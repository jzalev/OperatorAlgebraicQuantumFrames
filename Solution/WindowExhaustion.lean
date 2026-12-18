module
public import Solution.CornerAlgebra
public import Solution.WindowSymmetry
public import BoundaryV2.TwoCopies
@[expose] public section

/-!
# From elementary responses to the U(4) commutant

The algebra in the first theorem is abstract. It need not be presented as
operators on a previously chosen Hilbert space. The fixed labels below match
the partial isometries of a complete scalar-corner resolution to transitions.
The second theorem concerns the actual extension of those transitions in
D039. The entire old action is tested by individual transition units alone.
-/
namespace PalomarChallenge.WindowExhaustion
open CornerAlgebra
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {P : A} {ι : Type*} [Fintype ι]

abbrev Address (k : ℕ) := FrameIndex k × FrameIndex k

theorem address_count (k : ℕ) : Fintype.card (Address k) = 4 ^ k := by
  rw [Fintype.card_prod, frame_card, ← mul_pow]
  rfl

/-- Relabel the abstract transitions by the actual D012 indices. -/
def represent (d : Resolution P ι) (k : ℕ) (e : ι ≃ Address k) :
    A ≃⋆ₐ[ℂ] Superoperator (FrameIndex k) :=
  d.coordinates.trans (Matrix.reindexStarAlgEquiv ℂ ℂ e)

theorem represent_E (d : Resolution P ι) (k : ℕ) (e : ι ≃ Address k) (i j : ι) :
    represent d k e (d.E i j) = T (e i) (e j) := by
  classical
  unfold represent
  rw [StarAlgEquiv.trans_apply, d.coordinates_E]
  ext a b
  change Matrix.single i j (1 : ℂ) (e.symm a) (e.symm b) =
    Matrix.single (e i) (e j) (1 : ℂ) a b
  simp [Matrix.single_apply, Equiv.eq_symm_apply]

/-- Once the endpoint transitions are identified there is no undetermined
linear part of the frame algebra on which another representation can differ. -/
theorem representation_unique (d : Resolution P ι) (k : ℕ) (e : ι ≃ Address k) :
    ∃! F : A ≃⋆ₐ[ℂ] Superoperator (FrameIndex k), ∀ i j, F (d.E i j) = T (e i) (e j) := by
  refine ⟨represent d k e, represent_E d k e, ?_⟩
  intro F h
  apply StarAlgEquiv.ext
  intro a
  rw [← d.expand_coeff a, Resolution.expand]
  simp only [map_sum, map_smul, h, represent_E]

/-- No fixed carrier is assumed. A resolution with the number of distinct
records gives the full frame algebra, including all 16^k relations. -/
theorem grade (d : Resolution P ι) (k : ℕ) (h : Fintype.card ι = 4^k) :
    Module.finrank ℂ A = 16^k ∧
    ∃ e : ι ≃ Address k, ∃! F : A ≃⋆ₐ[ℂ] Superoperator (FrameIndex k),
      ∀ i j, F (d.E i j) = T (e i) (e j) := by
  constructor
  · rw [d.dimension,h,← mul_pow]
    rfl
  · let e := Fintype.equivOfCardEq (h.trans (address_count k).symm)
    exact ⟨e,representation_unique d k e⟩

/-- Each inherited elementary transition is a separate record test. -/
def Preserves (k : ℕ) (M : Superoperator (FrameIndex (k+1))) : Prop :=
  ∀ i j : Address k, M * extendComparison k (T i j) = extendComparison k (T i j) * M

private theorem amplified_sum (k : ℕ) (X : Superoperator (FrameIndex k)) :
    X ⊗ₖ (1 : WindowOperator) =
      ∑ i, ∑ j, X i j • (T i j ⊗ₖ (1 : WindowOperator)) := by
  ext a b
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    T, Matrix.single_apply, ite_mul, mul_ite, ite_and]

theorem all_inherited (k : ℕ) (M : Superoperator (FrameIndex (k+1))) :
    Preserves k M ↔ ∀ X : Superoperator (FrameIndex k),
      tensorCoordinates k M * (X ⊗ₖ (1 : WindowOperator)) =
      (X ⊗ₖ (1 : WindowOperator)) * tensorCoordinates k M := by
  constructor
  · intro hm X
    have h (i j : Address k) := congrArg (tensorCoordinates k) (hm i j)
    simp only [map_mul, extendComparison, StarAlgEquiv.apply_symm_apply] at h
    rw [amplified_sum k X]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
  · intro h i j
    apply (tensorCoordinates k).injective
    change tensorCoordinates k (M * extendComparison k (T i j)) =
      tensorCoordinates k (extendComparison k (T i j) * M)
    rw [map_mul, map_mul, extendComparison, StarAlgEquiv.apply_symm_apply]
    exact h _

theorem window_injective (k : ℕ) : Function.Injective (liftWindow k) := by
  intro U W h
  have he := congrArg (tensorCoordinates k) h
  simp only [liftWindow, StarAlgEquiv.apply_symm_apply] at he
  let z : Address k := (origin k, origin k)
  ext a b
  have ha := congrArg (fun M : Operator (Address k × WindowIndex) => M (z,a) (z,b)) he
  simpa [Matrix.kroneckerMap_apply] using ha

/-- Exhaustion in both directions. The full transition tests force one
and only one window. Every unitary on that window passes the tests. -/
theorem unique_window_iff (k : ℕ) (M : Superoperator (FrameIndex (k+1))) :
    IsMatrixUnitary M ∧ Preserves k M ↔
      ∃! W : WindowOperator, IsMatrixUnitary W ∧ M = liftWindow k W := by
  have fac := BoundaryV2.tensor_factor_unitary_commutant (origin k,origin k) (tensorCoordinates k M)
  constructor
  · rintro ⟨hu, hp⟩
    obtain ⟨W,hw,he⟩ := fac.mp ⟨(all_inherited k M).mp hp,tensorCoordinates_unitary k hu⟩
    have hm : M = liftWindow k W := by
      rw [liftWindow, ← he, StarAlgEquiv.symm_apply_apply]
    exact ⟨W,⟨hw,hm⟩,fun _ h => window_injective k (h.2.symm.trans hm)⟩
  · rintro ⟨W,⟨hw,rfl⟩,_⟩
    exact ⟨liftWindow_unitary k hw, (all_inherited k _).mpr
      (fac.mpr ⟨W,hw, (tensorCoordinates k).apply_symm_apply _⟩).1⟩

end
end PalomarChallenge.WindowExhaustion
