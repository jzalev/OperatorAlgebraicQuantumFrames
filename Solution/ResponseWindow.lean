module
public import Solution.WindowExhaustion
@[expose] public section
/-!
# A criterion on response data, without assuming a linear update

Columns are input records and their proposed successors, in the operator
coordinates of the new grade. Inputs may repeat and may be redundant. They
need only span. The two tests use overlaps and old transition insertions.
Neither test quantifies over candidate dynamics.
-/
namespace PalomarChallenge.WindowExhaustion
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq D]

def CompleteData (X : Matrix D R ℂ) : Prop :=
  Submodule.span ℂ (Set.range X.col) = ⊤

theorem right_inverse {X : Matrix D R ℂ} (hx : CompleteData X) :
    ∃ Z : Matrix R D ℂ, X * Z = 1 := by
  rw [CompleteData, ← Matrix.range_mulVecLin, LinearMap.range_eq_top] at hx
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp hx

theorem response_unique {X : Matrix D R ℂ} (hx : CompleteData X)
    {M N : Operator D} (e : M * X = N * X) : M = N := by
  obtain ⟨Z,hz⟩ := right_inverse hx
  have h := congrArg (fun B => B * Z) e
  simpa only [Matrix.mul_assoc, hz, Matrix.mul_one] using h

/-- Even linearity is a conclusion on a spanning input family. Equality
of the full Gram matrices is necessary and sufficient. -/
theorem unitary_response (X Y : Matrix D R ℂ) (hx : CompleteData X) :
    Xᴴ * X = Yᴴ * Y ↔ ∃! U : Operator D, IsMatrixUnitary U ∧ U * X = Y := by
  constructor
  · intro h
    obtain ⟨Z,hz⟩ := right_inverse hx
    let U := Y * Z
    have hu : Uᴴ * U = 1 := by
      unfold U
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ,
        ← h, Matrix.mul_assoc Xᴴ, hz, Matrix.mul_one, ← Matrix.conjTranspose_mul,
        hz, Matrix.conjTranspose_one]
    have hu' : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl D)).mp hu
    have he : Uᴴ * Y = X := by
      unfold U
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc,
        ← Matrix.conjTranspose_mul, hz, Matrix.conjTranspose_one, Matrix.one_mul]
    have hv : U * X = Y := by
      rw [← he, ← Matrix.mul_assoc, hu', Matrix.one_mul]
    exact ⟨U,⟨⟨hu,hu'⟩,hv⟩,fun _ hv' => response_unique hx (hv'.2.trans hv.symm)⟩
  · rintro ⟨U,⟨hu,rfl⟩,_⟩
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu.1,
      Matrix.one_mul]

theorem insertion_iff {X Y : Matrix D R ℂ} (hx : CompleteData X)
    {U : Operator D} (hu : IsMatrixUnitary U) (h : U * X = Y) (A : Operator D) :
    Xᴴ * A * X = Yᴴ * A * Y ↔ U * A = A * U := by
  subst Y
  constructor
  · intro he
    obtain ⟨Z,hz⟩ := right_inverse hx
    have h1 := congrArg (fun B => Zᴴ * B * Z) he
    simp only [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hz,
      Matrix.conjTranspose_one, Matrix.one_mul] at h1
    simp only [Matrix.mul_assoc, hz, Matrix.mul_one] at h1
    have h2 := congrArg (fun B => U * B) h1
    simpa only [← Matrix.mul_assoc, hu.2, Matrix.one_mul] using h2
  · intro hc
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ A (U * X), ← Matrix.mul_assoc A U,
      ← hc, Matrix.mul_assoc U A, Matrix.mul_assoc Xᴴ Uᴴ, ← Matrix.mul_assoc Uᴴ U,
      hu.1, Matrix.one_mul, Matrix.mul_assoc]

abbrev Records (k : ℕ) (ι : Type) := Matrix (Address (k+1)) ι ℂ

/-- The forward table contains no prior window, tangent, geometry or
hypothesis that the record update is linear or unitary. -/
def SameResponses (k : ℕ) (X Y : Records k R) : Prop :=
  Xᴴ * X = Yᴴ * Y ∧ ∀ i j : Address k,
    Xᴴ * extendComparison k (T i j) * X = Yᴴ * extendComparison k (T i j) * Y

/-- The only possible global response is a lift of a unique window, precisely
when the overlap and insertion tests agree. Every such window is admitted. -/
theorem window_iff_responses (k : ℕ) (X Y : Records k R) (hx : CompleteData X) :
    SameResponses k X Y ↔
      ∃! W : WindowOperator, IsMatrixUnitary W ∧ liftWindow k W * X = Y := by
  constructor
  · rintro ⟨h0,h⟩
    obtain ⟨U,⟨hu,he⟩,_⟩ := (unitary_response X Y hx).mp h0
    have hp : Preserves k U := fun i j => (insertion_iff hx hu he _).mp (h i j)
    obtain ⟨W,⟨hw,rfl⟩,_⟩ := (unique_window_iff k U).mp ⟨hu,hp⟩
    exact ⟨W,⟨hw,he⟩,fun _ h' => window_injective k (response_unique hx (h'.2.trans he.symm))⟩
  · rintro ⟨W,⟨hw,he⟩,_⟩
    have hu := liftWindow_unitary k hw
    have hp := ((unique_window_iff k _).mpr
      ⟨W,⟨hw,rfl⟩, fun _ hh => window_injective k hh.2.symm⟩).2
    refine ⟨(unitary_response X Y hx).mpr ⟨_,⟨hu,he⟩,
      fun _ h => response_unique hx (h.2.trans he.symm)⟩,?_⟩
    exact fun i j => (insertion_iff hx hu he _).mpr (hp i j)


/-- The data and even the number of tests may vary with every history.
The resulting family is unique on *all* histories, including zero weight
histories if they have been tested. The blank-input column is the original
record construction. Its completion cancels in both orders. -/
theorem family_iff_responses
    {I : (k : ℕ) → Word k → Type} [∀ k j, Fintype (I k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (I k j))
    (hx : ∀ k j, CompleteData (X k j)) :
    (∀ k j, SameResponses k (X k j) (Y k j)) ↔
    ∃! V : ParentDirections, UnitaryDirections V ∧
      (∀ k j, liftWindow k (V k j) * X k j = Y k j) ∧
      (∀ k j, IsMatrixUnitary (closedDilation (V k j)) ∧
        ∀ μ, dilationBlock (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ) := by
  constructor
  · intro h
    have hr := fun k j => (window_iff_responses k _ _ (hx k j)).mp (h k j)
    let V : ParentDirections := fun k j => Classical.choose (hr k j)
    have hv (k : ℕ) (j : Word k) := Classical.choose_spec (hr k j)
    exact ⟨V, ⟨fun k j => (hv k j).1.1, fun k j => (hv k j).1.2,
      fun k j => closed_dilation _ (hv k j).1.1⟩,
      fun W hw => funext fun k => funext fun j =>
        (hv k j).2 (W k j) ⟨hw.1 k j,hw.2.1 k j⟩⟩
  · rintro ⟨V,⟨hv,he,_⟩,_⟩ k j
    exact (window_iff_responses k _ _ (hx k j)).mpr
      ⟨V k j,⟨hv k j, he k j⟩,fun _ h =>
        window_injective k (response_unique (hx k j) (h.2.trans (he k j).symm))⟩

end
end PalomarChallenge.WindowExhaustion
