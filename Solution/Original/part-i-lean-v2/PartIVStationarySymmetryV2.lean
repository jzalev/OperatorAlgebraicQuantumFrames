module
public import PartIVRootedFullEnumerationV2
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section

/-! # Fixed signature and defect actions and their restrictions

The input group acts by represented unitary symmetries. Its fixed-data
subgroup and the image on the retained window are consequences of that
action. The full-parent instance applies the calculation to actual window
adjoint actions.
-/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators InnerProductSpace

section FixedData

variable {M G : Type*} [Monoid M] [Group G]

/-- Invertible operators commuting with every recorded operator. -/
def operatorStabilizer (data : Set M) : Subgroup Mˣ where
  carrier := {g | ∀ A ∈ data, Commute (g : M) A}
  one_mem' := fun A _ => Commute.one_left A
  mul_mem' := fun h₁ h₂ A hA => (h₁ A hA).mul_left (h₂ A hA)
  inv_mem' := fun h A hA => (h A hA).units_inv_left

/-- The fixed-data subgroup within an already represented group of
symmetries. The reference operators need not be invertible. -/
def fixedDataSymmetries (ρ : G →* Mˣ) (data : Set M) : Subgroup G :=
  (operatorStabilizer data).comap ρ

theorem fixedDataSymmetries_image (ρ : G →* Mˣ) (data : Set M) :
    (fixedDataSymmetries ρ data).map ρ =
      ((⊤ : Subgroup G).map ρ) ⊓ operatorStabilizer data := by
  ext u
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, Subgroup.mem_top g, rfl⟩, hg⟩
  · rintro ⟨⟨g, _, rfl⟩, hg⟩
    exact ⟨g, hg, rfl⟩

end FixedData

section SignatureData

variable {L R ResolutionPair Plaquette : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The window representation of unitary conjugation. -/
def boundaryAdjointRepresentation :
    Matrix.unitaryGroup (Fin 4) ℂ →* Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ where
  toFun U := ⟨barredUnitary (U : BoundaryMatrix), barredUnitary_unitary U.prop⟩
  map_one' := Subtype.ext barredUnitary_one
  map_mul' U V := Subtype.ext (barredUnitary_mul (U : BoundaryMatrix) (V : BoundaryMatrix)).symm

private theorem mem_unitaryCentralizer_iff
    (U : Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ) (X : Superoperator (Fin 4)) :
    X ∈ StarSubalgebra.centralizer ℂ ({(U : Superoperator (Fin 4))} : Set _) ↔
      Commute (U : Superoperator (Fin 4)) X := by
  rw [StarSubalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · exact fun h => h.1
  · intro h
    have hu : Commute (↑(Unitary.toUnits U) : Superoperator (Fin 4)) X := h
    have hinv := hu.units_inv_left
    rw [← map_inv] at hinv
    exact ⟨h.eq, hinv.eq⟩

/-- The stabilizer of the generated algebra is tested on the actual
corner projectors and the six represented plaquette actions. -/
theorem commutesWithSignatureAlgebra_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (U : Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ) :
    (∀ X ∈ signatureTransitionAlgebra PL PR W, Commute (U : Superoperator (Fin 4)) X) ↔
      (∀ q i n, Commute (U : Superoperator (Fin 4))
        (cornerProjection (PL q) (PR q) i n)) ∧
      (∀ p, Commute (U : Superoperator (Fin 4)) (W p)) := by
  rw [signatureTransitionAlgebra_eq_adjoin PL PR W r hL hR]
  constructor
  · intro h
    exact ⟨fun q i n => h _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨q, (i,n), rfl⟩)),
      fun p => h _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩))⟩
  · rintro ⟨hcorner, hplaquette⟩
    have hle :
        StarAlgebra.adjoin ℂ (signatureCornerProjectors PL PR ∪ Set.range W) ≤
          StarSubalgebra.centralizer ℂ ({(U : Superoperator (Fin 4))} : Set _) := by
      apply StarAlgebra.adjoin_le
      rintro X (⟨q, ⟨i,n⟩, rfl⟩ | ⟨p,rfl⟩)
      · exact (mem_unitaryCentralizer_iff _ _).2 (hcorner q i n)
      · exact (mem_unitaryCentralizer_iff _ _).2 (hplaquette p)
    exact fun X hX => (mem_unitaryCentralizer_iff _ _).1 (hle hX)

/-- A window adjoint symmetry of the full rooted parent is trivial on its
window when it commutes with the actual signature and plaquette data. -/
theorem rootedFull_boundaryAdjointStabilizer_eq_one
    (U : Matrix.unitaryGroup (Fin 4) ℂ)
    (hcorner : ∀ (s : Fin 3) (i n : Fin 2), Commute (barredUnitary (U : BoundaryMatrix))
      (cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n))
    (hW : ∀ p : Fin 6, Commute (barredUnitary (U : BoundaryMatrix))
      (barredUnitary (stationaryPauliParentPlaquette stationaryFullParent p))) :
    boundaryAdjointRepresentation U = 1 := by
  obtain ⟨z, hz⟩ := rootedFull_commutant_scalar _ hcorner hW
  have hfix : act (barredUnitary (U : BoundaryMatrix)) (1 : BoundaryMatrix) = 1 := by
    rw [barredUnitary_apply]
    simpa [adjointAction] using (show IsMatrixUnitary (U : BoundaryMatrix) from U.prop).2
  rw [hz] at hfix
  have hz₁ : z = 1 := by
    have hentry := congrArg (fun X : BoundaryMatrix => X 0 0) hfix
    simpa [act, Matrix.smul_mulVec, Matrix.one_mulVec, vec, Matrix.one_apply_eq] using hentry
  apply Subtype.ext
  change barredUnitary (U : BoundaryMatrix) = 1
  simpa only [hz₁, one_smul] using hz

/-- Any represented source group acting by window adjunction has trivial
fixed-data image for the full rooted witness. This conclusion does not
require surjectivity of the representation. -/
theorem rootedFull_fixedBoundaryImage_eq_bot {G : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup (Fin 4) ℂ) :
    let A := signatureTransitionAlgebra (fun _ : Fin 3 => rootedLeftResolution)
      (fun s => rootedRightResolution s.succ)
      (fun p : Fin 6 => barredUnitary (stationaryPauliParentPlaquette stationaryFullParent p))
    let action := Unitary.toUnits.comp (boundaryAdjointRepresentation.comp ρ)
    (fixedDataSymmetries action (A : Set (Superoperator (Fin 4)))).map action = ⊥ := by
  intro A action
  apply le_antisymm _ bot_le
  rintro u ⟨g, hg, rfl⟩
  have hdata : ∀ X ∈ A, Commute (barredUnitary (ρ g : BoundaryMatrix)) X := hg
  have htests :=
    (commutesWithSignatureAlgebra_iff _ _ _ (0 : Fin 3) rfl rfl
      (boundaryAdjointRepresentation (ρ g))).1 hdata
  have hact := rootedFull_boundaryAdjointStabilizer_eq_one (ρ g) htests.1 htests.2
  change Unitary.toUnits (boundaryAdjointRepresentation (ρ g)) = 1
  simp [hact]

end SignatureData

section RetainedWindow

variable {ι G Sector : Type*} [Fintype ι] [DecidableEq ι] [Group G]

def matrixIsometry :
    Matrix.unitaryGroup ι ℂ →*
      (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    (Unitary.map (StarMonoidHom.ofClass
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))).toMonoidHom

/-- The retained subspace in orthonormal window coordinates. In the
signature algebra application, §P§ is the sum of the retained sector
projectors. -/
abbrev retainedWindow (P : Operator ι) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P).toLinearMap

private theorem matrixIsometry_preserves_range
    (U : Matrix.unitaryGroup ι ℂ) (P : Operator ι) (h : Commute (U : Operator ι) P)
    (x : EuclideanSpace ℂ ι) (hx : x ∈ retainedWindow P) :
    matrixIsometry U x ∈ retainedWindow P := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨matrixIsometry U y, ?_⟩
  have hc := (h.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))).eq
  exact congrArg (fun f : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => f y) hc.symm

theorem retainedWindow_map_eq
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (data : Set (Operator ι))
    (P : Operator ι) (hP : P ∈ data)
    (g : fixedDataSymmetries (Unitary.toUnits.comp ρ) data) :
    (retainedWindow P).map (matrixIsometry (ρ g)).toLinearEquiv.toLinearMap =
      retainedWindow P := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact matrixIsometry_preserves_range (ρ g) P (g.prop P hP) x hx
  · intro x hx
    have hinv : Commute (ρ (↑(g⁻¹) : G) : Operator ι) P := (g⁻¹).prop P hP
    have hmem := matrixIsometry_preserves_range (ρ (↑(g⁻¹) : G)) P hinv x hx
    refine ⟨_, hmem, ?_⟩
    change (matrixIsometry (ρ g) * matrixIsometry (ρ (↑(g⁻¹) : G))) x = x
    rw [← map_mul, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one, map_one]
    rfl

/-- A fixed-data symmetry restricts unitarily to the retained window. -/
def retainedSectorRepresentation
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (data : Set (Operator ι))
    (P : Operator ι) (hP : P ∈ data) :
    fixedDataSymmetries (Unitary.toUnits.comp ρ) data →*
      (retainedWindow P ≃ₗᵢ[ℂ] retainedWindow P) where
  toFun g :=
    ((matrixIsometry (ρ g)).submoduleMap (retainedWindow P)).trans
      (LinearIsometryEquiv.ofEq _ _ (retainedWindow_map_eq ρ data P hP g))
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change matrixIsometry (ρ 1) (x : EuclideanSpace ℂ ι) = _
    rw [map_one, map_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change matrixIsometry (ρ ((g : G) * (h : G))) (x : EuclideanSpace ℂ ι) =
      matrixIsometry (ρ g) (matrixIsometry (ρ h) (x : EuclideanSpace ℂ ι))
    rw [map_mul, map_mul]
    rfl

theorem retainedSectorRepresentation_apply
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (data : Set (Operator ι))
    (P : Operator ι) (hP : P ∈ data)
    (g : fixedDataSymmetries (Unitary.toUnits.comp ρ) data) (x : retainedWindow P) :
    (retainedSectorRepresentation ρ data P hP g x : EuclideanSpace ℂ ι) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ g : Operator ι)
        (x : EuclideanSpace ℂ ι) := rfl

/-- Retaining several central sectors uses the same restriction
homomorphism for their sum. Each sector projector belongs to the
generated algebra, hence so does the sum. -/
def retainedSectorGroup
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : StarSubalgebra ℂ (Operator ι)) (retained : Finset Sector)
    (P : Sector → Operator ι) (hP : ∀ c ∈ retained, P c ∈ A) :
    Subgroup (retainedWindow (∑ c ∈ retained, P c) ≃ₗᵢ[ℂ]
      retainedWindow (∑ c ∈ retained, P c)) :=
  (retainedSectorRepresentation ρ (A : Set (Operator ι)) (∑ c ∈ retained, P c)
    (A.sum_mem hP)).range

/-- The range of the retained sum is exactly the span of the retained
sector ranges, using the actual mutually annihilating projectors. -/
theorem retainedWindow_sum_eq_iSup
    (retained : Finset Sector) (P : Sector → Operator ι) (hP : ∀ c, P c * P c = P c)
    (horth : ∀ c d, c ≠ d → P c * P d = 0) :
    retainedWindow (∑ c ∈ retained, P c) =
      ⨆ c : {i // i ∈ retained}, retainedWindow (P c) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (∑ c ∈ retained, P c) x ∈ _
    rw [map_sum, sum_apply]
    apply Submodule.sum_mem
    intro c hc
    exact le_iSup (fun d : {i // i ∈ retained} => retainedWindow (P d)) ⟨c, hc⟩ ⟨x, rfl⟩
  · apply iSup_le
    intro c
    rintro _ ⟨x, rfl⟩
    refine ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P c) x, ?_⟩
    have hsum : (∑ d ∈ retained, P d) * P c = P c := by
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem c.val c.prop, hP]
      intro d _ hd
      exact horth d c hd
    have he := congrArg (fun M : Operator ι => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M x) hsum
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (∑ d ∈ retained, P d)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P c) x) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P c) x
    simpa only [map_mul, mul_apply_eq_comp] using he

/-- Orthogonality of two retained ranges follows from the zero product
of their projectors in the same window coordinates. -/
theorem retainedWindow_orthogonal
    (P Q : Operator ι) (hP : Pᴴ = P) (hPQ : P * Q = 0)
    (x y : EuclideanSpace ℂ ι) (hx : x ∈ retainedWindow P)
    (hy : y ∈ retainedWindow Q) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  let f := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hadj : ContinuousLinearMap.adjoint (f P) = f P := by
    change star (f P) = f P
    rw [← map_star, Matrix.star_eq_conjTranspose, hP]
  change ⟪f P v, f Q w⟫_ℂ = 0
  calc
    _ = ⟪v, (f P * f Q) w⟫_ℂ := by
      have hinner := ContinuousLinearMap.adjoint_inner_left (f P) (f Q w) v
      rw [hadj] at hinner
      exact hinner
    _ = 0 := by rw [← map_mul, hPQ, map_zero, zero_apply, inner_zero_right]

end RetainedWindow

section FusionProducts

variable {A : Type*} [Monoid A] {n : ℕ} {Factor : Fin n → Type*}

/-- The product of the embedded factors intertwines the common action
once that action agrees on each actual embedded factor. The ordering is
the ordering of the factor embeddings. -/
theorem fusionProduct_equivariant (U : A ≃* A)
    (ι : (i : Fin n) → Factor i → A) (G : (i : Fin n) → Factor i → Factor i)
    (h : ∀ i X, U (ι i X) = ι i (G i X)) (X : ∀ i, Factor i) :
    U (List.ofFn (fun i => ι i (X i))).prod =
      (List.ofFn (fun i => ι i (G i (X i)))).prod := by
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => h i (X i)))

/-- Two lifts agreeing on all represented factors also agree on every
embedded product of those factors. -/
theorem fusionProduct_same_restriction (U V : A ≃* A)
    (ι : (i : Fin n) → Factor i → A)
    (h : ∀ i X, U (ι i X) = V (ι i X)) (X : ∀ i, Factor i) :
    U (List.ofFn (fun i => ι i (X i))).prod =
      V (List.ofFn (fun i => ι i (X i))).prod := by
  simp only [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => h i (X i)))

end FusionProducts

/-- Agreement of stationary lifts extends from the embedded products to
their whole complex linear span. -/
theorem fusionSpan_same_restriction {A : Type*} [Semiring A] [Algebra ℂ A]
    {n : ℕ} {Factor : Fin n → Type*} (U V : A ≃ₐ[ℂ] A)
    (ι : (i : Fin n) → Factor i → A)
    (h : ∀ i X, U (ι i X) = V (ι i X))
    (Y : A)
    (hY : Y ∈ Submodule.span ℂ
      (Set.range fun X : ∀ i, Factor i => (List.ofFn fun i => ι i (X i)).prod)) :
    U Y = V Y := by
  have hspan : Submodule.span ℂ
      (Set.range fun X : ∀ i, Factor i => (List.ofFn fun i => ι i (X i)).prod) ≤
      LinearMap.eqLocus U.toLinearMap V.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    exact LinearMap.mem_eqLocus.mpr (fusionProduct_same_restriction U.toMulEquiv V.toMulEquiv ι h X)
  exact LinearMap.mem_eqLocus.mp (hspan hY)













end
end BoundaryV2
