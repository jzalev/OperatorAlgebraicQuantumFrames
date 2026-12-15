module
public import PartIVGeneralSectorQuadraticV2
public import PartIVSignatureSectorActionV2
public import PartIVStationaryCommutantV2
@[expose] public section

/-!
# Part IV · Sector enumeration for diagonal stationary plaquettes

The signature resolutions remain those of the parent. If its plaquettes
are diagonal in the same branch coordinates, all of IV.2(i)'s generators
are diagonal on matrix units. Their joint eigenvalues determine the
minimal central sectors and the compressed ordered-frame spectra.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open scoped Matrix BigOperators Kronecker

section JointSectors

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]

def diagonalTestAlgebra (f : G → ι → ℂ) : StarSubalgebra ℂ (Operator ι) :=
  StarAlgebra.adjoin ℂ (Set.range fun g => Matrix.diagonal (f g))

def diagonalJointSector (f : G → ι → ℂ) (a : ι) : Operator ι := by
  classical
  exact Matrix.diagonal fun b => if ∀ g, f g b = f g a then 1 else 0

theorem diagonalTestAlgebra_entries (f : G → ι → ℂ) {A : Operator ι}
    (hA : A ∈ diagonalTestAlgebra f) :
    ∃ d : ι → ℂ, A = Matrix.diagonal d ∧
      ∀ a b, (∀ g, f g a = f g b) → d a = d b := by
  refine StarAlgebra.adjoin_induction
    (p := fun X _ => ∃ d : ι → ℂ, X = Matrix.diagonal d ∧
      ∀ a b, (∀ g, f g a = f g b) → d a = d b) ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨g, rfl⟩
    exact ⟨f g, rfl, fun _ _ h => h g⟩
  · intro z
    exact ⟨fun _ => z, rfl, fun _ _ _ => rfl⟩
  · rintro _ _ _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, Matrix.diagonal_add a b,
      fun i j h => by simp [ha i j h, hb i j h]⟩
  · rintro _ _ _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, Matrix.diagonal_mul_diagonal' _ _,
      fun i j h => by simp [ha i j h, hb i j h]⟩
  · rintro _ _ ⟨a, rfl, ha⟩
    exact ⟨star a, Matrix.diagonal_conjTranspose _,
      fun i j h => by simp [ha i j h]⟩

/-- For each test separately multiply the scalar interpolation factors
that equal one at its selected eigenvalue and vanish at the other
eigenvalues. This constructs the joint projector inside the algebra. -/
theorem diagonalJointSector_mem [Fintype G] (f : G → ι → ℂ) (a : ι) :
    diagonalJointSector f a ∈ diagonalTestAlgebra f := by
  classical
  let A := diagonalTestAlgebra f
  let D : (ι → ℂ) →ₐ[ℂ] Operator ι := Matrix.diagonalAlgHom ℂ
  let C := A.toSubalgebra.comap D
  let s := Finset.univ.filter (fun z : G × ι => f z.1 z.2 ≠ f z.1 a)
  let factor (z : G × ι) : ι → ℂ := fun b =>
    (f z.1 b - f z.1 z.2) / (f z.1 a - f z.1 z.2)
  have hfactor (z : G × ι) : factor z ∈ C := by
    change Matrix.diagonal (factor z) ∈ A
    have hgen : Matrix.diagonal (f z.1) ∈ A :=
      StarAlgebra.mem_adjoin_of_mem ℂ ⟨z.1, rfl⟩
    have hscalar : algebraMap ℂ (Operator ι) (f z.1 z.2) ∈ A :=
      A.algebraMap_mem _
    have h := A.smul_mem (sub_mem hgen hscalar) (f z.1 a - f z.1 z.2)⁻¹
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub, ← Matrix.diagonal_smul] at h
    exact (show Matrix.diagonal (factor z) =
      Matrix.diagonal ((f z.1 a - f z.1 z.2)⁻¹ • (f z.1 - fun _ => f z.1 z.2)) from by
        congr 1
        funext b
        simp only [factor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
        exact mul_comm _ _).symm ▸ h
  have hprod : (∏ z ∈ s, factor z) ∈ C := prod_mem fun z _ => hfactor z
  have heq : (∏ z ∈ s, factor z) =
      fun b => @ite ℂ (∀ g, f g b = f g a) (Classical.propDecidable _) 1 0 := by
    funext b
    rw [Finset.prod_apply]
    by_cases hb : ∀ g, f g b = f g a
    · rw [ite_eq_left hb]
      apply Finset.prod_eq_one
      intro z hz
      have hne : f z.1 z.2 ≠ f z.1 a := (Finset.mem_filter.mp hz).2
      unfold factor
      rw [hb z.1, div_self (sub_ne_zero.mpr hne.symm)]
    · rw [ite_eq_right hb]
      push Not at hb
      obtain ⟨g, hg⟩ := hb
      exact Finset.prod_eq_zero (i := (g,b)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
        (by simp [factor])
  change D (∏ z ∈ s, factor z) ∈ A at hprod
  rw [heq] at hprod
  exact hprod

open Classical in
theorem diagonalJointSector_rank (f : G → ι → ℂ) (a : ι) :
    (diagonalJointSector f a).rank = Fintype.card {b // ∀ g, f g b = f g a} := by
  classical
  rw [diagonalJointSector, Matrix.rank_diagonal]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro b
  by_cases h : ∀ g, f g b = f g a <;> simp [h]

end JointSectors

section BoundarySectors

variable {G : Type*}

private theorem diagonalTestProjection_has_entry
    (f : G → (Fin 4 × Fin 4) → ℂ) (a : Fin 4 × Fin 4) :
    diagonalJointSector f a a a = 1 := by
  simp [diagonalJointSector]

private theorem diagonalProjection_entry_eq_one
    {d : (Fin 4 × Fin 4) → ℂ}
    (h : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d)
    (a : Fin 4 × Fin 4) (ha : d a ≠ 0) : d a = 1 := by
  rw [Matrix.diagonal_mul_diagonal'] at h
  have he := congrArg (fun M : BoundaryDefect => M a a) h
  simp only [Matrix.diagonal_apply_eq] at he
  exact mul_right_cancel₀ ha (by simpa only [one_mul] using he)

private theorem exists_nonzero_diagonal_entry {d : (Fin 4 × Fin 4) → ℂ}
    (hd : Matrix.diagonal d ≠ 0) : ∃ a, d a ≠ 0 := by
  by_contra! h
  have hz : d = 0 := funext h
  exact hd (by simp [hz])

theorem diagonalJointSector_isCentral [Fintype G] (f : G → (Fin 4 × Fin 4) → ℂ)
    (a : Fin 4 × Fin 4) :
    IsCentralSectorProjection (diagonalTestAlgebra f) (diagonalJointSector f a) := by
  classical
  refine ⟨diagonalJointSector_mem f a, ?_, ?_, ?_, ?_⟩
  · rw [diagonalJointSector, Matrix.diagonal_conjTranspose]
    congr 1
    funext b
    by_cases h : ∀ g, f g b = f g a <;> simp [h]
  · rw [diagonalJointSector, Matrix.diagonal_mul_diagonal']
    congr 1
    funext b
    by_cases h : ∀ g, f g b = f g a <;> simp [h]
  · intro hzero
    have h := diagonalTestProjection_has_entry f a
    rw [hzero, Matrix.zero_apply] at h
    exact zero_ne_one h
  · intro A hA
    obtain ⟨d, rfl, _⟩ := diagonalTestAlgebra_entries f hA
    change diagonalJointSector f a * Matrix.diagonal d =
      Matrix.diagonal d * diagonalJointSector f a
    rw [diagonalJointSector, Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- A row for every nonempty joint class, and every minimal central
projection is exactly one such row. -/
theorem diagonalTestMinimalSector_iff [Fintype G] (f : G → (Fin 4 × Fin 4) → ℂ)
    (Q : BoundaryDefect) :
    IsMinimalCentralSectorProjection (diagonalTestAlgebra f) Q ↔
      ∃ a, Q = diagonalJointSector f a := by
  classical
  constructor
  · rintro ⟨hQ, hmin⟩
    obtain ⟨d, hQdiag, hclass⟩ := diagonalTestAlgebra_entries f hQ.mem
    have hd : Matrix.diagonal d ≠ 0 := hQdiag ▸ hQ.nonzero
    obtain ⟨a, ha⟩ := exists_nonzero_diagonal_entry hd
    have ha1 := diagonalProjection_entry_eq_one (hQdiag ▸ hQ.idempotent) a ha
    refine ⟨a, (hmin _ (diagonalJointSector_isCentral f a) ?_).symm⟩
    rw [hQdiag, diagonalJointSector, Matrix.diagonal_mul_diagonal']
    congr 1
    funext b
    by_cases hb : ∀ g, f g b = f g a
    · simp [hb, hclass b a hb, ha1]
    · simp [hb]
  · rintro ⟨a, rfl⟩
    refine ⟨diagonalJointSector_isCentral f a, ?_⟩
    intro T hT hle
    obtain ⟨d, rfl, hclass⟩ := diagonalTestAlgebra_entries f hT.mem
    obtain ⟨b, hb⟩ := exists_nonzero_diagonal_entry hT.nonzero
    have hb1 := diagonalProjection_entry_eq_one hT.idempotent b hb
    have hsub (c : Fin 4 × Fin 4) (hc : ¬∀ g, f g c = f g a) : d c = 0 := by
      rw [diagonalJointSector, Matrix.diagonal_mul_diagonal'] at hle
      have he := congrArg (fun M : BoundaryDefect => M c c) hle
      simpa [hc] using he.symm
    have hba : ∀ g, f g b = f g a := by
      by_contra h
      exact hb (hsub b h)
    rw [diagonalJointSector]
    congr 1
    funext c
    by_cases hc : ∀ g, f g c = f g a
    · rw [ite_eq_left hc, hclass c b (fun g => (hc g).trans (hba g).symm), hb1]
    · rw [ite_eq_right hc, hsub c hc]

end BoundarySectors

section StationaryRows

variable {L R ResolutionPair : Type*} [Fintype L] [DecidableEq L]
variable [Fintype R] [DecidableEq R] [Fintype ResolutionPair]

abbrev StationaryDiagonalIndex (ResolutionPair L R : Type*) :=
  (ResolutionPair × L × R) ⊕ Fin 6

def diagonalWindowTest
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Fin 6 → BoundaryMatrix) :
    StationaryDiagonalIndex ResolutionPair L R → (Fin 4 × Fin 4) → ℂ
  | .inl (q, i, n), (a, b) => (PL q).proj i a a * (PR q).proj n b b
  | .inr p, (a, b) => W p a a * star (W p b b)

/-- The joint row label uses both corner coordinates and the eigenvalues
of the six plaquette adjoint actions of the actual parent. -/
def stationaryDiagonalTest
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) :
    StationaryDiagonalIndex ResolutionPair L R → (Fin 4 × Fin 4) → ℂ :=
  diagonalWindowTest PL PR (stationaryPauliParentPlaquette V)

omit [Fintype ResolutionPair] in
private theorem diagonalWindowTest_plaquette
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Fin 6 → BoundaryMatrix) (p : Fin 6)
    (hW : W p = Matrix.diagonal (fun a => W p a a)) :
    barredUnitary (W p) = Matrix.diagonal (diagonalWindowTest PL PR W (.inr p)) := by
  conv_lhs => rw [hW]
  rw [barredUnitary, twoSided, Matrix.diagonal_conjTranspose, Matrix.diagonal_transpose,
    Matrix.diagonal_kronecker_diagonal]
  rfl

omit [Fintype ResolutionPair] in
private theorem diagonalWindowTransitionAlgebra_eq
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Fin 6 → BoundaryMatrix)
    (hPL : ∀ q i, (PL q).proj i = Matrix.diagonal (fun a => (PL q).proj i a a))
    (hPR : ∀ q n, (PR q).proj n = Matrix.diagonal (fun a => (PR q).proj n a a))
    (hW : ∀ p, W p = Matrix.diagonal (fun a => W p a a))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1) :
    signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) =
      diagonalTestAlgebra (diagonalWindowTest PL PR W) := by
  rw [signatureTransitionAlgebra_eq_adjoin PL PR _ r hL hR, diagonalTestAlgebra]
  congr 1
  have hcorner (q : ResolutionPair) (i : L) (n : R) :
      cornerProjection (PL q) (PR q) i n =
        Matrix.diagonal (diagonalWindowTest PL PR W (.inl (q, i, n))) := by
    rw [cornerProjection, twoSided]
    conv_lhs => rw [hPL q i, hPR q n, Matrix.diagonal_transpose,
      Matrix.diagonal_kronecker_diagonal]
    rfl
  ext X
  constructor
  · rintro (⟨q, ⟨i, n⟩, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨.inl (q,i,n), (hcorner q i n).symm⟩
    · exact ⟨.inr p, (diagonalWindowTest_plaquette PL PR W p (hW p)).symm⟩
  · rintro ⟨⟨q, i, n⟩ | p, rfl⟩
    · exact Or.inl ⟨q, (i,n), (hcorner q i n).symm⟩
    · exact Or.inr ⟨p, diagonalWindowTest_plaquette PL PR W p (hW p)⟩

omit [Fintype ResolutionPair] in
theorem stationaryDiagonalTransitionAlgebra_eq
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix)
    (hPL : ∀ q i, (PL q).proj i = Matrix.diagonal (fun a => (PL q).proj i a a))
    (hPR : ∀ q n, (PR q).proj n = Matrix.diagonal (fun a => (PR q).proj n a a))
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1) :
    signatureTransitionAlgebra PL PR (fun p => barredUnitary (stationaryPauliParentPlaquette V p)) =
      diagonalTestAlgebra (stationaryDiagonalTest PL PR V) :=
  diagonalWindowTransitionAlgebra_eq PL PR (stationaryPauliParentPlaquette V) hPL hPR hW r hL hR

theorem stationaryDiagonalMinimalSector_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix)
    (hPL : ∀ q i, (PL q).proj i = Matrix.diagonal (fun a => (PL q).proj i a a))
    (hPR : ∀ q n, (PR q).proj n = Matrix.diagonal (fun a => (PR q).proj n a a))
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (P : BoundaryDefect) :
    IsMinimalCentralSectorProjection
        (signatureTransitionAlgebra PL PR
          (fun p => barredUnitary (stationaryPauliParentPlaquette V p))) P ↔
      ∃ a, P = diagonalJointSector (stationaryDiagonalTest PL PR V) a := by
  rw [stationaryDiagonalTransitionAlgebra_eq PL PR V hPL hPR hW r hL hR]
  exact diagonalTestMinimalSector_iff _ _

private theorem diagonalTestDefectBlock {G : Type*}
    (f : G → (Fin 4 × Fin 4) → ℂ) (a : Fin 4 × Fin 4) (g : G) :
    diagonalJointSector f a * (Matrix.diagonal (f g) - 1) =
      (f g a - 1) • diagonalJointSector f a := by
  classical
  rw [diagonalJointSector, ← Matrix.diagonal_one', Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_smul]
  congr 1
  funext b
  by_cases h : ∀ r, f r b = f r a
  · simp [h, smul_eq_mul]
  · simp [h]

omit [Fintype ResolutionPair] in
/-- Each of the six projected defect maps is already scalar on its
selected joint sector. -/
theorem stationaryDiagonalDefectBlock
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) (a : Fin 4 × Fin 4) (p : Fin 6)
    (hW : stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun b => stationaryPauliParentPlaquette V p b b)) :
    diagonalJointSector (stationaryDiagonalTest PL PR V) a * stationaryOrientedDefect V p =
      (stationaryDiagonalTest PL PR V (.inr p) a - 1) •
        diagonalJointSector (stationaryDiagonalTest PL PR V) a := by
  rw [stationaryOrientedDefect,
    diagonalWindowTest_plaquette PL PR (stationaryPauliParentPlaquette V) p hW]
  exact diagonalTestDefectBlock (stationaryDiagonalTest PL PR V) a (.inr p)

omit [Fintype ResolutionPair] in
theorem stationaryDiagonalSector_retained_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) (a : Fin 4 × Fin 4)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun b => stationaryPauliParentPlaquette V p b b)) :
    (∃ p, diagonalJointSector (stationaryDiagonalTest PL PR V) a *
      stationaryOrientedDefect V p ≠ 0) ↔
    ∃ p, stationaryDiagonalTest PL PR V (.inr p) a ≠ 1 := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    intro hz
    apply hp
    rw [stationaryDiagonalDefectBlock PL PR V a p (hW p), hz, sub_self, zero_smul]
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    intro hz
    rw [stationaryDiagonalDefectBlock PL PR V a p (hW p)] at hz
    have he := congrArg (fun M : BoundaryDefect => M a a) hz
    simp only [Matrix.smul_apply, diagonalTestProjection_has_entry, smul_eq_mul, mul_one,
      Matrix.zero_apply] at he
    exact hp (sub_eq_zero.mp he)

theorem spatialSwapPlaquette_isDiagonal (z : unitary ℂ) (p : Fin 6) :
    stationaryPauliParentPlaquette (spatialSwapParent z) p =
      Matrix.diagonal (fun b => stationaryPauliParentPlaquette (spatialSwapParent z) p b b) := by
  simp only [spatialSwapParent_plaquette, spatialSwapPlaquetteInPauli]
  split
  · simp only [Matrix.diagonal_apply_eq]
  · split
    · simp only [Matrix.diagonal_apply_eq]
    · simp

/-- In a particular row count the appearances of a branch as the left
and the right index of an included matrix unit. -/
def diagonalSectorIncidence {G : Type*} (f : G → (Fin 4 × Fin 4) → ℂ)
    (a : Fin 4 × Fin 4) (i : Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b => ∀ g, f g (i,b) = f g a)).card +
    (Finset.univ.filter (fun b => ∀ g, f g (b,i) = f g a)).card

def stationaryDiagonalSectorWeight
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) (a : Fin 4 × Fin 4) : ℝ :=
  ∑ p : Fin 6, Complex.normSq (stationaryDiagonalTest PL PR V (.inr p) a - 1)

/-- For the selected sector of the actual diagonal stationary family the
three-root operator is already diagonal. Its three coefficients use the
same plaquette weight and the left/right matrix-unit counts of that row. -/
theorem stationaryDiagonalSectorSpatialQuadratic_eq
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) (a : Fin 4 × Fin 4)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun b => stationaryPauliParentPlaquette V p b b)) :
    stationaryGeneralSectorSpatialQuadratic V (diagonalJointSector (stationaryDiagonalTest PL PR V) a) =
      Matrix.diagonal (fun i : Fin 3 => (stationaryDiagonalSectorWeight PL PR V a : ℂ) *
        diagonalSectorIncidence (stationaryDiagonalTest PL PR V) a i.succ) := by
  classical
  let f := stationaryDiagonalTest PL PR V
  let P := diagonalJointSector f a
  let S (p : Fin 6) := P * stationaryOrientedDefect V p
  let c (p : Fin 6) := f (.inr p) a - 1
  have hP := diagonalJointSector_isCentral f a
  have hSS (p : Fin 6) : S p * (S p)ᴴ = (Complex.normSq (c p) : ℂ) • P := by
    have hblock : S p = c p • P := stationaryDiagonalDefectBlock PL PR V a p (hW p)
    rw [hblock, Matrix.conjTranspose_smul, hP.selfadjoint,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP.idempotent,
      Complex.normSq_eq_conj_mul_self, mul_comm (c p)]
    rfl
  have hpoint (p : Fin 6) (i j : Fin 4) :
      (∑ b : Fin 4 × Fin 4,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i j =
        (Complex.normSq (c p) : ℂ) *
          (if i = j then (diagonalSectorIncidence f a i : ℂ) else 0) := by
    rw [Finset.sum_add_distrib, Matrix.add_apply, matrixUnit_rightGram_eq,
      matrixUnit_leftGram_eq, hSS p]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    by_cases hij : i = j
    · subst j
      simp [P, diagonalJointSector, diagonalSectorIncidence, add_comm]
    · simp [P, diagonalJointSector, hij, Ne.symm hij]
  ext i j
  calc
    _ = ∑ p : Fin 6, (∑ b : Fin 4 × Fin 4,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i.succ j.succ := by
      simp only [stationaryGeneralSectorSpatialQuadratic, stationarySpatialRestriction,
        quadraticDefectMatrix, Fintype.sum_prod_type,
        Matrix.sum_apply, stationaryGeneralSectorDefectSample, standardBoundaryMatrixUnit, E, S, P, f]
    _ = _ := by
      simp_rw [hpoint]
      by_cases h : i = j
      · subst j
        simp [c, f, stationaryDiagonalSectorWeight, ← Finset.sum_mul]
      · simp [h]

theorem stationaryDiagonalSector_charpoly
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix) (a : Fin 4 × Fin 4)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun b => stationaryPauliParentPlaquette V p b b)) :
    (stationaryGeneralSectorSpatialQuadratic V
      (diagonalJointSector (stationaryDiagonalTest PL PR V) a)).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C
        ((stationaryDiagonalSectorWeight PL PR V a : ℂ) *
          diagonalSectorIncidence (stationaryDiagonalTest PL PR V) a i.succ)) := by
  rw [stationaryDiagonalSectorSpatialQuadratic_eq PL PR V a hW, Matrix.charpoly_diagonal]

omit [Fintype ResolutionPair] in
/-- When the left and right signature families each separate the four
branch coordinates, a joint sector consists of a single matrix unit. -/
theorem stationaryDiagonalJointClass_iff_eq
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (V : BoundaryMatrix)
    (hL : ∀ q, (PL q).support = 1) (hR : ∀ q, (PR q).support = 1)
    (hsepL : ∀ a b, (∀ q i, (PL q).proj i a a = (PL q).proj i b b) → a = b)
    (hsepR : ∀ a b, (∀ q n, (PR q).proj n a a = (PR q).proj n b b) → a = b)
    (a b : Fin 4 × Fin 4) :
    (∀ g, stationaryDiagonalTest PL PR V g a = stationaryDiagonalTest PL PR V g b) ↔ a = b := by
  have hl (q : ResolutionPair) (i : Fin 4) : ∑ l, (PL q).proj l i i = 1 := by
    rw [← Matrix.sum_apply, (PL q).sum_eq, hL q, Matrix.one_apply_eq]
  have hr (q : ResolutionPair) (i : Fin 4) : ∑ n, (PR q).proj n i i = 1 := by
    rw [← Matrix.sum_apply, (PR q).sum_eq, hR q, Matrix.one_apply_eq]
  constructor
  · intro h
    have hentry (q : ResolutionPair) (i : L) (n : R) :
        (PL q).proj i a.1 a.1 * (PR q).proj n a.2 a.2 =
          (PL q).proj i b.1 b.1 * (PR q).proj n b.2 b.2 := h (.inl (q, i, n))
    apply Prod.ext
    · apply hsepL
      intro q i
      have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun n _ => hentry q i n
      rw [← Finset.mul_sum, ← Finset.mul_sum, hr, hr, mul_one, mul_one] at he
      exact he
    · apply hsepR
      intro q n
      have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hentry q i n
      rw [← Finset.sum_mul, ← Finset.sum_mul, hl, hl, one_mul, one_mul] at he
      exact he
  · rintro rfl g
    rfl

end StationaryRows

section RootedOrderedPairs

/-- The temporal splitting together with the three nontrivial rooted
Pauli character splittings, used here as an explicit signature family. -/
def rootedPauliResolutions (s : Fin 4) : ProjectionResolution (Fin 2) (Fin 4) :=
  if s = 0 then rootedLeftResolution else rootedRightResolution s

private def rootedPauliSignature (s a : Fin 4) : Fin 2 :=
  if s = 0 then (if a = 0 then 0 else 1)
  else if a = 0 ∨ a = s then 1 else 0

private theorem rootedPauliResolutions_diagonal (s : Fin 4) (i : Fin 2) :
    (rootedPauliResolutions s).proj i =
      Matrix.diagonal (fun a => if rootedPauliSignature s a = i then 1 else 0) := by
  have hL (j : Fin 2) : rootedLeftResolution.proj j =
      if j = 0 then 1 - rootedSpatialProjector else rootedSpatialProjector := rfl
  have hR (p : Fin 4) (j : Fin 2) : (rootedRightResolution p).proj j =
      if j = 0 then 1 - pauliCharacterPlusProjector p else pauliCharacterPlusProjector p := rfl
  ext a b
  fin_cases s <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [rootedPauliResolutions, rootedPauliSignature, hL, hR, rootedSpatialProjector,
      pauliCharacterPlusProjector, pauliFourierCharacter, Matrix.diagonal_apply, Matrix.one_apply]

private theorem rootedPauliResolutions_support (s : Fin 4) :
    (rootedPauliResolutions s).support = 1 := by
  unfold rootedPauliResolutions
  split <;> rfl

private theorem rootedPauliResolutions_isDiagonal (s : Fin 4) (i : Fin 2) :
    (rootedPauliResolutions s).proj i =
      Matrix.diagonal (fun a => (rootedPauliResolutions s).proj i a a) := by
  simp only [rootedPauliResolutions_diagonal, Matrix.diagonal_apply_eq]

private theorem rootedPauliResolutions_separate (a b : Fin 4)
    (h : ∀ s i, (rootedPauliResolutions s).proj i a a =
      (rootedPauliResolutions s).proj i b b) : a = b := by
  have hb (s : Fin 4) : rootedPauliSignature s a = rootedPauliSignature s b := by
    have he := h s (rootedPauliSignature s a)
    simp only [rootedPauliResolutions_diagonal, Matrix.diagonal_apply_eq] at he
    by_contra! hne
    rw [ite_eq_right hne.symm] at he
    exact one_ne_zero he
  have hsep : ∀ a b : Fin 4, (∀ s, rootedPauliSignature s a = rootedPauliSignature s b) → a = b := by
    decide
  exact hsep a b hb

abbrev rootedPauliLeft (p : Fin 4 × Fin 4) := rootedPauliResolutions p.1
abbrev rootedPauliRight (p : Fin 4 × Fin 4) := rootedPauliResolutions p.2

theorem rootedPauliOrderedJointClass_iff_eq (V : BoundaryMatrix) (a b : Fin 4 × Fin 4) :
    (∀ g, stationaryDiagonalTest rootedPauliLeft rootedPauliRight V g a =
      stationaryDiagonalTest rootedPauliLeft rootedPauliRight V g b) ↔ a = b :=
  stationaryDiagonalJointClass_iff_eq rootedPauliLeft rootedPauliRight V
    (fun q => rootedPauliResolutions_support q.1) (fun q => rootedPauliResolutions_support q.2)
    (fun a b h => rootedPauliResolutions_separate a b fun s i => h (s, 0) i)
    (fun a b h => rootedPauliResolutions_separate a b fun s i => h (0, s) i) a b

theorem rootedPauliOrderedMinimalSector_iff
    (V : BoundaryMatrix) (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a)) (P : BoundaryDefect) :
    IsMinimalCentralSectorProjection
      (signatureTransitionAlgebra rootedPauliLeft rootedPauliRight
        (fun p => barredUnitary (stationaryPauliParentPlaquette V p))) P ↔
    ∃ a, P = Matrix.single a a 1 := by
  rw [stationaryDiagonalMinimalSector_iff rootedPauliLeft rootedPauliRight V
    (fun q => rootedPauliResolutions_isDiagonal q.1)
    (fun q => rootedPauliResolutions_isDiagonal q.2) hW (0, 0)
    (rootedPauliResolutions_support 0) (rootedPauliResolutions_support 0)]
  apply exists_congr
  intro a
  rw [diagonalJointSector]
  simp_rw [rootedPauliOrderedJointClass_iff_eq]
  rw [← Matrix.diagonal_single]
  have he : (fun b : Fin 4 × Fin 4 => if b = a then (1 : ℂ) else 0) = Pi.single a 1 := by
    funext b
    by_cases h : b = a
    · subst b
      simp
    · simp [h]
  rw [he]

theorem rootedPauliOrderedNeutralGeneratorCount
    (V : BoundaryMatrix)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a)) :
    Module.finrank ℝ (neutralWindowGenerators
      (windowSignatureTests rootedPauliLeft rootedPauliRight (stationaryPauliParentPlaquette V))) = 3 := by
  apply neutralWindowGenerators_finrank_of_separating_diagonal
  · rintro (⟨q,i⟩ | ⟨q,n⟩ | p)
    · exact rootedPauliResolutions_isDiagonal q.1 i
    · exact rootedPauliResolutions_isDiagonal q.2 n
    · exact hW p
  · intro i j hij
    by_contra! h
    exact hij (rootedPauliResolutions_separate i j fun s l => h (.inl ((s,0), l)))

theorem rootedPauliOrderedIncidence (V : BoundaryMatrix) (a : Fin 4 × Fin 4) (i : Fin 4) :
    diagonalSectorIncidence (stationaryDiagonalTest rootedPauliLeft rootedPauliRight V) a i =
      (if i = a.1 then 1 else 0) + (if i = a.2 then 1 else 0) := by
  classical
  rcases a with ⟨a, b⟩
  rw [diagonalSectorIncidence]
  simp_rw [rootedPauliOrderedJointClass_iff_eq, Prod.mk.injEq]
  by_cases h₁ : i = a
  · subst i
    by_cases h₂ : a = b <;> simp [h₂, Finset.filter_eq']
  · by_cases h₂ : i = b
    · subst i
      simp [h₁, Finset.filter_eq']
    · simp [h₁, h₂]

theorem imaginarySwapDiagonalTest_sub_one
    {L R ResolutionPair : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (p : Fin 6) (a : Fin 4 × Fin 4) :
    stationaryDiagonalTest PL PR receivingImaginarySwapParent (.inr p) a - 1 =
      if (p = 2 ∨ p = 3) ∧ receivingSwapSide a.1 ≠ receivingSwapSide a.2
        then (-2 : ℂ) else 0 := by
  have he := congrArg (fun D : BoundaryDefect => D a a)
    (stationaryOrientedDefect_imaginarySwap_diagonal p)
  rw [stationaryOrientedDefect, diagonalWindowTest_plaquette PL PR
    (stationaryPauliParentPlaquette receivingImaginarySwapParent) p
    (spatialSwapPlaquette_isDiagonal receivingImaginaryPhase p)] at he
  change diagonalWindowTest PL PR
    (stationaryPauliParentPlaquette receivingImaginarySwapParent) (.inr p) a - 1 = _
  simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using he

/-- The nonzero sectors for this parent, with every ordered pair of the
explicit rooted resolutions included in the transition algebra. -/
def rootedPauliSwapDefectRows : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun a => receivingSwapSide a.1 ≠ receivingSwapSide a.2

theorem rootedPauliSwapDefectRows_eq : rootedPauliSwapDefectRows =
    {(0,1), (0,2), (1,0), (1,3), (2,0), (2,3), (3,1), (3,2)} := by
  decide

theorem rootedPauliSwapRetained_iff (a : Fin 4 × Fin 4) :
    (∃ p, diagonalJointSector
        (stationaryDiagonalTest rootedPauliLeft rootedPauliRight receivingImaginarySwapParent) a *
      stationaryOrientedDefect receivingImaginarySwapParent p ≠ 0) ↔
    a ∈ rootedPauliSwapDefectRows := by
  rw [stationaryDiagonalSector_retained_iff rootedPauliLeft rootedPauliRight
    receivingImaginarySwapParent a (spatialSwapPlaquette_isDiagonal receivingImaginaryPhase)]
  simp only [rootedPauliSwapDefectRows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    apply hp
    have he := imaginarySwapDiagonalTest_sub_one rootedPauliLeft rootedPauliRight p a
    simp [h] at he
    exact sub_eq_zero.mp he
  · intro h
    refine ⟨(2 : Fin 6), ?_⟩
    intro hzero
    have he := imaginarySwapDiagonalTest_sub_one rootedPauliLeft rootedPauliRight (2 : Fin 6) a
    rw [hzero, sub_self] at he
    norm_num [h] at he

/-- The three quadratic roots of a retained matrix unit count where its
two indices lie among the three spatial Pauli labels. -/
theorem rootedPauliSwapQuadratic (a : Fin 4 × Fin 4) (ha : a ∈ rootedPauliSwapDefectRows) :
    stationaryGeneralSectorSpatialQuadratic receivingImaginarySwapParent
      (diagonalJointSector
        (stationaryDiagonalTest rootedPauliLeft rootedPauliRight receivingImaginarySwapParent) a) =
    Matrix.diagonal (fun i : Fin 3 => (8 : ℂ) *
      ((if i.succ = a.1 then 1 else 0) + (if i.succ = a.2 then 1 else 0))) := by
  have hside : receivingSwapSide a.1 ≠ receivingSwapSide a.2 := (Finset.mem_filter.mp ha).2
  have hw : stationaryDiagonalSectorWeight rootedPauliLeft rootedPauliRight
      receivingImaginarySwapParent a = 8 := by
    simp only [stationaryDiagonalSectorWeight, imaginarySwapDiagonalTest_sub_one]
    norm_num [Fin.sum_univ_succ, Complex.normSq_apply, hside]
  rw [stationaryDiagonalSectorSpatialQuadratic_eq rootedPauliLeft rootedPauliRight
    receivingImaginarySwapParent a (spatialSwapPlaquette_isDiagonal receivingImaginaryPhase), hw]
  congr 1
  funext i
  rw [rootedPauliOrderedIncidence]
  by_cases h₁ : i.succ = a.1 <;> by_cases h₂ : i.succ = a.2 <;> norm_num [h₁, h₂]

end RootedOrderedPairs














end
end BoundaryV2
