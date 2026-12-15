module
public import PartIVRectangularDerivativeV2
public import PartIVStationarySymmetryV2
@[expose] public section

/-!
# IV.6 · Neutral generators, spin, and exchange

The neutral test is on the simultaneous signature and plaquette algebra.
The spin calculation is on the complete rank-two right action, and the
exchange calculation is on its exterior representation. Identifying these
representations with the spatially rotated and occupied stationary sectors
requires the matching maps specified in IV.6.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

section Neutral

attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

variable {L R ResolutionPair Plaquette : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The represented generator space uses paths in the given common symmetry
group. Products of paths give sums of generators, and real reparameterization
gives scalar multiples. -/
def representedGeneratorSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (Matrix.unitaryGroup ι ℂ)) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | ∃ G : ℝ → K, G 0 = 1 ∧
    HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ)) (Complex.I • H) 0}
  zero_mem' := by
    refine ⟨fun _ => 1, rfl, ?_⟩
    simpa using (hasDerivAt_const (0 : ℝ) (1 : Matrix ι ι ℂ))
  add_mem' := by
    rintro H J ⟨G, hG0, hG⟩ ⟨F, hF0, hF⟩
    refine ⟨fun ε => G ε * F ε, by simp [hG0, hF0], ?_⟩
    change HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ) * (F ε : Matrix ι ι ℂ))
      (Complex.I • (H + J)) 0
    convert hG.mul hF using 1
    simp [hG0, hF0, smul_add]
  smul_mem' := by
    rintro a H ⟨G, hG0, hG⟩
    refine ⟨fun ε => G (a * ε), by simpa using hG0, ?_⟩
    have ha : HasDerivAt (fun ε : ℝ => a * ε) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have hG' : HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ)) (Complex.I • H) (a * 0) := by
      simpa using hG
    simpa [Function.comp_def, smul_comm a Complex.I H] using hG'.scomp 0 ha

theorem representedGeneratorSpace_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (Matrix.unitaryGroup ι ℂ)) (H : Matrix ι ι ℂ)
    (hH : H ∈ representedGeneratorSpace K) : H.IsHermitian := by
  obtain ⟨G, hG0, hG⟩ := hH
  simpa [hG0, smul_smul] using
    (unitaryPath_generator_isHermitian _ _ hG fun ε => (G ε).val.prop)

/-- The exponential criterion applied to the full algebra of IV.2(i). -/
theorem signatureNeutralExponential_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4)) (H : Superoperator (Fin 4)) :
    (∀ (ε : ℝ) A, A ∈ signatureTransitionAlgebra PL PR W →
      Commute (NormedSpace.exp (ε • (Complex.I • H))) A) ↔
    ∀ A ∈ signatureTransitionAlgebra PL PR W, Commute H A :=
  neutralExponential_iff (signatureTransitionAlgebra PL PR W : Set _) H

/-- Exponentiating the matrix generator and then taking its adjoint action
is the same as exponentiating the corresponding commutator superoperator. -/
theorem barredHermitianExponential_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Operator ι) (hH : H.IsHermitian) (ε : ℝ) :
    barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H))) =
      NormedSpace.exp ((ε : ℂ) • (Complex.I • (twoSided H 1 - twoSided 1 H))) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let X : Operator ι := Matrix.of fun a b => v (a, b)
  have hv : Matrix.vec Xᵀ = v := rfl
  rw [← hv]
  have ha := congrArg vec
    (barredUnitary_apply (NormedSpace.exp ((ε : ℂ) • (Complex.I • H))) X)
  rw [vec_act, adjointAction, hermitianExponential_adjoint H hH ε] at ha
  have he := rectangularEffectiveExponential_mulVec H H X (ε : ℂ)
  have hvec (Y : Operator ι) : Matrix.vec Yᵀ = vec Y := rfl
  change _ = NormedSpace.exp ((ε : ℂ) •
    (Complex.I • (twoSided H 1 - twoSided 1 H))) *ᵥ Matrix.vec Xᵀ
  exact ha.trans (by simpa only [twoSided, Matrix.transpose_one, hvec] using he.symm)

/-- An exact boundary test on unitary directions at any given parent.
This criterion tests the adjoint action of the finite window path. -/
theorem signatureNeutralAdjointExponential_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4)) (H : BoundaryMatrix) (hH : H.IsHermitian) :
    (∀ (ε : ℝ) A, A ∈ signatureTransitionAlgebra PL PR W →
      Commute (barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H)))) A) ↔
    ∀ A ∈ signatureTransitionAlgebra PL PR W, Commute (twoSided H 1 - twoSided 1 H) A := by
  have hscalar (ε : ℝ) :
      (ε : ℂ) • (Complex.I • (twoSided H 1 - twoSided 1 H)) =
        ε • (Complex.I • (twoSided H 1 - twoSided 1 H)) :=
    IsScalarTower.algebraMap_smul ℂ ε _
  simp_rw [barredHermitianExponential_eq H hH, hscalar]
  exact signatureNeutralExponential_iff PL PR W (twoSided H 1 - twoSided 1 H)

/-- The adjoint generator test is a system of linear equations on the
original corner projectors and plaquettes of the parent. -/
theorem signatureNeutralAdjointGenerator_iff_tests
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (H : BoundaryMatrix) (hH : H.IsHermitian) :
    let T := twoSided H 1 - twoSided 1 H
    (∀ A ∈ signatureTransitionAlgebra PL PR W, Commute T A) ↔
      (∀ q i n, Commute T (cornerProjection (PL q) (PR q) i n)) ∧
      (∀ p, Commute T (W p)) := by
  intro T
  constructor
  · intro h
    rw [signatureTransitionAlgebra_eq_adjoin PL PR W r hL hR] at h
    exact ⟨fun q i n => h _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨q, (i, n), rfl⟩)),
      fun p => h _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩))⟩
  · rintro ⟨hcorner, hplaquette⟩
    apply (signatureNeutralAdjointExponential_iff PL PR W H hH).mp
    intro ε
    let U : Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ :=
      ⟨barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H))),
        barredUnitary_unitary (hermitianExponential_unitary H hH ε)⟩
    have htest (A : Superoperator (Fin 4)) (hA : Commute T A) :
        Commute (U : Superoperator (Fin 4)) A := by
      change Commute (barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H)))) A
      rw [barredHermitianExponential_eq H hH ε]
      exact ((hA.smul_left Complex.I).smul_left (ε : ℂ)).exp_left
    exact (commutesWithSignatureAlgebra_iff PL PR W r hL hR U).mpr
      ⟨fun q i n => htest _ (hcorner q i n), fun p => htest _ (hplaquette p)⟩

/-- A differentiable path of fixed-data symmetries gives a Hermitian
generator in the commutant. In particular it commutes with each retained
sector projector which belongs to this algebra. -/
theorem signatureNeutralPath_generator
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (G : ℝ → Superoperator (Fin 4)) (dG : Superoperator (Fin 4))
    (hG : HasDerivAt G dG 0) (hidentity : G 0 = 1)
    (hunitary : ∀ ε, IsMatrixUnitary (G ε))
    (hfixed : ∀ ε A, A ∈ signatureTransitionAlgebra PL PR W → Commute (G ε) A) :
    ((-Complex.I) • dG).IsHermitian ∧
    ∀ A ∈ signatureTransitionAlgebra PL PR W, Commute ((-Complex.I) • dG) A := by
  refine ⟨?_, fun A hA => neutralUnitaryPath_generator_commutes A dG G hG
    (fun ε => hfixed ε A hA)⟩
  simpa only [hidentity, Matrix.conjTranspose_one, Matrix.mul_one] using
    unitaryPath_generator_isHermitian G dG hG hunitary

/-- When the represented group fixes the signature algebra, each of its
generators commutes with the retained projection of a plaquette defect. -/
theorem signatureGenerator_projected_defect_commutes
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (K : Subgroup (Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ))
    (hK : ∀ G ∈ K, ∀ A ∈ signatureTransitionAlgebra PL PR W,
      Commute (G : Superoperator (Fin 4)) A)
    (H P : Superoperator (Fin 4))
    (hH : H ∈ representedGeneratorSpace K)
    (hP : P ∈ signatureTransitionAlgebra PL PR W) (p : Plaquette) :
    Commute H (P * (W p - 1)) := by
  obtain ⟨G, hG0, hG⟩ := hH
  have hW : W p ∈ signatureTransitionAlgebra PL PR W := by
    rw [signatureTransitionAlgebra_eq_adjoin PL PR W r hL hR]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩)
  have hD := mul_mem hP (sub_mem hW (one_mem (signatureTransitionAlgebra PL PR W)))
  have h := neutralUnitaryPath_generator_commutes _ _ _ hG
    (fun ε => hK (G ε) (G ε).prop _ hD)
  simpa [smul_smul] using h

/-- For the full rooted parent, even an arbitrary linear boundary action
fixing the unit and all corner and plaquette data has zero generator. -/
theorem rootedFullNeutralPath_generator_eq_zero
    (G : ℝ → Superoperator (Fin 4)) (dG : Superoperator (Fin 4))
    (hG : HasDerivAt G dG 0)
    (hUnit : ∀ ε, act (G ε) (1 : BoundaryMatrix) = 1)
    (hcorner : ∀ ε (s : Fin 3) (i n : Fin 2),
      Commute (G ε) (cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n))
    (hW : ∀ ε (p : Fin 6), Commute (G ε)
      (barredUnitary (stationaryPauliParentPlaquette stationaryFullParent p))) :
    dG = 0 := by
  have hconstant : G = fun _ => (1 : Superoperator (Fin 4)) := by
    funext ε
    obtain ⟨z, hz⟩ := rootedFull_commutant_scalar (G ε) (hcorner ε) (hW ε)
    have hentry := congrArg (fun X : BoundaryMatrix => X 0 0) (hUnit ε)
    have hz₁ : z = 1 := by
      simpa [hz, act, Matrix.smul_mulVec, Matrix.one_mulVec, vec, Matrix.one_apply_eq] using hentry
    simpa only [hz₁, one_smul] using hz
  rw [hconstant] at hG
  exact hG.unique (hasDerivAt_const (0 : ℝ) (1 : Superoperator (Fin 4)))

end Neutral

section Spin

def pauliHalf (a : Fin 3) : Operator (Fin 2) :=
  (1 / 2 : ℂ) • spatialPauli a

private theorem pauliHalf_square (a : Fin 3) :
    pauliHalf a * pauliHalf a = (1 / 4 : ℂ) • (1 : Operator (Fin 2)) := by
  simp only [pauliHalf, Matrix.smul_mul, Matrix.mul_smul, smul_smul, spatialPauli, pauli_square]
  norm_num

/-- Hermitian generator of the right action of the Pauli spin rotations. -/
def rightPauliGenerator {L : Type*} (a : Fin 3) (X : Matrix L (Fin 2) ℂ) :
    Matrix L (Fin 2) ℂ :=
  -(X * pauliHalf a)

theorem rectangularSpinHalf_casimir {L : Type*} (X : Matrix L (Fin 2) ℂ) :
    ∑ a, rightPauliGenerator a (rightPauliGenerator a X) = (3 / 4 : ℂ) • X := by
  simp only [rightPauliGenerator, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, pauliHalf_square,
    Matrix.mul_smul, Matrix.mul_one]
  rw [Fin.sum_univ_three]
  module

/-- The central element is visible in the one-sided action. -/
theorem rectangularSpinHalf_center {L : Type*} [Fintype L] [DecidableEq L]
    (X : Matrix L (Fin 2) ℂ) :
    rectangularAction (1 : Matrix.unitaryGroup L ℂ) (-(1 : Matrix.unitaryGroup (Fin 2) ℂ)) X =
      -X := by
  change (1 : Matrix L L ℂ) * X * (-(1 : Operator (Fin 2)))ᴴ = -X
  simp

/-- Compare the right generator itself after conjugating the represented
action. The two-sided matrix action induces ordinary adjunction on it. -/
theorem rectangularRightGenerator_conjugation {L : Type*} [Fintype L] [DecidableEq L]
    (u : Matrix.unitaryGroup (Fin 2) ℂ) (HR : Operator (Fin 2))
    (X : Matrix L (Fin 2) ℂ) :
    rectangularAction (1 : Matrix.unitaryGroup L ℂ) u
        (-(rectangularAction (1 : Matrix.unitaryGroup L ℂ) u⁻¹ X * HR)) =
      -(X * adjointAction (u : Operator (Fin 2)) HR) := by
  simp [rectangularAction, adjointAction, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]

/-- The full adjoint Casimir has eigenvalue zero on the scalar line and
two on the traceless generator space. -/
theorem pauliAdjoint_casimir (H : Operator (Fin 2)) :
    ∑ a, matrixCommutator (pauliHalf a) (matrixCommutator (pauliHalf a) H) =
      (2 : ℂ) • (H - (Matrix.trace H / 2) • (1 : Operator (Fin 2))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [matrixCommutator, pauliHalf, spatialPauli, pauli, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im, div_eq_mul_inv] <;> ring

private theorem pauliTraceDecomposition (H : Operator (Fin 2)) :
    (Matrix.trace H / 2) • (1 : Operator (Fin 2)) +
        ∑ a, (Matrix.trace (spatialPauli a * H) / 2) • spatialPauli a = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spatialPauli, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      div_eq_mul_inv] <;> ring

/-- The same Pauli factor fixes the temporal matrix and supplies the
spatial rotation coefficients in the ordered spatial basis. -/
theorem rootedPauliRotation (u : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 3) :
    adjointAction (u : Operator (Fin 2)) (spatialPauli b) =
      ∑ a, (Matrix.trace
        (spatialPauli a * adjointAction (u : Operator (Fin 2)) (spatialPauli b)) / 2) •
        spatialPauli a := by
  have hunit := (show IsMatrixUnitary (u : Operator (Fin 2)) from u.prop).1
  have htrace : Matrix.trace (adjointAction (u : Operator (Fin 2)) (spatialPauli b)) = 0 := by
    unfold adjointAction
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    fin_cases b <;> norm_num [spatialPauli, pauli, Matrix.trace_fin_two]
  simpa only [htrace, zero_div, zero_smul, zero_add] using
    (pauliTraceDecomposition (adjointAction (u : Operator (Fin 2)) (spatialPauli b))).symm

/-- A plain conjugation of the Pauli carrier kills the central sign. The
matching required in IV.6(ii) must therefore account for its one-sided action. -/
theorem rootedPauliRotation_center (X : Operator (Fin 2)) :
    adjointAction (-(1 : Operator (Fin 2))) X = X := by
  simp [adjointAction]

/-- A linear map intertwining the two actions of the central element
must vanish. The rooted Pauli adjoint action alone cannot represent
the spinor action through an injective intertwiner. -/
theorem spinHalf_adjoint_center_intertwiner_eq_zero
    {L : Type*} [Fintype L] [DecidableEq L]
    (F : Matrix L (Fin 2) ℂ →ₗ[ℂ] Operator (Fin 2))
    (hcenter : ∀ X, F (rectangularAction (1 : Matrix.unitaryGroup L ℂ)
        (-(1 : Matrix.unitaryGroup (Fin 2) ℂ)) X) =
      adjointAction (-(1 : Operator (Fin 2))) (F X)) : F = 0 := by
  ext X i j
  have h := hcenter X
  rw [rectangularSpinHalf_center, rootedPauliRotation_center, map_neg] at h
  have hentry := congrArg (fun A : Operator (Fin 2) => A i j) h
  change -(F X i j) = F X i j at hentry
  change F X i j = 0
  linear_combination -(1 / 2 : ℂ) * hentry

end Spin

section Exchange

/-- Exterior multiplication by the two ordered modes, in the orthonormal
basis [1, ξ₁, ξ₂, ξ₁ ∧ ξ₂] of the exterior representation. Columns are the
four images in order. In particular ξ₂ ∧ ξ₁ has coefficient −1. -/
def exteriorTwoModeCreation (p : Fin 2) : Operator (Fin 4) :=
  ![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]] p

theorem exteriorTwoMode_creation_anticommute (p q : Fin 2) :
    exteriorTwoModeCreation p * exteriorTwoModeCreation q +
      exteriorTwoModeCreation q * exteriorTwoModeCreation p = 0 := by
  ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [exteriorTwoModeCreation, Matrix.mul_apply, Fin.sum_univ_four]

theorem exteriorTwoMode_mixed_anticommutator (p q : Fin 2) :
    (exteriorTwoModeCreation p)ᴴ * exteriorTwoModeCreation q +
      exteriorTwoModeCreation q * (exteriorTwoModeCreation p)ᴴ =
        if p = q then 1 else 0 := by
  ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp only [exteriorTwoModeCreation, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four] <;> norm_num [Matrix.one_apply]

theorem exteriorTwoMode_creation_squared_eq_zero (p : Fin 2) :
    exteriorTwoModeCreation p * exteriorTwoModeCreation p = 0 := by
  have h := exteriorTwoMode_creation_anticommute p p
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Exchange of the two ordered copies in tensor coordinates. -/
def exchangePair {ι : Type*} (X : ι × ι → ℂ) (i : ι × ι) : ℂ :=
  X i.swap

def exteriorPairProjection {ι : Type*} (X : ι × ι → ℂ) : ι × ι → ℂ :=
  (1 / 2 : ℂ) • (X - exchangePair X)

theorem exteriorPairProjection_pure {ι : Type*} (ξ η : ι → ℂ) (i j : ι) :
    exteriorPairProjection (fun p => ξ p.1 * η p.2) (i, j) =
      (ξ i * η j - η i * ξ j) / 2 := by
  simp [exteriorPairProjection, exchangePair, div_eq_mul_inv, mul_comm]

theorem exteriorPairProjection_fixed_iff {ι : Type*} (X : ι × ι → ℂ) :
    exteriorPairProjection X = X ↔ exchangePair X = -X := by
  constructor
  · intro h
    funext i
    have he := congrFun h i
    change (1 / 2 : ℂ) * (X i - X i.swap) = X i at he
    change X i.swap = -X i
    linear_combination -2 * he
  · intro h
    rw [exteriorPairProjection, h, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num

theorem exteriorPairProjection_idempotent {ι : Type*} (X : ι × ι → ℂ) :
    exteriorPairProjection (exteriorPairProjection X) = exteriorPairProjection X := by
  apply (exteriorPairProjection_fixed_iff _).2
  funext i
  simp only [exchangePair, exteriorPairProjection, Pi.smul_apply, Pi.sub_apply,
    Pi.neg_apply, Prod.swap_swap, smul_eq_mul]
  ring

end Exchange




















end
end BoundaryV2
