module
public import ChallengeIV.IV2Rectangular
public import ChallengeIV.IV1Algebra
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped Matrix BigOperators Kronecker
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
end ChallengeIV
