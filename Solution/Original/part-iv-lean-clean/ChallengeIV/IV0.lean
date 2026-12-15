module
public import ChallengeIV.Core
@[expose] public section

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped Matrix BigOperators Kronecker
open BoundaryV2

/-- The four actual restrictions are recovered from one upstream stationary family. -/
theorem actual_restriction (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (μ : Fin 4) :
    actualBoundaryRelative (stationaryRefinementFrames W) k j μ =
      boundaryPrefix (windowBranch μ * W.value k j * (windowBranch μ)ᴴ) :=
  stationaryRefinement_actualRelative W k j μ

theorem closed_dilation :
    measurementDilationᴴ * measurementDilation = 1 ∧
      measurementDilation * measurementDilationᴴ = 1 :=
  measurementDilation_unitary

/-- Includes all coherent off-diagonal record blocks, not just probabilities. -/
theorem closed_dilation_block (X : Superoperator (Fin 2)) (μ ν : Fin 4) :
    (measurementDilation * Matrix.single (0 : Fin 4) (0 : Fin 4) X * measurementDilationᴴ :
      Matrix (Fin 4) (Fin 4) (Superoperator (Fin 2))) μ ν =
      pauliLine μ * X * pauliLine ν :=
  measurementDilation_block X μ ν

theorem coordinate_mul (B : U4) (X Y : M) :
    coordinates B (X * Y) = coordinates B X * coordinates B Y := by
  unfold coordinates adjointAction
  have hcancel (A : M) : (B : M)ᴴ * ((B : M) * A) = A := by
    rw [← Matrix.mul_assoc, (unitary_eqs B).1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hcancel]

theorem coordinate_star (B : U4) (X : M) :
    coordinates B Xᴴ = (coordinates B X)ᴴ := by
  simp only [coordinates, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem coordinate_plaquette (B : U4) (X Y : M) :
    matrixPlaquette (coordinates B X) (coordinates B Y) =
      coordinates B (matrixPlaquette X Y) :=
  by rw [matrixPlaquette, matrixPlaquette, ← coordinate_star, ← coordinate_star,
      ← coordinate_mul, ← coordinate_mul, ← coordinate_mul]

theorem coordinate_nonclosure (B : U4) (X Y Z : M) :
    windowNonclosure (coordinates B X) (coordinates B Y) (coordinates B Z) =
      coordinates B (windowNonclosure X Y Z) :=
  by
    have hcancel (A : M) : (B : M)ᴴ * ((B : M) * A) = A := by
      rw [← Matrix.mul_assoc, (unitary_eqs B).1, Matrix.one_mul]
    rw [windowNonclosure, windowNonclosure, windowPlaquette, windowPlaquette,
      coordinate_plaquette]
    simp only [coordinates, adjointAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hcancel]

theorem left_right_commute (A B X : M) : A * (X * B) = (A * X) * B :=
  (Matrix.mul_assoc A X B).symm

theorem phases_disappear (z : ℂ) (hz : star z * z = 1) (X : M) :
    barredUnitary (z • X) = barredUnitary X :=
  by
    have h : z • X = Matrix.scalar Index z * X := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_mul, smul_eq_mul]
    rw [h, ← barredUnitary_mul, barredUnitary_scalar z hz, Matrix.one_mul]

/-- A realized Pauli component supplies exactly the final projector selected in III.3. -/
theorem receiving_final_support (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ = pauliLine μ := by
  rw [pauliBuresPolar_finalSupport W μ hW hμ, operatorLineSupport,
    stationaryPauliComponent_self_pairing, stationaryPauliComponent_eq, pauliLine]
  let c := stationaryPauliCoefficient W μ
  have hc : c ≠ 0 := stationaryPauliCoefficient_ne_zero_of_component_ne_zero W μ hμ
  have hc' : star c ≠ 0 := star_ne_zero.mpr hc
  have hfactor : ((2 : ℂ) * (star c * c))⁻¹ * (star c * c) = 2⁻¹ := by
    field_simp
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, rawOuter, Matrix.vecMulVec_apply,
    vec, Pi.star_apply, star_mul']
  rw [← hfactor]
  ring

end
end ChallengeIV
