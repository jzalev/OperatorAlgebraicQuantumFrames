module
public import ChallengeIV.IV5Forces
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix BigOperators
section PureCorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pureCornerTangent_supported
    (H C : Operator ι) (hC : C * C = C) :
    C * symmetryMomentumVelocity H C + symmetryMomentumVelocity H C * C =
      symmetryMomentumVelocity H C := by
  rw [symmetryMomentumVelocity, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1
  calc
    C * (H * C - C * H) + (H * C - C * H) * C =
        H * (C * C) - (C * C) * H := by noncomm_ring
    _ = H * C - C * H := by rw [hC]

theorem pureCorner_symmetricLogarithmicDerivative
    (H C : Operator ι) (hC : C * C = C) :
    (1 / 2 : ℂ) •
      (C * ((2 : ℂ) • symmetryMomentumVelocity H C) +
        ((2 : ℂ) • symmetryMomentumVelocity H C) * C) =
      symmetryMomentumVelocity H C := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    pureCornerTangent_supported H C hC, smul_smul]
  norm_num

omit [DecidableEq ι] in
private theorem trace_tangentPair (C D E : Operator ι) (hD : C * D + D * C = D) :
    Matrix.trace (C * (D * E + E * D)) = Matrix.trace (D * E) := by
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_cycle' C E D,
    ← mul_assoc, ← mul_assoc, ← Matrix.trace_add, ← Matrix.add_mul, hD]

/-- The symmetric-logarithmic-derivative pairing is four times the quadratic
overlap pairing on the pure corner. -/
theorem pureCorner_quantumFisher_eq_four_bures
    (H K C : Operator ι) (hC : C * C = C) :
    let D := symmetryMomentumVelocity H C
    let E := symmetryMomentumVelocity K C
    let L := (2 : ℂ) • D
    let N := (2 : ℂ) • E
    (1 / 2 : ℂ) * Matrix.trace (C * (L * N + N * L)) =
      4 * ((1 / 2 : ℂ) * Matrix.trace (D * E)) := by
  intro D E L N
  have hD : C * D + D * C = D := pureCornerTangent_supported H C hC
  dsimp only [L, N]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, Matrix.trace_smul,
    smul_eq_mul]
  rw [trace_tangentPair C D E hD]
  ring

end PureCorner
end
end ChallengeIV
