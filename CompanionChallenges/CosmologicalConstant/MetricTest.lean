module
public import CompanionChallenges.CosmologicalConstant.LambdaKProof
@[expose] public section

/-!
# Refinement and the metric test

The trace problem determines Lambda k. To identify a scalar in a given
four-dimensional tensor equation, one must also check the traceless part
of its residual. Here h is the inverse metric, written explicitly so that
the sole inverse identity used in the proof is visible. The test supplies
no effective fields and assumes no identification of Lambda with curvature.
-/
namespace LambdaK
noncomputable section
set_option autoImplicit false

theorem refinement_ratio (k n : ℕ) :
    Lambda (k+n) / Lambda k = 1 / (1 + (n:ℝ) / (k+1))^2 := by
  rw [lambda_value, lambda_value, Nat.cast_add]
  have e : 1 + (n:ℝ) / (k+1) = ((k:ℝ) + n + 1) / (k+1) := by
    field_simp
    ring
  rw [e, div_pow]
  simp only [one_div, inv_div_inv, inv_div]

abbrev Tensor4 := Matrix (Fin 4) (Fin 4) ℝ

def metricCoefficient (h D : Tensor4) : ℝ := (h * D).trace / 4

theorem metric_scalar (h g : Tensor4) (hg : h * g = 1) (a : ℝ) :
    metricCoefficient h (a • g) = a := by
  rw [metricCoefficient, Matrix.mul_smul, hg, Matrix.trace_smul, Matrix.trace_one]
  norm_num

/-- The coefficient and the entire remaining tensor must both agree. -/
theorem metric_test (h g D : Tensor4) (hg : h * g = 1) (a : ℝ) :
    D = a • g ↔
      D - metricCoefficient h D • g = 0 ∧ metricCoefficient h D = a := by
  constructor
  · rintro rfl
    rw [metric_scalar h g hg a]
    exact ⟨sub_self _, rfl⟩
  · rintro ⟨hd, ha⟩
    rw [ha] at hd
    exact sub_eq_zero.mp hd

/-- With the original equality and both tensors fixed, no nonzero
additional multiple of the metric is possible. -/
theorem fixed_fields (h g G T : Tensor4) (hg : h * g = 1) (κ a : ℝ)
    (original : G = κ • T) : G + a • g = κ • T ↔ a = 0 := by
  rw [← original, add_eq_left]
  constructor
  · intro hz
    have ha := metric_scalar h g hg a
    rw [hz, metricCoefficient, Matrix.mul_zero, Matrix.trace_zero, zero_div] at ha
    exact ha.symm
  · rintro rfl
    exact zero_smul _ _

#print axioms refinement_ratio
#print axioms metric_scalar
#print axioms metric_test
#print axioms fixed_fields
end
end LambdaK
end
