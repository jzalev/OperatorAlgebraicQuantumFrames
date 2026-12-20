module
public import CompanionChallenges.CosmologicalConstant.LocalFrame
@[expose] public section

/-!
# Recovering a depth and converting between length units

The symbol Lambda k denotes the dimensionless history trace coefficient.
Its value is proved in LambdaKProof from the original frame construction.
Here p is any positive unit of length. The convention R = k * p
is explicit wherever it is used. This file contains no expansion data,
field equation, or identification of either length with an observation.
-/
namespace LambdaK
open PalomarChallenge PalomarChallenge.Part9Draft PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false

private theorem inverseSquareRoot (x : ℝ) (hx : 0 < x) :
    1 / Real.sqrt (1 / x^2) = x := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hx.le]
  simp [one_div]

/-- No identification of lengths is used in the recovery of the depth. -/
theorem recover_depth (k : ℕ) :
    1 / Real.sqrt (Lambda k) - 1 = (k : ℝ) := by
  rw [lambda_value, inverseSquareRoot _ (by positivity)]
  ring

/-- The same inverse works on the trace test over any continuation space. -/
theorem recover_frame_depth {k : ℕ} (j : Word k) (L : ℕ) (a : ℝ)
    (ha : (opProjection (shared (k+L)) -
      (a : ℂ) • opProjection (sharedAtFrame j L)).trace = 0) :
    1 / Real.sqrt a - 1 = (k : ℝ) := by
  rw [(current_frame j L a).mp ha, recover_depth]

/-- Fixing a length unit converts the recovered ratio into a radius. -/
theorem radius_from_unit (k : ℕ) (R p : ℝ) :
    R = (k:ℝ) * p ↔ R = p * (1 / Real.sqrt (Lambda k) - 1) := by
  rw [recover_depth, mul_comm]

/-- At depth zero the radius vanishes for every unit. Inversion for the
unit therefore requires positive depth. -/
theorem unit_from_radius (k : ℕ) (hk : 0 < k) (R p : ℝ) :
    R = (k:ℝ) * p ↔ p = R / (1 / Real.sqrt (Lambda k) - 1) := by
  rw [recover_depth, eq_div_iff (by positivity : (k:ℝ) ≠ 0), mul_comm p, eq_comm]

/-- A common change of length scale preserves the conversion. -/
theorem common_rescaling (k : ℕ) (R p s : ℝ) (h : R = (k:ℝ) * p) :
    s * R = (k:ℝ) * (s * p) := by
  rw [h]
  ring

/-- Express the dimensionless coefficient per square unit of length. -/
theorem dimensional_value (k : ℕ) (R p : ℝ) (hp : 0 < p) (h : R = (k:ℝ) * p) :
    Lambda k / p^2 = 1 / (R+p)^2 := by
  rw [lambda_value, h]
  field_simp

/-- Recover each length from the dimensional coefficient and the other
length. The sign of the square root is determined by R+p > 0. -/
theorem dimensional_inverse (R p : ℝ) (hR : 0 ≤ R) (hp : 0 < p) :
    1 / Real.sqrt (1 / (R+p)^2) - p = R ∧
    1 / Real.sqrt (1 / (R+p)^2) - R = p := by
  rw [inverseSquareRoot _ (by positivity)]
  constructor <;> ring

/-- Relative decrease from the leading approximation 1/k². -/
theorem root_correction (k : ℕ) (hk : 0 < k) :
    1 - Lambda k / (1 / (k:ℝ)^2) =
      (2 * (k:ℝ) + 1) / ((k:ℝ) + 1)^2 := by
  rw [lambda_value]
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
  ring

/-- A dimensionful measurement q can agree with the proposed expression
only if q R² < 1. This test does not require an assigned value of p. -/
theorem positive_length_test (R p : ℝ) (hR : 0 ≤ R) (hp : 0 < p) :
    (1 / (R+p)^2) * R^2 < 1 := by
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity : 0 < (R+p)^2)]
  nlinarith [mul_nonneg hR hp.le]

theorem excludes_larger_coefficient (q R p : ℝ) (hR : 0 ≤ R) (hp : 0 < p)
    (hq : 1 ≤ q * R^2) : q ≠ 1 / (R+p)^2 := by
  rintro rfl
  exact (not_lt_of_ge hq) (positive_length_test R p hR hp)

#print axioms recover_depth
#print axioms recover_frame_depth
#print axioms radius_from_unit
#print axioms unit_from_radius
#print axioms common_rescaling
#print axioms dimensional_value
#print axioms dimensional_inverse
#print axioms root_correction
#print axioms positive_length_test
#print axioms excludes_larger_coefficient
end
end LambdaK
end
