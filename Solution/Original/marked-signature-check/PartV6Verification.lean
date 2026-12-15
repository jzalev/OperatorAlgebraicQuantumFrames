module
public import PartV6SelectedWeights
public import PartV6DeflectionCheck
public import PartV6RangeCheck
public import PartV6SphereFourierCheck
@[expose] public section

/-! Joint import and the Fourier convention of the V.6 proposal. -/
namespace PartV6Verification
open PartV6ShellCheck Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Fourier transform of the canonical unit-weight shell with the negative
phase convention, including zero frequency. -/
theorem shell_fourier (ξ : Space) (R : ℝ) :
    (∫ n : Direction, phase (-R) ⟪ξ, n.val⟫_ℝ ∂angularMeasure) / (4*(π:ℂ)) =
      Real.sinc (R*‖ξ‖) := by
  simpa only [neg_mul, Real.sinc_neg] using PartV6SphereFourierCheck.canonical_sinc ξ (-R)

theorem shell_fourier_zero (R : ℝ) :
    (∫ n : Direction, phase (-R) ⟪(0 : Space), n.val⟫_ℝ ∂angularMeasure) /
      (4*(π:ℂ)) = 1 := by simpa using shell_fourier (0 : Space) R























end
end PartV6Verification
