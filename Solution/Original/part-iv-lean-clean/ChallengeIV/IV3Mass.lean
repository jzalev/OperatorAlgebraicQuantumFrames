module
public import ChallengeIV.IV3Spectral
public import ChallengeIV.ActualSectors
@[expose] public section

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_projector_positive {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) :
    (hermitianSpectralProjector hA lambda).PosSemidef := by
  have hs := hermitianSpectralProjector_selfadjoint hA lambda
  have hi := hermitianSpectralProjector_idempotent hA lambda
  simpa only [hs,hi] using Matrix.posSemidef_conjTranspose_mul_self (hermitianSpectralProjector hA lambda)

theorem spectral_trace_nonzero {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ)
    (hne : hermitianSpectralProjector hA lambda ≠ 0) :
    Matrix.trace (hermitianSpectralProjector hA lambda) ≠ 0 := by
  exact mt (spectral_projector_positive hA lambda).trace_eq_zero_iff.mp hne

theorem spectral_quadratic_ratio {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ)
    (hne : hermitianSpectralProjector hA lambda ≠ 0) :
    Matrix.trace (hermitianSpectralProjector hA lambda * A * hermitianSpectralProjector hA lambda) /
      Matrix.trace (hermitianSpectralProjector hA lambda) = (lambda : ℂ) := by
  rw [hermitianSpectralProjector_sandwich hA lambda,Matrix.trace_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ _ (spectral_trace_nonzero hA lambda hne)

theorem actual_sector_quadratic_ratio (V : U4) (P : EndM) (lambda : ℝ)
    (hne : hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda ≠ 0) :
    Matrix.trace (hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda *
      spatialQuadratic V P * hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda) /
      Matrix.trace (hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda) = (lambda : ℂ) :=
  spectral_quadratic_ratio _ lambda hne

theorem spectral_square_root (lambda : ℝ) (hlambda : 0 ≤ lambda) : (Real.sqrt lambda)^2=lambda := Real.sq_sqrt hlambda

theorem event_weighted_temporal {J : Type*} [Fintype J]
    (weight : J → ℝ) (lambda : ℝ) (hweight : ∑ j, weight j ≠ 0) (α : Fin 4) :
    (∑ j, weight j * ((if α=0 then (1 : ℝ) else 0)*Real.sqrt lambda)) / (∑ j, weight j) =
      (if α=0 then (1 : ℝ) else 0)*Real.sqrt lambda := by
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hweight

end
end ChallengeIV
