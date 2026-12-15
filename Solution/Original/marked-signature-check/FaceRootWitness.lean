module
public import FaceSignatureBridge
public import PauliPhaseCovariance
@[expose] public section

namespace FaceRootWitness
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal
open FaceSignatureImageProbe FaceSignatureCertificates FaceSignatureBridge DiagonalPauliPhase
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def rootPhase : ℂ := (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I)

theorem rootPhase_square : rootPhase * rootPhase = Complex.I := by
  apply Complex.ext <;> norm_num [rootPhase,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem rootPhase_unit : star rootPhase * rootPhase = 1 := by
  apply Complex.ext <;> norm_num [rootPhase,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def rootParent : U4 := parent (witness 5) 1 rootPhase rootPhase_unit

theorem core_raw : core (witness 5) 1 2 Complex.I =
    (128:ℂ)⁻¹ • eval (rootCore (rawParent 5) 1 2 (0,1) 1) := by
  have hg : phase 1 Complex.I = (2:ℂ)⁻¹ • eval (rawTurn 1 (0,1) 1) := by
    simpa [zvalue,phaseValue,phaseDenom,val] using phase_from_raw 1 0
  unfold core
  rw [hg,actual_child]
  change (((2:ℂ)⁻¹ • eval (rawParent 5)) * _ * _ * _ *
    ((2:ℂ)⁻¹ • eval (rawParent 5))ᴴ * _ * _) = _
  simp only [rootCore,ParentDerivedTemporal.em,es,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

theorem first_pattern : ∀ i n : Line,
    lineWeight (plaquette rootParent 0 1) i = lineWeight (plaquette rootParent 0 1) n ↔
      row 5 i = row 5 n := by
  intro i n
  rw [rootParent,same_face_weights,same_face_weights]
  rw [same_raw_values _ _ (2:ℂ)⁻¹ rfl (by norm_num)]
  exact (pairs_iff _ _).mp root_checked.1 i n

theorem second_pattern : ∀ i n : Line,
    lineWeight (plaquette rootParent 0 2) i = lineWeight (plaquette rootParent 0 2) n ↔
      row 7 i = row 7 n := by
  intro i n
  rw [rootParent,other_face_weights _ 1 2 i (by decide) (by decide) (by decide),
    other_face_weights _ 1 2 n (by decide) (by decide) (by decide),rootPhase_square,core_raw]
  rw [raw_operator_equalities _ _ (by norm_num)]
  exact (pairs_iff _ _).mp root_checked.2 i n




end
end FaceRootWitness
