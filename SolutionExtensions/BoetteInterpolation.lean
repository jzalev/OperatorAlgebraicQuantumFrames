module
public import BoetteSequence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
@[expose] public section

/-! II.1(iv)(c): every finite unitary has a Hermitian logarithm with
phase in [0,2*pi), including eigenvalue 1 and all repeated eigenvalues.
Finite spectrum makes the selected phase continuous ON that spectrum;
no excluded eigenvalue or logarithm-branch hypothesis is supplied. -/
namespace BoetteInterpolation
open BoundaryV2
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phase (z : ℂ) : ℝ :=
  if Complex.arg z≤0 then -Complex.arg z else 2*Real.pi-Complex.arg z

theorem phase_range (z : ℂ) : 0≤phase z ∧ phase z<2*Real.pi := by
  have hl := Complex.neg_pi_lt_arg z
  have hu := Complex.arg_le_pi z
  have hp := Real.pi_pos
  unfold phase
  split_ifs with h <;> constructor <;> linarith

theorem phase_exp (z : ℂ) (hz : ‖z‖=1) :
    Complex.exp ((-Complex.I)*(phase z:ℂ))=z := by
  have he : Complex.exp ((Complex.arg z:ℂ)*Complex.I)=z := by
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  unfold phase
  split_ifs with h
  · have ha : (-Complex.I)*((-Complex.arg z:ℝ):ℂ)=(Complex.arg z:ℂ)*Complex.I := by
      push_cast
      ring
    rw [ha]
    exact he
  · have ha : (-Complex.I)*((2*Real.pi-Complex.arg z:ℝ):ℂ)=
        (Complex.arg z:ℂ)*Complex.I-2*Real.pi*Complex.I := by push_cast; ring
    rw [ha,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
    exact he

def generator (U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun z : ℂ => (phase z:ℂ)) (U:Matrix ι ι ℂ)

theorem generator_hermitian (U : Matrix.unitaryGroup ι ℂ) :
    (generator U).IsHermitian := by
  change star (generator U)=generator U
  unfold generator
  rw [← cfc_star]
  congr 1
  funext z
  exact Complex.conj_ofReal (phase z)

theorem exp_generator (U : Matrix.unitaryGroup ι ℂ) :
    NormedSpace.exp ((-Complex.I) • generator U)=(U:Matrix ι ι ℂ) := by
  have hf : ContinuousOn (fun z : ℂ => (phase z:ℂ))
      (spectrum ℂ (U:Matrix ι ι ℂ)) := (U:Matrix ι ι ℂ).finite_spectrum.continuousOn _
  have hg : ContinuousOn (fun z : ℂ => (-Complex.I)*(phase z:ℂ))
      (spectrum ℂ (U:Matrix ι ι ℂ)) := (U:Matrix ι ι ℂ).finite_spectrum.continuousOn _
  have hn : IsStarNormal ((-Complex.I) • generator U) := by
    rw [generator,← cfc_smul (-Complex.I) _ _ hf]
    exact cfc_predicate _ _
  rw [← CFC.exp_eq_normedSpace_exp (𝕜:=ℂ) hn,generator,
    ← cfc_smul (-Complex.I) _ _ hf]
  rw [← Complex.exp_eq_exp_ℂ]
  simp only [smul_eq_mul]
  change cfc Complex.exp (cfc (fun z : ℂ => (-Complex.I)*(phase z:ℂ))
    (U:Matrix ι ι ℂ))= _
  rw [← cfc_comp' Complex.exp _ _ Complex.continuous_exp.continuousOn hg]
  calc
    _ = cfc (id:ℂ → ℂ) (U:Matrix ι ι ℂ) := by
      apply cfc_congr
      intro z hz
      exact phase_exp z (spectrum.norm_eq_one_of_unitary U.property hz)
    _ = _ := cfc_id ℂ _

def interpolate (U : Matrix.unitaryGroup ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (((-Complex.I)*(t:ℂ)) • generator U)

theorem interpolate_one (U : Matrix.unitaryGroup ι ℂ) :
    interpolate U 1=(U:Matrix ι ι ℂ) := by
  simpa only [interpolate,Complex.ofReal_one,mul_one] using exp_generator U

theorem interpolate_integer (U : Matrix.unitaryGroup ι ℂ) (r : ℕ) :
    interpolate U r=(U:Matrix ι ι ℂ)^r := by
  have he : ((-Complex.I)*((r:ℝ):ℂ)) • generator U=
      r • ((-Complex.I) • generator U) := by
    rw [Complex.ofReal_natCast,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    congr 1
    ring
  rw [interpolate,he,Matrix.exp_nsmul,exp_generator]

theorem interpolate_add (U : Matrix.unitaryGroup ι ℂ) (t s : ℝ) :
    interpolate U (t+s)=interpolate U t*interpolate U s := by
  have he : ((-Complex.I)*((t+s:ℝ):ℂ)) • generator U=
      ((-Complex.I)*(t:ℂ)) • generator U+((-Complex.I)*(s:ℂ)) • generator U := by
    push_cast
    rw [mul_add,add_smul]
  unfold interpolate
  rw [he,Matrix.exp_add_of_commute]
  exact (Commute.refl (generator U)).smul_left _ |>.smul_right _

theorem interpolate_continuous (U : Matrix.unitaryGroup ι ℂ) :
    Continuous (interpolate U) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  apply NormedSpace.exp_continuous.comp
  fun_prop

theorem interpolate_unitary (U : Matrix.unitaryGroup ι ℂ) (t : ℝ) :
    interpolate U t ∈ Matrix.unitaryGroup ι ℂ := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have hs : (-Complex.I)*(t:ℂ)∈skewAdjoint ℂ := by
    change star ((-Complex.I)*(t:ℂ))= -((-Complex.I)*(t:ℂ))
    simp
  have hh : IsSelfAdjoint (generator U) := generator_hermitian U
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (hh.smul_mem_skewAdjoint hs)

theorem boette_integer_sample (U : BoetteSequence.Sequence ι) (m r : ℕ) (hr : r≤m) :
    interpolate (BoetteSequence.transition U m) r*
      BoetteSequence.inclusion (ι:=ι) (0:Fin (m+1))=
        BoetteSequence.inclusion (⟨r,by omega⟩:Fin (m+1))*
          BoetteSequence.cumulative U r := by
  rw [interpolate_integer]
  exact BoetteSequence.transition_integer_sample U m r hr

theorem any_finite_sequence_has_generator (m : ℕ)
    (U : Fin m → Matrix.unitaryGroup ι ℂ) :
    ∃ H : Matrix (Fin (m+1) × ι) (Fin (m+1) × ι) ℂ,
      H.IsHermitian ∧ NormedSpace.exp ((-Complex.I) • H)=
        (BoetteSequence.transition (BoetteSequence.ofFinite U) m:
          Matrix (Fin (m+1) × ι) (Fin (m+1) × ι) ℂ) :=
  ⟨generator _,generator_hermitian _,exp_generator _⟩

end
end BoetteInterpolation
