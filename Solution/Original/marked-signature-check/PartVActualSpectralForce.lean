module
public import PartVClosedWindowGenerator
@[expose] public section

/-! Exact finite variation of the actual two-sided defect quadratic and
its positive spectral root. Nothing is substituted for the actual
selected samples. This avoids holding the momentum observable fixed
while the parent window and its samples change. No division by a mass,
differentiability of sqrt at zero, or independent mass parameter enters.

The identities compute the response. They do not assume or establish
the outstanding four-term local/incident balance of IV.5(iii).
-/
namespace PartVActualSpectralForce
open BoundaryV2 ChallengeIV PartVMomentumSourceMatch
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both hands and the finite mixed terms are essential. -/
theorem sample_quadratic_change (X Y : Operator ι) :
    Yᴴ*Y+Y*Yᴴ-(Xᴴ*X+X*Xᴴ)=
      Xᴴ*(Y-X)+(Y-X)ᴴ*X+(Y-X)ᴴ*(Y-X)+
      X*(Y-X)ᴴ+(Y-X)*Xᴴ+(Y-X)*(Y-X)ᴴ := by
  simp only [Matrix.conjTranspose_sub]
  noncomm_ring

def sampleChange (Vminus Vplus : U4) (Pminus Pplus : EndM) (s : SampleIndex) : M :=
  selectedSamples Vplus Pplus s-selectedSamples Vminus Pminus s

theorem actual_quadratic_change (Vminus Vplus : U4) (Pminus Pplus : EndM) :
    spatialQuadratic Vplus Pplus-spatialQuadratic Vminus Pminus=
      spatialPauliEmbeddingᴴ*(∑ s : SampleIndex, (
        (selectedSamples Vminus Pminus s)ᴴ*sampleChange Vminus Vplus Pminus Pplus s+
        (sampleChange Vminus Vplus Pminus Pplus s)ᴴ*selectedSamples Vminus Pminus s+
        (sampleChange Vminus Vplus Pminus Pplus s)ᴴ*sampleChange Vminus Vplus Pminus Pplus s+
        selectedSamples Vminus Pminus s*(sampleChange Vminus Vplus Pminus Pplus s)ᴴ+
        sampleChange Vminus Vplus Pminus Pplus s*(selectedSamples Vminus Pminus s)ᴴ+
        sampleChange Vminus Vplus Pminus Pplus s*(sampleChange Vminus Vplus Pminus Pplus s)ᴴ))*
      spatialPauliEmbedding := by
  unfold spatialQuadratic quadraticDefectMatrix
  rw [← Matrix.sub_mul,← Matrix.mul_sub,← Finset.sum_sub_distrib]
  apply congrArg (fun A : M => spatialPauliEmbeddingᴴ*A*spatialPauliEmbedding)
  apply Finset.sum_congr rfl
  intro s _
  simpa only [sampleChange] using sample_quadratic_change
    (selectedSamples Vminus Pminus s) (selectedSamples Vplus Pplus s)

/-- This exact Sylvester identity determines the finite root response
from the actual quadratic change, including zero mass levels. -/
theorem actual_root_change (Vminus Vplus : U4) (Pminus Pplus : EndM) :
    actualRest Vplus Pplus*(actualRest Vplus Pplus-actualRest Vminus Pminus)+
      (actualRest Vplus Pplus-actualRest Vminus Pminus)*actualRest Vminus Pminus=
      spatialQuadratic Vplus Pplus-spatialQuadratic Vminus Pminus := by
  calc
    _ = actualRest Vplus Pplus*actualRest Vplus Pplus-
        actualRest Vminus Pminus*actualRest Vminus Pminus := by noncomm_ring
    _ = _ := by rw [actualRest_square,actualRest_square]

/-- The temporal direction is a COMPONENT in a common event basis.
Its change and the change of the spectral root both participate. -/
theorem actual_momentum_component_change (Vminus Vplus : U4) (Pminus Pplus : EndM)
    (eMinus ePlus : ℝ) :
    (ePlus:ℂ) • actualRest Vplus Pplus-(eMinus:ℂ) • actualRest Vminus Pminus=
      (ePlus:ℂ) • (actualRest Vplus Pplus-actualRest Vminus Pminus)+
      ((ePlus-eMinus:ℝ):ℂ) • actualRest Vminus Pminus := by
  simp only [Complex.ofReal_sub,smul_sub,sub_smul]
  abel

/-- Trace evaluation uses the same unnormalized density operator.
It is linear in every actual sample/root/orientation contribution. -/
theorem actual_momentum_pairing (Vminus Vplus : U4) (Pminus Pplus : EndM)
    (eMinus ePlus : ℝ) (rho : Operator (Fin 3)) :
    (rho*((ePlus:ℂ) • actualRest Vplus Pplus)).trace-
      (rho*((eMinus:ℂ) • actualRest Vminus Pminus)).trace=
      (ePlus:ℂ)*(rho*(actualRest Vplus Pplus-actualRest Vminus Pminus)).trace+
      ((ePlus-eMinus:ℝ):ℂ)*(rho*actualRest Vminus Pminus).trace := by
  rw [← Matrix.trace_sub,← Matrix.mul_sub,actual_momentum_component_change]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]






end
end PartVActualSpectralForce
