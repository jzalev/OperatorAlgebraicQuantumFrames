module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-! V.6(iii)(c). Volumes are integrals of the actual supplied cell metrics;
the ratio is computed from their determinants, never a supplied scale factor.
The theorem is universal in those metrics and the regional mass values. -/
namespace PartV6SpatialVolume
open MeasureTheory
noncomputable section
set_option autoImplicit false

abbrev SpatialMetric := Matrix (Fin 3) (Fin 3) ℝ

def volumeDensity (h : SpatialMetric) : ℝ := Real.sqrt h.det

def localRatio (hm hp : SpatialMetric) : ℝ := Real.sqrt (hp.det/hm.det)

theorem volumeDensity_pos (h : SpatialMetric) (hh : h.PosDef) :
    0<volumeDensity h := Real.sqrt_pos.mpr hh.det_pos

theorem volumeDensity_ratio (hm hp : SpatialMetric)
    (_hmp : hm.PosDef) (hpp : hp.PosDef) :
    volumeDensity hp/volumeDensity hm=localRatio hm hp := by
  exact (Real.sqrt_div (le_of_lt hpp.det_pos) hm.det).symm

theorem ratio_times_density (hm hp : SpatialMetric)
    (hmp : hm.PosDef) (hpp : hp.PosDef) :
    localRatio hm hp*volumeDensity hm=volumeDensity hp := by
  rw [← volumeDensity_ratio hm hp hmp hpp]
  exact div_mul_cancel₀ _ (volumeDensity_pos hm hmp).ne'

variable {A : Type*} [MeasurableSpace A]

def cellVolume (h : A → SpatialMetric) (mu : Measure A) : ℝ :=
  ∫ x,volumeDensity (h x) ∂mu

def cellRatio (hm hp : A → SpatialMetric) (mu : Measure A) : ℝ :=
  cellVolume hp mu/cellVolume hm mu

theorem cellRatio_weighted_average (hm hp : A → SpatialMetric)
    (hmp : ∀ x,(hm x).PosDef) (hpp : ∀ x,(hp x).PosDef) (mu : Measure A) :
    cellRatio hm hp mu=
      (1/cellVolume hm mu)*
        ∫ x,localRatio (hm x) (hp x)*volumeDensity (hm x) ∂mu := by
  have he : (∫ x,localRatio (hm x) (hp x)*volumeDensity (hm x) ∂mu)=cellVolume hp mu := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => ratio_times_density _ _ (hmp x) (hpp x))
  rw [he]
  simp only [cellRatio,div_eq_mul_inv,one_mul,mul_comm]

theorem finite_mass_per_volume (mm mp vm vp : ℝ) (hm : 0<vm) (hp : 0<vp) :
    mp/vp=(vp/vm)⁻¹*(mm/vm+(mp-mm)/vm) := by
  field_simp
  ring

theorem cell_mass_per_volume (hm hp : A → SpatialMetric) (mu : Measure A)
    (vm : 0<cellVolume hm mu) (vp : 0<cellVolume hp mu) (mm mp : ℝ) :
    mp/cellVolume hp mu=(cellRatio hm hp mu)⁻¹*
      (mm/cellVolume hm mu+(mp-mm)/cellVolume hm mu) :=
  finite_mass_per_volume _ _ _ _ vm vp

end
end PartV6SpatialVolume
