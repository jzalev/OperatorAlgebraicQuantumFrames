module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section

/-! Disk sections of the cone over a unit spherical cap. Lebesgue volume on
the product is integrated by horizontal height. The join belongs to the lower band. -/
namespace PartV6CapSliceCheck
open MeasureTheory Set Metric
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def band (u : Set ℝ) (k : ℝ → ℝ) : Set (ℝ × Plane) :=
  {p | p.1 ∈ u ∧ ‖p.2‖^2 < k p.1}

def lowHeight (a t : ℝ) := t^2/a^2 - t^2
def highHeight (t : ℝ) := 1-t^2

private theorem measurable_band {u : Set ℝ} (hu : MeasurableSet u)
    {k : ℝ → ℝ} (hk : Continuous k) : MeasurableSet (band u k) :=
  (hu.preimage measurable_fst).inter
    (isOpen_lt (continuous_snd.norm.pow 2) (hk.comp continuous_fst)).measurableSet

private theorem disk_volume {h : ℝ} (hh : 0 ≤ h) :
    volume {z : Plane | ‖z‖^2 < h} = ENNReal.ofReal (Real.pi*h) := by
  have he : {z : Plane | ‖z‖^2 < h} = ball 0 (Real.sqrt h) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg z)]
  rw [he, EuclideanSpace.volume_ball_fin_two, mul_comm Real.pi,
    ENNReal.ofReal_mul hh, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hh]

private theorem band_integral {u : Set ℝ} (hu : MeasurableSet u)
    {k : ℝ → ℝ} (hk : Continuous k) (hn : ∀ t ∈ u, 0 ≤ k t)
    (hi : IntegrableOn (fun t => Real.pi*k t) u) :
    volume (band u k) = ENNReal.ofReal (∫ t in u, Real.pi*k t) := by
  classical
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_band hu hk)]
  have hf (t : ℝ) :
      volume (Prod.mk t ⁻¹' band u k) = u.indicator (fun s => ENNReal.ofReal (Real.pi*k s)) t := by
    by_cases ht : t ∈ u
    · rw [Set.indicator_of_mem ht]
      have he : Prod.mk t ⁻¹' band u k = {z : Plane | ‖z‖^2 < k t} := by ext z; simp [band,ht]
      rw [he, disk_volume (hn _ ht)]
    · rw [Set.indicator_of_notMem ht]
      have he : Prod.mk t ⁻¹' band u k = ∅ := by ext z; simp [band,ht]
      rw [he,measure_empty]
  simp_rw [hf]
  rw [lintegral_indicator hu, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem (μ := volume) hu] with t ht
  exact mul_nonneg Real.pi_pos.le (hn t ht)

theorem band_volume (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (volume : Measure (ℝ × Plane)) (band (Ioc 0 a) (lowHeight a) ∪ band (Ioo a 1) highHeight) =
      ENNReal.ofReal (2*Real.pi*(1-a)/3) := by
  have lowC : Continuous (lowHeight a) := by unfold lowHeight; fun_prop
  have highC : Continuous highHeight := by unfold highHeight; fun_prop
  have lowP (t : ℝ) (_ : t ∈ Ioc 0 a) : 0 ≤ lowHeight a t := by
    have hd : a^2 ≤ 1 := by nlinarith
    have key := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
    unfold lowHeight
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    simpa using key
  have highP (t : ℝ) (ht : t ∈ Ioo a 1) : 0 ≤ highHeight t := by
    have ht0 := ha.trans ht.1
    unfold highHeight
    nlinarith [ht.2, mul_pos (sub_pos.mpr ht.2) (by linarith : 0 < 1+t)]
  have lowI : IntegrableOn (fun t => Real.pi*lowHeight a t) (Ioc 0 a) :=
    ((continuous_const.mul lowC).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have highI : IntegrableOn (fun t => Real.pi*highHeight t) (Ioo a 1) :=
    ((continuous_const.mul highC).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hd : Disjoint (band (Ioc 0 a) (lowHeight a)) (band (Ioo a 1) highHeight) := by
    apply Set.disjoint_left.mpr
    intro p h1 h2
    exact (not_lt_of_ge h1.1.2) h2.1.1
  rw [measure_union hd (measurable_band measurableSet_Ioo highC),
    band_integral measurableSet_Ioc lowC lowP lowI,
    band_integral measurableSet_Ioo highC highP highI,
    ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioc (fun t ht => mul_nonneg Real.pi_pos.le (lowP t ht)))
      (setIntegral_nonneg measurableSet_Ioo (fun t ht => mul_nonneg Real.pi_pos.le (highP t ht)))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    ← intervalIntegral.integral_of_le ha1.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold lowHeight highHeight
  have sqC : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
  rw [intervalIntegral.integral_sub ((sqC.div_const _).intervalIntegrable _ _) (sqC.intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (sqC.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [integral_pow, Nat.reduceAdd, Nat.cast_ofNat, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, sub_zero, one_pow, smul_eq_mul, mul_one]
  field_simp
  ring


end
end PartV6CapSliceCheck
