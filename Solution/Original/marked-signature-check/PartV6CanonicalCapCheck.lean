module
public import PartV6ShellCheck
public import PartV6CapSliceCheck
@[expose] public section

/-! The pushforward of the Euclidean sphere's Haar area to one height
coordinate, obtained by slicing the solid cone over a spherical cap. -/
namespace PartV6CanonicalCapCheck
open Set Metric MeasureTheory PartV6ShellCheck
open scoped Pointwise
noncomputable section
set_option autoImplicit false

abbrev XY := EuclideanSpace ℝ (Fin 2)

def splitSpace : Space ≃ᵐ ℝ × XY :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem splitSpace_preserves_volume : MeasurePreserving splitSpace := by
  exact ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
        (PiLp.volume_preserving_ofLp (Fin 3)))

theorem split_radius (y : Space) :
    ‖y‖ ^ 2 = (splitSpace y).1 ^ 2 + ‖(splitSpace y).2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  change (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = (y 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2))
  ring

def cap (a : ℝ) : Set Direction := {n | a < n.val 2}

def cone (a : ℝ) : Set Space := {y | ‖y‖ < 1 ∧ a*‖y‖ < y 2}

private theorem cap_measurable (a : ℝ) : MeasurableSet (cap a) := by
  apply measurableSet_lt measurable_const
  fun_prop

theorem cone_over_cap (a : ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' cap a) = cone a := by
  ext y
  constructor
  · rintro ⟨r, ⟨hr, hr1⟩, _, ⟨n, hn, rfl⟩, rfl⟩
    have hnorm : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    change ‖r • n.val‖ < 1 ∧ a*‖r • n.val‖ < (r • n.val) 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnorm, mul_one]
    exact ⟨hr1, by simpa [mul_comm, PiLp.smul_apply] using mul_lt_mul_of_pos_left hn hr⟩
  · rintro ⟨hr1, hangle⟩
    have hy : y ≠ 0 := by
      intro h
      subst y
      simp at hangle
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let n : Direction := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne'])⟩
    have hn : n ∈ cap a := by
      change a < ‖y‖⁻¹ * y 2
      rw [← div_eq_inv_mul]
      exact (lt_div_iff₀ hr).mpr hangle
    refine ⟨‖y‖, ⟨hr,hr1⟩, n.val, ⟨n,hn,rfl⟩, ?_⟩
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem cap_area_from_cone (a : ℝ) :
    angularMeasure (cap a) = 3 * (volume : Measure Space) (cone a) := by
  rw [Measure.toSphere_apply' _ (cap_measurable a), cone_over_cap]
  simp

private theorem split_test (a r t s : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 ≤ r) (hsq : r^2 = t^2+s^2) :
    (r < 1 ∧ a*r < t) ↔
    ((0 < t ∧ t ≤ a) ∧ s^2 < t^2/a^2-t^2) ∨
    ((a < t ∧ t < 1) ∧ s^2 < 1-t^2) := by
  have hc (ht : 0 ≤ t) : (a*r < t) ↔ s^2 < t^2/a^2-t^2 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos ha),
      ← sq_lt_sq₀ (mul_nonneg ha.le hr) ht, mul_pow, hsq]
    constructor <;> intro h <;> linarith
  have hb : (r < 1) ↔ s^2 < 1-t^2 := by
    rw [← sq_lt_sq₀ hr zero_le_one, one_pow, hsq]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hr1, hat⟩
    have ht := (mul_nonneg ha.le hr).trans_lt hat
    by_cases hta : t ≤ a
    · exact Or.inl ⟨⟨ht,hta⟩, (hc ht.le).mp hat⟩
    · have ht1 : t < 1 := by nlinarith [hb.mp hr1, sq_nonneg s]
      exact Or.inr ⟨⟨lt_of_not_ge hta,ht1⟩,hb.mp hr1⟩
  · rintro (⟨⟨ht,hta⟩, h⟩ | ⟨⟨hat, _⟩,h⟩)
    · have hangle := (hc ht.le).mpr h
      exact ⟨(mul_lt_mul_iff_right₀ ha).mp (by simpa using hangle.trans_le hta), hangle⟩
    · have hr1 := hb.mpr h
      exact ⟨hr1, ((mul_lt_mul_of_pos_left hr1 ha).trans_le (by simp)).trans hat⟩

/-- The lower portion is bounded by the cone, the upper by the unit
sphere. The wall at height a is counted exactly once. -/
theorem cone_slices (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    cone a = splitSpace ⁻¹'
      ({p : ℝ × XY | (0 < p.1 ∧ p.1 ≤ a) ∧ ‖p.2‖^2 < p.1^2/a^2-p.1^2} ∪
       {p : ℝ × XY | (a < p.1 ∧ p.1 < 1) ∧ ‖p.2‖^2 < 1-p.1^2}) := by
  ext y
  exact split_test a ‖y‖ (splitSpace y).1 ‖(splitSpace y).2‖ ha ha1 (norm_nonneg _) (split_radius y)

/-- The cap above height a on the unit sphere has area 2π(1-a). The
measure here is the canonical angular measure induced by Euclidean volume. -/
theorem cap_area (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    angularMeasure {n : Direction | a < n.val 2} =
      ENNReal.ofReal (2*Real.pi*(1-a)) := by
  change angularMeasure (cap a) = _
  rw [cap_area_from_cone, cone_slices a ha ha1, splitSpace_preserves_volume.measure_preimage_equiv]
  change 3 * (volume : Measure (ℝ × XY))
      (PartV6CapSliceCheck.band (Ioc 0 a) (PartV6CapSliceCheck.lowHeight a) ∪
       PartV6CapSliceCheck.band (Ioo a 1) PartV6CapSliceCheck.highHeight) = _
  rw [PartV6CapSliceCheck.band_volume a ha ha1,
    show (3:ENNReal) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring





end
end PartV6CanonicalCapCheck
