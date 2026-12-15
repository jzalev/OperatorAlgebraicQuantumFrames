module
public import PartV6CanonicalCapCheck
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section

/-! Height/azimuth coordinates for the sphere in an arbitrary orthonormal frame.
The parameterized area integral uses the Gram determinant of the actual chart
derivatives. The endpoint heights have zero parameter area. -/
namespace PartV6SphereFourierCheck
open PartV6ShellCheck Real Set MeasureTheory Filter
open scoped InnerProductSpace Pointwise Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def latitudeRadius (u : ℝ) : ℝ := √(1-u^2)

def chart (u φ : ℝ) : Space := !₂[latitudeRadius u * cos φ, latitudeRadius u * sin φ, u]

def dHeight (u φ : ℝ) : Space := !₂[(-u/latitudeRadius u) * cos φ,
  (-u/latitudeRadius u) * sin φ, 1]

def dAzimuth (u φ : ℝ) : Space := !₂[-(latitudeRadius u * sin φ),
  latitudeRadius u * cos φ, 0]

def axis : Space := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem radius_sq {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (latitudeRadius u)^2 = 1-u^2 := by
  apply Real.sq_sqrt
  nlinarith [(mul_nonneg (show 0 ≤ 1+u by linarith [hu.1]) (show 0 ≤ 1-u by linarith [hu.2]))]

theorem chart_on_sphere {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (φ : ℝ) : ‖chart u φ‖ = 1 := by
  have hh := EuclideanSpace.real_norm_sq_eq (chart u φ)
  simp [chart, Fin.sum_univ_three] at hh
  change ‖chart u φ‖^2 = (latitudeRadius u * cos φ)^2 +
    (latitudeRadius u * sin φ)^2 + u^2 at hh
  nlinarith [radius_sq hu, norm_nonneg (chart u φ),
    congrArg ((latitudeRadius u)^2 * ·) (Real.sin_sq_add_cos_sq φ)]

/-- The chart covers both poles and every open belt. The half-open
longitude interval counts the seam only once. -/
theorem chart_covers (n : Direction) : ∃ u ∈ Icc (-1:ℝ) 1, ∃ φ ∈ Ioc (-π) π,
    chart u φ = n.val := by
  let z : ℂ := ⟨n.val 0, n.val 1⟩
  have hn := EuclideanSpace.real_norm_sq_eq n.val
  rw [mem_sphere_zero_iff_norm.mp n.property, one_pow, Fin.sum_univ_three] at hn
  have hu : n.val 2 ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (n.val 0), sq_nonneg (n.val 1)]
  have hz : latitudeRadius (n.val 2) = ‖z‖ := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    change ‖z‖^2 = n.val 0 * n.val 0 + n.val 1 * n.val 1 at h
    have hw : 0 ≤ latitudeRadius (n.val 2) := Real.sqrt_nonneg _
    nlinarith only [radius_sq hu, h, hn, norm_nonneg z, hw]
  refine ⟨_, hu, z.arg, z.arg_mem_Ioc, ?_⟩
  ext i
  fin_cases i
  · change latitudeRadius (n.val 2) * cos z.arg = _
    rw [hz, Complex.norm_mul_cos_arg]
    rfl
  · change latitudeRadius (n.val 2) * sin z.arg = _
    rw [hz, Complex.norm_mul_sin_arg]
    rfl
  · rfl

theorem chart_unique_interior {u v φ ψ : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1)
    (hφ : φ ∈ Ioc (-π) π) (hψ : ψ ∈ Ioc (-π) π) (he : chart u φ = chart v ψ) :
    u = v ∧ φ = ψ := by
  have huv : u = v := congrArg (fun x : Space => x 2) he
  subst v
  refine ⟨rfl, ?_⟩
  have hw : latitudeRadius u ≠ 0 := (Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)])).ne'
  have hc : cos φ = cos ψ := mul_left_cancel₀ hw (congrArg (fun x : Space => x 0) he)
  have hs : sin φ = sin ψ := mul_left_cancel₀ hw (congrArg (fun x : Space => x 1) he)
  rw [← Complex.arg_cos_add_sin_mul_I hφ, ← Complex.arg_cos_add_sin_mul_I hψ,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc, hs]

theorem height_derivative {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => chart v φ i) (dHeight u φ i) u := by
  have hu' : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)]
  have hw := ((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).pow 2)).sqrt hu'.ne'
  have hr : HasDerivAt latitudeRadius (-u/latitudeRadius u) u := by
    convert hw using 1
    · rfl
    · simp [latitudeRadius]
      ring
  fin_cases i
  · exact hr.mul_const _
  · exact hr.mul_const _
  · exact hasDerivAt_id u

theorem azimuth_derivative (u φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun ψ => chart u ψ i) (dAzimuth u φ i) φ := by
  fin_cases i
  · change HasDerivAt (fun ψ => latitudeRadius u * cos ψ) (-(latitudeRadius u * sin φ)) φ
    rw [← mul_neg]
    exact (Real.hasDerivAt_cos φ).const_mul _
  · exact (Real.hasDerivAt_sin φ).const_mul _
  · exact hasDerivAt_const _ _

def gram (v w : Space) : ℝ := ⟪v,v⟫_ℝ * ⟪w,w⟫_ℝ - ⟪v,w⟫_ℝ^2

theorem chart_gram {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    gram (dHeight u φ) (dAzimuth u φ) = 1 := by
  have hpos : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)]
  have hne : latitudeRadius u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hrs := radius_sq (show u ∈ Icc (-1 : ℝ) 1 from ⟨hu.1.le, hu.2.le⟩)
  let w := latitudeRadius u
  have hww : w^2 = 1-u^2 := hrs
  have hw : w ≠ 0 := hne
  have ht := Real.sin_sq_add_cos_sq φ
  simp only [gram, dHeight, dAzimuth, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  change ((-u/w*cos φ)*(-u/w*cos φ)+(-u/w*sin φ)*(-u/w*sin φ)+1*1) *
    ((-(w*sin φ))*(-(w*sin φ))+(w*cos φ)*(w*cos φ)+0*0) -
    ((-(w*sin φ))*(-u/w*cos φ)+(w*cos φ)*(-u/w*sin φ)+0*1)^2 = 1
  have h1 : (-u/w*cos φ)*(-u/w*cos φ)+(-u/w*sin φ)*(-u/w*sin φ)+1*1 =
      (-u/w)^2+1 := by linear_combination (-u/w)^2 * ht
  have h2 : (-(w*sin φ))*(-(w*sin φ))+(w*cos φ)*(w*cos φ)+0*0 = w^2 := by
    linear_combination w^2 * ht
  rw [h1, h2]
  field_simp
  linear_combination hww

private theorem axis_norm : ‖axis‖ = 1 := by simp [axis, EuclideanSpace.single]

/-- A frame aligned with any nonzero frequency exists by an orthogonal reflection. -/
theorem exists_bearing_frame (k : Space) :
    ∃ J : Space ≃ₗᵢ[ℝ] Space, k = ‖k‖ • J axis := by
  by_cases hk : k = 0
  · exact ⟨LinearIsometryEquiv.refl _ _, by simp [hk]⟩
  have hn := norm_ne_zero_iff.mpr hk
  let v := ‖k‖⁻¹ • k
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn]
  refine ⟨(ℝ ∙ (axis - v))ᗮ.reflection, ?_⟩
  rw [Submodule.reflection_sub (axis_norm.trans hv.symm)]
  simp [v, smul_smul, hn]

/-- The surface integral in height/azimuth coordinates for any wave vector.
The normalized integral has the same value for every choice of azimuthal
axes about the wave vector. The surface area density is one by chart_gram. -/
theorem bearing_chart_sinc (k : Space) (R : ℝ) (J : Space ≃ₗᵢ[ℝ] Space)
    (hJ : k = ‖k‖ • J axis) :
    (∫ u in (-1 : ℝ)..1, ∫ φ in (-Real.pi)..Real.pi,
      phase R ⟪k, J (chart u φ)⟫_ℝ) / (4 * (Real.pi : ℂ)) =
      Real.sinc (R * ‖k‖) := by
  have hp (u φ : ℝ) : phase R ⟪k, J (chart u φ)⟫_ℝ = phase u (R*‖k‖) := by
    conv_lhs => arg 2; rw [hJ]
    rw [real_inner_smul_left, J.inner_map_map, axis, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    unfold phase
    congr 1
    push_cast
    change (R:ℂ) * (↑‖k‖ * ↑u) * Complex.I = (u:ℂ) * (↑R * ↑‖k‖) * Complex.I
    ring
  simp_rw [hp]
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul,
    intervalIntegral.integral_const_mul, Complex.ofReal_add]
  rw [← polar_fourier_sinc]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- An orthogonal change of bearing preserves canonical sphere area.
This follows from its defining solid-cone volume. -/
def rotate (J : Space ≃ₗᵢ[ℝ] Space) : Direction ≃ₜ Direction :=
  J.toHomeomorph.subtype (fun x => by
    change x ∈ Metric.sphere 0 1 ↔ J x ∈ Metric.sphere 0 1
    simp)

theorem rotate_preserves_area (J : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (rotate J) angularMeasure angularMeasure := by
  refine ⟨(rotate J).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (rotate J).measurable hs]
  rw [angularMeasure, Measure.toSphere_apply' _ ((rotate J).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' ((rotate J) ⁻¹' s)) =
      J ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨t, ht, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨t, ht, J n.val, ⟨rotate J n, hn, rfl⟩, (J.map_smul t n.val).symm⟩
    · rintro ⟨t, ht, _, ⟨n, hn, rfl⟩, hy⟩
      refine ⟨t, ht, J.symm n.val,
        ⟨(rotate J).symm n, by simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hn,
          rfl⟩, J.injective ?_⟩
      rw [J.map_smul, J.apply_symm_apply]
      exact hy
  rw [hc]
  exact J.measurePreserving.measure_preimage_emb J.toHomeomorph.measurableEmbedding _

/-- For canonical area, arbitrary frequencies reduce to the same axial
integral, without a surface-coordinate convention or restriction on k. -/
theorem canonical_bearing_reduction (k : Space) (R : ℝ) :
    (∫ n : Direction, phase R ⟪k, n.val⟫_ℝ ∂angularMeasure) =
      ∫ n : Direction, phase (n.val 2) (R*‖k‖) ∂angularMeasure := by
  obtain ⟨J, hJ⟩ := exists_bearing_frame k
  rw [← (rotate_preserves_area J).integral_comp (rotate J).measurableEmbedding
    (fun n : Direction => phase R ⟪k, n.val⟫_ℝ)]
  apply integral_congr_ae
  filter_upwards with n
  change phase R ⟪k, J n.val⟫_ℝ = _
  conv_lhs => arg 2; rw [hJ]
  rw [real_inner_smul_left, J.inner_map_map, axis, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, phase]
  congr 1
  push_cast
  ring

def height (n : Direction) : ℝ := n.val 2

private theorem height_measurable : Measurable height := by
  unfold height
  fun_prop

private theorem tail_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ)
    (hpos : ∀ x : ℝ, 0 < x → μ (Ioi x) = ν (Ioi x))
    (hneg : ∀ x : ℝ, x < 0 → μ (Iio x) = ν (Iio x)) : μ = ν := by
  apply Measure.ext_of_Iic
  intro a
  have hclosed (b : ℝ) (hb : 0 < b) : μ (Iic b) = ν (Iic b) := by
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), hmass, hpos b hb]
  have hlim (s : ℕ → Set ℝ) (hs : Antitone s) (hm : ∀ n, MeasurableSet (s n))
      (he : ∀ n, μ (s n) = ν (s n)) (ha : Iic a = ⋂ n, s n) : μ (Iic a) = ν (Iic a) := by
    rw [ha, hs.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
        hs.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact iInf_congr he
  by_cases ha : a < 0
  · obtain ⟨u, hanti, hu, ht⟩ := exists_seq_strictAnti_tendsto' ha
    apply hlim (fun n => Iio (u n)) (fun i j hij => Iio_subset_Iio (hanti.antitone hij))
      (fun _ => measurableSet_Iio) (fun n => hneg _ (hu n).2)
    ext t
    simp only [mem_Iic, mem_iInter, mem_Iio]
    constructor
    · exact fun h n => h.trans_lt (hu n).1
    · intro h
      by_contra! hh
      obtain ⟨n, hn⟩ := (ht.eventually_lt_const hh).exists
      exact (h n).asymm hn
  · obtain ⟨u, hanti, hu, ht⟩ := exists_seq_strictAnti_tendsto a
    apply hlim (fun n => Iic (u n)) (fun i j hij => Iic_subset_Iic.mpr (hanti.antitone hij))
      (fun _ => measurableSet_Iic) (fun n => hclosed _ ((le_of_not_gt ha).trans_lt (hu n)))
    ext t
    simp only [mem_Iic, mem_iInter]
    constructor
    · exact fun h n => h.trans (hu n).le
    · intro h
      by_contra! hh
      obtain ⟨n, hn⟩ := (ht.eventually_lt_const hh).exists
      exact (h n).not_gt hn

/-- Only positive open caps are needed. Antipodal symmetry supplies the
negative tails; finite continuity supplies the equator and the boundaries. -/
theorem canonical_height_pushforward :
    angularMeasure.map height = ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1) := by
  let ν : Measure ℝ := ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1)
  let μ := angularMeasure.map height
  have hc : 0 ≤ 2*π := by positivity
  have hνp (a : ℝ) (ha : 0 < a) : ν (Ioi a) = ENNReal.ofReal (2*π*(1-a)) := by
    have he : Ioi a ∩ Ioc (-1:ℝ) 1 = Ioc a 1 := by ext; simp; grind
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi,
      he, Real.volume_Ioc, ENNReal.ofReal_mul hc]
  have hνn (a : ℝ) (ha : 0 < a) : ν (Iio (-a)) = ENNReal.ofReal (2*π*(1-a)) := by
    have he : Iio (-a) ∩ Ioc (-1:ℝ) 1 = Ioo (-1) (-a) := by ext; simp; grind
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio,
      he, Real.volume_Ioo, ENNReal.ofReal_mul hc]
    congr 2
    ring
  have hμp (a : ℝ) (ha : 0 < a) : μ (Ioi a) = ENNReal.ofReal (2*π*(1-a)) := by
    rw [show μ (Ioi a) = angularMeasure {n : Direction | a < n.val 2} from
      Measure.map_apply height_measurable measurableSet_Ioi]
    by_cases ha1 : a < 1
    · exact PartV6CanonicalCapCheck.cap_area a ha ha1
    · have he : {n : Direction | a < n.val 2} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n
        obtain ⟨u, hu, φ, _, he⟩ := chart_covers n
        have h2 : u = n.val 2 := congrArg (fun x : Space => x 2) he
        change ¬ a < n.val 2
        linarith [hu.2]
      rw [he, measure_empty, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))]
  have hμn (a : ℝ) (ha : 0 < a) : μ (Iio (-a)) = ENNReal.ofReal (2*π*(1-a)) := by
    let J := LinearIsometryEquiv.neg (E := Space) ℝ
    have he : height ⁻¹' Iio (-a) = (rotate J) ⁻¹' (height ⁻¹' Ioi a) := by
      ext n
      change height n < -a ↔ a < -(height n)
      constructor <;> intro h <;> linarith
    rw [show μ (Iio (-a)) = angularMeasure (height ⁻¹' Iio (-a)) from
      Measure.map_apply height_measurable measurableSet_Iio, he,
      (rotate_preserves_area J).measure_preimage_emb (rotate J).measurableEmbedding,
      ← Measure.map_apply height_measurable measurableSet_Ioi]
    exact hμp a ha
  have ht : μ univ = ν univ := by
    rw [show μ univ = angularMeasure univ by
        simp only [μ, Measure.map_apply height_measurable MeasurableSet.univ, preimage_univ],
      ← ofReal_measureReal, sphere_area]
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    ring
  let : IsFiniteMeasure ν := ⟨by rw [← ht]; exact measure_lt_top μ _⟩
  apply tail_ext μ ν ht (fun a ha => (hμp a ha).trans (hνp a ha).symm)
  intro a ha
  simpa only [neg_neg] using (hμn (-a) (neg_pos.mpr ha)).trans (hνn (-a) (neg_pos.mpr ha)).symm

/-- The normalized Fourier transform of the Euclidean uniform spherical shell.
The radius and wave vector can vanish; every spatial bearing is included. -/
theorem canonical_sinc (k : Space) (R : ℝ) :
    (∫ n : Direction, phase R ⟪k, n.val⟫_ℝ ∂angularMeasure) / (4*(π:ℂ)) =
      Real.sinc (R*‖k‖) := by
  have hc : Continuous (fun t : ℝ => phase t (R*‖k‖)) := by unfold phase; fun_prop
  rw [canonical_bearing_reduction, ← polar_fourier_sinc]
  change (∫ n : Direction, phase (height n) (R * ‖k‖) ∂angularMeasure) / _ = _
  rw [← integral_map height_measurable.aemeasurable hc.aestronglyMeasurable,
    canonical_height_pushforward, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    Complex.real_smul]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring













end
end PartV6SphereFourierCheck
