module
public import PartVEventRadialResponse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section

/-! V.6(iii). All distances in the continuum calculation use the Euclidean
metric of a single aligned spatial slice. The finite calculation uses the
three joint spectral coordinates, with an index for every represented record. -/
namespace PartV6ShellCheck
open BoundaryV2 ChallengeIV Filter MeasureTheory Metric Set
open scoped Topology Matrix BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false

/-- Each inward crossing adds one and each outward crossing subtracts one.
No monotonicity of the intermediate spatial radii is assumed. -/
theorem net_inward_crossings (d : ℕ → ℝ) (R : ℝ) (N : ℕ)
    (hR : 0 ≤ R) (hstart : R < d 0) (hend : d N = 0) :
    ∑ n ∈ Finset.range N, ((if d (n+1) ≤ R then (1:ℝ) else 0) -
      (if d n ≤ R then 1 else 0)) = 1 := by
  let inside := fun n => if d n ≤ R then (1:ℝ) else 0
  have tel (k : ℕ) : ∑ n ∈ Finset.range k, (inside (n+1) - inside n) =
      inside k - inside 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  simpa [inside, hend, hR, not_le.mpr hstart] using tel N

theorem crossing_weight_per_area {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (d : ι → ℕ → ℝ) (R : ℝ) (N : ι → ℕ)
    (hR : 0 < R) (hstart : ∀ i, R < d i 0) (hend : ∀ i, d i (N i) = 0) :
    (∑ i, w i * ∑ n ∈ Finset.range (N i),
        ((if d i (n+1) ≤ R then (1:ℝ) else 0) -
         (if d i n ≤ R then 1 else 0))) / (4 * Real.pi * R^2) =
      (∑ i, w i) / (4 * Real.pi * R^2) := by
  simp only [net_inward_crossings _ _ _ hR.le (hstart _) (hend _), mul_one]

def firstArrivalAt (weight : ℕ → ℝ) (n : ℕ) : Prop :=
  0 < weight n ∧ ∀ k < n, ¬ 0 < weight k

private theorem incident_trace_transport {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) (P ρ : Operator κ) :
    (adjointAction (U : Operator κ) P * adjointAction (U : Operator κ) ρ *
      adjointAction (U : Operator κ) P).trace = (P * ρ * P).trace := by
  have hu : (U : Operator κ)ᴴ * (U : Operator κ) = 1 := Unitary.coe_star_mul_self U
  have hm (A B : Operator κ) :
      adjointAction (U : Operator κ) A * adjointAction (U : Operator κ) B =
      adjointAction (U : Operator κ) (A * B) := by
    simp only [adjointAction, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Operator κ)ᴴ (U : Operator κ), hu, Matrix.one_mul]
  rw [hm, hm, trace_adjointAction hu]

/-- Express the same incident carrier and origin projector in a different
frame at each step. The carrier spaces may change dimension with the step. -/
theorem first_arrival_frame_invariant {κ : ℕ → Type*}
    [(k : ℕ) → Fintype (κ k)] [(k : ℕ) → DecidableEq (κ k)]
    (U : (k : ℕ) → Matrix.unitaryGroup (κ k) ℂ)
    (P ρ : (k : ℕ) → Operator (κ k)) (n : ℕ) :
    firstArrivalAt (fun k => (adjointAction (U k : Operator (κ k)) (P k) *
        adjointAction (U k : Operator (κ k)) (ρ k) *
        adjointAction (U k : Operator (κ k)) (P k)).trace.re) n ↔
      firstArrivalAt (fun k => (P k * ρ k * P k).trace.re) n := by
  simp only [incident_trace_transport]

def phase (s q : ℝ) : ℂ := Complex.exp ((s*q : ℝ) * Complex.I)

/-- Symmetric average of a real-frequency plane wave, including zero. -/
theorem phase_average (T q : ℝ) (hT : 0 < T) :
    (∫ s in -T..T, phase s q) / (2*(T:ℂ)) = Real.sinc (T*q) := by
  by_cases hq : q = 0
  · subst q
    simp [phase, intervalIntegral.integral_const, Complex.real_smul,
      hT.ne', two_mul]
  · have h := intervalIntegral.integral_comp_mul_right
        (fun x : ℝ => Complex.exp (x * Complex.I)) (a := -T) (b := T) hq
    rw [neg_mul, integral_exp_mul_I_eq_sinc] at h
    unfold phase
    rw [h, Complex.real_smul]
    push_cast
    have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
    field_simp

/-- In spherical polar coordinates with polar axis along the frequency,
the normalized azimuth integral is one and the polar coordinate cos θ
has measure du/2 on [-1,1]. This evaluates that remaining integral. -/
theorem polar_fourier_sinc (R frequencyNorm : ℝ) :
    (∫ u in (-1 : ℝ)..1, phase u (R*frequencyNorm)) / 2 =
      Real.sinc (R*frequencyNorm) := by
  simpa using phase_average 1 (R*frequencyNorm) one_pos

def radiusSq (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

/-- Product of the three separate spectral phases and the scalar radius
phase, in the common eigenbasis of the commuting event coordinates. -/
def shellPhase (s R : ℝ) (y : Fin 3 → ℝ) : ℂ :=
  phase s (-(R^2)) * phase s (y 0 ^ 2) * phase s (y 1 ^ 2) * phase s (y 2 ^ 2)

theorem shell_phase_gap (s R : ℝ) (y : Fin 3 → ℝ) :
    shellPhase s R y = phase s (radiusSq y - R^2) := by
  simp only [shellPhase, phase, ← Complex.exp_add]
  congr 1
  unfold radiusSq
  push_cast
  ring

private theorem phase_average_limit (q : ℝ) :
    Tendsto (fun T : ℝ => (∫ s in -T..T, phase s q) / (2*(T:ℂ)))
      atTop (𝓝 (if q = 0 then (1:ℂ) else 0)) := by
  have he : (fun T : ℝ => (∫ s in -T..T, phase s q) / (2*(T:ℂ)))
      =ᶠ[atTop] fun T => (Real.sinc (T*q) : ℂ) :=
    (eventually_gt_atTop (0:ℝ)).mono fun T hT => phase_average T q hT
  apply Filter.Tendsto.congr' he.symm
  by_cases hq : q = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    apply squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * |q|⁻¹)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      rw [Complex.norm_real, Real.norm_eq_abs, Real.sinc_of_ne_zero (mul_ne_zero hT.ne' hq),
        abs_div, abs_mul, abs_of_pos hT]
      calc
        _ ≤ 1 / (T * |q|) := by
          gcongr
          exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
        _ = T⁻¹ * |q|⁻¹ := by field_simp
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const |q|⁻¹

/-- Operator limit in the joint spectral representation. Integrals are
entrywise in this finite matrix space. Equal radii on distinct records
give a single projector retaining every matching joint eigenspace. -/
theorem finite_shell_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Fin 3 → ℝ) (R : ℝ) :
    Tendsto (fun T : ℝ => Matrix.diagonal fun i =>
        (∫ s in -T..T, shellPhase s R (y i)) / (2*(T:ℂ)))
      atTop (𝓝 (Matrix.diagonal fun i =>
        if radiusSq (y i) = R^2 then (1:ℂ) else 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hij : i = j
  · subst j
    have e : (if radiusSq (y i)-R^2 = 0 then (1:ℂ) else 0) =
        (if radiusSq (y i) = R^2 then 1 else 0) := by split_ifs <;> grind
    have hs := phase_average_limit (radiusSq (y i) - R^2)
    rw [e] at hs
    simpa only [Matrix.diagonal_apply_eq, shell_phase_gap] using hs
  · simp [hij]

section JointSpectrum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def separationOperator (y : ι → Fin 3 → ℝ) (d : Fin 3) : Operator ι :=
  Matrix.diagonal fun i => (y i d : ℂ)

def shellIntegrand (Y : Fin 3 → Operator ι) (s R : ℝ) : Operator ι :=
  let e := fun d => NormedSpace.exp (((s:ℂ)*Complex.I) • ((Y d)^2))
  phase s (-(R^2)) • (e 0 * e 1 * e 2)

private theorem spectral_phase_exp (y : ι → Fin 3 → ℝ) (d : Fin 3) (s : ℝ) :
    NormedSpace.exp (((s:ℂ)*Complex.I) • (separationOperator y d)^2) =
      Matrix.diagonal fun i => phase s (y i d ^ 2) := by
  rw [separationOperator, Matrix.diagonal_pow, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem shell_integrand_spectral (y : ι → Fin 3 → ℝ) (s R : ℝ) :
    shellIntegrand (separationOperator y) s R = Matrix.diagonal fun i => shellPhase s R (y i) := by
  simp only [shellIntegrand, spectral_phase_exp, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, shellPhase]
  ring

/-- The Cesàro average of the actual three matrix exponentials, integrated
entrywise, in the joint spectral basis of the event coordinates. -/
theorem matrix_shell_projector (y : ι → Fin 3 → ℝ) (R : ℝ) :
    Tendsto (fun T : ℝ => Matrix.of fun i j =>
        (∫ s in -T..T, shellIntegrand (separationOperator y) s R i j) / (2*(T:ℂ)))
      atTop (𝓝 (Matrix.diagonal fun i =>
        if radiusSq (y i) = R^2 then (1:ℂ) else 0)) := by
  convert finite_shell_projector y R using 1
  funext T i j
  by_cases hij : i = j
  · subst j
    simp [shell_integrand_spectral]
  · simp [shell_integrand_spectral, hij]
end JointSpectrum

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := sphere (0 : Space) 1

abbrev angularMeasure : Measure Direction := (volume : Measure Space).toSphere

theorem sphere_area : angularMeasure.real univ = 4*Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem shell_unit_weight (R : ℝ) :
    (∫ n : Direction, (∫ _ : Space, (1:ℝ) ∂Measure.dirac (R • (n : Space)))
        ∂angularMeasure) / (4*Real.pi) = 1 := by
  calc
    _ = (∫ _n : Direction, (1:ℝ) ∂angularMeasure) / (4*Real.pi) := by
      simp only [integral_dirac]
    _ = angularMeasure.real univ / (4*Real.pi) := by
      rw [integral_const, smul_eq_mul, mul_one]
    _ = 1 := by rw [sphere_area]; exact div_self (by positivity : 4*Real.pi ≠ 0)

/-- Delta shells as distributions are specified by how they act on test
functions. The three Cartesian point masses evaluate the three coordinates
at R*n; the radial point mass acts against the polar Jacobian r². -/
theorem shell_test_function (R : ℝ) (hR : 0 < R) (f : Space → ℝ) :
    (∫ n : Direction, (∫ y, f y ∂Measure.dirac (R • (n : Space))) ∂angularMeasure) /
        (4*Real.pi) =
    (∫ n : Direction, (∫ r : ℝ, r^2 * f (r • (n : Space)) ∂Measure.dirac R)
        ∂angularMeasure) / (4*Real.pi*R^2) := by
  simp only [integral_dirac, integral_const_mul]
  field_simp

theorem cartesian_delta_product (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ → ℝ → ℝ) :
    (∫ n : Direction, (∫ a, ∫ b, ∫ c, f a b c ∂Measure.dirac (R*n.val 2)
      ∂Measure.dirac (R*n.val 1) ∂Measure.dirac (R*n.val 0)) ∂angularMeasure) / (4*Real.pi) =
    (∫ n : Direction, (∫ r : ℝ, r^2 * f (r*n.val 0) (r*n.val 1) (r*n.val 2)
      ∂Measure.dirac R) ∂angularMeasure) / (4*Real.pi*R^2) := by
  simp only [integral_dirac, integral_const_mul]
  field_simp

private theorem polar_integral (g : Space → ℝ) :
    (∫ z, g z) = ∫ p : Direction × Ioi (0:ℝ), g (p.2.val • p.1.val)
      ∂angularMeasure.prod (.volumeIoiPow 2) := by
  let e := homeomorphUnitSphereProd Space
  have h := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding e) (fun p : Direction × Ioi (0:ℝ) => g (e.symm p).val)
  simp only [finrank_euclideanSpace_fin] at h
  calc
    _ = ∫ z : ({(0:Space)}ᶜ : Set Space), g z.val ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by simpa [e, angularMeasure, homeomorphUnitSphereProd_symm_apply_coe] using h

/-- The full directional timing identity, one component at a time. The
hypothesis is absolute integrability of the polar-coordinate integrand
before its radial Jacobian is canceled. delay is a given straight-ray
delay density. No particle dynamics enters the change of variables. -/
theorem ray_moment (x : Space) (j : Fin 3) (delay : Space → ℝ)
    (hint : Integrable (fun p : Direction × Ioi (0:ℝ) =>
      (p.2.val • p.1.val) j / ‖p.2.val • p.1.val‖^3 *
        delay (x + p.2.val • p.1.val)) (angularMeasure.prod (.volumeIoiPow 2))) :
    (∫ n : Direction, n.val j * (∫ r in Ioi (0:ℝ), delay (x + r • n.val))
        ∂angularMeasure) / (4*Real.pi) =
      (∫ y : Space, (y-x) j / ‖y-x‖^3 * delay y) / (4*Real.pi) := by
  congr 1
  rw [← integral_add_left_eq_self x (μ := (volume : Measure Space))
    (f := fun y : Space => (y-x) j / ‖y-x‖^3 * delay y)]
  simp only [add_sub_cancel_left]
  rw [polar_integral, integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards with n
  rw [← integral_const_mul]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    ← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => n.val j * delay (x + r • n.val))]
  · apply integral_congr_ae
    filter_upwards with r
    have hr' : 0 < r.val := r.property
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    simp [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_pos hr', hn, PiLp.smul_apply, smul_eq_mul]
    field_simp
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- A nonnegative excess delay supported in the open half-space toward b
has strictly positive timing moment along b if its support has positive
volume. This direction test concerns the timing kernel. -/
theorem positive_delay_toward_source (x : Space) (b : Direction) (delay : Space → ℝ)
    (hpos : ∀ y, 0 ≤ delay y)
    (hside : ∀ y, delay y ≠ 0 → 0 < ⟪b.val,y-x⟫_ℝ)
    (hmass : 0 < (volume : Measure Space) (Function.support delay))
    (hint : Integrable (fun y : Space => ⟪b.val,y-x⟫_ℝ / ‖y-x‖^3 * delay y)) :
    0 < (∫ y : Space, ⟪b.val,y-x⟫_ℝ / ‖y-x‖^3 * delay y) / (4*Real.pi) := by
  apply div_pos _ (by positivity)
  have hp (y : Space) (hy : delay y ≠ 0) :
      0 < ⟪b.val,y-x⟫_ℝ / ‖y-x‖^3 * delay y := by
    have hd := hside y hy
    have hne : y-x ≠ 0 := by
      intro he
      simp [he] at hd
    exact mul_pos (div_pos hd (pow_pos (norm_pos_iff.mpr hne) _)) ((hpos y).lt_of_ne' hy)
  apply (integral_pos_iff_support_of_nonneg _ hint).mpr
  · apply hmass.trans_le
    apply measure_mono
    exact fun y hy => (hp y hy).ne'
  · intro y
    by_cases hy : delay y = 0
    · simp [hy]
    · exact (hp y hy).le

/-- Evaluate this diagnostic on the independently obtained impulse Δp.
The equivalence checks the coefficient and transverse requirements only. -/
theorem inverse_square_test (n : Direction) (Δp : Space) (r mA mB c : ℝ)
    (hr : 0 < r) (hA : 0 < mA) (hB : 0 < mB) :
    (-(4*Real.pi*r^2) / (mA*mB) * ⟪n.val, Δp⟫_ℝ = c ∧
      Δp - ⟪n.val, Δp⟫_ℝ • n.val = 0) ↔
    Δp = (-(c*mA*mB) / (4*Real.pi*r^2)) • n.val := by
  have hs : ⟪n.val,n.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n.property, one_pow]
  have harea : 4*Real.pi*r^2 ≠ 0 := by positivity
  have hm : mA*mB ≠ 0 := by positivity
  constructor
  · rintro ⟨hc, ht⟩
    rw [sub_eq_zero.mp ht]
    congr 1
    apply (eq_div_iff harea).mpr
    field_simp [hm] at hc
    linarith only [hc]
  · intro h
    rw [h, real_inner_smul_right, hs, mul_one]
    constructor
    · field_simp
    · exact sub_self _

/-- A positive diagnostic coefficient is exactly a negative component
of the supplied impulse along the outward unit separation. -/
theorem positive_coefficient_iff_inward (n : Direction) (Δp : Space) (r mA mB : ℝ)
    (hr : 0 < r) (hA : 0 < mA) (hB : 0 < mB) :
    0 < -(4*Real.pi*r^2) / (mA*mB) * ⟪n.val, Δp⟫_ℝ ↔ ⟪n.val, Δp⟫_ℝ < 0 := by
  have hc : -(4*Real.pi*r^2) / (mA*mB) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  exact smul_pos_iff_of_neg_left hc
















end
end PartV6ShellCheck
