module
public import PartVDistanceResponse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section

/-! V.6(v). Finite spatial similarities, a weighted scale diagnostic, evolution along
a common sequence of slices, and a site-clearance estimate. The two tuples of events
are comparison inputs. All distances use the spatial coordinates of the Part III
event points. Choosing corresponding centres and proving their realized evolution
are separate framework questions. -/
namespace PartV6ExpansionCheck

open BoundaryV2 PartVDistanceResponse
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false

abbrev Tetrahedron := Fin 4 → EventPoint
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def spatial (x : EventPoint) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => x i.succ)

theorem dist_spatial (x y : EventPoint) :
    dist (spatial x) (spatial y) = spatialDistance x y := by
  simp [EuclideanSpace.dist_eq, spatial, Real.dist_eq, spatialDistance, sq_abs]

private theorem distance_sq (x y : EventPoint) :
    spatialDistance x y ^ 2 = ∑ k : Fin 3, (x k.succ - y k.succ)^2 := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem distance_self (x : EventPoint) : spatialDistance x x = 0 := by
  rw [← dist_spatial, dist_self]

private theorem distance_comm (x y : EventPoint) :
    spatialDistance x y = spatialDistance y x := by
  rw [← dist_spatial, ← dist_spatial, dist_comm]

def edges (p : Tetrahedron) : Mat3 :=
  fun k i => p i.succ k.succ - p 0 k.succ

def gram (p : Tetrahedron) : Mat3 := (edges p)ᵀ * edges p

/-- Exactly the six unordered pairs of distinct labels. -/
def sixScale (p q : Tetrahedron) (a : ℝ) : Prop :=
  ∀ i j : Fin 4, i < j → spatialDistance (q i) (q j) = a * spatialDistance (p i) (p j)

private theorem six_all {p q : Tetrahedron} {a : ℝ} (h : sixScale p q a) (i j : Fin 4) :
    spatialDistance (q i) (q j) = a * spatialDistance (p i) (p j) := by
  rcases lt_trichotomy i j with hi | rfl | hj
  · exact h _ _ hi
  · simp [distance_self]
  · rw [distance_comm (q i), distance_comm (p i)]
    exact h _ _ hj

theorem polarization (p : Tetrahedron) (i j : Fin 3) :
    2 * gram p i j = spatialDistance (p 0) (p i.succ) ^ 2 +
      spatialDistance (p 0) (p j.succ) ^ 2 -
      spatialDistance (p i.succ) (p j.succ) ^ 2 := by
  simp [gram, edges, Matrix.mul_apply, distance_sq, Fin.sum_univ_succ]
  ring

private theorem gram_diag (p : Tetrahedron) (i : Fin 3) :
    gram p i i = spatialDistance (p 0) (p i.succ) ^ 2 := by
  have h := polarization p i i
  rw [distance_self] at h
  linarith

theorem sixScale_iff_gram (p q : Tetrahedron) {a : ℝ} (ha : 0 ≤ a) :
    sixScale p q a ↔ gram q = a ^ 2 • gram p := by
  constructor
  · intro h
    ext i j
    change gram q i j = a ^ 2 * gram p i j
    have hq := polarization q i j
    simp only [six_all h] at hq
    linear_combination (hq - a ^ 2 * polarization p i j) / 2
  · intro h
    have entry (i j : Fin 3) : gram q i j = a ^ 2 * gram p i j :=
      congrArg (fun M : Mat3 => M i j) h
    have ds (i : Fin 3) : spatialDistance (q 0) (q i.succ) ^ 2 =
        a ^ 2 * spatialDistance (p 0) (p i.succ) ^ 2 := by
      simpa only [gram_diag] using entry i i
    have recover (x y z t : EventPoint)
        (hd : spatialDistance x y ^ 2 = a ^ 2 * spatialDistance z t ^ 2) :
        spatialDistance x y = a * spatialDistance z t := by
      have hx : 0 ≤ spatialDistance x y := Real.sqrt_nonneg _
      have hz : 0 ≤ a * spatialDistance z t := mul_nonneg ha (Real.sqrt_nonneg _)
      exact (sq_eq_sq₀ hx hz).mp (by simpa only [mul_pow] using hd)
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => exact recover _ _ _ _ (ds j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        apply recover
        have hq := polarization q i j
        rw [ds i, ds j, entry] at hq
        linear_combination hq - a ^ 2 * polarization p i j

def deformation (p q : Tetrahedron) : Mat3 := edges q * (edges p)⁻¹

/-- Recover the actual deformation matrix up to an orthogonal factor. Reflections
are allowed. Only the reference tuple has to be shown nondegenerate. -/
theorem sixScale_iff_orthogonal (p q : Tetrahedron) {a : ℝ} (ha : 0 < a)
    (hp : (edges p).det ≠ 0) :
    sixScale p q a ↔ ∃ Q : Mat3, Qᵀ * Q = 1 ∧ deformation p q = a • Q := by
  have hinv := Matrix.nonsing_inv_mul (edges p) (isUnit_iff_ne_zero.mpr hp)
  have hright := Matrix.mul_nonsing_inv (edges p) (isUnit_iff_ne_zero.mpr hp)
  have hE : deformation p q * edges p = edges q := by
    rw [deformation, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [sixScale_iff_gram p q ha.le]
  constructor
  · intro hg
    have hF : (deformation p q)ᵀ * deformation p q = a ^ 2 • (1 : Mat3) := by
      calc
        _ = ((edges p)⁻¹)ᵀ * gram q * (edges p)⁻¹ := by
          simp only [deformation, gram, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = a ^ 2 • (((edges p)⁻¹)ᵀ * gram p * (edges p)⁻¹) := by
          rw [hg, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by
          have ht := congrArg Matrix.transpose hright
          rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
          simp only [gram, ← Matrix.mul_assoc, ht, Matrix.one_mul, hright]
    refine ⟨a⁻¹ • deformation p q, ?_, ?_⟩
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hF, smul_smul,
          smul_smul, show a⁻¹ * a⁻¹ * a ^ 2 = 1 by field_simp, one_smul]
    · rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · rintro ⟨Q, hQ, hf⟩
    have heq : edges q = a • (Q * edges p) := by rw [← hE, hf, Matrix.smul_mul]
    unfold gram
    rw [heq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.transpose_mul, Matrix.mul_assoc (edges p)ᵀ, ← Matrix.mul_assoc Qᵀ,
      hQ, Matrix.one_mul, pow_two]

def tetraVolume (p : Tetrahedron) : ℝ := |(edges p).det| / 6

theorem sixScale_iff_affine_similarity (p q : Tetrahedron) {a : ℝ} (ha : 0 < a)
    (hp : (edges p).det ≠ 0) :
    sixScale p q a ↔ ∃ Q : Mat3, Qᵀ * Q = 1 ∧ ∀ (i : Fin 4) (k : Fin 3),
      q i k.succ = q 0 k.succ + a * ∑ u, Q k u * (p i u.succ - p 0 u.succ) := by
  rw [sixScale_iff_orthogonal p q ha hp]
  have hinv := Matrix.nonsing_inv_mul (edges p) (isUnit_iff_ne_zero.mpr hp)
  have hright := Matrix.mul_nonsing_inv (edges p) (isUnit_iff_ne_zero.mpr hp)
  constructor
  · rintro ⟨Q,hQ,hF⟩
    have he : edges q = a • (Q * edges p) := by
      calc
        _ = deformation p q * edges p := by rw [deformation, Matrix.mul_assoc, hinv, Matrix.mul_one]
        _ = _ := by rw [hF, Matrix.smul_mul]
    refine ⟨Q,hQ,?_⟩
    intro i k
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have hd := congrArg (fun M : Mat3 => M k j) he
      change q j.succ k.succ - q 0 k.succ =
        a * (∑ u, Q k u * (p j.succ u.succ - p 0 u.succ)) at hd
      linarith
  · rintro ⟨Q,hQ,hm⟩
    have he : edges q = a • (Q * edges p) := by
      ext k j
      change q j.succ k.succ - q 0 k.succ =
        a * (∑ u, Q k u * (p j.succ u.succ - p 0 u.succ))
      linarith [hm j.succ k]
    refine ⟨Q,hQ,?_⟩
    rw [deformation, he, Matrix.smul_mul, Matrix.mul_assoc, hright, Matrix.mul_one]

theorem volume_scales (p q : Tetrahedron) {a : ℝ} (ha : 0 ≤ a) (h : sixScale p q a) :
    tetraVolume q = a ^ 3 * tetraVolume p := by
  have hd := congrArg Matrix.det ((sixScale_iff_gram p q ha).mp h)
  simp only [gram, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin] at hd
  have heq : |(edges q).det| ^ 2 = (a ^ 3 * |(edges p).det|) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    linear_combination hd
  have he := (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (pow_nonneg ha _) (abs_nonneg _))).mp heq
  unfold tetraVolume
  rw [he]
  ring

section Weighted
variable {ι : Type*} [Fintype ι]

def baseline (w d : ι → ℝ) : ℝ := ∑ i, w i * d i ^ 2
def cross (w d e : ι → ℝ) : ℝ := ∑ i, w i * d i * e i
def fit (w d e : ι → ℝ) : ℝ := cross w d e / baseline w d
def loss (w d e : ι → ℝ) (t : ℝ) : ℝ := ∑ i, w i * (e i - t * d i)^2
def residual (w d e : ι → ℝ) : ℝ := loss w d e (fit w d e) / baseline w d

private theorem loss_expand (w d e : ι → ℝ) (t : ℝ) :
    loss w d e t = baseline w e - 2*t*cross w d e + t^2*baseline w d := by
  unfold loss baseline cross
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fit_decomposition (w d e : ι → ℝ) (hB : 0 < baseline w d) (t : ℝ) :
    loss w d e t = loss w d e (fit w d e) + baseline w d * (t - fit w d e)^2 := by
  simp only [loss_expand, fit]
  field_simp [hB.ne']
  ring

theorem fit_unique_minimum (w d e : ι → ℝ) (hB : 0 < baseline w d) (t : ℝ) :
    loss w d e (fit w d e) ≤ loss w d e t ∧
      (loss w d e t = loss w d e (fit w d e) ↔ t = fit w d e) := by
  rw [fit_decomposition w d e hB t]
  constructor
  · linarith [mul_nonneg hB.le (sq_nonneg (t - fit w d e))]
  · constructor
    · intro he
      have hz : baseline w d * (t - fit w d e)^2 = 0 := by linarith
      have := (mul_eq_zero.mp hz).resolve_left hB.ne'
      nlinarith
    · rintro rfl
      simp

theorem residual_zero_iff (w d e : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hB : 0 < baseline w d) :
    residual w d e = 0 ↔ ∀ i, 0 < w i → e i = fit w d e * d i := by
  rw [residual, div_eq_zero_iff]
  simp only [hB.ne', or_false]
  constructor
  · intro hz i hi
    have hn (j : ι) : 0 ≤ w j * (e j - fit w d e * d j)^2 := mul_nonneg (hw _) (sq_nonneg _)
    have hs : w i * (e i - fit w d e * d i)^2 ≤ loss w d e (fit w d e) :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [hz] at hs
    have hp := (mul_eq_zero.mp (le_antisymm hs (hn i))).resolve_left hi.ne'
    nlinarith
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rcases (hw i).eq_or_lt with he | hi
    · simp [← he]
    · simp [h i hi]

theorem exact_scale_recovered (w d e : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 < baseline w d) (a : ℝ) (he : ∀ i, 0 < w i → e i = a * d i) :
    fit w d e = a ∧ residual w d e = 0 := by
  have hc : cross w d e = a * baseline w d := by
    unfold cross baseline
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hw i).eq_or_lt with hz | hi
    · simp [← hz]
    · rw [he i hi]
      ring
  have hf : fit w d e = a := by rw [fit,hc]; field_simp
  exact ⟨hf,(residual_zero_iff w d e hw hB).mpr (by simpa only [hf] using he)⟩
end Weighted

theorem successive_products (d a : ℕ → ℝ) (hd : ∀ k, d (k+1) = a k * d k)
    (k n : ℕ) : d (k+n) = d k * ∏ i ∈ Finset.range n, a (k+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, hd, ih, Finset.prod_range_succ]
    ring

theorem distance_second_difference (d a : ℕ → ℝ) (hd : ∀ k, d (k+1) = a k * d k)
    (k : ℕ) : d (k+2) - 2*d (k+1) + d k = d k * (a k * a (k+1) - 2*a k + 1) := by
  rw [show k+2 = (k+1)+1 by omega, hd (k+1), hd k]
  ring

theorem acceleration_iff (d a : ℕ → ℝ) (hd : ∀ k, d (k+1) = a k * d k)
    (k : ℕ) (hpos : 0 < d k) :
    0 < d (k+2) - 2*d (k+1) + d k ↔ 0 < a k * a (k+1) - 2*a k + 1 := by
  rw [distance_second_difference d a hd, mul_pos_iff_of_pos_left hpos]

theorem constant_factor (d : ℕ → ℝ) (r : ℝ) (hd : ∀ k, d (k+1) = r * d k)
    (k n : ℕ) : d (k+n) = d k * r ^ n := by
  simpa using successive_products d (fun _ => r) hd k n

theorem linear_factors (d : ℕ → ℝ)
    (hd : ∀ s : ℕ, 1 ≤ s → d (s+1) = ((s:ℝ)+1)/(s:ℝ) * d s)
    (s : ℕ) (hs : 1 ≤ s) : d s = (s:ℝ) * d 1 := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have hp : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    rw [hd s hs, ih]
    push_cast
    field_simp

theorem represented_distance_product (p : ℕ → Tetrahedron) (a : ℕ → ℝ)
    (hs : ∀ k, sixScale (p k) (p (k+1)) (a k)) (i j : Fin 4) (k n : ℕ) :
    spatialDistance (p (k+n) i) (p (k+n) j) =
      spatialDistance (p k i) (p k j) * ∏ t ∈ Finset.range n, a (k+t) :=
  successive_products (fun s => spatialDistance (p s i) (p s j)) a
    (fun s => six_all (hs s) i j) k n

theorem constant_factor_acceleration (d : ℕ → ℝ) (r : ℝ) (hd : ∀ k, d (k+1) = r * d k)
    (k : ℕ) : d (k+2) - 2*d (k+1) + d k = d k * (r-1)^2 := by
  rw [distance_second_difference d (fun _ => r) hd k]
  ring

theorem constant_factor_exponential (d : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ k, d (k+1) = r * d k) (k n : ℕ) :
    d (k+n) = d k * Real.exp (n * Real.log r) := by
  rw [constant_factor d r hd, Real.exp_nat_mul, Real.exp_log hr]

/-- The clearance assumes a lower bound to every represented centre. An attaining
centre or a tessellation is unnecessary for this metric implication. -/
theorem clearance {ι κ : Type*} (v : EventPoint) (centre : ι → EventPoint)
    (site : κ → EventPoint) (owner : κ → ι) (R b : ℝ)
    (hc : ∀ i, R ≤ spatialDistance v (centre i))
    (hb : ∀ j, spatialDistance (site j) (centre (owner j)) ≤ b) (j : κ) :
    R - b ≤ spatialDistance v (site j) := by
  have ht := dist_triangle (spatial v) (spatial (site j)) (spatial (centre (owner j)))
  simp only [dist_spatial] at ht
  linarith [hc (owner j), hb j]

/-- Scaling all centre-to-vertex distances scales their attained minimum. -/
theorem nearest_scales {ι : Type*} (v v' : EventPoint) (c c' : ι → EventPoint)
    (nearest : ι) {a : ℝ} (ha : 0 ≤ a) (R : ℝ)
    (hl : ∀ i, R ≤ spatialDistance v (c i)) (he : spatialDistance v (c nearest) = R)
    (hs : ∀ i, spatialDistance v' (c' i) = a * spatialDistance v (c i)) :
    (∀ i, a*R ≤ spatialDistance v' (c' i)) ∧ spatialDistance v' (c' nearest) = a*R := by
  constructor
  · intro i
    rw [hs]
    exact mul_le_mul_of_nonneg_left (hl i) ha
  · rw [hs,he]

theorem expanded_empty_ball {ι κ : Type*} (v : EventPoint) (centre : ι → EventPoint)
    (site : κ → EventPoint) (owner : κ → ι) (a R b : ℝ)
    (hc : ∀ i, a*R ≤ spatialDistance v (centre i))
    (hb : ∀ j, spatialDistance (site j) (centre (owner j)) ≤ b) :
    ∀ j, spatial (site j) ∉ Metric.ball (spatial v) (a*R-b) := by
  intro j hj
  rw [Metric.mem_ball, dist_comm, dist_spatial] at hj
  exact (not_lt_of_ge (clearance v centre site owner (a*R) b hc hb j)) hj






















end
end PartV6ExpansionCheck
