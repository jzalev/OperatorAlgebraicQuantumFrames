module
public import PartVEventRadialResponse
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section

/-! V.6(iii). Test a supplied spatial momentum output in a common observer frame.
The area and mass normalization is applied to the output. No evolution law is
imposed on the refinements. The differential test uses componentwise derivatives
of a relative path at rest. The unit-hop test uses the actual discrete
increment at relative rest. -/
namespace PartV6DeflectionCheck
open PartVEventRadialResponse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Vec := Fin 3 → ℝ

def radius (r : Vec) : ℝ := Real.sqrt (spatialPairing r r)
def direction (r : Vec) : Vec := (radius r)⁻¹ • r
def transverse (r p : Vec) : Vec := p - spatialPairing (direction r) p • direction r
def measuredStrength (mA mB : ℝ) (r p : Vec) : ℝ :=
  -(4 * Real.pi * radius r ^ 2) / (mA*mB) * spatialPairing (direction r) p

private theorem dot_scale_left (r p : Vec) (a : ℝ) :
    spatialPairing (a • r) p = a * spatialPairing r p := by
  simp [spatialPairing, Fin.sum_univ_three]
  ring

private theorem dot_scale_right (r p : Vec) (a : ℝ) :
    spatialPairing r (a • p) = a * spatialPairing r p := by
  simp [spatialPairing, Fin.sum_univ_three]
  ring

theorem radius_pos {r : Vec} (hr : r ≠ 0) : 0 < radius r := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (r j)) (Finset.mem_univ i))

theorem unit_direction {r : Vec} (hr : r ≠ 0) :
    spatialPairing (direction r) (direction r) = 1 := by
  have hsq : radius r ^ 2 = spatialPairing r r :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_self_nonneg (r i)))
  rw [direction, dot_scale_left, dot_scale_right, ← hsq]
  field_simp [(radius_pos hr).ne']

theorem transverse_orthogonal {r : Vec} (hr : r ≠ 0) (p : Vec) :
    spatialPairing (direction r) (transverse r p) = 0 := by
  have sub_dot (u v w : Vec) :
      spatialPairing u (v-w) = spatialPairing u v - spatialPairing u w := by
    simp [spatialPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [transverse, sub_dot, dot_scale_right, unit_direction hr, mul_one, sub_self]

/-- The two independently computed outputs characterize the vector inverse-square
law at each nonzero separation. Common fixed positive strength on a family of
such comparisons is quantified in the next theorem. -/
theorem inverse_square_output_iff {r : Vec} (hr : r ≠ 0) (p : Vec)
    {mA mB : ℝ} (hA : 0 < mA) (hB : 0 < mB) (C : ℝ) :
    p = (-(C*mA*mB)/(4*Real.pi*radius r ^ 2)) • direction r ↔
      measuredStrength mA mB r p = C ∧ transverse r p = 0 := by
  have hR := (radius_pos hr).ne'
  constructor
  · rintro rfl
    constructor
    · rw [measuredStrength, dot_scale_right, unit_direction hr, mul_one]
      field_simp [hR, hA.ne', hB.ne', Real.pi_ne_zero]
    · rw [transverse, dot_scale_right, unit_direction hr, mul_one, sub_self]
  · rintro ⟨hc,ht⟩
    have hp := sub_eq_zero.mp ht
    have hs : spatialPairing (direction r) p = -(C*mA*mB)/(4*Real.pi*radius r ^ 2) := by
      rw [← hc, measuredStrength]
      field_simp [hR, hA.ne', hB.ne', Real.pi_ne_zero]
    exact hp.trans (by rw [hs])

theorem common_inverse_square_iff {I : Type*} (r p : I → Vec)
    (mA mB : I → ℝ) (hr : ∀ i, r i ≠ 0)
    (hA : ∀ i, 0 < mA i) (hB : ∀ i, 0 < mB i) :
    (∃ C : ℝ, 0 < C ∧ ∀ i,
      p i = (-(C*mA i*mB i)/(4*Real.pi*radius (r i)^2)) • direction (r i)) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ i,
      measuredStrength (mA i) (mB i) (r i) (p i) = C ∧ transverse (r i) (p i) = 0 := by
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  exact inverse_square_output_iff (hr i) (p i) (hA i) (hB i) C

theorem positive_strength_iff_inward {r : Vec} (hr : r ≠ 0) (p : Vec)
    {mA mB : ℝ} (hA : 0 < mA) (hB : 0 < mB) :
    0 < measuredStrength mA mB r p ↔ spatialPairing r p < 0 := by
  have hR := radius_pos hr
  have hc : 0 < (4*Real.pi*radius r ^ 2) / (mA*mB) * (radius r)⁻¹ := by positivity
  rw [measuredStrength, direction, dot_scale_left, neg_div, neg_mul, ← mul_assoc]
  exact neg_pos.trans (by simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ (b := spatialPairing r p) (c := 0) hc))

/-- An arbitrary differentiable spatial path whose velocity has a derivative
at the tested instant. Initial relative rest is imposed only at that instant. -/
theorem second_derivative_at_rest (x v : ℝ → Vec) (t₀ : ℝ) (a : Vec)
    (hx : ∀ i t, HasDerivAt (fun s => x s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (a i) t₀) (hrest : v t₀ = 0) :
    deriv (deriv (fun t => spatialPairing (x t) (x t))) t₀ = 2*spatialPairing (x t₀) a := by
  have first (t : ℝ) :
      HasDerivAt (fun s => spatialPairing (x s) (x s)) (2*spatialPairing (x t) (v t)) t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hx i t).mul (hx i t))
    have hs : 2*spatialPairing (x t) (v t) = ∑ i, (v t i*x t i + x t i*v t i) := by
      unfold spatialPairing
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    exact hh
  have hfirst := funext (fun t => (first t).deriv)
  rw [hfirst]
  have hs := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hx i t₀).mul (hv i))).const_mul 2
  simpa [spatialPairing, hrest] using hs.deriv

theorem inward_at_rest_iff (x v : ℝ → Vec) (t₀ : ℝ) (a : Vec)
    (hx : ∀ i t, HasDerivAt (fun s => x s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (a i) t₀) (hrest : v t₀ = 0) :
    deriv (deriv (fun t => spatialPairing (x t) (x t))) t₀ < 0 ↔
      spatialPairing (x t₀) a < 0 := by
  rw [second_derivative_at_rest x v t₀ a hx hv hrest]
  constructor <;> intro h <;> linarith

theorem finite_approach_iff (r a : Vec) :
    spatialPairing (r+a) (r+a) < spatialPairing r r ↔
      2*spatialPairing r a + spatialPairing a a < 0 :=
  closer_from_relative_rest_iff r a

theorem finite_approach_is_inward (r a : Vec)
    (h : spatialPairing (r+a) (r+a) < spatialPairing r r) : spatialPairing r a < 0 := by
  have ha : 0 ≤ spatialPairing a a := Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  linarith [(finite_approach_iff r a).mp h]

theorem inward_can_overshoot :
    ∃ r a : Vec, spatialPairing r a < 0 ∧ spatialPairing r r < spatialPairing (r+a) (r+a) := by
  refine ⟨![1,0,0], ![-3,0,0], ?_⟩
  norm_num [spatialPairing, Fin.sum_univ_three, Pi.add_apply]












end
end PartV6DeflectionCheck
