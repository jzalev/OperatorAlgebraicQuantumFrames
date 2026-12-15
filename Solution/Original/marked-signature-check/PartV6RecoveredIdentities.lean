module
public import PartV6Verification
@[expose] public section

/-! Identities for the momentum calculation in S.V.6.
These are the algebraic statements at their original conditional scope. -/
namespace PartV6RecoveredIdentities
open BoundaryV2
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem timing_offset_cancellation {A B : Type*} (T : A → B → ℝ)
    (f : A → ℝ) (g : B → ℝ) (a a' : A) (b b' : B) :
    ((T a' b + f a' + g b) - (T a b + f a + g b)) -
      ((T a' b' + f a' + g b') - (T a b' + f a + g b')) =
        (T a' b - T a b) - (T a' b' - T a b') := by ring

theorem transverse_radius_gap (r h : ℝ) :
    (Real.sqrt (r^2+h^2)-r)*(Real.sqrt (r^2+h^2)+r) = h^2 := by
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r^2+h^2)]

private theorem transverse_radius_pos {r h : ℝ} (hr : 0 ≤ r) (hh : h ≠ 0) :
    r < Real.sqrt (r^2+h^2) := by
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r^2+h^2),
    Real.sqrt_nonneg (r^2+h^2), sq_pos_of_ne_zero hh]

theorem transverse_timing_entry (t : ℝ → ℝ) {r h : ℝ} (hr : 0 ≤ r) (hh : h ≠ 0) :
    let R := Real.sqrt (r^2+h^2)
    2*(t R-t r)/h^2 = 2*((t R-t r)/(R-r))/(R+r) := by
  dsimp only
  have hg := transverse_radius_gap r h
  have hd := transverse_radius_pos hr hh
  have hp : 0 < Real.sqrt (r^2+h^2)+r := by linarith
  field_simp [hh, (sub_pos.mpr hd).ne', hp.ne']
  nlinarith only [congrArg (fun z : ℝ => (t (Real.sqrt (r^2+h^2))-t r)*z) hg]

theorem transverse_area_ratio (r h s : ℝ) (hs : s ≠ 0) :
    (Matrix.det ((2*s/(Real.sqrt (r^2+h^2)+r)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) / s^2 =
      4/(Real.sqrt (r^2+h^2)+r)^2 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  simp only [mul_one]
  by_cases hz : Real.sqrt (r^2+h^2)+r=0
  · simp [hz]
  · field_simp
    ring

theorem transverse_area_remainder {r h : ℝ} (hr : 0 < r) :
    1 - 4*r^2/(Real.sqrt (r^2+h^2)+r)^2 =
      h^2*(Real.sqrt (r^2+h^2)+3*r)/(Real.sqrt (r^2+h^2)+r)^3 := by
  have hp : 0 < Real.sqrt (r^2+h^2)+r := by positivity
  have hg := transverse_radius_gap r h
  field_simp [hp.ne']
  nlinarith

def voronoiScore (x a b : Fin 3 → ℝ) (wA wB : ℝ) : ℝ :=
  (∑ i, (x i-a i)^2) - wA - ((∑ i, (x i-b i)^2) - wB)

theorem voronoi_separation (x a b : Fin 3 → ℝ) (wA wB : ℝ) (d : Fin 3) :
    (voronoiScore (x+Pi.single d 1) a b wA wB - voronoiScore x a b wA wB)/2 = b d-a d := by
  fin_cases d <;> simp [voronoiScore, Fin.sum_univ_succ, Pi.add_apply, Pi.single_apply] <;> ring

theorem voronoi_squared_separation (x a b : Fin 3 → ℝ) (wA wB : ℝ) :
    (1/4 : ℝ) * ∑ d, (voronoiScore (x+Pi.single d 1) a b wA wB -
      voronoiScore x a b wA wB)^2 = ∑ d, (b d-a d)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have h := voronoi_separation x a b wA wB d
  have he := (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp h
  rw [he]
  ring

theorem temporal_spatial_loop (Sminus Splus TA TB : EventPoint ≃ₗ[ℝ] EventPoint)
    (u : EventPoint) :
    Splus.symm (TB (Sminus u)) - TA u =
      Splus.symm (TB (Sminus (TA.symm (TA u)))) - TA u := by simp

theorem reduced_snapshot_difference {ι : Type*} [Fintype ι]
    (w Iminus Iplus Ominus Oplus : ι → ℂ)
    (hm : (∑ i, w i * Iminus i) ≠ 0) (hp : (∑ i, w i * Iplus i) ≠ 0) :
    let Oold := (∑ i, w i * Iminus i * Ominus i)/(∑ i, w i * Iminus i)
    let Onew := (∑ i, w i * Iplus i * Oplus i)/(∑ i, w i * Iplus i)
    (∑ i, w i * Iplus i) * (Onew-Oold) =
      (∑ i, w i * Iplus i * (Oplus i-Ominus i)) +
      ∑ i, w i * (Iplus i-Iminus i) * (Ominus i-Oold) := by
  dsimp only
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring










end
end PartV6RecoveredIdentities
