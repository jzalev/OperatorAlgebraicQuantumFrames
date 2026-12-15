module
public import PartIIIMetricFromHistoryV2
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
@[expose] public section

/-! V.6(iii)(e): exact positive null coefficient and its finite comparison.
The temporal and spatial sign conditions are those stated in the solution.
No force law, source tensor, or prescribed sign of metric change is input. -/
namespace PartV6MetricSlowness
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def positiveTemporal (a b c : ℝ) : ℝ :=
  (-b + Real.sqrt (b^2-a*c))/a

private theorem sqrt_gap {a b c : ℝ} (ha : 0<a) (hc : c<0) :
    |b| < Real.sqrt (b^2-a*c) := by
  have hac : a*c<0 := mul_neg_of_pos_of_neg ha hc
  have h := Real.sqrt_lt_sqrt (sq_nonneg b) (show b^2<b^2-a*c by linarith)
  simpa only [Real.sqrt_sq_eq_abs] using h

theorem positiveTemporal_pos {a b c : ℝ} (ha : 0<a) (hc : c<0) :
    0<positiveTemporal a b c := by
  have hb : b<Real.sqrt (b^2-a*c) := lt_of_le_of_lt (le_abs_self b) (sqrt_gap ha hc)
  exact div_pos (by linarith) ha

theorem positiveTemporal_null {a b c : ℝ} (ha : 0<a) (hc : c<0) :
    a*(positiveTemporal a b c)^2+2*b*positiveTemporal a b c+c=0 := by
  have hac : a*c<0 := mul_neg_of_pos_of_neg ha hc
  have hs := Real.sq_sqrt (show 0 ≤ b^2-a*c by nlinarith [sq_nonneg b])
  unfold positiveTemporal
  field_simp
  nlinarith [sq_nonneg b]

theorem comparison_coefficient_pos {a b c s : ℝ}
    (ha : 0<a) (hc : c<0) (hs : 0<s) :
    0<a*(positiveTemporal a b c+s)+2*b := by
  have hroot : a*positiveTemporal a b c=-b+Real.sqrt (b^2-a*c) := by
    unfold positiveTemporal
    field_simp
  have hb : -b<Real.sqrt (b^2-a*c) := lt_of_le_of_lt (neg_le_abs b) (sqrt_gap ha hc)
  nlinarith [mul_pos ha hs]

theorem positiveTemporal_unique {a b c s : ℝ}
    (ha : 0<a) (hc : c<0) (hs : 0<s)
    (hnull : a*s^2+2*b*s+c=0) : s=positiveTemporal a b c := by
  have hr := positiveTemporal_null (b:=b) ha hc
  have hf : (s-positiveTemporal a b c)*(a*(s+positiveTemporal a b c)+2*b)=0 := by
    nlinarith only [hnull,hr]
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  · have hp := comparison_coefficient_pos (b:=b) ha hc hs
    rw [add_comm (positiveTemporal a b c) s] at hp
    exact False.elim (hp.ne' h)

theorem finite_null_difference (am bm cm ap bp cp sm sp : ℝ)
    (hm : am*sm^2+2*bm*sm+cm=0)
    (hp : ap*sp^2+2*bp*sp+cp=0) :
    (ap*(sp+sm)+2*bp)*(sp-sm)=
      -((ap-am)*sm^2+2*(bp-bm)*sm+(cp-cm)) := by
  nlinarith only [hm,hp]

theorem slowness_increases_iff {am bm cm ap bp cp : ℝ}
    (ham : 0<am) (hcm : cm<0) (hap : 0<ap) (hcp : cp<0) :
    positiveTemporal am bm cm ≤ positiveTemporal ap bp cp ↔
      (ap-am)*(positiveTemporal am bm cm)^2+
        2*(bp-bm)*positiveTemporal am bm cm+(cp-cm) ≤ 0 := by
  have h := finite_null_difference am bm cm ap bp cp
    (positiveTemporal am bm cm) (positiveTemporal ap bp cp)
    (positiveTemporal_null ham hcm) (positiveTemporal_null hap hcp)
  have hcoef := comparison_coefficient_pos (b:=bp) hap hcp (positiveTemporal_pos (b:=bm) ham hcm)
  constructor
  · intro hs
    have hz := mul_nonneg (le_of_lt hcoef) (sub_nonneg.mpr hs)
    linarith
  · intro hd
    by_contra hn
    have hn' : positiveTemporal ap bp cp-positiveTemporal am bm cm<0 := by linarith
    have hz := mul_neg_of_pos_of_neg hcoef hn'
    linarith

/-- Expand the actual event-metric pairing on a temporal-plus-spatial
displacement, rather than introducing an unrelated scalar quadratic. -/
theorem metric_null_expansion (g : BoundaryV2.MetricFromHistory.EventMatrix)
    (hg : gᵀ=g) (e v : BoundaryV2.EventPoint) (s : ℝ) :
    g.toBilin' (s • e+v) (s • e+v)=
      g.toBilin' e e*s^2+2*g.toBilin' e v*s+g.toBilin' v v := by
  have hsym : g.toBilin' v e=g.toBilin' e v := by
    simp only [Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hentry : g b a=g a b := congrFun (congrFun hg a) b
    rw [hentry]
    ring
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,hsym]
  ring

theorem metric_positive_null (g : BoundaryV2.MetricFromHistory.EventMatrix)
    (hg : gᵀ=g) (e v : BoundaryV2.EventPoint)
    (ha : 0<g.toBilin' e e) (hc : g.toBilin' v v<0) :
    let s := positiveTemporal (g.toBilin' e e) (g.toBilin' e v) (g.toBilin' v v)
    0<s ∧ g.toBilin' (s • e+v) (s • e+v)=0 ∧
      ∀ t : ℝ,0<t → g.toBilin' (t • e+v) (t • e+v)=0 → t=s := by
  dsimp only
  refine ⟨positiveTemporal_pos ha hc,?_,?_⟩
  · rw [metric_null_expansion g hg]
    exact positiveTemporal_null ha hc
  · intro t ht hnull
    rw [metric_null_expansion g hg] at hnull
    exact positiveTemporal_unique ha hc ht hnull

/-- Apply the null-root result to the existing path metric. The rooted
basis is the explicit upstream input of III.3(vi), not silently derived here. -/
theorem pathMetric_positive_null (basis : BoundaryV2.MetricFromHistory.RootedBasisFamily)
    (k depth : ℕ) (j : BoundaryV2.Word k) (eta : BoundaryV2.Word depth)
    (e v : BoundaryV2.EventPoint)
    (ha : 0<(BoundaryV2.MetricFromHistory.pathMetric basis k depth j eta).toBilin' e e)
    (hc : (BoundaryV2.MetricFromHistory.pathMetric basis k depth j eta).toBilin' v v<0) :
    let g := BoundaryV2.MetricFromHistory.pathMetric basis k depth j eta
    let s := positiveTemporal (g.toBilin' e e) (g.toBilin' e v) (g.toBilin' v v)
    0<s ∧ g.toBilin' (s • e+v) (s • e+v)=0 ∧
      ∀ t : ℝ,0<t → g.toBilin' (t • e+v) (t • e+v)=0 → t=s :=
  metric_positive_null _ (BoundaryV2.MetricFromHistory.metricFromBasis_symmetric _) _ _ ha hc

end
end PartV6MetricSlowness
