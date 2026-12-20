module
public import Solution.ArrivalLaw
@[expose] public section

namespace PalomarChallenge.Arrival
open Part8Draft Part9Draft Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! S.V.7(ii). For a prefix position x η n in the initial frame,
x η L gives the initial event of the full continuation. The first-visit
projectors refine the event projector on the record. Tensoring each
with the identity leaves the represented occurrence factors intact. -/
open scoped Classical Kronecker
variable {L m : ℕ} (x : Word L → ℕ → EventPoint) (q : EventPoint)

def selects (n : Fin (L+1)) (η : Word L) := x η L = q ∧ firstAt (x η) q n

def mask (n : Fin (L+1)) (η : Word L) : ℂ :=
  if selects x q n η then 1 else 0

def green (m : ℕ) (n : Fin (L+1)) : Density L m :=
  recordLift L m (recordObservable L (mask x q n))

theorem mask_total (η : Word L) :
    ∑ n, mask x q n η = if x η L = q then 1 else 0 := by
  by_cases h : x η L = q
  · obtain ⟨n,hn,hf⟩ := first_by_endpoint h
    let i : Fin (L+1) := ⟨n,Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left h]
    · exact ite_eq_left (show selects x q i η from ⟨h,hf⟩)
    · intro j _ hj
      exact ite_eq_right (show ¬ selects x q j η from fun e =>
        hj (Fin.ext (unique_first e.2 hf)))
  · simp [mask, selects, h]

theorem green_products (n d : Fin (L+1)) :
    green x q m n * green x q m d = if n = d then green x q m n else 0 := by
  simp only [green,recordLift,recordObservable,← Matrix.mul_kronecker_mul,one_mul,
    Matrix.diagonal_mul_diagonal]
  by_cases h : n = d
  · subst d
    rw [ite_eq_left rfl]
    congr 2
    funext η
    simp only [mask]
    split <;> simp
  · rw [ite_eq_right h]
    have hz : (fun η => mask x q n η * mask x q d η) = (0 : Word L → ℂ) := by
      funext η
      by_cases hn : selects x q n η
      · have hd : ¬ selects x q d η := fun hd => h (Fin.ext (unique_first hn.2 hd.2))
        simp [mask,hd]
      · simp [mask,hn]
    rw [hz]
    simp

theorem green_total :
    (∑ n, green x q m n) = recordLift L m (eventProjection L (fun η => x η L) {q}) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  simp only [Matrix.sum_apply, green,recordLift,recordObservable,eventProjection,
    Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Set.mem_singleton_iff]
  by_cases h : η = ξ
  · subst ξ
    simp [← Finset.sum_mul,mask_total]
  · simp [h]

/-- The response is additive in the unnormalized source contribution. -/
theorem green_add (R S : Density L m) (n : Fin (L+1)) :
    ((R + S) * green x q m n).trace =
    (R * green x q m n).trace + (S * green x q m n).trace := by
  rw [add_mul, Matrix.trace_add]

theorem green_response (R : Density L m) (n : Fin (L+1)) :
    (R * green x q m n).trace.re =
      ∑ η, if selects x q n η then mass R η else 0 := by
  have hw := snapshot_reduction L m R (fun η => x η L) (mask x q n) Set.univ
  have eu : eventProjection L (fun η => x η L) Set.univ = 1 := by
    simp [eventProjection]
  simp only [eventNumerator, eu, one_mul,Set.mem_univ, ite_true] at hw
  rw [green, hw,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : selects x q n η <;> simp [h,mask,mass]

/-- The denominator in the first-arrival mean is the initial event weight. -/
theorem green_denominator (R : Density L m) :
    (∑ n, (R * green x q m n).trace) = eventWeight L m R (fun η => x η L) {q} := by
  rw [← Matrix.trace_sum, ← Finset.mul_sum, green_total, eventWeight,
    eventNumerator, recordObservable, Matrix.diagonal_one, mul_one]

#print axioms mask_total
#print axioms green_products
#print axioms green_total
#print axioms green_add
#print axioms green_response
#print axioms green_denominator
end
end PalomarChallenge.Arrival
end
