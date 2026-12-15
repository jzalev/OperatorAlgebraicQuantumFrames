module
public import PartV6ClassicalRetainedData
public import PartVInteractionBalance
@[expose] public section
namespace JointOccurrences
open BoundaryV2 ChallengeIV PartV6ClassicalRetainedData PartVInteractionBalance
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [DecidableEq Ω] (P : ProjectionResolution α ι) (q : α → Ω)

def joint (v : Ω) := ∑ a ∈ Finset.univ.filter (fun a => q a = v), P.proj a

theorem joint_star (v : Ω) : (joint P q v)ᴴ = joint P q v := by
  simp only [joint, Matrix.conjTranspose_sum, P.selfadjoint]

theorem select (v : Ω) (b : α) :
    joint P q v * P.proj b = if q b = v then P.proj b else 0 := by
  simp [joint, Matrix.sum_mul,P.orthogonal]

theorem orthogonal (v w : Ω) :
    joint P q v * joint P q w = if v = w then joint P q v else 0 := by
  unfold joint at *
  rw [Matrix.mul_sum]
  by_cases h : v = w
  · subst w
    rw [ite_eq_left rfl]
    exact Finset.sum_congr rfl (fun a ha =>
      (select P q v a).trans (ite_eq_left (Finset.mem_filter.mp ha).2))
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun a ha =>
    (select P q v a).trans (ite_eq_right (fun he => h (he.symm.trans (Finset.mem_filter.mp ha).2)))

theorem count_on_joint (v : Ω) (n : Ω → ℂ) :
    joint P q v * weighted P (n ∘ q) = n v • joint P q v := by
  rw [weighted, Matrix.mul_sum]
  simp_rw [Matrix.mul_smul,select]
  rw [joint,Finset.smul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : q a = v <;> simp [he]

theorem positive_iff (R : Operator ι) (hR : R.PosSemidef) (v : Ω) :
    0 < (R * joint P q v).trace ↔
      ∃ a, q a = v ∧ 0 < (R * P.proj a).trace := by
  rw [joint, Matrix.mul_sum, Matrix.trace_sum]
  constructor
  · intro h
    obtain ⟨a,ha,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨a,(Finset.mem_filter.mp ha).2,
      lt_of_le_of_ne (record_weight_nonnegative P R hR a) (Ne.symm hne)⟩
  · rintro ⟨a,ha,h⟩
    exact Finset.sum_pos' (fun b _ => record_weight_nonnegative P R hR b)
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,h⟩

end
end JointOccurrences
