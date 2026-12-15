module
public import ParentDerivedOppositeParent
@[expose] public section
/-! All six Gram operators are scalar. The six adjoint actions
nevertheless detect both signs of the second factor. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

local notation "R" => ParentDerivedCycle.T

theorem phase_cases (p : Face) : ∃ (a : F) (z : ℂ), a ≠ 0 ∧ star z*z=1 ∧
    (W V p = z • K a ∨ W V p = z • (Z * K a)) := by
  obtain ⟨⟨i,j⟩,hij⟩ := p
  change i < j at hij
  by_cases h : i = 0
  · subst i
    exact ⟨rotateIndex j,Complex.I,by fin_cases j <;> first | contradiction | decide,
      by simp,Or.inr (primary j (ne_of_gt hij))⟩
  have hcases : (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨2,-Complex.I,by decide,by simp,Or.inl edge₁₂⟩
  · exact ⟨1,Complex.I,by decide,by simp,Or.inl edge₁₃⟩
  · exact ⟨3,-Complex.I,by decide,by simp,Or.inl edge₂₃⟩

theorem Ktrace (a : F) (h : a ≠ 0) : (K a).trace=0 := by
  rw [K,blocks_trace]
  fin_cases a <;> first | contradiction | norm_num [rotateIndex,pauli,Matrix.trace,Fin.sum_univ_two]

theorem Ztrace (a : F) : (Z*K a).trace=0 := by
  rw [K,Z,blocks_mul,blocks_trace,one_mul,neg_one_mul,Matrix.trace_neg]
  fin_cases a <;> norm_num [rotateIndex,pauli,Matrix.trace,Fin.sum_univ_two]

theorem trace_zero (p : Face) : (W V p).trace = 0 := by
  obtain ⟨a,z,ha,_,h|h⟩ := phase_cases p
  · rw [h,Matrix.trace_smul,Ktrace a ha,smul_zero]
  · rw [h,Matrix.trace_smul,Ztrace,smul_zero]

theorem scalar_gram (p : Face) : faceLeftGram V p = (8:ℂ) • (1:M) := by
  have h := trace_zero p
  unfold W at h
  rw [actual_face_leftGram,gram_formula,Matrix.trace_conjTranspose,h,star_zero,
    zero_smul,zero_smul,sub_zero,sub_zero]

theorem acts (p : Face) : ∃ a : F,
    barredUnitary (W V p) = move (R a) ∨ barredUnitary (W V p) = H * move (R a) := by
  obtain ⟨a,z,_,hz,h|h⟩ := phase_cases p
  · exact ⟨a,Or.inl (by rw [h,phases_disappear _ hz,Tcoord])⟩
  · exact ⟨a,Or.inr (by rw [h,phases_disappear _ hz,H,Tcoord,barredUnitary_mul])⟩

theorem axis_mem (a : F) : move (R a) ∈ A := by
  have h12 := ParentDerivedCovariance.face_mem V 1 2
  have h13 := ParentDerivedCovariance.face_mem V 1 3
  have h23 := ParentDerivedCovariance.face_mem V 2 3
  rw [edge₁₂,phases_disappear _ (by simp),← Tcoord] at h12
  rw [edge₁₃,phases_disappear _ (by simp),← Tcoord] at h13
  rw [edge₂₃,phases_disappear _ (by simp),← Tcoord] at h23
  fin_cases a
  · rw [show (⟨0,by decide⟩:F) = 0 by rfl,T_zero,map_one]
    exact A.one_mem
  · exact h13
  · exact h12
  · exact h23

theorem H_mem : H ∈ A := by
  have hm := ParentDerivedCovariance.face_mem V 0 1
  rw [primary 1 (by decide),phases_disappear _ (by simp),← barredUnitary_mul,← Tcoord] at hm
  have he := A.mul_mem hm (axis_mem (rotateIndex 1))
  rw [mul_assoc,← map_mul,T_mul,receiving_label_self,T_zero,map_one,mul_one] at he
  exact he

theorem HS (a : F) : H * move (S a) = move (S a) * H := by
  simp only [S,map_smul,map_add,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,HT]

theorem axis_proj (a : F) : move (S a) ∈ A := by
  simp only [S,map_smul,map_add]
  exact A.smul_mem (A.add_mem (A.add_mem (A.add_mem (axis_mem 0)
    (A.smul_mem (axis_mem 1) _)) (A.smul_mem (axis_mem 2) _)) (A.smul_mem (axis_mem 3) _)) _





end
end ParentDerivedOpposite

