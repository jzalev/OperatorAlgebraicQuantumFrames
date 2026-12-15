module
public import ParentDerivedProductSlots
@[expose] public section
/-! Any central character of rank at least eight includes two distinct
Pauli slots. Their positions follow from covariance at the same parent. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open ParentDerivedThree
open ParentDerivedCovariance (move move_apply rank_preserved)
variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)

theorem large_fixed {P : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P)
    (hr : 8 ≤ P.rank) (a : F) : move a P = P := by
  by_contra hn
  have hQ := ParentDerivedCovariance.minimal _ a P hp
  have he := distinctMinimalCentralSectors_mul_zero hQ hp hn
  have he' := distinctMinimalCentralSectors_mul_zero hp hQ (Ne.symm hn)
  have hs : move a (S 0) = S 0 := by
    change ParentDerivedCycle.T a * S 0 * (ParentDerivedCycle.T a)ᴴ = S 0
    rw [T_star,TS,smul_mul_assoc,ParentDerivedCycle.ST]
    simp [χ]
  by_cases ht : P = ParentDerivedScalar.T (direction hu hv)
  · have h0 : P * S 0 = S 0 := by rw [ht,zero_slot]
    have h1 := congrArg (move a) h0
    rw [map_mul,hs] at h1
    have h2 := congrArg (fun X => X * S 0) he
    simp only [mul_assoc,h0,h1,zero_mul] at h2
    exact S_nonzero 0 h2
  · have h0 : P * S 0 = 0 := by
      have h := distinctMinimalCentralSectors_mul_zero hp (minimal hu hv) ht
      rw [← zero_slot hu hv,← mul_assoc,h,zero_mul]
    have h1 := congrArg (move a) h0
    rw [map_mul,hs,map_zero] at h1
    have hi : (P + move a P) * (P + move a P) = P + move a P := by
      rw [add_mul,mul_add,mul_add,hp.1.idempotent,hQ.1.idempotent,he,he',zero_add,add_zero]
    have h2 : (P + move a P) * spatial = P + move a P := by
      rw [spatial,mul_sub,mul_one,add_mul,h0,h1,zero_add,sub_zero]
    have h3 := Matrix.rank_mul_le_right (P + move a P) spatial
    rw [h2,ParentDerivedThree.rank] at h3
    have h4 := idempotent_trace_rank hi
    rw [Matrix.trace_add,idempotent_trace_rank hp.1.idempotent,
      idempotent_trace_rank hQ.1.idempotent,rank_preserved] at h4
    have hh : P.rank + P.rank = (P + move a P).rank := by exact_mod_cast h4
    omega

theorem receiver_slots {P : EndM} (h : ∀ a : F, move a P = P) (i : F) :
    P * S i = S i * P := by
  have hc (a : F) : P * ParentDerivedCycle.T a = ParentDerivedCycle.T a * P := by
    have hm := h a
    change ParentDerivedCycle.T a * P * (ParentDerivedCycle.T a)ᴴ = P at hm
    have he := congrArg (fun X => X * ParentDerivedCycle.T a) hm
    simp only [T_star,mul_assoc,T_mul,receiving_label_self,T_zero,mul_one] at he
    exact he.symm
  simp only [S,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hc]

theorem two_slots {P : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P)
    (hr : 8 ≤ P.rank) : ∃ i j : F, i ≠ j ∧ P * S i = S i ∧ P * S j = S j := by
  have hs (i : F) := scalar_slot hu hv hp.1.mem i (receiver_slots (large_fixed hu hv hp hr) i)
    hp.1.idempotent
  have he : ∑ i : F, P * S i = P := by rw [← Finset.mul_sum,S_complete,mul_one]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.1.nonzero)
  have hi' := (hs i).resolve_left hi
  by_contra! h
  have hj (j : F) (_ : j ∈ Finset.univ) (hne : j ≠ i) : P * S j = 0 :=
    (hs j).resolve_right (h i j (Ne.symm hne) hi')
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) hj,hi'] at he
  rw [← he,S_rank] at hr
  omega




end
end ParentDerivedProduct

