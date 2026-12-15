module
public import ParentDerivedThreeConnected
@[expose] public section

/-! For this single actual parent, B is represented by a single
active M₃ of multiplicity four and a fixed scalar summand of rank four.
All other active type counts vanish. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

open ParentDerivedTypeCounts

theorem exact_minimals (P : EndM) :
    IsMinimalCentralSectorProjection B0 P ↔ P = S 0 ∨ P = spatial := by
  constructor
  · intro hp
    by_contra! h
    have hz := distinctMinimalCentralSectors_mul_zero hp zero_minimal h.1
    have hs := distinctMinimalCentralSectors_mul_zero hp spatial_minimal h.2
    rw [spatial,mul_sub,mul_one,hz,sub_zero] at hs
    exact hp.1.nonzero hs
  · rintro (rfl|rfl)
    · exact zero_minimal
    · exact spatial_minimal

theorem mult {P : EndM} (hp : IsMinimalCentralSectorProjection B0 P)
    (i : F) (hi : P * S i = S i) : multiplicity V P = 4 := by
  classical
  obtain ⟨_,s,_,_,hr,_⟩ := represented (V:=V) hp
  have he : (∑ j : s.s, j.val * S i) ≠ 0 := by
    rw [← Finset.sum_mul,s.total,hi]
    exact S_nonzero i
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hn : j.val * (1 : EndM) * S i ≠ 0 := by rw [mul_one]; exact hj
  obtain ⟨U,_,_,_,h₁,h₂⟩ := related_of_corner (s.atom j) (atom i) B0.one_mem hn
  have eq := Matrix.trace_mul_comm U Uᴴ
  rw [h₁,h₂,idempotent_trace_rank (s.atom j).1.idempotent,hr j,S_trace] at eq
  exact_mod_cast eq

theorem zero_type : TypeOf V (S 0) 1 4 :=
  (determined zero_minimal _ _).mpr
    ⟨(inactive_degree silent).symm,(mult zero_minimal 0 (S_idem 0)).symm⟩

theorem spatial_type : TypeOf V spatial 3 4 := by
  have hm := mult spatial_minimal 1 (hit 1 (by decide))
  have hr := ((determined spatial_minimal _ _).mpr ⟨rfl,rfl⟩).2.2.1
  rw [rank,hm] at hr
  exact (determined spatial_minimal _ _).mpr ⟨by omega,hm.symm⟩

theorem is_active : Active V spatial := by
  refine ⟨spatial_minimal,?_⟩
  by_contra! h
  have he := ((determined spatial_minimal _ _).mp spatial_type).1
  have hd := inactive_degree (V:=V) (P:=spatial) ⟨spatial_minimal,h⟩
  omega

theorem exact_active (P : EndM) : Active V P ↔ P = spatial := by
  constructor
  · intro hp
    rcases (exact_minimals P).mp hp.1 with h|h
    · obtain ⟨p,hp⟩ := hp.2
      exact False.elim (hp (h.symm ▸ silent.2 p))
    · exact h
  · rintro rfl
    exact is_active

theorem full_hull : hull V = ⊤ := by
  have hn : hull V ≠ ⊥ := by
    intro h
    obtain ⟨p,hp⟩ := is_active.2
    obtain ⟨z,hz,he⟩ := (zero_bimodule_iff_scalar_faces V).mp h p
    exact hp (by rw [faceD,defect,he,phases_disappear z hz,barredUnitary_one,sub_self,mul_zero])
  by_contra h
  rcases proper_dichotomy V hn h with ⟨_,P,hP,he⟩ | ⟨_,P,Q,hP,hQ,_,_,he⟩
  · have hi := (he spatial).mp is_active
    rw [← hi,rank] at hP
    contradiction
  · rcases (he spatial).mp is_active with he|he
    · rw [← he,rank] at hP
      contradiction
    · rw [← he,rank] at hQ
      contradiction

theorem exact_table (d m : ℕ) :
    activeCount V d m = if d = 3 ∧ m = 4 then 1 else 0 := by
  rw [← ParentDerivedTypeCounts.active_exact]
  have hh : TypeOf V spatial d m ↔ d=3 ∧ m=4 := by
    obtain ⟨hd,hm⟩ := (determined spatial_minimal _ _).mp spatial_type
    rw [determined spatial_minimal,← hd,← hm]
  by_cases h : d = 3 ∧ m = 4
  · have he : {P | Active V P ∧ TypeOf V P d m} = {spatial} := by
      apply Set.ext
      intro P
      exact ⟨fun hp => (exact_active P).mp hp.1,fun hp => by
        obtain rfl : P = spatial := hp
        exact ⟨is_active,hh.mpr h⟩⟩
    rw [he,Set.ncard_singleton,ite_eq_left h]
  · have he : {P | Active V P ∧ TypeOf V P d m} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro P ⟨hp,ht⟩
      rw [(exact_active P).mp hp] at ht
      exact h (hh.mp ht)
    rw [he,Set.ncard_empty,ite_eq_right h]








end
end ParentDerivedThree

