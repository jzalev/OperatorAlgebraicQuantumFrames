module
public import CarrierTypesCommon
@[expose] public section

/-! The minimal central ranks of the actual parent carrier. In the two-sector
case the normalizers either interchange the halves or force both scalar. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

theorem two_only {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (carrier V) P)
    (hr : P.rank = 2) (Q : M) (hq : IsMinimalCentralSectorProjection (carrier V) Q) :
    Q = P ∨ Q = 1-P := by
  by_cases he : Q = P
  · exact Or.inl he
  right
  by_contra hn
  have h := distinctMinimalCentralSectors_mul_zero hq (partner_two hp hr).1 hn
  rw [Matrix.mul_sub,mul_one,distinctMinimalCentralSectors_mul_zero hq hp he,sub_zero] at h
  exact hq.1.nonzero h

def ScalarPart (V : U4) (P : M) : Prop :=
  ∀ X ∈ carrier V, ∃ z : ℂ, P*X=z • P

theorem scalar_image {V : U4} {f : Aut} (hf : Preserves V f) {P : M}
    (h : ScalarPart V P) : ScalarPart V (f P) := by
  intro X hx
  obtain ⟨z,hz⟩ := h (f.symm X) ((inverse_preserves hf X).mpr hx)
  exact ⟨z,by simpa only [map_mul,map_smul,f.apply_symm_apply] using congrArg f hz⟩

theorem two_alternative {V : U4} {P : M}
    (hp : IsMinimalCentralSectorProjection (carrier V) P) (hr : P.rank = 2) :
    (∃ f : Aut, Preserves V f ∧ f P = 1-P ∧ f (1-P) = P) ∨
    (ScalarPart V P ∧ ScalarPart V (1-P)) := by
  by_cases hn : ∃ f : Aut, Preserves V f ∧ f P ≠ P
  · obtain ⟨f,hf,hne⟩ := hn
    have h := (two_only hp hr _ (minimal hf hp)).resolve_left hne
    exact Or.inl ⟨f,hf,h,by rw [map_sub,map_one,h,sub_sub_cancel]⟩
  right
  have h1 (a : Fin 4) : receive a P = P := by
    by_contra hh
    exact hn ⟨_,branch_preserves V a,hh⟩
  have h2 (p : Face) : face V p P = P := by
    by_contra hh
    exact hn ⟨_,face_preserves V p,hh⟩
  have hq := partner_two hp hr
  constructor
  · intro X hX
    obtain ⟨z,hz,_⟩ := common_action V hp.1.selfadjoint hp.1.idempotent hr h1 h2 X hX
    exact ⟨z,hz⟩
  · intro X hX
    obtain ⟨z,hz,_⟩ := common_action V hq.1.1.selfadjoint hq.1.1.idempotent hq.2
      (by intro a;rw [map_sub,map_one,h1]) (by intro p;rw [map_sub,map_one,h2]) X hX
    exact ⟨z,hz⟩

theorem same_type {V : U4} {P : M}
    (hp : IsMinimalCentralSectorProjection (carrier V) P) (hr : P.rank = 2) :
    ScalarPart V P ↔ ScalarPart V (1-P) := by
  rcases two_alternative hp hr with ⟨f,hf,h1,h2⟩ | ⟨h1,h2⟩
  · constructor
    · intro hh
      have h := scalar_image hf hh
      rwa [h1] at h
    · intro hh
      have h := scalar_image hf hh
      rwa [h2] at h
  · exact iff_of_true h1 h2

theorem central_ranks (V : U4) :
    ∃ s : Finset M, (∀ P, P ∈ s ↔ IsMinimalCentralSectorProjection (carrier V) P) ∧
      (∑ P ∈ s, P = 1) ∧ (∑ P ∈ s, P.rank = 4) ∧
      ((s.card = 1 ∧ ∀ P ∈ s, P.rank = 4) ∨
       (s.card = 2 ∧ ∀ P ∈ s, P.rank = 2 ∧ (ScalarPart V P ↔ ScalarPart V (1-P))) ∨
       (s.card = 4 ∧ ∀ P ∈ s, P.rank = 1)) := by
  classical
  obtain ⟨s,hs,h1,ho⟩ := centralSectorResolution (carrier V)
  have hsum : (∑ P ∈ s, P.rank) = 4 := by
    have hh := congrArg Matrix.trace h1
    rw [Matrix.trace_sum,Matrix.trace_one] at hh
    have ht : (∑ P ∈ s, P.trace) = ∑ P ∈ s, (P.rank : ℂ) :=
      Finset.sum_congr rfl (fun P hP => idempotent_trace_rank ((hs P).mp hP).1.idempotent)
    rw [ht] at hh
    norm_num [Index,WindowIndex] at hh
    exact_mod_cast hh
  refine ⟨s,hs,h1,hsum,?_⟩
  by_cases h4 : ∃ P ∈ s, P.rank = 4
  · obtain ⟨P,hp,hr⟩ := h4
    have hi := ((hs P).mp hp).1.idempotent
    have hi' : (1-P)*(1-P)=1-P := by
      rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hi,sub_self,sub_zero]
    have h := (idempotent_trace_rank hi').symm
    rw [Matrix.trace_sub,Matrix.trace_one,idempotent_trace_rank hi,hr] at h
    norm_num [Index,WindowIndex] at h
    have he := (sub_eq_zero.mp (matrix_zero h)).symm
    have hh : s = {P} := by
      ext Q
      rw [Finset.mem_singleton]
      constructor
      · intro hq
        by_contra hne
        have hz := ho Q hq P hp hne
        rw [he,mul_one] at hz
        exact ((hs Q).mp hq).1.nonzero hz
      · rintro rfl
        exact hp
    left
    simp [hh,hr]
  right
  by_cases h2 : ∃ P ∈ s, P.rank = 2
  · obtain ⟨P,hp,hr⟩ := h2
    have hp' := (hs P).mp hp
    have hall : ∀ Q ∈ s, Q.rank = 2 := by
      intro Q hq
      rcases two_only hp' hr Q ((hs Q).mp hq) with h | h
      · exact h.symm ▸ hr
      · exact h.symm ▸ (partner_two hp' hr).2
    have he := Finset.sum_congr (s₁:=s) rfl hall
    rw [Finset.sum_const,smul_eq_mul,hsum] at he
    exact Or.inl ⟨by omega,fun Q hq => ⟨hall Q hq,same_type ((hs Q).mp hq) (hall Q hq)⟩⟩
  have hall : ∀ Q ∈ s, Q.rank = 1 := by
    intro Q hq
    have hh := (hs Q).mp hq
    have hn : Q.rank ≠ 0 := fun h => hh.1.nonzero (matrix_zero h)
    have hu := Matrix.rank_le_card_width Q
    norm_num [Index,WindowIndex] at hu
    have hne4 : Q.rank ≠ 4 := fun h => h4 ⟨Q,hq,h⟩
    have hne2 : Q.rank ≠ 2 := fun h => h2 ⟨Q,hq,h⟩
    have hne3 := no_three hh
    omega
  have he := Finset.sum_congr (s₁:=s) rfl hall
  rw [Finset.sum_const,smul_eq_mul,hsum] at he
  exact Or.inr ⟨by omega,hall⟩




end
end CarrierTypes
