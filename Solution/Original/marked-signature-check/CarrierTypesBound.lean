module
public import CarrierTypesComplete
public import ParentDerivedRepresentationGeneric
@[expose] public section

/-! A bound derived from the actual parent. The candidate list does not
assert that a given candidate occurs. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

def size (V : U4) (P : M) : ℕ :=
  Module.finrank ℂ ((carrier V).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ P))

def Shape (V : U4) (n d m : ℕ) : Prop :=
  ∃ s : Finset M, (∀ P, P ∈ s ↔ IsMinimalCentralSectorProjection (carrier V) P) ∧
    (∑ P ∈ s, P = 1) ∧ s.card = n ∧ ∀ P ∈ s, P.rank = d*m ∧ size V P = d^2

theorem rank_types {V : U4} {P : M}
    (hp : IsMinimalCentralSectorProjection (carrier V) P) :
    (P.rank = 1 → size V P = 1) ∧
    (P.rank = 2 → size V P = 1 ∨ size V P = 4) ∧
    (P.rank = 4 → size V P = 1 ∨ size V P = 4 ∨ size V P = 16) := by
  obtain ⟨d,m,hd,hm,hr,hsize⟩ := ParentDerivedRepresentationGeneric.representation hp
  have hu := Matrix.rank_le_card_width P
  norm_num [Index,WindowIndex] at hu
  have hd' : d ≤ 4 := by nlinarith
  have hm' : m ≤ 4 := by nlinarith
  have hh : size V P = d^2 := hsize
  rw [hr,hh]
  interval_cases d <;> interval_cases m <;> norm_num

theorem six_candidates (V : U4) :
    Shape V 1 1 4 ∨ Shape V 1 2 2 ∨ Shape V 1 4 1 ∨
    Shape V 2 1 2 ∨ Shape V 2 2 1 ∨ Shape V 4 1 1 := by
  classical
  obtain ⟨s,hs,h1,_,h⟩ := central_ranks V
  have hm {P : M} (hp : P ∈ s) := (hs P).mp hp
  rcases h with ⟨hn,hr⟩ | ⟨hn,hr⟩ | ⟨hn,hr⟩
  · obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hn
    have hp : P ∈ s := by simp [hP]
    have eq (Q : M) (hq : Q ∈ s) : Q = P := by simpa [hP] using hq
    rcases (rank_types (hm hp)).2.2 (hr P hp) with h | h | h
    · exact Or.inl ⟨s,hs,h1,hn,fun Q hq => ⟨hr Q hq,by rw [eq Q hq];exact h⟩⟩
    · exact Or.inr (Or.inl ⟨s,hs,h1,hn,fun Q hq => ⟨hr Q hq,by rw [eq Q hq];exact h⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s,hs,h1,hn,fun Q hq => ⟨hr Q hq,by rw [eq Q hq];exact h⟩⟩))
  · right;right;right
    by_cases h : ∃ P ∈ s, size V P = 1
    · obtain ⟨P,hp,hp1⟩ := h
      left
      refine ⟨s,hs,h1,hn,?_⟩
      intro Q hq
      refine ⟨(hr Q hq).1,?_⟩
      rcases two_only (hm hp) (hr P hp).1 Q (hm hq) with he | he
      · rw [he]; exact hp1
      · have heq : size V Q = 1 := by
          apply (ParentDerivedRepresentationGeneric.scalar_iff (hm hq)).mpr
          rw [he]
          exact (hr P hp).2.mp ((ParentDerivedRepresentationGeneric.scalar_iff (hm hp)).mp hp1)
        exact heq
    · right;left
      exact ⟨s,hs,h1,hn,fun Q hq => ⟨(hr Q hq).1,
        ((rank_types (hm hq)).2.1 (hr Q hq).1).resolve_left (fun hh => h ⟨Q,hq,hh⟩)⟩⟩
  · right;right;right;right;right
    exact ⟨s,hs,h1,hn,fun Q hq => ⟨hr Q hq,(rank_types (hm hq)).1 (hr Q hq)⟩⟩


end
end CarrierTypes
