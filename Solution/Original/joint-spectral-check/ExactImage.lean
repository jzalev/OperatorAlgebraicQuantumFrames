module
public import MaskWitnesses
public import RotateFaces
public import ProperWitness
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

/-- If one nonempty subset of the three opposite pairs occurs, the cyclic
permutations also occur. Each witness is still one single parent. -/
theorem attainable_rotations (V : U4) (a b c : Bool)
    (hv : bits V = (a,b,c)) (hne : (a,b,c) ≠ unsplit) :
    (16,a,b,c) ∈ Set.range profile ∧ (16,b,c,a) ∈ Set.range profile ∧
    (16,c,a,b) ∈ Set.range profile := by
  have h1 : bits (rotate V) = (b,c,a) := by rw [rotate_bits,hv]
  have h2 : bits (rotate (rotate V)) = (c,a,b) := by rw [rotate_bits,h1]
  have hn1 : (b,c,a) ≠ unsplit := by
    simp only [unsplit,ne_eq,Prod.mk.injEq] at hne ⊢
    tauto
  have hn2 : (c,a,b) ≠ unsplit := by
    simp only [unsplit,ne_eq,Prod.mk.injEq] at hne ⊢
    tauto
  refine ⟨⟨V,?_⟩,⟨rotate V,?_⟩,⟨rotate (rotate V),?_⟩⟩
  · rw [full_profile V (split_only_full V (by rw [hv]; exact hne)),hv]
  · rw [full_profile _ (split_only_full _ (by rw [h1]; exact hn1)),h1]
  · rw [full_profile _ (split_only_full _ (by rw [h2]; exact hn2)),h2]

theorem every_full_mask (m : Mask) : (16,m) ∈ Set.range profile := by
  obtain ⟨a,b,c⟩ := m
  obtain ⟨h001,h010,h100⟩ := attainable_rotations _ _ _ _ bits_one (by decide)
  obtain ⟨h110,h101,h011⟩ := attainable_rotations _ _ _ _ bits_two (by decide)
  have h111 := (attainable_rotations _ _ _ _ bits_three (by decide)).1
  have h000 : (16,false,false,false) ∈ Set.range profile :=
    ⟨_,(full_profile _ cycle_full).trans (congrArg (fun m : Mask => (16,m)) bits_full_same)⟩
  cases a <;> cases b <;> cases c <;> assumption

/-- Exhaustion and realization over *all* unitary parents. -/
theorem exact_image : Set.range profile = (profiles : Set Data) := by
  ext x
  constructor
  · rintro ⟨V,rfl⟩
    exact upper_bound V
  · intro h
    change x ∈ profiles at h
    simp only [profiles,Finset.mem_insert,Finset.mem_image] at h
    rcases h with rfl | rfl | ⟨m,_,rfl⟩
    · exact ⟨_,vacuum_profile⟩
    · exact ⟨_,proper_profile⟩
    · exact every_full_mask m

def spatialClass (p : Data) : ℕ × ℕ :=
  (p.1,p.2.1.toNat + p.2.2.1.toNat + p.2.2.2.toNat)

def spatialPermutations (m : Mask) : Finset Mask :=
  let (a,b,c) := m
  {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

theorem spatial_iff (p q : Data) :
    spatialClass p = spatialClass q ↔ p.1=q.1 ∧ q.2 ∈ spatialPermutations p.2 := by
  have hm : ∀ a b : Mask,
      a.1.toNat + a.2.1.toNat + a.2.2.toNat = b.1.toNat + b.2.1.toNat + b.2.2.toNat ↔
        b ∈ spatialPermutations a := by decide
  simp only [spatialClass,Prod.mk.injEq,hm]

theorem exact_spatial_image :
    Set.range (spatialClass ∘ profile) =
      (profiles.image spatialClass : Set (ℕ × ℕ)) := by
  rw [Set.range_comp,exact_image,Finset.coe_image]

theorem counts : profiles.card = 10 ∧ (profiles.image spatialClass).card = 6 ∧
    (profiles.image Prod.snd).card = 8 ∧
    (profiles.image (fun p => (spatialClass p).2)).card = 4 := by decide








end
end ActualJointSpectrum
