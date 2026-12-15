module
public import FaceRootWitness
@[expose] public section

/-! The joint image below is explicitly the TWO FACE-RESPONSE comparison.
It is not yet an identification with the full linking-algebra signatures.
Faces are allowed to vary with the requested pair. -/
namespace FaceSignatureSurjectivity
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal
open FaceSignatureImageProbe FaceSignatureCertificates FaceSignatureBridge FaceRootWitness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def HasPattern (V : U4) (a b : Line) (p : Part) : Prop :=
  ∀ i n : Line, lineWeight (plaquette V a b) i = lineWeight (plaquette V a b) n ↔
    row p i = row p n

def Attains (l r : Fin 5) : Prop :=
  ∃ V : U4, ∃ a b c d : Line, ∃ p q : Part,
    a < b ∧ c < d ∧ HasPattern V a b p ∧ HasPattern V c d q ∧
      unmarkedShape p = l ∧ unmarkedShape q = r

theorem cert_faces (k : Fin 25) :
    (cert k).2.2.2.1.1 < (cert k).2.2.2.1.2 ∧
    (cert k).2.2.2.2.1.1 < (cert k).2.2.2.2.1.2 := by
  fin_cases k <;> decide +kernel

theorem ordinary (k : Fin 25) (h13 : k ≠ 13) (h17 : k ≠ 17) :
    Attains ⟨k.val/5,by omega⟩ ⟨k.val%5,by omega⟩ := by
  have h := checked k h13 h17
  have hf := cert_faces k
  rcases hc : cert k with ⟨j,d,s,⟨a,b⟩,⟨c,e⟩,p,q⟩
  rw [hc] at h hf
  exact ⟨actualParent j d s,a,b,c,e,p,q,hf.1,hf.2,
    actual_pattern j d s a b p h.1,actual_pattern j d s c e q h.2.1,
    h.2.2.1,h.2.2.2⟩

theorem root_pair : Attains 2 3 := by
  exact ⟨rootParent,0,1,0,2,5,7,by decide,by decide,
    first_pattern,second_pattern,by decide,by decide⟩

theorem root_pair_reverse : Attains 3 2 := by
  exact ⟨rootParent,0,2,0,1,7,5,by decide,by decide,
    second_pattern,first_pattern,by decide,by decide⟩

theorem all_indices (k : Fin 25) :
    Attains ⟨k.val/5,by omega⟩ ⟨k.val%5,by omega⟩ := by
  by_cases h13 : k = 13
  · subst k; exact root_pair
  by_cases h17 : k = 17
  · subst k; exact root_pair_reverse
  exact ordinary k h13 h17

theorem all_pairs (l r : Fin 5) : Attains l r := by
  have hk : l.val*5+r.val < 25 := by omega
  have h := all_indices ⟨l.val*5+r.val,hk⟩
  convert h using 1
  · apply Fin.ext
    change l.val = (l.val*5+r.val)/5
    omega
  · apply Fin.ext
    change r.val = (l.val*5+r.val)%5
    omega

theorem exact_coarse_image : {p : Fin 5 × Fin 5 | Attains p.1 p.2} = Set.univ := by
  ext p
  simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  exact all_pairs p.1 p.2



end
end FaceSignatureSurjectivity
