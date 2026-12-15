module
public import ChallengeIV.Core
public import Mathlib.Data.List.Sort
import all Mathlib.Data.List.Sort
@[expose] public section

namespace ChallengeIV
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Four available sign-pair classes; the distinguished line is t=0. -/
def signatureClassSize (f : Fin 4 → Fin 4) (b : Fin 4) : ℕ :=
  (Finset.univ.filter (fun a => f a=b)).card

def signatureProfile (f : Fin 4 → Fin 4) : ℕ × List ℕ :=
  (signatureClassSize f (f 0),
    ((([0,1,2,3] : List (Fin 4)).filter (fun b => b ≠ f 0 ∧ signatureClassSize f b ≠ 0) |>.map
      (signatureClassSize f)).insertionSort (· ≤ ·)))

def signatureAssignments : List (Fin 4 → Fin 4) :=
  [0,1,2,3].flatMap fun a => [0,1,2,3].flatMap fun b =>
    [0,1,2,3].flatMap fun c => [0,1,2,3].map fun d => ![a,b,c,d]

theorem signatureAssignments_complete (f : Fin 4 → Fin 4) : f ∈ signatureAssignments := by
  have he : f = ![f 0,f 1,f 2,f 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  have hall : ∀ a : Fin 4, a ∈ ([0,1,2,3] : List (Fin 4)) := by decide
  simp only [signatureAssignments,List.mem_flatMap,List.mem_map]
  exact ⟨f 0,hall _,f 1,hall _,f 2,hall _,f 3,hall _,rfl⟩

def allSignatureProfiles : Finset (ℕ × List ℕ) := (signatureAssignments.map signatureProfile).toFinset


theorem signatureProfile_mem (f : Fin 4 → Fin 4) :
    signatureProfile f ∈ [(4,[]),(3,[1]),(2,[2]),(2,[1,1]),(1,[3]),(1,[1,2]),(1,[1,1,1])] := by
  generalize ha : f 0 = a
  generalize hb : f 1 = b
  generalize hc : f 2 = c
  generalize hd : f 3 = d
  have he : f = ![a,b,c,d] := by
    funext i
    fin_cases i <;> simp [← ha,← hb,← hc,← hd]
  rw [he]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

/-- Exhaustive over all 4^4 assignments, rather than selected assignments. -/
theorem seven_signature_profiles : allSignatureProfiles =
    {(4,[]),(3,[1]),(2,[2]),(2,[1,1]),(1,[3]),(1,[1,2]),(1,[1,1,1])} := by
  ext p
  constructor
  · intro hp
    simp only [allSignatureProfiles,List.mem_toFinset,List.mem_map] at hp
    obtain ⟨f,_,rfl⟩ := hp
    have h := signatureProfile_mem f
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,
      Finset.mem_insert,Finset.mem_singleton] using h
  · intro hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [allSignatureProfiles,List.mem_toFinset,List.mem_map]
      first
      | exact ⟨![0,0,0,0],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,0,0,1],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,0,1,1],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,0,1,2],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,1,1,1],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,1,2,2],signatureAssignments_complete _,by decide +kernel⟩
      | exact ⟨![0,1,2,3],signatureAssignments_complete _,by decide +kernel⟩

end ChallengeIV
