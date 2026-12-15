module
public import OrderedCorners
public import R1672SevenRecovery
import all Mathlib.Data.List.Sort
@[expose] public section

/-!
A bound for the equality patterns obtained by refining any collection of
branch-diagonal face spectral projectors. The combinatorial image below is
exact over the balanced tests. The parent theorem proves containment only.
It does not assert that one parent realizes any prescribed collection.
-/
namespace ParentDerivedBalancedProfiles
open ChallengeIV BoundaryV2 ActualJointSpectrum MarkedSignatures R1672SevenRecovery
open scoped Matrix BigOperators ComplexOrder Kronecker
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

abbrev Probe := Line → Bool
abbrev Choice := Finset (Fin 8)

def weights (t : Probe) : ℕ := (Finset.univ.filter fun a => t a = true).card
def Balanced (t : Probe) : Prop := weights t = 0 ∨ weights t = 2 ∨ weights t = 4
instance (t : Probe) : Decidable (Balanced t) := by unfold Balanced; infer_instance

/-- Coordinates in order t,x,y,z. Complementary tests remain in the list. -/
def probe : Fin 8 → Probe :=
  ![![false,false,false,false], ![true,true,true,true],
    ![true,true,false,false], ![false,false,true,true],
    ![true,false,true,false], ![false,true,false,true],
    ![true,false,false,true], ![false,true,true,false]]

theorem eight (t : Probe) : Balanced t ↔ ∃ i : Fin 8, ∀ a : Line, probe i a = t a := by
  have h : ∀ a b c d : Bool, Balanced ![a,b,c,d] ↔
      ∃ i : Fin 8, ∀ j : Line, probe i j = (![a,b,c,d] : Probe) j := by decide +kernel
  have he : t = ![t 0,t 1,t 2,t 3] := by funext a; fin_cases a <;> rfl
  rw [he]
  exact h _ _ _ _

theorem distinct : Function.Injective probe := by
  have h : ∀ i j : Fin 8, (∀ a, probe i a = probe j a) → i=j := by decide +kernel
  exact fun i j he => h i j (congrFun he)

def choices : Finset Choice := (Finset.univ : Finset (Fin 8)).powerset

theorem all_choices : choices.card = 256 ∧ ∀ S : Choice, S ∈ choices := by
  simp [choices]

/-- The same equality partition, with t fixed in the first slot. -/
def Joint (S : Choice) (p : Part) : Prop :=
  ∀ a b : Line, row p a = row p b ↔ ∀ i ∈ S, probe i a = probe i b

theorem unique_partition (S : Choice) : ∃! p, Joint S p := by
  obtain ⟨p,hp,hu⟩ := encode (fun a => fun i : S => probe i.val a)
  refine ⟨p,?_,?_⟩
  · intro a b
    rw [← hp a b]
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩
  · intro q hq
    apply hu q
    intro a b
    rw [hq a b]
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩

theorem even_test : ∀ (i : Fin 8) (a b : Line),
    probe i a = probe i b ↔ probe i 0 = probe i (pauliProductLabel a b) := by
  decide +kernel

theorem translation_bound (p : Part)
    (h : ∀ a b : Line, row p a = row p b ↔ row p 0 = row p (pauliProductLabel a b)) :
    signatureProfile (row p) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) := by
  have hh : ∀ q : Part,
      (∀ a b : Line, row q a = row q b ↔ row q 0 = row q (pauliProductLabel a b)) →
      signatureProfile (row q) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) := by
    intro q
    fin_cases q <;> decide +kernel
  exact hh p h

theorem joint_bound {S : Choice} {p : Part} (h : Joint S p) :
    signatureProfile (row p) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) := by
  apply translation_bound
  intro a b
  rw [h a b,h 0 (pauliProductLabel a b)]
  exact ⟨fun H i hi => (even_test i a b).mp (H i hi),
    fun H i hi => (even_test i a b).mpr (H i hi)⟩

def profiles : Set (ℕ × List ℕ) :=
  {d | ∃ S : Choice, ∃ p : Part, Joint S p ∧ signatureProfile (row p) = d}

theorem exact_marked : profiles = {(4,[]),(2,[2]),(1,[1,1,1])} := by
  ext d
  constructor
  · rintro ⟨S,p,h,rfl⟩
    simpa only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_insert_iff,
      Set.mem_singleton_iff] using joint_bound h
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨∅,0,by unfold Joint; decide +kernel,by decide +kernel⟩
    · exact ⟨{2},4,by unfold Joint; decide +kernel,by decide +kernel⟩
    · exact ⟨{2,4},14,by unfold Joint; decide +kernel,by decide +kernel⟩

def descending (s : ℕ × List ℕ) := (s.1 :: s.2).insertionSort (· ≥ ·)

theorem exact_unmarked : descending '' profiles = {[4],[2,2],[1,1,1,1]} := by
  rw [exact_marked,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  rfl

noncomputable section
def selected (b : Probe) : M := ∑ a : Line, if b a then pauliLine a else 0

theorem selected_rank (b : Probe) : (selected b).rank = weights b := by
  let w : Assignment := fun a => if b a then 0 else 1
  have he : selected b = block w 0 := by
    apply Finset.sum_congr rfl
    intro a _
    cases ha : b a <;> simp [w,ha]
  rw [he,block_rank]
  simp [signatureClassSize,w,weights]

theorem face_bound (V : U4) (p : Face) (i : labels V p) (b : Probe)
    (h : (res V p).proj i = selected b) : Balanced b := by
  have hr := rank_res V p i
  rw [h,selected_rank,width] at hr
  unfold Balanced
  split_ifs at hr <;> simp [hr]

/-- Any family of actual spectral projectors that are sums of the four
recording lines. This includes the family of all such complete resolutions
when there is simultaneous alignment. Labels and phases are never chosen
as substitutes for the parent face observables. -/
theorem parent_bound {J : Type} (V : U4) (f : J → Face)
    (i : ∀ j, labels V (f j)) (b : J → Probe)
    (h : ∀ j, (res V (f j)).proj (i j) = selected (b j)) :
    ∃! p : Part, (∀ a d, row p a = row p d ↔ ∀ j, b j a = b j d) ∧
      signatureProfile (row p) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) := by
  classical
  obtain ⟨p,hp,hu⟩ := encode (fun a => fun j => b j a)
  have hq (q : Part) : (∀ a d, row q a = row q d ↔ ∀ j, b j a = b j d) ↔
      ∀ a d, (fun j => b j a) = (fun j => b j d) ↔ row q a = row q d := by
    constructor
    · intro he a d
      rw [he a d,funext_iff]
    · intro he a d
      rw [← he a d,funext_iff]
  refine ⟨p,⟨(hq p).mpr hp,?_⟩,fun q hh => hu q ((hq q).mp hh.1)⟩
  apply translation_bound
  intro a d
  rw [← hp a d,← hp 0 (pauliProductLabel a d),funext_iff,funext_iff]
  apply forall_congr'
  intro j
  obtain ⟨k,hk⟩ := (eight (b j)).mp (face_bound V (f j) (i j) (b j) (h j))
  simp only [← hk]
  exact even_test k a d
end





end ParentDerivedBalancedProfiles

