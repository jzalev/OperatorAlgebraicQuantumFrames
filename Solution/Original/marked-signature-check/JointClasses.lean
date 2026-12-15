module
public import BranchPartitions
@[expose] public section
namespace MarkedSignatures
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

abbrev PairCode := Part × Part
abbrev Key := Shape × Shape × Bool

def place (s : Shape) (i : Axis) : Part :=
  ![0, ![1,2,3] i, ![4,5,6] i, ![7,8,9] i, 10, ![11,12,13] i, 14] s
def direction (p : Part) : Axis := (mark p).getD 0
def shifted (a : Fin 6) (p : Part) : Part :=
  place (shape p) ⟨((perm a (direction p).succ).val + 2) % 3,by omega⟩
def move (a : Fin 6) (s : PairCode) : PairCode := (shifted a s.1,shifted a s.2)

theorem move_correct : ∀ a : Fin 6, ∀ p : Part,
    pairs (row (shifted a p) ∘ perm a) = pairs (row p) := by
  intro a
  fin_cases a <;> decide +kernel

def different (l r : Part) : Bool :=
  (mark l).isSome && (mark r).isSome && decide (direction l ≠ direction r)
def key (p : PairCode) : Key := (shape p.1,shape p.2,different p.1 p.2)
def representative (k : Key) : PairCode :=
  (place k.1 0,place k.2.1 (if k.2.2 then 1 else 0))
def normal (p : PairCode) : PairCode := representative (key p)
def orbit (p : PairCode) : Finset PairCode := Finset.univ.image (fun a => move a p)

theorem invariant : ∀ a : Fin 6, ∀ p q : Part, key (move a (p,q)) = key (p,q) := by
  intro a
  fin_cases a <;> decide +kernel

theorem reaches_normal : ∀ p q : Part, ∃ a, move a (p,q) = normal (p,q) := by
  intro p
  fin_cases p <;> decide +kernel

theorem compose_perm : ∀ a b : Fin 6, ∃ c : Fin 6, ∀ p : Part,
    shifted c (shifted a p) = shifted b p := by decide +kernel

theorem key_iff (p q : PairCode) : key p = key q ↔ ∃ a, move a p = q := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := reaches_normal p.1 p.2
    obtain ⟨b,hb⟩ := reaches_normal q.1 q.2
    have he : move a p = move b q := ha.trans ((congrArg representative h).trans hb.symm)
    obtain ⟨c,hc⟩ := compose_perm b 0
    have h0 : ∀ i : Part, shifted 0 i = i := by decide
    have hcomp : ∀ x y : Fin 6, ∃ z : Fin 6, ∀ i : Part,
        shifted z i = shifted x (shifted y i) := by decide +kernel
    obtain ⟨e,he'⟩ := hcomp c a
    refine ⟨e,?_⟩
    have het : move e p = move c (move a p) := Prod.ext (he' p.1) (he' p.2)
    rw [het,he]
    exact Prod.ext ((hc q.1).trans (h0 _)) ((hc q.2).trans (h0 _))
  · rintro ⟨a,rfl⟩
    exact (invariant a p.1 p.2).symm

def distinctCells (p : PairCode) : Bool :=
  decide (∀ i j : Line, row p.1 i = row p.1 j → row p.2 i = row p.2 j → i = j)

def keys : Finset Key :=
  (Finset.univ : Finset PairCode).image key

def shapeOnly : Finset Shape := Finset.univ.image shape
def paired : Finset PairCode := keys.image representative
def fullSlots : Finset PairCode := paired.filter (fun p => distinctCells p)
def sameSide : Finset Key := (Finset.univ : Finset Part).image (fun i => key (i,i))

theorem diagonal : shapeOnly.card = 7 ∧ sameSide.card = 7 := by decide +kernel
theorem enumeration : keys.card = 65 ∧ paired.card = 65 ∧ fullSlots.card = 30 := by
  decide +kernel
theorem normalized_keys : ∀ k ∈ keys, key (representative k) = k := by
  intro k hk
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨a,ha⟩ := reaches_normal p.1 p.2
  exact ((key_iff p (normal p)).mpr ⟨a,ha⟩).symm






end MarkedSignatures
