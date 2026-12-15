module
public import ForgetTemporal
@[expose] public section

/-!
The distinction between an unmarked four-line partition and the same
partition with one line fixed. These are signature equality patterns,
not a realization or enumeration theorem for the whole six-face family.
-/
namespace MarkedSignatures
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

/-- 4, 3+1, 2+2, 2+1+1, 1+1+1+1, respectively. -/
def forgetMark : Shape → Fin 5 := ![0,1,2,3,1,3,4]

def unmarkedShape (p : Part) : Fin 5 := forgetMark (shape p)

theorem unmarked_classification : ∀ p q : Part,
    unmarkedShape p = unmarkedShape q ↔
      ∃ t : Line, ∃ a : Fin 6,
        pairs (row p) = pairs (row q ∘ unmarked t a) := by
  intro p
  fin_cases p <;> decide +kernel

theorem marked_classification : ∀ p q : Part,
    shape p = shape q ↔
      ∃ a : Fin 6, pairs (row p) = pairs (row q ∘ perm a) := by
  intro p
  fin_cases p <;> decide +kernel

theorem counts :
    ((Finset.univ : Finset Part).image unmarkedShape).card = 5 ∧
    ((Finset.univ : Finset Part).image shape).card = 7 := by
  decide +kernel

theorem mark_fibres :
    (List.finRange 5).map (fun i =>
      ((Finset.univ : Finset Shape).filter (fun s => forgetMark s = i)).card)
      = [1,2,1,2,1] := by decide +kernel





end MarkedSignatures
