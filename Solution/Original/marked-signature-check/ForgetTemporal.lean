module
public import BranchPartitions
@[expose] public section
namespace MarkedSignatures
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- Send t to any of the four labels, then enumerate the six choices on the rest. -/
def unmarked (t : Line) (a : Fin 6) (i : Line) : Line := Equiv.swap 0 t (perm a i)
theorem all_unmarked (σ : Line ≃ Line) : ∃ t a, (σ : Line → Line) = unmarked t a := by
  let τ := σ.trans (Equiv.swap 0 (σ 0))
  have ht : τ 0 = 0 := by simp [τ]
  obtain ⟨a,h⟩ := all_perms τ ht
  refine ⟨σ 0,a,?_⟩
  funext i
  rw [unmarked,← h]
  simp [τ]

theorem unique_unmarked : ∀ t u : Line, ∀ a b : Fin 6,
    (∀ i, unmarked t a i = unmarked u b i) → t = u ∧ a = b := by
  intro t
  fin_cases t <;> decide +kernel
def fixed (f : Line → Line) : Nat :=
  ((List.finRange 15).filter fun i => pairs (row i ∘ f) == pairs (row i)).length
def totals := (List.finRange 4).flatMap fun t => (List.finRange 6).map fun a => fixed (unmarked t a)
theorem burnside : totals.sum = 24*5 ∧ (totals.map (fun n => n*n)).sum = 24*33 := by
  decide +kernel




end MarkedSignatures
