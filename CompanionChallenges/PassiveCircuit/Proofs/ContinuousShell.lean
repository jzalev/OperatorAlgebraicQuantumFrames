module
public import PauliShell
@[expose] public section

/-! Full Hilbert–Schmidt sphere and its Pauli resolution.
A point is any matrix of the specified norm. Resolve it with the actual
frame projectors. No Pauli label or product form is required of an input. -/
namespace PalomarChallenge.ContinuousShell
open Part8Draft Part9Draft PauliShell MaskAudit
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false

def sphere (k : ℕ) := {X : Operator (FrameIndex k) // hsLength X = Real.sqrt (2^k)}

/-- The resolved component itself is retained. The input is not a word. -/
def resolved (k : ℕ) :=
  {p : sphere k × Operator (FrameIndex k) //
    p.2 ≠ 0 ∧ ∃ j : Word k, act (frameCorner k j) p.1.val = p.2}

def input (k : ℕ) (p : resolved k) : sphere k := p.val.1
def corner (k : ℕ) (p : resolved k) := normalizedCorner p.val.2

/-- Coverage of the entire sphere and exact quotient of its nonzero
components in matched coordinates. The projection to the input need
not be injective. This quotient counts resolved corners. -/
theorem resolution_of_sphere (k : ℕ) :
    Function.Surjective (input k) ∧
    Set.range (corner k) = Set.range (frameCorner k) ∧
    Nat.card (Quotient (Setoid.ker (corner k))) = 4^k := by
  have full : Function.Surjective (input k) := by
    intro x
    have ex : ∃ j, act (frameCorner k j) x.val ≠ 0 := by
      by_contra! h
      have e := congrArg (fun F => act F x.val) (PauliShell.resolution k)
      simp only [act_sum, h, Finset.sum_const_zero, act_one] at e
      have hn := x.property
      rw [← e] at hn
      have hp : 0 < Real.sqrt ((2 : ℝ)^k) := by positivity
      have he : hsLength (0 : Operator (FrameIndex k)) = 0 := by simp [hsLength,pairing]
      exact hp.ne' (he.symm.trans hn).symm
    obtain ⟨j,hj⟩ := ex
    exact ⟨⟨(x,act (frameCorner k j) x.val),hj,j,rfl⟩,rfl⟩
  have eq : Set.range (corner k) = Set.range (frameCorner k) := by
    apply Set.ext
    intro C
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨hne,j,hj⟩ := p.property
      rw [frameCorner_action,smul_smul] at hj
      let c := ((2 : ℂ)^k)⁻¹ * Matrix.trace ((Q k j)ᴴ * p.val.1.val)
      have hn : c ≠ 0 := by
        intro hz
        change c • Q k j = p.val.2 at hj
        rw [hz,zero_smul] at hj
        exact hne hj.symm
      refine ⟨j,?_⟩
      unfold corner
      rw [← hj,normalizedCorner_smul _ hn,normalizedCorner_Q]
    · rintro ⟨j,rfl⟩
      let x : sphere k := ⟨Q k j,(lengths k j).1⟩
      have hx : act (frameCorner k j) x.val = Q k j := by
        exact (frameCorner_act_Q k j j).trans (ite_eq_left rfl)
      exact ⟨⟨(x,Q k j),Q_ne_zero k j,j,hx⟩,normalizedCorner_Q k j⟩
  refine ⟨full,eq,?_⟩
  rw [Nat.card_congr (Setoid.quotientKerEquivRange (corner k)),eq,shell_count]
#print axioms resolution_of_sphere
end
end PalomarChallenge.ContinuousShell
