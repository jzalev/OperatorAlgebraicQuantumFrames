module
public import PartVGeneratedState
@[expose] public section

/-! The nonlocal density operator is the restriction of the ACTUAL selected
joint suffix to its target factor algebra. The joint suffix and its marginal
are distinct; selecting a prefix alone is not a reason to discard coherence.
All positivity statements are derived from the reference corner/refinement. -/
namespace PartVGeneratedNonlocal
open BoundaryV2 PartVGeneratedState PartVLocalRecord
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def jointSuffix (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) :
    Operator (Word p × Word q) :=
  (selectedSuffix W k (p+q) j).submatrix (splitWord p q).symm (splitWord p q).symm

def nonlocalDensity (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) : Operator (Word q) :=
  marginal (jointSuffix W k p q j)

theorem positive (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) :
    (nonlocalDensity W k p q j).PosSemidef :=
  marginal_positive _ ((selected_positive W k (p+q) j).submatrix _)

theorem trace_preserved (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) :
    (nonlocalDensity W k p q j).trace=(selectedSuffix W k (p+q) j).trace := by
  rw [nonlocalDensity,marginal_trace]
  exact ((splitWord p q).symm.sum_comp
    (fun η : Word (p+q) => selectedSuffix W k (p+q) j η η))

theorem rank_bound (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) :
    (nonlocalDensity W k p q j).rank≤4^q := by
  simpa only [word_card] using Matrix.rank_le_card_width (nonlocalDensity W k p q j)

theorem expectations (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k)
    (A : Operator (Word q)) :
    (nonlocalDensity W k p q j*A).trace=
      (jointSuffix W k p q j*((1:Operator (Word p)) ⊗ₖ A)).trace := marginal_expectation _ _

theorem unique (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k)
    (σ : Operator (Word q)) :
    (∀ A : Operator (Word q), (σ*A).trace=
      (jointSuffix W k p q j*((1:Operator (Word p)) ⊗ₖ A)).trace) ↔
        σ=nonlocalDensity W k p q j := marginal_unique _ _

theorem description (W : WindowUnitaryFamily) (k p q : ℕ) (j : Word k) :
    (nonlocalDensity W k p q j).PosSemidef ∧
    (nonlocalDensity W k p q j).trace=(selectedSuffix W k (p+q) j).trace ∧
    (nonlocalDensity W k p q j).rank≤4^q ∧
    (∀ σ : Operator (Word q),
      (∀ A : Operator (Word q), (σ*A).trace=
        (jointSuffix W k p q j*((1:Operator (Word p)) ⊗ₖ A)).trace) ↔
          σ=nonlocalDensity W k p q j) :=
  ⟨positive W k p q j,trace_preserved W k p q j,rank_bound W k p q j,unique W k p q j⟩







end
end PartVGeneratedNonlocal
