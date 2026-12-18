module
public import LeafHistory
public import PassiveFlow
public import PresentCircuit
public import CircuitSplit
@[expose] public section

/-!
# Reading a continuation circuit through the retained history

Cancel the inherited unitary on the full cut. Only then compress the
prefix indices of the relative operator to the D037 history of j.
The retained history includes the current Pauli corner. The two-index
formula consequently gives every suffix and window matrix element of
the continuation at this address. This requires the relative operator.
The corner alone supplies the address, with no inference of unknown
gates from the probabilities of a single preparation.
-/
namespace PalomarChallenge.MaskedCircuit
open BranchNetwork PresentCircuit LeafHistory
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (L : ℕ)

/-- Both factors act at the same grade and in the same register order. -/
def relative := CircuitSplit.whole V k L * (CircuitSplit.inherited V k L)ᴴ

/-- Keep the two suffix-window indices free, in the Pauli operator basis
on the prefix. -/
def slice (x y : Word L × WindowIndex) : Superoperator (FrameIndex k) :=
  basis k * (relative V k L).submatrix (fun i => (i,x)) (fun i => (i,y)) * (basis k)ᴴ

/-- Coordinate extraction still works after the retained history mask. -/
theorem masked_entry (M : Operator (Word k)) :
    Matrix.trace (frameCorner k j *
      (piHistory k j * (basis k * M * (basis k)ᴴ) * piHistory k j)) = M j j := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, leaf_in_history, Matrix.trace_mul_cycle,
    history_contains_leaf, ← address, Matrix.mul_assoc _ (basis k)ᴴ,
    ← Matrix.mul_assoc (basis k)ᴴ, ← Matrix.mul_assoc (basis k)ᴴ, orthonormal,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, orthonormal, Matrix.one_mul, Matrix.trace_single_mul, one_smul]

include hV in
theorem relative_eq : relative V k L = CircuitSplit.layer V k L := by
  rw [relative,CircuitSplit.factor,Matrix.mul_assoc,
    (CircuitSplit.inherited_unitary V hV k L).2,Matrix.mul_one]

include hV in
/-- This holds for every input and output suffix, including nonblank
inputs and prefixes of zero weight. It is a circuit identity. -/
theorem read (x y : Word L × WindowIndex) :
    network V k j L x y =
      Matrix.trace (frameCorner k j *
        (piHistory k j * slice V k L x y * piHistory k j)) := by
  rw [slice, masked_entry, relative_eq V hV, Matrix.submatrix_apply,
    CircuitSplit.layer_entry, ite_eq_left rfl]

/-- The two flow indices belong to one history at the same grade.
The initial history increment P and the current Pauli corner have
different roles in the reading formula. -/
def flowBlock (x y : Word L × WindowIndex) (r s : Fin (k+1)) :=
  let P := historyCorner k j 0
  let U := cumulativeFlow k j r.val
  let T := cumulativeFlow k j s.val
  P * (Uᴴ * slice V k L x y * T) * P

include hV in
theorem read_flows (x y : Word L × WindowIndex) :
    network V k j L x y =
      ∑ r : Fin (k+1), ∑ s : Fin (k+1),
        let U := cumulativeFlow k j r.val
        let T := cumulativeFlow k j s.val
        Matrix.trace (frameCorner k j * (U * flowBlock V k j L x y r s * Tᴴ)) := by
  rw [read V hV, PassiveFlow.history_blocks]
  simp only [Finset.mul_sum,Matrix.trace_sum,flowBlock]

include hV in
/-- Equality of the full set of retained comparisons at this address
suffices for equality of its continuation unitaries. -/
theorem same_network (W : ParentDirections) (hW : UnitaryDirections W)
    (he : ∀ x y r s, flowBlock V k j L x y r s = flowBlock W k j L x y r s) :
    network V k j L = network W k j L := by
  ext x y : 1
  rw [read_flows V hV, read_flows W hW]
  simp only [he]

end
end PalomarChallenge.MaskedCircuit
