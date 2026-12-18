module
public import BranchNetwork
public import PassiveFlow
@[expose] public section

/-!
# One circuit indexed by every finite leaf, acting on the actual branch flows

D020 fixes the frame completions at common grade K. The address is a direct
sum index for the resulting family. It is not a second observer operation.
The equations keep the full address, since G009 alone does not make the
chosen completions prefix-compatible. In particular a change of representation
from the S.V.0 recording circuit to this action is not assumed.
-/
namespace PalomarChallenge.LeafFlowCircuit
open scoped Matrix Kronecker BigOperators
open BranchNetwork
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

section Selector
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def select (U : I → Operator A) : Operator (I × A) := blocks (Equiv.prodComm I A) U

theorem select_unitary (U : I → Operator A) (h : ∀ i, IsMatrixUnitary (U i)) :
    IsMatrixUnitary (select U) := blocks_unitary _ U h

omit [Fintype A] [DecidableEq A] in
theorem select_tensor (U : I → Operator A) :
    select U = ∑ i, (Matrix.single i i (1:ℂ)) ⊗ₖ U i := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · by_cases h : i = j <;>
      simp [select,blocks,Matrix.blockDiagonal_apply,h]
  · intro l _ hl
    simp [hl]
  · simp

omit [DecidableEq A] in
theorem select_mul (U V : I → Operator A) :
    select U * select V = select (fun i => U i * V i) := by
  rw [select, select, blocks, blocks, Matrix.submatrix_mul_equiv,
    ← Matrix.blockDiagonal_mul]
  rfl

def entry (X : Operator (I × A)) (i j : I) : Operator A :=
  X.submatrix (fun a => (i,a)) (fun b => (j,b))

omit [DecidableEq A] in
private theorem left_block (U : I → Operator A) (X : Operator (I × A)) (i j : I) :
    entry (select U * X) i j = U i * entry X i j := by
  ext a b : 1
  simp [entry,Matrix.mul_apply,Fintype.sum_prod_type,select,blocks,
    Matrix.blockDiagonal_apply,ite_mul]

omit [DecidableEq A] in
private theorem right_block (U : I → Operator A) (X : Operator (I × A)) (i j : I) :
    entry (X * (select U)ᴴ) i j = entry X i j * (U j)ᴴ := by
  ext a b : 1
  simp [entry,Matrix.mul_apply,Fintype.sum_prod_type,select,blocks,
    Matrix.blockDiagonal_apply,Matrix.conjTranspose_apply,apply_ite]

omit [DecidableEq A] in
/-- Includes coherence between two different addresses. -/
theorem coherent_action (U : I → Operator A) (X : Operator (I × A)) (i j : I) :
    entry (adjointAction (select U) X) i j = U i * entry X i j * (U j)ᴴ := by
  rw [adjointAction, right_block, left_block]

end Selector

abbrev Target (K : ℕ) := FrameIndex K × FrameIndex K
abbrev Circuit (K : ℕ) := Operator (Word K × Target K)

def layer (K n : ℕ) : Circuit K := select (fun j => branchFlow K j n)
def run (K n : ℕ) : Circuit K := select (fun j => cumulativeFlow K j n)

variable (K n : ℕ)

theorem layer_unitary (hn : n < K) : IsMatrixUnitary (layer K n) := by
  apply select_unitary
  intro j
  have hf := (Classical.choose_spec (history_frames K j)).2
  exact matrixUnitary_mul (hf (n+1) hn).1 (matrixUnitary_adjoint (hf n hn.le).1)

theorem run_unitary (hn : n ≤ K) : IsMatrixUnitary (run K n) :=
  select_unitary _ fun j => (PassiveFlow.transport K j n hn).1

theorem run_zero : run K 0 = 1 := by
  change (Matrix.blockDiagonal (1 : Word K → Operator (Target K))).submatrix
    (Equiv.prodComm (Word K) (Target K)) (Equiv.prodComm (Word K) (Target K)) = _
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

theorem run_step : run K (n+1) = layer K n * run K n := by
  rw [layer,run,run,select_mul]
  rfl

/-- The diagonal blocks give precisely D021 on each address. -/
theorem branch_action (X : Circuit K) (j : Word K) :
    entry (adjointAction (layer K n) X) j j = branchAdjointFlow K j n (entry X j j) :=
  coherent_action _ X j j

theorem history_action (hn : n ≤ K) (X : Circuit K) (j : Word K)
    (hx : entry X j j = historyCorner K j 0) :
    entry (adjointAction (run K n) X) j j = historyCorner K j n := by
  rw [run,coherent_action,hx]
  exact (PassiveFlow.transport K j n hn).2

#print axioms select_unitary
#print axioms select_tensor
#print axioms select_mul
#print axioms coherent_action
#print axioms layer_unitary
#print axioms run_unitary
#print axioms run_zero
#print axioms run_step
#print axioms branch_action
#print axioms history_action
end
end PalomarChallenge.LeafFlowCircuit
