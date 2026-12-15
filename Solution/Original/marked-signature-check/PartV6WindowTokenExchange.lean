module
public import PartV6SameWindowResponse
public import PartV3ClosedEntanglement
@[expose] public section

/-!
The actual blank-input column, in the existing Pauli coordinates, transfers
the oriented window into the new four-way factor and resets its internal
window. This is calculated from branchStep, not an assumed swap unitary.

The equality below retains every off-diagonal entry and applies to an
arbitrary observable. It does NOT identify an independently specified
incoming momentum with the oriented observable on its right-hand side.
-/
namespace PartV6WindowTokenExchange
open BoundaryV2 ChallengeIV PartVPropagation PartV3ClosedEntanglement
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

abbrev D := Fin 4
abbrev Pair := D × D

/-- The actual branch matrices, with the same Pauli coordinates on each
input and output window. -/
def actualColumn (V : U4) : Matrix Pair D ℂ :=
  fun p q => pauliBranch V p.1 p.2 q

def transferColumn : Matrix Pair D ℂ :=
  fun p q => if p.2=0 then (1:M4) p.1 q else 0

theorem actual_column_factor (V : U4) :
    actualColumn V=transferColumn*pauliDirection V := by
  ext ⟨mu,a⟩ b
  change pauliBranch V mu a b = _
  rw [pauliBranch_eq]
  simp [transferColumn,Matrix.mul_apply,Matrix.single,Matrix.of_apply,
    Matrix.one_apply,ite_and,eq_comm]

theorem transfer_gram : transferColumnᴴ*transferColumn=1 := by
  ext a b
  simp [transferColumn,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]

theorem transfer_left (A : M4) :
    (A ⊗ₖ (1:M4))*transferColumn=transferColumn*A := by
  ext ⟨a,b⟩ c
  simp [transferColumn,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,
    Finset.sum_ite_irrel]

theorem transfer_right (B : M4) :
    transferColumnᴴ*((1:M4) ⊗ₖ B)*transferColumn=B 0 0 • (1:M4) := by
  ext a b
  by_cases h : a=b
  · subst b
    simp [transferColumn,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
      Matrix.one_apply,apply_ite]
  · simp [transferColumn,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,apply_ite,h,Ne.symm h]

theorem actual_column_gram (V : U4) :
    (actualColumn V)ᴴ*actualColumn V=1 := by
  rw [actual_column_factor,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc transferColumnᴴ transferColumn,
    transfer_gram,Matrix.one_mul,(pauliDirection_unitary V).1]

/-- Every matrix entry, not only the four branch weights, is transferred. -/
theorem full_coherent_transfer (V : U4) (X : M4) :
    actualColumn V*X*(actualColumn V)ᴴ=
      (pauliDirection V*X*(pauliDirection V)ᴴ) ⊗ₖ Matrix.single (0:D) 0 (1:ℂ) := by
  rw [actual_column_factor,Matrix.conjTranspose_mul]
  have he (Y : M4) : transferColumn*Y*transferColumnᴴ=
      Y ⊗ₖ Matrix.single (0:D) 0 (1:ℂ) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases hb : b=0 <;> by_cases hd : d=0 <;>
      simp [transferColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.single,
        Matrix.of_apply,ite_and,apply_ite,hb,hd,eq_comm]
  simpa only [Matrix.mul_assoc] using he (pauliDirection V*X*(pauliDirection V)ᴴ)

theorem outgoing_branch_observable (V : U4) (A : M4) :
    (actualColumn V)ᴴ*(A ⊗ₖ (1:M4))*actualColumn V=
      (pauliDirection V)ᴴ*A*pauliDirection V := by
  rw [actual_column_factor,Matrix.conjTranspose_mul]
  have he : transferColumnᴴ*(A ⊗ₖ (1:M4))*transferColumn=A := by
    rw [Matrix.mul_assoc,transfer_left,← Matrix.mul_assoc,transfer_gram,Matrix.one_mul]
  calc
    _ = (pauliDirection V)ᴴ*(transferColumnᴴ*(A ⊗ₖ (1:M4))*transferColumn)*
        pauliDirection V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

theorem outgoing_internal_observable (V : U4) (B : M4) :
    (actualColumn V)ᴴ*((1:M4) ⊗ₖ B)*actualColumn V=B 0 0 • (1:M4) := by
  rw [actual_column_factor,Matrix.conjTranspose_mul]
  have he := transfer_right B
  calc
    _ = (pauliDirection V)ᴴ*(transferColumnᴴ*((1:M4) ⊗ₖ B)*transferColumn)*
        pauliDirection V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      (pauliDirection_unitary V).1]

/-- The two actual outgoing factors have this exact total. No incoming
physical momentum or conservation hypothesis occurs in the theorem. -/
theorem complete_window_observable (V : U4) (A B : M4) :
    (actualColumn V)ᴴ*(A ⊗ₖ (1:M4)+(1:M4) ⊗ₖ B)*actualColumn V=
      (pauliDirection V)ᴴ*A*pauliDirection V+B 0 0 • (1:M4) := by
  rw [Matrix.mul_add,Matrix.add_mul,outgoing_branch_observable,
    outgoing_internal_observable]

/-- The trace identity uses the same arbitrary incoming operator, retaining
its correlations and coherences; positivity is not an extra premise. -/
theorem complete_window_trace (V : U4) (X A B : M4) :
    ((actualColumn V*X*(actualColumn V)ᴴ)*
      (A ⊗ₖ (1:M4)+(1:M4) ⊗ₖ B)).trace=
      (X*((pauliDirection V)ᴴ*A*pauliDirection V+B 0 0 • (1:M4))).trace := by
  rw [← complete_window_observable V A B]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (actualColumn V)
    (X*(actualColumn V)ᴴ*(A ⊗ₖ (1:M4)+(1:M4) ⊗ₖ B))

/-- The finite one-step response is the actual unitary commutator.
No logarithm, chosen Hamiltonian, or small-step approximation enters. -/
theorem finite_window_change (V : U4) (A : M4) :
    (actualColumn V)ᴴ*(A ⊗ₖ (1:M4))*actualColumn V-A=
      (pauliDirection V)ᴴ*(A*pauliDirection V-pauliDirection V*A) := by
  rw [outgoing_branch_observable,Matrix.mul_sub,← Matrix.mul_assoc
    (pauliDirection V)ᴴ (pauliDirection V),
    (pauliDirection_unitary V).1,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem finite_window_trace_change (V : U4) (X A : M4) :
    ((actualColumn V*X*(actualColumn V)ᴴ)*(A ⊗ₖ (1:M4))).trace-
      (X*A).trace=
      (X*((pauliDirection V)ᴴ*(A*pauliDirection V-pauliDirection V*A))).trace := by
  have ht : ((actualColumn V*X*(actualColumn V)ᴴ)*(A ⊗ₖ (1:M4))).trace=
      (X*((actualColumn V)ᴴ*(A ⊗ₖ (1:M4))*actualColumn V)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (actualColumn V)
      (X*(actualColumn V)ᴴ*(A ⊗ₖ (1:M4)))
  rw [ht,← Matrix.trace_sub,← Matrix.mul_sub,finite_window_change]











end
end PartV6WindowTokenExchange
