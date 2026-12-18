module
public import AlignedShell
public import BranchNetwork
@[expose] public section

/-!
# The raw endpoint and the four child windows

The label control in this file selects a D040 child window. It is
distinct from the Pauli-line control of the S.V.0 recording shift.
-/
namespace PalomarChallenge.WindowLeafEndpoint
open AlignedShell BranchNetwork
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (k : ℕ) (j : Word k)

/-- In D040 the entering orientation cancels the last adjoint. -/
theorem enter (μ : Fin 4) :
    childWindow V k j μ * windowLeft μ = windowLeft μ * V k j := by
  rw [childWindow,Matrix.mul_assoc,(windowLeft_unitary μ).1,Matrix.mul_one]

/-- G012 before removing the final window. The inherited factor has
already been aligned. The new factor still contains the parent V. -/
theorem endpoint (μ : Fin 4) :
    tensorCoordinates k (boundaryEndpoint V (k+1) (j,μ)) =
      aligned V k j ⊗ₖ (windowLeft μ * V k j) := by
  rw [boundaryEndpoint, liftWindow, liftWindow, extendComparison,
    map_mul, map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,enter]
  rfl

/-- Keep the register first, as in the submitted dilation. -/
def labelControl (F : Fin 4 → WindowOperator) : Gate :=
  blocks (Equiv.prodComm (Fin 4) WindowIndex) F

private theorem control_mul (F G : Fin 4 → WindowOperator) :
    labelControl F * labelControl G = labelControl (fun μ => F μ * G μ) := by
  rw [labelControl,labelControl,labelControl,blocks,blocks,blocks,
    Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]

private theorem control_adj (F : Fin 4 → WindowOperator) :
    (labelControl F)ᴴ = labelControl (fun μ => (F μ)ᴴ) := by
  rw [labelControl,labelControl,blocks,blocks,Matrix.conjTranspose_submatrix,
    Matrix.blockDiagonal_conjTranspose]

private theorem control_common (W : WindowOperator) :
    (1 : Operator (Fin 4)) ⊗ₖ W = labelControl (fun _ => W) := by
  ext ⟨μ,a⟩ ⟨ν,b⟩ : 1
  change (1 : Operator (Fin 4)) μ ν * W a b = if μ = ν then W a b else 0
  simp [Matrix.one_apply]

/-- The receiving orientation in S.V.0 is the adjoint of this control. -/
theorem receiving : (labelControl windowLeft)ᴴ = orient := by
  rw [control_adj]
  rfl

/-- All four D040 blocks are obtained from a single common parent
by conjugating with the label-controlled Pauli left action. -/
theorem child_factor :
    labelControl (childWindow V k j) =
      labelControl windowLeft * ((1 : Operator (Fin 4)) ⊗ₖ V k j) * (labelControl windowLeft)ᴴ := by
  rw [control_common,control_adj,control_mul,control_mul]
  rfl

theorem child_unitary (hV : UnitaryDirections V) :
    IsMatrixUnitary (labelControl (childWindow V k j)) :=
  blocks_unitary _ _ (childWindow_unitary V hV k j)

/-- Applying the orientation on the right leaves exactly the four
new tensor factors in the endpoint formula. -/
theorem endpoint_blocks :
    labelControl (childWindow V k j) * labelControl windowLeft =
      labelControl windowLeft * ((1 : Operator (Fin 4)) ⊗ₖ V k j) := by
  rw [control_common,control_mul,control_mul]
  exact congrArg labelControl (funext (enter V k j))

#print axioms enter
#print axioms receiving
#print axioms endpoint_blocks
#print axioms endpoint
#print axioms child_factor
#print axioms child_unitary
end
end PalomarChallenge.WindowLeafEndpoint
