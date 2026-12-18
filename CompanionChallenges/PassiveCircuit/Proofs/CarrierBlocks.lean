module
public import StateMass
@[expose] public section

/-!
# S.V.2(ii) on the actual D056 joint operator

Cut off the first symbol of the remaining record. The four existing G020
comparisons act together on this regrouped carrier, with no measurement
or dephasing inside the complete comparison. The two endpoints of a
non-diagonal block can carry different comparisons.
-/
namespace PalomarChallenge.CarrierBlocks
open Part8Draft Part9Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Tail (L m : ℕ) := Word L × Copies SourceIndex m

/-- Put the first symbol last in the index, as used by Matrix.blockDiagonal.
The suffix and all m carrier indices are unchanged. -/
def cut (L m : ℕ) : (Tail L m × Fin 4) ≃ Tail (L+1) m where
  toFun p := (firstWord L p.2 p.1.1,p.1.2)
  invFun p := (((splitFirst L p.1).2,p.2),(splitFirst L p.1).1)
  left_inv := by
    rintro ⟨⟨η,a⟩,μ⟩
    simp only [splitFirst_firstWord]
  right_inv := by
    rintro ⟨η,a⟩
    simp only [firstWord_splitFirst]

def block {A : Type} (R : Operator (A × Fin 4)) (μ ν : Fin 4) : Operator A :=
  R.submatrix (fun a => (a,μ)) (fun b => (b,ν))

theorem block_ext {A : Type} {X Y : Operator (A × Fin 4)}
    (h : ∀ μ ν, block X μ ν = block Y μ ν) : X = Y := by
  ext ⟨a,μ⟩ ⟨b,ν⟩
  exact congrArg (fun R : Operator A => R a b) (h μ ν)

private theorem block_left {A : Type} [Fintype A] (D : Fin 4 → Operator A)
    (R : Operator (A × Fin 4)) (μ ν : Fin 4) :
    block (Matrix.blockDiagonal D * R) μ ν = D μ * block R μ ν := by
  ext a b
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type,Matrix.blockDiagonal_apply]

private theorem block_right {A : Type} [Fintype A] (D : Fin 4 → Operator A)
    (R : Operator (A × Fin 4)) (μ ν : Fin 4) :
    block (R * (Matrix.blockDiagonal D)ᴴ) μ ν = block R μ ν * (D ν)ᴴ := by
  ext a b
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    Matrix.conjTranspose_apply]

theorem conjugate_blocks {A : Type} [Fintype A] (D : Fin 4 → Operator A)
    (R : Operator (A × Fin 4)) (μ ν : Fin 4) :
    block (adjointAction (Matrix.blockDiagonal D) R) μ ν =
      D μ * block R μ ν * (D ν)ᴴ := by
  rw [adjointAction,block_right,block_left]

variable (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)

/-- S.V.2(ii) direct sum of the submitted step comparisons. -/
def comparison : Operator (Tail L m × Fin 4) :=
  Matrix.blockDiagonal (stepComparison V k j L m)

theorem comparison_unitary (hV : UnitaryDirections V) :
    IsMatrixUnitary (comparison V k j L m) := by
  let U := stepComparison V k j L m
  have hU : ∀ μ, IsMatrixUnitary (U μ) :=
    StateMass.comparison_unitary V hV k j L m
  have hl : (fun μ => (U μ)ᴴ * U μ) = (1 : Fin 4 → Operator (Tail L m)) :=
    funext fun μ => (hU μ).1
  have hr : (fun μ => U μ * (U μ)ᴴ) = (1 : Fin 4 → Operator (Tail L m)) :=
    funext fun μ => (hU μ).2
  change IsMatrixUnitary (Matrix.blockDiagonal U)
  constructor
  · rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hl,
        Matrix.blockDiagonal_one]
  · rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hr,
        Matrix.blockDiagonal_one]

def incoming : Operator (Tail L m × Fin 4) :=
  (jointState V h ell k j (L+1) m).submatrix (cut L m) (cut L m)

theorem incoming_block (μ ν : Fin 4) :
    block (incoming V h ell k j L m) μ ν =
      (jointState V h ell k j (L+1) m).submatrix
        (fun p : Tail L m => (firstWord L μ p.1,p.2))
        (fun p : Tail L m => (firstWord L ν p.1,p.2)) := rfl

theorem incoming_diagonal (μ : Fin 4) :
    block (incoming V h ell k j L m) μ μ = selectedIncoming V h ell k j L m μ := rfl

def receiving : Operator (Tail L m × Fin 4) :=
  adjointAction (comparison V k j L m) (incoming V h ell k j L m)

/-- S.V.2(ii) includes every off-diagonal branch pair. -/
theorem all_blocks (μ ν : Fin 4) :
    block (receiving V h ell k j L m) μ ν =
      stepComparison V k j L m μ * block (incoming V h ell k j L m) μ ν *
        (stepComparison V k j L m ν)ᴴ :=
  conjugate_blocks (stepComparison V k j L m) (incoming V h ell k j L m) μ ν

/-- Each diagonal is exactly the selected child under the original dynamics. -/
theorem child (μ : Fin 4) :
    block (receiving V h ell k j L m) μ μ =
      jointState V h ell (k+1) (j,μ) L m := by
  rw [all_blocks, incoming_diagonal, jointState_next, adjointAction]

theorem recover_block (hV : UnitaryDirections V) (μ ν : Fin 4) :
    (stepComparison V k j L m μ)ᴴ * block (receiving V h ell k j L m) μ ν *
        stepComparison V k j L m ν =
      block (incoming V h ell k j L m) μ ν := by
  rw [all_blocks, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (StateMass.comparison_unitary V hV k j L m μ).1, Matrix.one_mul, Matrix.mul_assoc,
    (StateMass.comparison_unitary V hV k j L m ν).1, Matrix.mul_one]

/-- Undoing the four child-frame changes and the index permutation recovers
the original joint state, with all its coherences and its original trace. -/
theorem recover_joint (hV : UnitaryDirections V) :
    (adjointAction (comparison V k j L m)ᴴ (receiving V h ell k j L m)).submatrix
      (cut L m).symm (cut L m).symm = jointState V h ell k j (L+1) m := by
  rw [receiving, adjointAction_mul,(comparison_unitary V k j L m hV).1]
  ext a b
  simp [adjointAction, incoming]

/-- Passive comparison for every observable on the regrouped carrier, including
tests with non-diagonal branch entries. This property fixes the full output. -/
theorem trace_iff (R : Operator (Tail L m × Fin 4)) :
    (∀ X, Matrix.trace (R * X) = Matrix.trace (incoming V h ell k j L m *
        adjointAction (comparison V k j L m)ᴴ X)) ↔ R = receiving V h ell k j L m := by
  simpa only [PartVRepresentedSource.restriction, receiving, adjointAction,
    Matrix.conjTranspose_conjTranspose] using
      PartVRepresentedSource.restriction_unique (comparison V k j L m)ᴴ
        (incoming V h ell k j L m) R

theorem passive (X : Operator (Tail L m × Fin 4)) :
    Matrix.trace (receiving V h ell k j L m * X) =
      Matrix.trace (incoming V h ell k j L m * adjointAction (comparison V k j L m)ᴴ X) :=
  (trace_iff V h ell k j L m _).mpr rfl X

/-- The same trace criterion can be expressed by the sixteen exact block identities. -/
theorem blocks_iff (R : Operator (Tail L m × Fin 4)) :
    (∀ μ ν, block R μ ν =
      stepComparison V k j L m μ * block (incoming V h ell k j L m) μ ν *
        (stepComparison V k j L m ν)ᴴ) ↔
    (∀ X, Matrix.trace (R * X) = Matrix.trace (incoming V h ell k j L m *
        adjointAction (comparison V k j L m)ᴴ X)) := by
  rw [trace_iff]
  constructor
  · exact fun H => block_ext fun μ ν => (H μ ν).trans (all_blocks V h ell k j L m μ ν).symm
  · rintro rfl
    exact all_blocks V h ell k j L m

#print axioms trace_iff
#print axioms passive
#print axioms blocks_iff
#print axioms comparison_unitary
#print axioms all_blocks
#print axioms child
#print axioms recover_block
#print axioms recover_joint
end
end PalomarChallenge.CarrierBlocks
