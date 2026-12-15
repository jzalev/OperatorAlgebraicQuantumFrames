module
public import PartVHistoryConsistency
@[expose] public section

/-! The history update is the blank-register block of the already defined
closed unitary dilation, followed by the actual receiving Pauli alignment.
No independent transition operator is supplied. Different history parents
are allowed on the two sides of a coherent block. -/
namespace PartVClosedStep
open BoundaryV2 ChallengeIV PartVPropagation PartVReceivingFrame
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def alignment : WindowPauliDilation.Block :=
  Matrix.diagonal fun μ => (windowBranch μ)ᴴ

theorem alignment_star : alignmentᴴ =
    Matrix.diagonal (fun μ : Fin 4 => windowBranch μ) := by
  ext a b : 1
  by_cases h : a=b <;>
    simp [alignment,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose,h,Ne.symm]

theorem alignment_unitary : alignmentᴴ*alignment=1 ∧ alignment*alignmentᴴ=1 := by
  constructor
  · rw [alignment_star,alignment,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(windowBranch_unitary a).2,Matrix.one_apply]
  · rw [alignment_star,alignment,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(windowBranch_unitary a).1,Matrix.one_apply]

def closed (V : U4) : WindowPauliDilation.Block :=
  alignment * WindowPauliDilation.closed V

theorem closed_unitary (V : U4) : (closed V)ᴴ*closed V=1 ∧
    closed V*(closed V)ᴴ=1 := by
  constructor
  · rw [closed,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc alignmentᴴ alignment,alignment_unitary.1,one_mul,
      (WindowPauliDilation.closed_unitary V).1]
  · rw [closed,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (WindowPauliDilation.closed V)
        (WindowPauliDilation.closed V)ᴴ,
      (WindowPauliDilation.closed_unitary V).2,one_mul,alignment_unitary.2]

theorem blank_step (V : U4) (μ : Fin 4) : closed V μ 0=branchStep V μ := by
  simp only [closed,alignment,Matrix.diagonal_mul,
    WindowPauliDilation.blank_register,branchStep]

theorem full_step_cross (V Z : U4) (X : M) (μ ν : Fin 4) :
    (closed V * Matrix.single (0:Fin 4) 0 X * (closed Z)ᴴ :
      WindowPauliDilation.Block) μ ν =
      branchStep V μ * X * (branchStep Z ν)ᴴ := by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same,blank_step]
    change _ * (closed Z ν 0)ᴴ = _
    rw [blank_step]
  · intro i _ hi
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi,zero_mul]
  · simp

theorem actual_history_step (W : WindowUnitaryFamily) (n : ℕ)
    (η ξ : Word n) (μ ν : Fin 4) (ρ : M) :
    (closed (parent W n η) *
      Matrix.single (0:Fin 4) 0 (historyBlock W n ρ η ξ) *
        (closed (parent W n ξ))ᴴ : WindowPauliDilation.Block) μ ν =
      historyBlock W (n+1) ρ (η,μ) (ξ,ν) := by
  rw [full_step_cross]
  simp only [historyBlock,path,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def controlled (W : WindowUnitaryFamily) (n : ℕ) :
    Matrix (Word n) (Word n) WindowPauliDilation.Block :=
  Matrix.diagonal fun η => closed (parent W n η)

theorem controlled_star (W : WindowUnitaryFamily) (n : ℕ) :
    (controlled W n)ᴴ =
      Matrix.diagonal (fun η : Word n => (closed (parent W n η))ᴴ) := by
  ext a b : 1
  by_cases h : a=b <;>
    simp [controlled,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose,h,Ne.symm]

/-- Every previous history advances in the same closed controlled layer.
No branch is omitted when its local parent direction is selected. -/
theorem controlled_unitary (W : WindowUnitaryFamily) (n : ℕ) :
    (controlled W n)ᴴ*controlled W n=1 ∧
      controlled W n*(controlled W n)ᴴ=1 := by
  constructor
  · rw [controlled_star,controlled,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(closed_unitary (parent W n a)).1,Matrix.one_apply]
  · rw [controlled_star,controlled,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(closed_unitary (parent W n a)).2,Matrix.one_apply]






end
end PartVClosedStep
