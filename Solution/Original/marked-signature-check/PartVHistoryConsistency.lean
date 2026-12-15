module
public import PartVReceivingFrame
@[expose] public section

/-! The same closed refinement applies from any selected finite prefix.
This is an identity of the actual parent tree, not an independent law for
a remote observer or a chosen transition matrix. -/
namespace PartVHistoryConsistency
open BoundaryV2 ChallengeIV PartVPropagation PartVReceivingFrame
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def append (k n : ℕ) (j : Word k) (η : Word n) : Word (k+n) :=
  (splitWord k n).symm (j,η)

theorem append_zero (k : ℕ) (j : Word k) (η : Word 0) : append k 0 j η=j := rfl

theorem append_succ (k n : ℕ) (j : Word k) (η : Word n) (μ : Fin 4) :
    append k (n+1) j (η,μ)=(append k n j η,μ) := rfl

def rooted (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) : WindowUnitaryFamily where
  value := fun n η => W.value (k+n) (append k n j η)
  unitary := fun n η => W.unitary (k+n) (append k n j η)

theorem rooted_parent (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) (η : Word n) :
    parent (rooted W k j) n η=parent W (k+n) (append k n j η) := rfl

theorem path_append (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) (η : Word n) :
    path W (k+n) (append k n j η) = path (rooted W k j) n η * path W k j := by
  induction n with
  | zero => simp only [append_zero,path,one_mul,Nat.add_zero]
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    rw [append_succ]
    change branchStep (parent W (k+n) (append k n j η)) μ *
      path W (k+n) (append k n j η) =
        (branchStep (parent (rooted W k j) n η) μ * path (rooted W k j) n η) *
          path W k j
    rw [ih,rooted_parent]
    exact (Matrix.mul_assoc _ _ _).symm

/-- A selected prefix carries its actual unnormalized local operator into
the identical subsequent refinement. All suffix cross terms are kept. -/
theorem conditional_suffix_block (W : WindowUnitaryFamily) (k n : ℕ)
    (j : Word k) (η ξ : Word n) (ρ : M) :
    historyBlock W (k+n) ρ (append k n j η) (append k n j ξ) =
      historyBlock (rooted W k j) n (historyBlock W k ρ j j) η ξ := by
  simp only [historyBlock,path_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem conditional_suffix_density (W : WindowUnitaryFamily) (k n : ℕ)
    (j : Word k) (η ξ : Word n) (ρ : M) :
    historyDensity W (k+n) ρ (append k n j η) (append k n j ξ) =
      historyDensity (rooted W k j) n (historyBlock W k ρ j j) η ξ :=
  congrArg Matrix.trace (conditional_suffix_block W k n j η ξ ρ)

theorem prefix_projection_weight (W : WindowUnitaryFamily) (k n : ℕ)
    (j : Word k) (ρ : M) :
    (historyDensity (rooted W k j) (n+1) (historyBlock W k ρ j j)).trace =
      (historyBlock W k ρ j j).trace := history_trace _ _ _





end
end PartVHistoryConsistency
