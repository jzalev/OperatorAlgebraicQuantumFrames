module
public import PartVSourcePropagation
@[expose] public section

/-! Extend the actual window recursion by an arbitrary finite spectator
operator algebra. This covers joint carrier operators and their correlations;
it does not replace the joint source by a window-only marginal. -/
namespace PartVJointCarrierTransport
open BoundaryV2 ChallengeIV PartVPropagation
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def jointColumn (W : WindowUnitaryFamily) (n : ℕ) :
    Matrix ((Word n × Index) × κ) (Index × κ) ℂ :=
  column W n ⊗ₖ (1:Operator κ)

theorem joint_isometry (W : WindowUnitaryFamily) (n : ℕ) :
    (jointColumn (κ:=κ) W n)ᴴ * jointColumn (κ:=κ) W n=1 := by
  simp only [jointColumn,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,column_isometry,one_mul,Matrix.one_kronecker_one]

def jointCoherent (W : WindowUnitaryFamily) (n : ℕ) (ρ : Operator (Index × κ)) :
    Operator ((Word n × Index) × κ) := jointColumn W n * ρ * (jointColumn W n)ᴴ

theorem joint_positive (W : WindowUnitaryFamily) (n : ℕ) (ρ : Operator (Index × κ))
    (hρ : ρ.PosSemidef) : (jointCoherent W n ρ).PosSemidef := by
  simpa only [jointCoherent,Matrix.conjTranspose_conjTranspose] using
    hρ.conjTranspose_mul_mul_same (jointColumn W n)ᴴ

theorem joint_recover (W : WindowUnitaryFamily) (n : ℕ) (ρ : Operator (Index × κ)) :
    (jointColumn W n)ᴴ * jointCoherent W n ρ * jointColumn W n=ρ := by
  unfold jointCoherent
  calc
    _ = ((jointColumn W n)ᴴ * jointColumn W n) * ρ *
      ((jointColumn W n)ᴴ * jointColumn W n) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [joint_isometry]; simp

theorem joint_trace (W : WindowUnitaryFamily) (n : ℕ) (ρ : Operator (Index × κ)) :
    (jointCoherent W n ρ).trace=ρ.trace := by
  rw [jointCoherent,Matrix.trace_mul_comm,← Matrix.mul_assoc,joint_isometry,one_mul]

theorem joint_rank (W : WindowUnitaryFamily) (n : ℕ) (ρ : Operator (Index × κ)) :
    (jointCoherent W n ρ).rank=ρ.rank := by
  apply le_antisymm
  · unfold jointCoherent
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hr := Matrix.rank_mul_le_right ((jointColumn (κ:=κ) W n)ᴴ)
      (jointCoherent W n ρ * jointColumn W n)
    have ht := Matrix.rank_mul_le_left (jointCoherent W n ρ) (jointColumn W n)
    rw [← Matrix.mul_assoc,joint_recover] at hr
    exact hr.trans ht

def jointSourceTag (W : WindowUnitaryFamily) (n : ℕ) (Q : Operator (Index × κ)) :=
  jointColumn W n * Q * (jointColumn W n)ᴴ

theorem joint_source_transport (W : WindowUnitaryFamily) (n : ℕ)
    (Q ρ : Operator (Index × κ)) :
    jointCoherent W n (Q*ρ*Q) =
      jointSourceTag W n Q * jointCoherent W n ρ * jointSourceTag W n Q := by
  let C : Matrix ((Word n × Index) × κ) (Index × κ) ℂ := jointColumn W n
  have hi : Cᴴ*C=1 := joint_isometry W n
  change C*(Q*ρ*Q)*Cᴴ=(C*Q*Cᴴ)*(C*ρ*Cᴴ)*(C*Q*Cᴴ)
  calc
    C*(Q*ρ*Q)*Cᴴ = C*Q*(Cᴴ*C)*ρ*(Cᴴ*C)*Q*Cᴴ := by
      simp only [hi,mul_one,Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Source and receiving event maps live at their respective stages.
The receiving event is exactly the origin, as in IV.5. -/
theorem joint_source_arrival (W : WindowUnitaryFamily) (n : ℕ)
    (xSource : Index × κ → EventPoint)
    (xReceiving : (Word n × Index) × κ → EventPoint)
    (q : EventPoint) (ρ : Operator (Index × κ)) :
    let Q := eventProjector xSource {q}
    let P := eventProjector xReceiving {0}
    P * jointCoherent W n (Q*ρ*Q) * P =
      P * jointSourceTag W n Q * jointCoherent W n ρ * jointSourceTag W n Q * P := by
  dsimp only
  rw [joint_source_transport]
  simp only [Matrix.mul_assoc]







end
end PartVJointCarrierTransport
