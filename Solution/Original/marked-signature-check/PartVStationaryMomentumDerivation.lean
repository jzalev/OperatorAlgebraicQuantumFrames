module
public import PartVFullWindowForceResponse
@[expose] public section

/-! Apply the momentum commutator to the ONE stationary insertion
U-dagger U=I. Both factors are differentiated; no conserved total or
commutation with U is assumed. The two product contributions are not
defined as independent particle momenta. Their identification with the
four spectral endpoint sums in IV.5(iii) remains an application to prove.
-/
namespace PartVStationaryMomentumDerivation
open BoundaryV2 ChallengeIV PartVClosedWindowGenerator PartVSourceInclusion
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def momentumDerivation (P X : Operator ι) : Operator ι := P*X-X*P

theorem derivation_product (P A B : Operator ι) :
    momentumDerivation P (A*B)=momentumDerivation P A*B+A*momentumDerivation P B := by
  unfold momentumDerivation
  noncomm_ring

theorem insertion_balance (P U : Operator ι) (hU : Uᴴ*U=1) :
    momentumDerivation P Uᴴ*U+Uᴴ*momentumDerivation P U=0 := by
  rw [← derivation_product,hU]
  simp [momentumDerivation]

theorem forward_insertion_response (P U : Operator ι) (hU : Uᴴ*U=1) :
    Uᴴ*momentumDerivation P U=Uᴴ*P*U-P := by
  simp only [momentumDerivation,Matrix.mul_sub,← Matrix.mul_assoc,hU,Matrix.one_mul]

theorem inverse_insertion_response (P U : Operator ι) (hU : Uᴴ*U=1) :
    momentumDerivation P Uᴴ*U=P-Uᴴ*P*U := by
  simp only [momentumDerivation,Matrix.sub_mul,Matrix.mul_assoc,hU,Matrix.mul_one]

theorem insertion_event_balance (P U rho Q : Operator ι) (hU : Uᴴ*U=1) :
    (rho*Q*(momentumDerivation P Uᴴ*U)*Q).trace+
      (rho*Q*(Uᴴ*momentumDerivation P U)*Q).trace=0 := by
  rw [← Matrix.trace_add,← Matrix.add_mul,← Matrix.mul_add,insertion_balance P U hU]
  simp

/-- First-order terms of the same inverse and forward factors at I. -/
theorem generator_balance (P H : Operator ι) :
    momentumDerivation P ((-Complex.I) • H)+momentumDerivation P (Complex.I • H)=0 := by
  rw [show (-Complex.I) • H= -(Complex.I • H) from neg_smul Complex.I H]
  simp only [momentumDerivation,Matrix.mul_neg,Matrix.neg_mul]
  abel

/-- Exact finite product rule for the existing paired comparison. The
three terms include changes of BOTH occurrence/frame inclusions. -/
theorem paired_finite_change {a b κ : Type*}
    [Fintype a] [Fintype b] [Fintype κ]
    (PhiPlus0 PhiPlus1 : Matrix κ a ℂ) (R0 R1 : Operator κ)
    (PhiMinus0 PhiMinus1 : Matrix κ b ℂ) :
    PhiPlus1ᴴ*R1*PhiMinus1-PhiPlus0ᴴ*R0*PhiMinus0=
      (PhiPlus1ᴴ-PhiPlus0ᴴ)*R1*PhiMinus1+
      PhiPlus0ᴴ*(R1-R0)*PhiMinus1+
      PhiPlus0ᴴ*R0*(PhiMinus1-PhiMinus0) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem actual_closed_unitary (V : U4) : IsMatrixUnitary (closed V) := by
  constructor
  · simp only [closed,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc fixedFrameᴴ fixedFrame,fixedFrame_unitary.1,Matrix.one_mul,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,(unitary_eqs V).1,Matrix.one_mul,Matrix.one_kronecker_one]
  · simp only [closed,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_assoc ((1:Operator (Fin 4)) ⊗ₖ (V:M))
        ((1:Operator (Fin 4)) ⊗ₖ (V:M)ᴴ),
      ← Matrix.mul_kronecker_mul,(unitary_eqs V).2,Matrix.one_mul,Matrix.one_kronecker_one,
      fixedFrame_unitary.2]

theorem actual_operator_insertion (V : U4) (P : Superoperator (Fin 4 × Index)) :
    momentumDerivation P (operatorLift (closed V))ᴴ*operatorLift (closed V)+
      (operatorLift (closed V))ᴴ*momentumDerivation P (operatorLift (closed V))=0 :=
  insertion_balance _ _ (operatorLift_gram _ (actual_closed_unitary V).1)

theorem actual_operator_event_balance (V : U4)
    (P rho Q : Superoperator (Fin 4 × Index)) :
    (rho*Q*(momentumDerivation P (operatorLift (closed V))ᴴ*
      operatorLift (closed V))*Q).trace+
      (rho*Q*((operatorLift (closed V))ᴴ*momentumDerivation P
        (operatorLift (closed V)))*Q).trace=0 :=
  insertion_event_balance _ _ _ _ (operatorLift_gram _ (actual_closed_unitary V).1)

theorem actual_operator_generator_balance (P : Superoperator (Fin 4 × Index)) (H : M) :
    momentumDerivation P ((-Complex.I) • onOperators H)+
      momentumDerivation P (Complex.I • onOperators H)=0 :=
  generator_balance _ _











end
end PartVStationaryMomentumDerivation
