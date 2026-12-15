module
public import PartVActualSpectralForce
@[expose] public section

/-! Full force-response algebra on the actual closed window. The
generator is derived from the one parent, not supplied as an independent
interaction. Event projection and momentum-operator variations remain
explicit. This is an identity for computing the response; zero total
response for the actual local/incident operators is not a premise here.
-/
namespace PartVFullWindowForceResponse
open BoundaryV2 ChallengeIV PartVClosedWindowGenerator
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stateTangent (H rho : Operator ι) : Operator ι :=
  Complex.I • (H*rho-rho*H)

def observableTangent (P Pd M Md : Operator ι) : Operator ι :=
  Pd*M*P+P*Md*P+P*M*Pd

theorem tangent_pairing (H rho F : Operator ι) :
    (stateTangent H rho*F).trace=
      (rho*(Complex.I • (F*H-H*F))).trace := by
  have hc : ((H*rho)*F).trace=(rho*(F*H)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm H (rho*F),Matrix.mul_assoc]
  calc
    _ = Complex.I*(((H*rho)*F).trace-((rho*H)*F).trace) := by
      simp only [stateTangent,Matrix.smul_mul,Matrix.sub_mul,Matrix.trace_smul,
        Matrix.trace_sub,smul_eq_mul]
    _ = Complex.I*((rho*(F*H)).trace-(rho*(H*F)).trace) := by
      rw [hc,Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.mul_smul,Matrix.mul_sub,Matrix.trace_smul,Matrix.trace_sub,
        smul_eq_mul]

/-- Product rule for the actual event-weighted momentum pairing. It
includes changes of the density, event projection and momentum itself. -/
theorem full_event_response (H rho P Pd M Md : Operator ι) :
    (stateTangent H rho*(P*M*P)).trace+
      (rho*observableTangent P Pd M Md).trace=
      (rho*(Complex.I • ((P*M*P)*H-H*(P*M*P))+
        observableTangent P Pd M Md)).trace := by
  rw [tangent_pairing,Matrix.mul_add,Matrix.trace_add]

theorem three_observable_variations (rho P Pd M Md : Operator ι) :
    (rho*observableTangent P Pd M Md).trace=
      (rho*(Pd*M*P)).trace+(rho*(P*Md*P)).trace+(rho*(P*M*Pd)).trace := by
  simp only [observableTangent,Matrix.mul_add,Matrix.trace_add]

def parentResponse (H : M) (rho P Pd Q Qd : Operator (Fin 4 × Index)) : ℂ :=
  (rho*(Complex.I • ((P*Q*P)*effective H-effective H*(P*Q*P))+
    observableTangent P Pd Q Qd)).trace

/-- The full generator is the fixed closed-dilation transform of the
same H_win. All four branches are present before this event restriction. -/
theorem actual_parent_response (H : M)
    (rho P Pd Q Qd : Operator (Fin 4 × Index)) :
    (stateTangent (effective H) rho*(P*Q*P)).trace+
      (rho*observableTangent P Pd Q Qd).trace=
      parentResponse H rho P Pd Q Qd :=
  full_event_response _ _ _ _ _ _

/-- Coupling terms are applied to BOTH endpoint observables. Additivity
does not assert their sum is zero; that remains the application to prove. -/
theorem response_add_participants (H : M)
    (rho P Pd localM localMd incidentM incidentMd : Operator (Fin 4 × Index)) :
    parentResponse H rho P Pd (localM+incidentM) (localMd+incidentMd)=
      parentResponse H rho P Pd localM localMd+
      parentResponse H rho P Pd incidentM incidentMd := by
  have hs : Complex.I • ((P*(localM+incidentM)*P)*effective H-
      effective H*(P*(localM+incidentM)*P))+
      observableTangent P Pd (localM+incidentM) (localMd+incidentMd)=
      (Complex.I • ((P*localM*P)*effective H-effective H*(P*localM*P))+
        observableTangent P Pd localM localMd)+
      (Complex.I • ((P*incidentM*P)*effective H-effective H*(P*incidentM*P))+
        observableTangent P Pd incidentM incidentMd) := by
    simp only [observableTangent,Matrix.mul_add,Matrix.add_mul,smul_add,smul_sub]
    abel
  unfold parentResponse
  rw [hs]
  simp only [Matrix.mul_add,Matrix.trace_add]

/-- The actual density operator of an OPERATOR occurrence is one level
higher. The generator is the already derived two-sided lift, not the
underlying window matrix applied at the wrong level. -/
def parentOperatorResponse (H : M)
    (rho P Pd Q Qd : Superoperator (Fin 4 × Index)) : ℂ :=
  (rho*(Complex.I • ((P*Q*P)*onOperators H-onOperators H*(P*Q*P))+
    observableTangent P Pd Q Qd)).trace

theorem actual_operator_parent_response (H : M)
    (rho P Pd Q Qd : Superoperator (Fin 4 × Index)) :
    (stateTangent (onOperators H) rho*(P*Q*P)).trace+
      (rho*observableTangent P Pd Q Qd).trace=
      parentOperatorResponse H rho P Pd Q Qd :=
  full_event_response _ _ _ _ _ _

theorem operator_response_add_participants (H : M)
    (rho P Pd localM localMd incidentM incidentMd : Superoperator (Fin 4 × Index)) :
    parentOperatorResponse H rho P Pd (localM+incidentM) (localMd+incidentMd)=
      parentOperatorResponse H rho P Pd localM localMd+
      parentOperatorResponse H rho P Pd incidentM incidentMd := by
  have hs : Complex.I • ((P*(localM+incidentM)*P)*onOperators H-
      onOperators H*(P*(localM+incidentM)*P))+
      observableTangent P Pd (localM+incidentM) (localMd+incidentMd)=
      (Complex.I • ((P*localM*P)*onOperators H-onOperators H*(P*localM*P))+
        observableTangent P Pd localM localMd)+
      (Complex.I • ((P*incidentM*P)*onOperators H-onOperators H*(P*incidentM*P))+
        observableTangent P Pd incidentM incidentMd) := by
    simp only [observableTangent,Matrix.mul_add,Matrix.add_mul,smul_add,smul_sub]
    abel
  unfold parentOperatorResponse
  rw [hs]
  simp only [Matrix.mul_add,Matrix.trace_add]








end
end PartVFullWindowForceResponse
