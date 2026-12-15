module
public import PartVFullWindowForceResponse
public import ChallengeIV.IV5Bures
@[expose] public section

/-!
Derive the Fisher-like pairing FROM the momentum response. For a corner C,
the relevant second direction is i[C,P], not P itself. The force is first
the derivative pairing Tr(i[H,C] P); its Bures/SLD expression is a proved
identity. No interaction tensor, scalar coupling or conservation equation
is postulated here. The generated-corner application discharges C^2=C.

This fixed-observable identity is one part of the full conditional step.
It does not discard the event, inclusion or observable variations.
-/
namespace PartV6ForceFisherPairing
open BoundaryV2 ChallengeIV PartVFullWindowForceResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def momentumDirection (C P : Operator ι) : Operator ι :=
  Complex.I • (C*P-P*C)

def buresPair (C H K : Operator ι) : ℂ :=
  (1/2:ℂ)*(stateTangent H C*stateTangent K C).trace

def fisherPair (C H K : Operator ι) : ℂ :=
  let L := (2:ℂ) • stateTangent H C
  let N := (2:ℂ) • stateTangent K C
  (1/2:ℂ)*(C*(L*N+N*L)).trace

theorem tangent_supported (H C : Operator ι) (hC : C*C=C) :
    C*stateTangent H C+stateTangent H C*C=stateTangent H C :=
  pureCornerTangent_supported H C hC

theorem tangent_corner_zero (H C : Operator ι) (hC : C*C=C) :
    C*stateTangent H C*C=0 := by
  simp only [stateTangent,Matrix.mul_smul,Matrix.smul_mul]
  have he : C*(H*C-C*H)*C=0 := by
    calc
      _ = C*H*(C*C)-(C*C)*H*C := by noncomm_ring
      _ = 0 := by rw [hC]; simp
  rw [he,smul_zero]

omit [DecidableEq ι] in
theorem momentumDirection_hermitian (C P : Operator ι)
    (hC : C.IsHermitian) (hP : P.IsHermitian) :
    (momentumDirection C P).IsHermitian :=
  symmetryMomentumVelocity_hermitian hC hP

/-- The corner forces the off-diagonal part of momentum to be the
gradient paired with its unitary tangent. -/
theorem momentumDirection_tangent (C P : Operator ι) (hC : C*C=C) :
    stateTangent (momentumDirection C P) C =
      C*P+P*C-(2:ℂ) • (C*P*C) := by
  have he : (C*P-P*C)*C-C*(C*P-P*C)=
      (2:ℂ) • (C*P*C)-P*C-C*P := by
    calc
      _ = (2:ℂ) • (C*P*C)-P*(C*C)-(C*C)*P := by noncomm_ring; module
      _ = _ := by rw [hC]
  simp only [stateTangent,momentumDirection,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_sub,smul_smul,Complex.I_mul_I]
  rw [he]
  module

theorem tangent_momentum_pairing (C H P : Operator ι) (hC : C*C=C) :
    (stateTangent H C*stateTangent (momentumDirection C P) C).trace =
      (stateTangent H C*P).trace := by
  let D := stateTangent H C
  have hd : C*D+D*C=D := tangent_supported H C hC
  have hz : C*D*C=0 := tangent_corner_zero H C hC
  have htrace : (D*(C*P+P*C)).trace=(D*P).trace := by
    rw [Matrix.mul_add,Matrix.trace_add]
    have ht : (D*(P*C)).trace=(C*D*P).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (D*P) C
    rw [ht,← Matrix.mul_assoc,← Matrix.trace_add,← Matrix.add_mul,add_comm (D*C),hd]
  have hzero : (D*(C*P*C)).trace=0 := by
    calc
      _ = (C*D*C*P).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (D*C*P) C
      _ = 0 := by rw [hz]; simp
  rw [momentumDirection_tangent C P hC]
  change (D*(C*P+P*C-(2:ℂ) • (C*P*C))).trace=(D*P).trace
  rw [Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
    htrace,hzero]
  simp

/-- The response is derived before it is recognized as a metric pairing. -/
theorem force_equals_bures_pair (C H P : Operator ι) (hC : C*C=C) :
    fixedMomentumResponse C P H = 2*buresPair C H (momentumDirection C P) := by
  have ht : (stateTangent H C*P).trace=fixedMomentumResponse C P H :=
    tangent_pairing H C P
  rw [← ht,buresPair,tangent_momentum_pairing C H P hC]
  ring

theorem fisher_equals_four_bures (C H K : Operator ι) (hC : C*C=C) :
    fisherPair C H K=4*buresPair C H K :=
  pureCorner_quantumFisher_eq_four_bures H K C hC

theorem force_equals_fisher_pair (C H P : Operator ι) (hC : C*C=C) :
    fixedMomentumResponse C P H =
      (1/2:ℂ)*fisherPair C H (momentumDirection C P) := by
  rw [fisher_equals_four_bures C H _ hC,force_equals_bures_pair C H P hC]
  ring

omit [DecidableEq ι] in
theorem force_pairing_real (C H P : Operator ι)
    (hC : C.IsHermitian) (hH : H.IsHermitian) (hP : P.IsHermitian) :
    star (fixedMomentumResponse C P H)=fixedMomentumResponse C P H :=
  fixedMomentumResponse_real hC hP hH

/-- Actual generated corner, with no corner idempotence input. The
supplied H is a symmetry direction, not a fitted interaction tensor. -/
theorem generated_force_equals_fisher (W : WindowUnitaryFamily) (n : ℕ)
    (H P : Operator (Word n × Index)) :
    fixedMomentumResponse (PartVGeneratedState.state W n) P H =
      (1/2:ℂ)*fisherPair (PartVGeneratedState.state W n) H
        (momentumDirection (PartVGeneratedState.state W n) P) :=
  force_equals_fisher_pair _ _ _ (PartVGeneratedState.state_projector W n)











end
end PartV6ForceFisherPairing
