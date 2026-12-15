module
public import PartV6RecordedMomentum
public import PartVStationaryMomentumDerivation
@[expose] public section

/-!
The window identity, with the unitary child windows kept distinct
from the four rank-one dilation blocks. The identity is then contracted
with the mass-root current calculated from the recorded samples.

The full-record current formula below is not defined as an arbitrary
transport of an incoming momentum. Its equality to that representation
was proved in recorded_sector_current from actual_recorded_quadratic.
All coherent branch blocks are retained.

Scope: this proves preservation of one intrinsic current under its actual
dilation representation. Identifying the separately specified local and
incident endpoint sums with this complete expression remains necessary.
No snapshot-coordinate equality, conserved-total premise, or geometric
regular-simplex assertion is introduced.
-/
namespace PartV6WindowIdentityBalance
open BoundaryV2 ChallengeIV PartVPropagation PartVSourceInclusion
open PartVOccurrenceProducts PartVSourcePauliFrame PartV6RecordedMomentum
open PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem parent_identity (V : U4) :
    (V : M)*(1 : M)*(V : M)ᴴ=1 := by
  rw [Matrix.mul_one,(unitary_eqs V).2]

theorem child_identity (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) :
    derivedChildWindow W k j mu*(1 : M)*(derivedChildWindow W k j mu)ᴴ=1 := by
  rw [Matrix.mul_one]
  exact (derivedChildWindow_unitary W k j mu).2

/-- Four effects together equal the incoming window unit. Individual
branchStep matrices are not being asserted to be unitary. -/
theorem four_branch_identity (V : U4) :
    (∑ mu : Fin 4, (branchStep V mu)ᴴ*branchStep V mu)=1 :=
  one_step_complete V

theorem four_branch_balance (V : U4) :
    (∑ mu : Fin 4, (branchStep V mu)ᴴ*branchStep V mu)-(1 : M)=0 := by
  rw [four_branch_identity,sub_self]

theorem four_branch_trace (V : U4) (R : M) :
    (∑ mu : Fin 4, (branchStep V mu*R*(branchStep V mu)ᴴ).trace)=R.trace := by
  have he (mu : Fin 4) :
      (branchStep V mu*R*(branchStep V mu)ᴴ).trace=
        (R*((branchStep V mu)ᴴ*branchStep V mu)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (branchStep V mu)
      (R*(branchStep V mu)ᴴ)
  simp_rw [he]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,four_branch_identity,Matrix.mul_one]

theorem complete_closed_identity (V : U4) :
    PartVClosedWindowGenerator.closed V*(1 : Operator (Fin 4 × Index))*
      (PartVClosedWindowGenerator.closed V)ᴴ=1 := by
  rw [Matrix.mul_one]
  exact (PartVStationaryMomentumDerivation.actual_closed_unitary V).2

/-- The actual mass-weighted recorded expression contracts to the existing
intrinsic current, not merely to the unweighted identity. -/
theorem recorded_current_pullback (V : U4) (P : EndM) (v : ℝ) :
    (pauliInclusion V)ᴴ*
      ((representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*
        representedSector V P)*pauliInclusion V=currentBlock V P v := by
  rw [recorded_sector_current]
  calc
    _ = ((pauliInclusion V)ᴴ*pauliInclusion V)*currentBlock V P v*
          ((pauliInclusion V)ᴴ*pauliInclusion V) := by
      simp only [representedCurrent,Matrix.mul_assoc]
    _ = _ := by rw [pauliInclusion_gram,Matrix.one_mul,Matrix.mul_one]

/-- An arbitrary input operator is used on both sides. No independent
outgoing density operator or discarded off-diagonal blocks are supplied. -/
theorem recorded_current_trace (V : U4) (P R : EndM) (v : ℝ) :
    ((pauliInclusion V*R*(pauliInclusion V)ᴴ)*
      ((representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*
        representedSector V P)).trace=(R*currentBlock V P v).trace := by
  calc
    _ = (R*((pauliInclusion V)ᴴ*
        ((representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*
          representedSector V P)*pauliInclusion V)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (pauliInclusion V)
        (R*(pauliInclusion V)ᴴ*
          ((representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*
            representedSector V P))
    _ = _ := by rw [recorded_current_pullback]

theorem recorded_current_balance (V : U4) (P R : EndM) (v : ℝ) :
    ((pauliInclusion V*R*(pauliInclusion V)ᴴ)*
      ((representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*
        representedSector V P)).trace-(R*currentBlock V P v).trace=0 := by
  rw [recorded_current_trace,sub_self]










end
end PartV6WindowIdentityBalance
