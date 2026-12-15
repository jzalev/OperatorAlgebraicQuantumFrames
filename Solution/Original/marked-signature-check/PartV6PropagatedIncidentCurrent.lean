module
public import PartV6PropagatedMassForce
public import PartV6MatchedEventMomentum
@[expose] public section

/-!
The actual incident mass-root current is transported by the existing
shared-root operator action, with its full sector and mass spectrum.
The conditional temporal component is not held fixed. A receiving-event
selection is applied to both endpoints of the same occurrence.

This is the propagation contribution, not an assumption that interacting
defects preserve their individual mode or that local/incident totals cancel.
-/
namespace PartV6PropagatedIncidentCurrent
open BoundaryV2 ChallengeIV PartVPropagation PartVCarrierAdvance
open PartVActualCarrierAdvance PartVMomentumSourceMatch PartV6SpectralEventCurrent
open PartV6PropagatedMassForce PartVRegionalResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def carrierCurrent (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (v : ℝ) : EndM :=
  information W k r s d ell j (currentBlock (sourceParent W k r s ell) P v)

theorem current_linear_component (V : U4) (P : EndM) (v : ℝ) :
    currentBlock V P v=(v:ℂ) • currentBlock V P 1 := by
  simp only [currentBlock,Complex.ofReal_one,one_smul]

theorem carrier_linear_component (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (v : ℝ) :
    carrierCurrent W k r s d ell j P v=
      (v:ℂ) • carrierCurrent W k r s d ell j P 1 := by
  unfold carrierCurrent
  rw [current_linear_component _ _ v]
  simp only [information,adjointAction,Matrix.mul_smul,Matrix.smul_mul]

theorem carrier_current_step (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM) (v : ℝ) :
    carrierCurrent W k r s (d+1) ell (j,mu) P v=
      adjointAction (nextComparison W k d r j mu : EndM)
        (carrierCurrent W k r s d ell j P v) := by
  exact information_succ W k r s d ell j mu _

theorem carrier_current_hermitian (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (v : ℝ) :
    (carrierCurrent W k r s d ell j P v).IsHermitian := by
  change (adjointAction _ (currentBlock _ _ _)).IsHermitian
  have hh := (currentBlock_hermitian (sourceParent W k r s ell) P v).eq
  change (adjointAction _ _)ᴴ=adjointAction _ _
  simp only [adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hh,Matrix.mul_assoc]

theorem carrier_component_change (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM)
    (vm vp : ℝ) :
    adjointAction (nextComparison W k d r j mu : EndM)ᴴ
        (carrierCurrent W k r s (d+1) ell (j,mu) P vp)-
      carrierCurrent W k r s d ell j P vm=
        ((vp-vm:ℝ):ℂ) • carrierCurrent W k r s d ell j P 1 := by
  rw [carrier_current_step,carrier_linear_component _ _ _ _ _ _ _ _ vp,
    carrier_linear_component _ _ _ _ _ _ _ _ vm]
  have hu : IsMatrixUnitary (nextComparison W k d r j mu : EndM) :=
    Unitary.mem_iff.mp (nextComparison W k d r j mu).property
  have he := unitary_component_change _ hu
    (carrierCurrent W k r s d ell j P 1) 1 vm vp
  simp only [one_mul,adjointAction,Matrix.mul_smul,Matrix.smul_mul] at he ⊢
  exact he

/-- Both endpoint density operators are restricted by the same receiving
event. The displacement difference is an actual conditional input; this
identity does not replace its Bures/path derivation by a conservation law. -/
theorem receiving_event_change (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM)
    (vm vp : ℝ) (R Q : EndM) :
    let U := (nextComparison W k d r j mu : EndM)
    ((adjointAction U (Q*R*Q))*carrierCurrent W k r s (d+1) ell (j,mu) P vp).trace-
      ((Q*R*Q)*carrierCurrent W k r s d ell j P vm).trace=
        ((vp-vm:ℝ):ℂ)*((Q*R*Q)*carrierCurrent W k r s d ell j P 1).trace := by
  dsimp only
  rw [observable_change,carrier_component_change,Matrix.mul_smul,Matrix.trace_smul]
  rfl







end
end PartV6PropagatedIncidentCurrent
