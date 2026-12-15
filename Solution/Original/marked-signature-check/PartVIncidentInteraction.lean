module
public import PartVInteractionSequence
@[expose] public section

/-! The interaction at the receiving origin uses the same occurrence on
both sides. Its incoming event filter is the receiving origin expressed
on the matched suffix, not the earlier frame's separate origin. -/
namespace PartVIncidentInteraction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVCarrierHistory PartVInteractionBalance PartVInteractionApplication
open PartVCompleteTypeResolution
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem origin_commutes (x : σ → EventPoint) (U : Operator κ) :
    zeroEvent x*liftCarrier U=liftCarrier U*zeroEvent x := by
  rw [zeroEvent_eq_history_tensor,liftCarrier,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

def incidentIncoming (R : Operator (Fin 4 × (σ × κ))) (μ : Fin 4)
    (x : σ → EventPoint) : Operator (σ × κ) :=
  zeroEvent x*recordBlock R μ μ*zeroEvent x

theorem incident_comparison (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    incidentChild R U V μ x=
      adjointAction (liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ)))
        (incidentIncoming R μ x) := by
  rw [incidentChild,childDescription_eq_ordered]
  let T := liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ))
  have hc : zeroEvent x*T=T*zeroEvent x := origin_commutes x _
  have hs : (zeroEvent (κ:=κ) x)ᴴ=zeroEvent x := eventProjector_selfadjoint _ _
  have hd : Tᴴ*zeroEvent x=zeroEvent x*Tᴴ := by
    have he := congrArg Matrix.conjTranspose hc
    simpa only [Matrix.conjTranspose_mul,hs] using he
  change zeroEvent x*(T*recordBlock R μ μ*Tᴴ)*zeroEvent x=
    T*(zeroEvent x*recordBlock R μ μ*zeroEvent x)*Tᴴ
  calc
    _ = (zeroEvent x*T)*recordBlock R μ μ*(Tᴴ*zeroEvent x) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc,hd]; simp only [Matrix.mul_assoc]

theorem incident_trace (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    (incidentChild R U V μ x).trace=(incidentIncoming R μ x).trace := by
  rw [incident_comparison]
  apply trace_adjointAction
  have h := liftCarrier_unitary (σ:=σ) (V*U)
  exact h.1

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (A : StarSubalgebra ℂ EndM) (m : ℕ) :
    DecidableEq (Copies (CompleteSector A) m) := copiesDecidableEq _ m

theorem actual_incident_positive
    (A₀ : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (μ : Fin 4) (x : Word L → EventPoint) :
    (incidentIncoming (PartVActualSourceState.retainedContribution
      A₀ W h ell k j L m F G) μ x).PosSemidef := by
  have hp := (PartVActualSourceState.retainedContribution_positive
    A₀ W h ell k j L m F G).submatrix (fun p => (μ,p))
  have hs : (zeroEvent (κ:=Copies FullRecord m) x)ᴴ=zeroEvent x :=
    eventProjector_selfadjoint _ _
  simpa only [incidentIncoming,recordBlock,hs] using
    hp.conjTranspose_mul_mul_same (zeroEvent (κ:=Copies FullRecord m) x)

theorem actual_incident_count_balance
    (A₀ AMinus APlus : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (cMinus : CompleteSector AMinus) (cPlus : CompleteSector APlus)
    (x : Word L → EventPoint) :
    let S := PartVActualSourceState.retainedContribution A₀ W h ell k j L m F G
    let R := incidentIncoming S μ x
    let U := PartVCarrierHistory.liftCarrier
      (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    let VMinus := PartVPropagation.parent W k j
    let VPlus := PartVPropagation.parent W (k+1) (j,μ)
    let P := tagged (ι:=Word L) (occurrenceResolution AMinus VMinus m)
      (occurrence_support AMinus VMinus m)
    let Q := tagged (ι:=Word L) (occurrenceResolution APlus VPlus m)
      (occurrence_support APlus VPlus m)
    let nMinus := fun z => occurrenceWeight AMinus VMinus cMinus m z.2
    let nPlus := fun z => occurrenceWeight APlus VPlus cPlus m z.2
    (incidentChild S 1 (H μ*star G) μ x*
      recordOperator (fun _ => representedCount APlus VPlus cPlus m)).trace-
      (R*recordOperator (fun _ => representedCount AMinus VMinus cMinus m)).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  rw [incident_comparison]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  have ht := density_weighted_balance
    (tagged (ι:=Word L) (occurrenceResolution AMinus (PartVPropagation.parent W k j) m)
      (occurrence_support AMinus (PartVPropagation.parent W k j) m))
    (tagged (ι:=Word L) (occurrenceResolution APlus (PartVPropagation.parent W (k+1) (j,μ)) m)
      (occurrence_support APlus (PartVPropagation.parent W (k+1) (j,μ)) m))
    rfl rfl (carrierUnitary L m G H μ)
    (incidentIncoming (PartVActualSourceState.retainedContribution A₀ W h ell k j L m F G) μ x)
    (fun z => (1:ℂ)*occurrenceWeight AMinus (PartVPropagation.parent W k j) cMinus m z.2)
    (fun z => (1:ℂ)*occurrenceWeight APlus (PartVPropagation.parent W (k+1) (j,μ)) cPlus m z.2)
  rw [tagged_weighted
      (occurrenceResolution APlus (PartVPropagation.parent W (k+1) (j,μ)) m)
      (occurrence_support APlus (PartVPropagation.parent W (k+1) (j,μ)) m)
      (occurrenceWeight APlus (PartVPropagation.parent W (k+1) (j,μ)) cPlus m)
      (fun _ : Word L => (1:ℂ)),
    tagged_weighted
      (occurrenceResolution AMinus (PartVPropagation.parent W k j) m)
      (occurrence_support AMinus (PartVPropagation.parent W k j) m)
      (occurrenceWeight AMinus (PartVPropagation.parent W k j) cMinus m)
      (fun _ : Word L => (1:ℂ)),
    occurrence_count_spectral,occurrence_count_spectral] at ht
  simpa only [one_smul,one_mul,carrierUnitary] using ht





end
end PartVIncidentInteraction
