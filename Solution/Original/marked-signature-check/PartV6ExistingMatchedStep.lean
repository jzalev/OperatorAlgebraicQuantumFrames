module
public import PartV6MatchedEventMomentum
public import PartV6ExistingMomentumMatch
@[expose] public section

/-!
Apply the complete conditional step to the unchanged earlier IV.5
momentum definition. Its event selector and temporal coefficient are
separate: the matched occurrence uses the receiving selector at BOTH
endpoints, while its incoming temporal component is still evaluated in
the incoming conditional snapshot.

The application is the previously verified canonical spatial inclusion.
No total momentum, source identity or conservation equation is an input.
-/
namespace PartV6ExistingMatchedStep
open BoundaryV2 ChallengeIV PartVOccurrenceProducts
open PartVRegionalCount PartVRegionalResponse PartVRegionalFourier
open PartV6SpectralEventCurrent PartV6ConditionalMomentumStep
open PartV6MatchedEventMomentum PartV6ExistingMomentumMatch
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def existingMatchedChange (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) : ℂ :=
  let V := completedParent W k L j mu
  let ap := a (k+1) (j,mu) L
  let am := incomingCoefficients a k L j mu
  let amNext := incomingCoefficients a k (L+1) j mu
  let apNext := a (k+1) (j,mu) (L+1)
  (spatialHistoryDensity L (afterDensity W k L j mu) Pp *
    existingMomentum L V Pp
      (fun eta => temporalDisplacement L ap apNext eta alpha) ap).trace -
  (spatialHistoryDensity L (incomingSource W k j L 1 mu) Pm *
    existingMomentum L V Pm
      (fun eta => temporalDisplacement L am amNext eta alpha) ap).trace

theorem existing_matched_current_change (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Pm Pp : Word L → EndM) (alpha : Fin 4) :
    existingMatchedChange W a k L j mu Pm Pp alpha =
      matchedChange W a k L j mu Pm Pp alpha {0} := by
  dsimp only [existingMatchedChange]
  rw [existingMomentum_pairing,existingMomentum_pairing]
  rfl

theorem existing_matched_current_pairing (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Pm Pp : Word L → EndM) (alpha : Fin 4) :
    existingMatchedChange W a k L j mu Pm Pp alpha =
      (selectedSource W a k L j mu {0} *
        (adjointAction (childComparison W k j L 1 mu :
          Operator (Word L × Copies Source 1))ᴴ
          (recordOperator (afterMomentum W a k L j mu Pp alpha)) -
            recordOperator (beforeMomentum W a k L j mu Pm alpha))).trace := by
  rw [existing_matched_current_change]
  exact matched_change_pairing W a k L j mu Pm Pp alpha {0}

/-- Separate calculation: the same old momentum formula evaluated at
each snapshot's own zero-event selection includes the selector change. -/
theorem existing_snapshot_current_change (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Pm Pp : Word L → EndM) (alpha : Fin 4) :
    let V := completedParent W k L j mu
    let ap := a (k+1) (j,mu) L
    let am := incomingCoefficients a k L j mu
    let amNext := incomingCoefficients a k (L+1) j mu
    let apNext := a (k+1) (j,mu) (L+1)
    (spatialHistoryDensity L (afterDensity W k L j mu) Pp *
      existingMomentum L V Pp
        (fun eta => temporalDisplacement L ap apNext eta alpha) ap).trace -
    (spatialHistoryDensity L (incomingSource W k j L 1 mu) Pm *
      existingMomentum L V Pm
        (fun eta => temporalDisplacement L am amNext eta alpha) am).trace =
      fullChange W a k L j mu Pm Pp alpha {0} {0} := by
  dsimp only
  rw [existingMomentum_pairing,existingMomentum_pairing]
  unfold fullChange beforeRegional afterRegional beforeMomentum afterMomentum
  change value _ _ _ _ - value _ _ _ _ = value _ _ _ _ - value _ _ _ _
  rw [incoming_coordinates]
  rfl




end
end PartV6ExistingMatchedStep
