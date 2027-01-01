module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.MeasuredLaw
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.ConditionalRecord
@[expose] public section
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion BoundaryV2.InheritedAction
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The closed ensemble, all four recording effects and D033–D034 at every grade.
The input includes the operation, including its complex blocks. No marked entry,
curvature, spectral value or coupling coefficient is included. -/
def ClosedMeasurement (V : ParentDirections) : Prop :=
  EnsembleOrigin V ∧
  (∀ k j μ, measurementEffect (V k j) μ = (V k j)ᴴ * pauliLine μ * V k j ∧
      (measurementEffect (V k j) μ).PosSemidef ∧ IsProjection (measurementEffect (V k j) μ)) ∧
  ∀ k j n, (Omega V k j n).PosSemidef ∧ (Omega V k j n).trace = 1 ∧
    (Omega V k j n).rank = 1 ∧ (∑ η, historyWeight V k j n η) = 1 ∧
    ∀ η : Word n, 0 ≤ historyWeight V k j n η ∧
      (∑ μ : Fin 4, historyWeight V k j (n+1) (η,μ)) = historyWeight V k j n η ∧
      omegaBlock V k j n η η = (historyWeight V k j n η : ℂ) • pauliLine 0 ∧
      (0 < historyWeight V k j n η → conditionalRecord V k j n η = pauliLine 0)

/-- Measurement follows from the compatible unitary parent construction.
The converse reads the parent unitarity carried by EnsembleOrigin. -/
theorem closed_measurement_iff (V : ParentDirections) : ClosedMeasurement V ↔ UnitaryDirections V := by
  constructor
  · rintro ⟨⟨hv,_⟩,_⟩
    exact hv
  · intro hv
    exact ⟨ensemble_origin V hv,fun k j => ((dilation_forces V hv).1 k j).2.2.1,
      conditional_measurement V hv⟩

/-- No predicate of the full D033 state history, all effects and all individual branch
operations decides the field identity on all closed measurements admitting ordered fits.
This uses the same generated states at every history, including all off-diagonal blocks.
The two coherent instruments differ. The theorem does not identify their columns. -/
theorem no_state_only_decision :
    ¬ ∃ Decide : ((k : ℕ) → Word k → (n : ℕ) → QState (Operator (Word n × WindowIndex))) →
      ((k : ℕ) → Word k → Fin 4 → WindowOperator) →
      ((k : ℕ) → Word k → (n : ℕ) → Word n → WindowOperator → WindowOperator) → Prop,
      ∀ (V : ParentDirections) (hv : UnitaryDirections V) (g : EventRepresentation),
        ClosedMeasurement V → Fits (columns V) V g →
        (Decide (recordState V hv) (fun k j => measurementEffect (V k j))
          (fun k j n η => adjointAction (continuation V k j n η)) ↔ FieldIdentity V g) := by
  rintro ⟨decide,h⟩
  let p : Arc := ⟨3/5,4/5,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨hr,he,ho,hfit,field,fail,_⟩ := recorded_state_separation p
  have good := (h _ (parent_unitary p) _ ((closed_measurement_iff _).mpr (parent_unitary p))
    (ExclusionChain.actual p)).mpr field
  apply fail
  apply (h _ (RelativePhase.unit p) _ ((closed_measurement_iff _).mpr (RelativePhase.unit p)) hfit).mp
  have r : recordState (RelativePhase.W p) (RelativePhase.unit p) = recordState (parent p) (parent_unitary p) :=
    funext fun k => funext fun j => funext (hr k j)
  have e : (fun k j => measurementEffect (RelativePhase.W p k j)) =
      (fun k j => measurementEffect (parent p k j)) := funext fun k => funext fun j => funext (he k j)
  have o : (fun k j n η => adjointAction (continuation (RelativePhase.W p) k j n η)) =
      (fun k j n η => adjointAction (continuation (parent p) k j n η)) :=
    funext fun k => funext fun j => funext fun n => funext fun η => funext (ho k j n η)
  rw [r,e,o]
  exact good

/-- The specific reflected family passes the dilation and ordered event fit but misses one
real amplitude. The original parent passes it. Only the original has unique ordered labels.
The reciprocal coordinate comparison is stated separately in reciprocal_decoding. -/
theorem amplitude_boundary (p : Arc) :
    let W := RelativePhase.W p
    ClosedMeasurement W ∧ Fits (columns W) W (RelativePhase.G p) ∧
    (∀ k j, let M := markedPauliCoordinates (W k j)
            (M 0 0).re = 1 ∧ (M 3 3).re = 1 ∧ 0 < (M 2 1).re ∧ 0 < (M 2 1).im ∧
            (M 1 2).re < 1 ∧ (markedPauliCoordinates (parent p k j) 1 2).re = 1) ∧
    (∀ k j, (∃! m, OrderedReading.Identifies (parent p) k j m) ∧
      ¬ (∃! m, OrderedReading.Identifies W k j m)) ∧
    ¬ Tested (fromDilation W) ∧ Tested (fromDilation (parent p)) := by
  intro W
  obtain ⟨_,fit,_⟩ := reflected_origin p
  obtain ⟨_,_,_,_,_,_,ok,fail,_⟩ := recorded_state_separation p
  have hm := ((dilation_test_iff _ (parent_unitary p)).mp ok).2
  refine ⟨(closed_measurement_iff _).mpr (RelativePhase.unit p),fit,?_,ordered_label_separation p,fail,ok⟩
  intro k j M
  obtain ⟨a,b,c,d,e⟩ := RelativePhase.other_entries p k j
  exact ⟨a,b,c,d,e,(hm k j).2.1⟩

end
end PalomarChallenge.Uniqueness.Joint
