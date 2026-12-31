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

end
end PalomarChallenge.Uniqueness.Joint
