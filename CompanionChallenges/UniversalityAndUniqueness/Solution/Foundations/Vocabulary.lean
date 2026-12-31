module
public import Solution.MeasuredIntervals
public import Solution.WindowGeometry
public import Solution.WindowExhaustion
public import Solution.ExclusionChain
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# Recording columns, event probes and path consistency
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft Part9Draft.ArcFamily Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry MeasuredIntervals AdmissionAudit
noncomputable section
set_option autoImplicit false

/-- Compare unitary parents and ordered readings on the same complete column. -/
def Matches (C : Column) (W : ParentDirections × EventRepresentation) : Prop :=
  UnitaryDirections W.1 ∧ (∀ k j, closedColumn (W.1 k j) = C) ∧ Reads C W.2

/-- Ask whether a stationary column forces the same joint law on every admitted
chain. -/
def RecordedJointLaw : Prop :=
  ∀ C : Column, (∃ p : Arc, column p = C) →
    (∃! W, Matches C W) ∧
    ∀ W, Matches C W →
      OnEveryChain W.1 W.2 (leafScalar W.2 0 () 0 ()) ∧
      ∀ k j L η (a κ : ℝ),
        (leafRicci W.2 k j L η - (a * leafScalar W.2 k j L η) • leafMetric W.2 k j L η =
          κ • leafSource W.1 W.2 k j L η ↔ a = 1/2 ∧ κ = 1)

end
end PalomarChallenge.Uniqueness

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {L : ℕ}

/-- Compare tensor records at every positive-weight event using the same normalized
joint state on both sides. Quantifying over all probes permits recovery of
individual labels even at a common event. -/
def AgreeOnEvents (x : EventQuery L) (F G : Word L → EventMatrix) : Prop :=
  ∀ (m : ℕ) (ρ : Operator (Word L × Copies SourceIndex m)), ρ.PosSemidef → ρ.trace = 1 →
  ∀ p : EventPoint, 0 < (eventWeight L m ρ x {p}).re → ∀ α β : Fin 4,
    snapshotValue L m ρ x (fun η => (F η α β : ℂ)) p =
    snapshotValue L m ρ x (fun η => (G η α β : ℂ)) p

end
end PalomarChallenge.Uniqueness

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable (P : (k : ℕ) → Word k → Arc)

/-- Select the parent prescribed by each history’s measured parameter. -/
def rowParents : ParentDirections := fun k j => parent (P k j) k j

/-- Assemble the measured transports and tangents in one rooted geometry. -/
def rowGeometry : EventRepresentation :=
  rootedRepresentation (fun k j => transport (P k j)) (fun k j => tangent (P k j))

/-- Compare the successive child action with the measured tangent loop at every
history and pair of letters. The test uses only the parameter table, so it can
precede the field equation. -/
def LoopTest : Prop :=
  ∀ k j μ ν v,
    act (barred (successiveWindowLoop (rowParents P) k j μ ν)) (tangent (P k j) v) =
    tangent (P k j) (tangentLoop (rowGeometry P) k j μ ν *ᵥ v)

open WindowExhaustion

/-- Extract one diagonal block at an inherited address before proving
factorization. -/
def sampledWindow (k : ℕ) (M : Superoperator (FrameIndex (k+1))) (z : Address k) :
    WindowOperator := fun a b => PalomarChallenge.tensorCoordinates k M (z,a) (z,b)


end
end PalomarChallenge.Uniqueness
