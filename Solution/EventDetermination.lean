module
public import Solution.FrameReadings
public import Solution.ZeroCompression
public import Solution.RootVariation
@[expose] public section

/-!
## G025–G029. From the recording operators to the conditional field equation

The G025 update subtracts an existing displacement. It cannot provide its
own initial values. The exhibited realization uses the four unit Pauli
columns at every local frame. The equation for the C028 effects fixes
those columns on the full input space, including outcomes of zero weight
in one state. For every suffix, the ν component is (1 − δν)/2 where
δν is the change in tree distance to that leaf on taking branch ν.
The remaining displacement depends on the suffix and its transports.
This does not assign unit length to a particle trajectory.

The ordered axes are read in fixed Pauli representatives as in S.III.3(ii).
Uniqueness below compares realizations obeying both readings, with equal
coherent recording columns. It does not assert uniqueness for the update
alone, for an arbitrary choice of axes, or for equal Born probabilities.

In S.III.2 multiple histories can contribute to the same event. In the
constructed family, σₜ followed by σ_z and the reverse order have the same
position. Equality of positions makes no claim about the weights of the
histories. Projection and unnormalized pushforward apply to every region.
Pointwise conditioning and the reduced Einstein equation require positive
event weight. The incident carrier comparison of S.V.7 is a separate test.
-/

namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft ArcFamily
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- C028 and S.III.3(ii,vi). Reproduce all four effects on the input space. In fixed Pauli
representatives, read the ordered tangent axes from the parent matrix entry (y,x). -/
def EventReading (V : ParentDirections) (g : EventRepresentation) : Prop :=
  (∀ k j i, (∑ μ, (g.events k j 1 ((),μ) i : ℂ) • measurementEffect (V k j) μ) = measurementEffect (V k j) i) ∧
  ∀ k j v, let P := fun i l => ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft l)ᴴ * pauliLine l)
           let z := Matrix.trace (P ⟨1,by decide⟩ ⟨2,by decide⟩ * V k j)
           let B := ![pauliLine ⟨0,by decide⟩, P ⟨0,by decide⟩ ⟨3,by decide⟩ + P ⟨3,by decide⟩ ⟨0,by decide⟩, (-Complex.I) • P ⟨0,by decide⟩ ⟨3,by decide⟩ + Complex.I • P ⟨3,by decide⟩ ⟨0,by decide⟩,
             (-1/(z.im : ℂ)) • pauliLine ⟨0,by decide⟩ + ((z.re : ℂ)/z.im) • pauliLine ⟨3,by decide⟩]
           g.tangent k j v = ∑ i, (v i : ℂ) • B i
/-- G025–G029. The same coherent columns determine the labelled intervals under EventReading.
The event map identifies distinct labels. Its pushforward uses the given state, including at zero weight. -/
def DeterminesEvents (V : ParentDirections) (g : EventRepresentation) : Prop :=
  EventReading V g ∧
  (∀ k j μ, g.events k j 1 ((),μ) = Pi.single μ 1) ∧
  (∀ k j n μ (η : Word n), g.events k j (n+1) (firstWord n μ η) = Pi.single μ 1 + (g.transport k j μ)⁻¹ *ᵥ g.events (k+1) (j,μ) n η) ∧
  (∀ W h, UnitaryDirections W → (∀ k j, closedColumn (W k j) = closedColumn (V k j)) → RealizesGeometry W h → EventReading W h →
    W = V ∧ h = g ∧ geometricIntervalComponents h = geometricIntervalComponents g) ∧
  (g.events 0 () 2 (((),⟨0,by decide⟩),⟨3,by decide⟩) = g.events 0 () 2 (((),⟨3,by decide⟩),⟨0,by decide⟩)) ∧
  ∀ k j L m (ρ : Operator (Word L × Copies SourceIndex m)),
    let x := g.events k j L
    (∀ M, eventProjection L x M = ∑ η : Word L, if x η ∈ M then E η η else 0) ∧
    (∀ o M, eventNumerator L m ρ x o M = eventPushforward L x (fun η => Matrix.trace (ρ * Part9Draft.recordLift L m (E η η)) * o η) M) ∧
    ∀ p, ρ.PosSemidef → 0 < (eventWeight L m ρ x {p}).re →
      (∀ o, ∃! z : ℂ, eventWeight L m ρ x {p} * z = eventNumerator L m ρ x o {p}) ∧
      ∀ α β, reducedRicci g k j L m ρ p α β - reducedScalar g k j L m ρ p / ((2 : ℕ) : ℝ) * reducedMetric g k j L m ρ p α β =
        ((sourceNormalization : ℂ) * snapshotValue L m ρ x (fun η => (leafSource V g k j L η α β : ℂ)) p).re

/-- For this family both operator readings hold. They are conclusions for
the exhibited realization and explicit conditions on any competitor. -/
theorem determination_for_arc (p : Arc) (hf : FieldIdentity (parent p) (geometry p)) :
    DeterminesEvents (parent p) (geometry p) := by
  have actual := ExclusionChain.actual p
  have hg := actual.geometry
  have hu : ∀ k j μ, (geometry p).events k j 1 ((),μ) = Pi.single μ 1 := by
    intro k j μ
    exact (RecordGeometry.reproduces_iff (actual.unitary k j) _).mp (actual.readings k j) μ
  refine ⟨⟨actual.readings, actual.axes⟩, hu, ?_, ?_, (RootVariation.distinguishes p).1, ?_⟩
  · intro k j n μ η
    rw [FrameReadings.continuation_reading actual.unitary hg actual.spectrum,
        RecordGeometry.definite_indicator]
  · intro W h hw hcol hh hread
    have fit : ExclusionChain.Fits (ExclusionChain.columns (parent p)) W h :=
      ⟨hw, funext fun k => funext (hcol k), hh, hread.1, hread.2⟩
    obtain ⟨hW, he⟩ := ExclusionChain.unique fit actual
    exact ⟨hW, he, congrArg geometricIntervalComponents he⟩
  · intro k j L m ρ
    refine ⟨fun M => (event_projector L _ M).1, fun o M => event_pushforward L m ρ _ o M, ?_⟩
    intro q hρ hq
    refine ⟨fun o => (snapshot_unique L m ρ _ o q hq).2, ?_⟩
    intro α β
    have h1 := (reduced_geometry _ _ hg k j L m ρ hρ q hq).2 α β
    have h2 := (field_pushforward _ _ hf k j L m ρ α β).2.2 q
    exact h1.symm.trans (congrArg Complex.re h2)

end
end PalomarChallenge.GaugeStatements
