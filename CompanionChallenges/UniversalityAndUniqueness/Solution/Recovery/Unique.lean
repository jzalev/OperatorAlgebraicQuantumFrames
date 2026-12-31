module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.Graph
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.WindowSlices
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.MarkedTest
@[expose] public section

/-!
# From one ordered realization to all competitors

Only the exhibited realization is tested for membership in the measured arc.
Competitors enter through the original table, ordering and event tests.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- C4. The lifted responses fix every parent when the window slices span.
The original rigidity theorem for any common complete column table then fixes
the geometry. The two competitors need no prescribed arc parameter. -/
theorem pair_unique_of_window_span {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (W U : ParentDirections × EventRepresentation)
    (hw : FitsResponses X Y W) (hu : FitsResponses X Y U) : U = W := by
  have eq : U.1 = W.1 := by
    funext k j
    exact window_eq_of_span k (X k j) (hx k j) _ _
      ((hu.1 k j).trans (hw.1 k j).symm)
  have hf : Fits (columns W.1) U.1 U.2 := by rw [← eq]; exact hu.2
  exact Prod.ext eq (ExclusionChain.unique hf hw.2).2

/-- F2. Once any ordered realization fits the data, four-dimensional window
span and the original event probes force the entire image of every passing
law to be the same singleton. This holds outside the chosen arc as well. -/
theorem one_fit_forces_output {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (W : ParentDirections × EventRepresentation) (hw : FitsResponses X Y W) :
    ∀ Law : (ParentDirections × EventRepresentation) →
      ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop,
      ((∃ U F, Law U F) ∧ ∀ U F, Law U F → PassesReadout X Y U F) ↔
      (∀ U F, Law U F ↔ U = W ∧ F = leafSource W.1 W.2) :=
  (exclusion_iff_pair_unique X Y W hw).mp (fun U => pair_unique_of_window_span X Y hx W U hw)

/-- C3–C4. For an actual ordered fit passing the four-entry test, the parameter
table is recovered uniquely. The loop condition follows from the fit and is
not a separate premise in this direction. -/
theorem marked_fit_recovers_loop (W : ParentDirections × EventRepresentation)
    (h : Fits (columns W.1) W.1 W.2) (hm : ∀ k j, MarkedTest (W.1 k j)) :
    ∃! P : (k : ℕ) → Word k → Arc,
      (∀ k j, columns W.1 k j = column (P k j)) ∧ LoopTest P := by
  choose P hp using fun k j => ((marked_test_iff _ (h.unitary k j)).mp (hm k j)).exists
  have ec : columns W.1 = columns (rowParents P) := by
    funext k j
    exact hp k j
  have hc : Fits (columns (rowParents P)) W.1 W.2 := by rw [← ec]; exact h
  refine ⟨P,⟨hp,loop_of_fit P hc⟩,?_⟩
  intro Q hq
  funext k j
  exact parameter_unique ((hq.1 k j).symm.trans (hp k j))

/-- D–F. Apply the marked test to one exhibited fit only. It supplies the
field identity, canonical decomposition, marked action and generator tests
and both coefficients at every label. Every passing rival, with no arc or
field condition on that rival, gives this same pair and Einstein record. -/
theorem one_marked_fit_excludes {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (W : ParentDirections × EventRepresentation) (hw : FitsResponses X Y W)
    (hm : ∀ k j, MarkedTest (W.1 k j)) :
    FieldIdentity W.1 W.2 ∧ CanonicalDefectDecomposition W.1 ∧
    Matched.DetectsAction W.1 ∧ Moving.DetectsGenerators W.1 ∧
    (∀ k j L (a κ : Word L → ℝ),
      AgreeOnEvents (W.2.events k j L)
        (fun η => leafRicci W.2 k j L η -
          (a η * leafScalar W.2 k j L η) • leafMetric W.2 k j L η)
        (fun η => κ η • leafSource W.1 W.2 k j L η) ↔
      ∀ η, a η = 1/2 ∧ κ η = 1) ∧
    ∀ Law : (ParentDirections × EventRepresentation) →
      ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop,
      ((∃ U F, Law U F) ∧ ∀ U F, Law U F → PassesReadout X Y U F) ↔
      (∀ U F, Law U F ↔ U = W ∧ F = leafEinstein W.2) := by
  obtain ⟨P,⟨hp,_⟩,_⟩ := marked_fit_recovers_loop W hw.2 hm
  obtain ⟨hf,hd,ha,hg,hc⟩ := variable_joint_law hw.2 (fun k j => ⟨P k j,hp k j⟩)
  have e : leafSource W.1 W.2 = leafEinstein W.2 := by
    funext k j L η
    simpa only [sourceNormalization_eq_one,one_smul] using (hf.2 k j L η).symm
  refine ⟨hf,hd,ha,hg,hc,?_⟩
  rw [← e]
  exact one_fit_forces_output X Y hx W hw

end
end PalomarChallenge.Uniqueness
