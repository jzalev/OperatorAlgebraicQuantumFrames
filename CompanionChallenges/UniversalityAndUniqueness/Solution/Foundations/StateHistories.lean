module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Prior
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Vocabulary
public import Solution.TransitionLift
public import PartIIIV2
public import PartVPositiveTensor
@[expose] public section

/-!
# Quantum-state transitions and the uniqueness of the coupled output

The representation proof starts with a normalized positive functional on a unital
complex star algebra. A history records the state after each input word.
The coupled proof compares arbitrary laws by all outputs they permit for the
same measured data. These include the images of PDE solution sets.

StateInput.lean contains the initial-state characterization and the
candidate-law equivalence. Forward.lean derives the comparison from
the responses. Exclusion.lean proves the output criterion.

## Which declarations are being checked?

Prior.lean imports the original declarations at commit
960096871e589aa2a0d13309dfb74c1b2f01fb5b. Each prior target retains
its own statement. The four results here specialize
the earlier library to quantum states and families of record densities.

## A. What arbitrary means in the earlier commit

* ResponseHistory.Machine.quotient_forced, successor_forced,
  fixed_update_iff, stable_iff_complete, stimulus_iff and arbitrary_history_iff
  test deterministic descent. Equality of visible states must survive each
  input for a unique visible answer after every word.
* ResponseHistory.canonical_unique, Machine.minimal_iff and representation
  start with any answer type and any function on words. The unique map
  compares reachable separated realizations of the same answers.
  ResidualSpan.forced, optimal, finite_iff, Presentation.canonical_equiv,
  minimal_iff and isomorphism_unique address linear presentations.
* TransitionLift.unique_lift, unique_response_matrix, unique_state_matrix,
  record_split, weighted_composition, total_iff and canonical_formal_update
  control the formal label space. relations_iff_linear, superoperator_iff,
  transition_units_iff, unique_superoperator_iff, arbitrary_outside,
  history_superoperator_iff, visible_history_iff and canonical_tables_iff
  decide what descends through an encoding. state_unitary_iff and
  reversible_completion treat reversibility at their stated domains.
* PartVPositiveTensor.positive_gram and the ClosedGlobalSnapshot trace
  theorem supply density_snapshot_iff. The prior representation and formal
  update theorems apply to these densities in density_history_representation.
  OAQF.Assembly.retraction and unique_record_iff_unit_expectation give
  record_history_iff. The trace test is explicit for each history.

## B. Which structure is determined at a refinement?

* BoundaryV2.OrbitUniqueness.match_iff, compares_iff, orbit_uniqueness,
  one_vector_iff, gates_iff_words and labelled_uniqueness compare orbits.
  InheritedAction.unique_representation, representation_of_orbits,
  orbit_iff_step, scalar_iff_overlap, questions_iff_step, forced_by_answers,
  adjacent_iff and adjacent_all_iff address retention of the old action.
  PartialInnovation.closed_counterexample tests the weaker closure condition.
* AdmissionAudit.admitted_iff assumes generation. every_admitted_chain
  inducts from the initial line. BoundaryV2.two_copy_unitary_commutant,
  compatible_two_copy_unitary_pauli_classification, measured_refinement_counts
  and DisjointRefinement.disjoint_refinement concern the copy and record.
  PartVLocalRecord.suffix_unique and marginal_unique identify restrictions.
  PassiveInduction.unique_recursion and PassiveCircuit.induction_iff test
  the recursive description under their own data.
* CornerAlgebra.Resolution.unique_expansion, coordinates_E and change_unique
  fix the transition coordinates. WindowExhaustion.representation_unique,
  grade, all_inherited, unique_window_iff, insertion_iff, window_iff_responses,
  family_iff_responses and tensor_response_questions_only classify windows
  under the indicated inherited-unit or response tests. A recovered window
  still has to pass the measured-column and consistency tests.

## C. What survives the reduction and what fixes the law?

* exists_unique_projection, Part8Draft.central_resolution_unique and
  Part10Draft.eigenprojection_unique concern fixed projection data.
  Part9Draft.event_projector, event_pushforward and snapshot_unique,
  RecordGeometry.quotient_universal and SharpPushforward.sharp_iff distinguish
  pushforward from recovering a label. Conditional uniqueness needs weight.
* ParentRecovery.parent_unique, RecordGeometry.representation_unique,
  column_exists_unique, unique_spectral_arc, ExclusionChain.unique,
  MeasurementRecovery.unique_from_tests and MeasuredIntervals.reads_iff
  use different data. In particular the representation theorem compares
  tangents that agree. The ordered reading fixes the marking used here.
* GaugeStatements.palomar_challenge, record_determination,
  determination_for_arc, joint_child_recovery and phase_challenge carry
  conclusions on the same family. Inspect Necessity.classify_positive_windows
  before using it. Its hypotheses include FieldIdentity and positivity.
  That implication cannot derive FieldIdentity from arbitrary histories.

## D. How the two theorems meet

A specializes the earlier arbitrary-answer theorem and proves coverage.
B identifies the extra data needed for the four-way refinement. C checks
the response tables, full measured column and loop. D derives the field
and marked sectors. E separates forward fibre sums from recovery with
varying probes. F compares all outputs at fixed input. The two conjuncts
of quantum_history_exclusion share a history. Only the second supplies
the law proof.
-/

/-!
# Quantum state answers on finite histories

The prior response theorem allows an arbitrary answer type. Here each answer
can be a state on a unital complex star algebra, or a full finite density
matrix. The latter uses the original snapshot and positive Gram construction.
The state of the response machine remembers *all* continuation answers.
Reading just its present matrix can discard information, so the last
equivalence states the exact test for a visible matrix action.
-/

namespace PalomarChallenge.Uniqueness
open ResponseHistory TransitionLift
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false

/-- A2. The pin covers every answer type. Substitute all normalized positive
functionals on the given algebra. For a fixed history, reachable and separated
realizations agree up to unique relabelling. No dimension bound is used. -/
theorem functional_history_representation {A R : Type*} [Ring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] (S : Type*)
    (f : List A → {φ : R →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x : R, 0 ≤ φ (star x * x)}) :
    (canonical f).answer (point f []) = f ∧
    (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧
    ∀ (M : Machine A {φ : R →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x : R, 0 ≤ φ (star x * x)} S)
      (r : S), M.Reachable r → M.Separated →
      (M.answer r = f ↔ ∃! e, M.Relabels (canonical f) r (point f []) e) := by
  exact ResponseHistory.representation f

/-- A finite complex matrix is the reduced density of a closed snapshot exactly
when it is positive semidefinite with trace one. A Gram factor supplies the
snapshot, including for mixed states and matrices with off-diagonal entries. The
assertion concerns existence of a witness. -/
theorem density_snapshot_iff {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (∃ s : BoundaryV2.ClosedGlobalSnapshot ι ι, s.reducedDensity = ρ) ↔
      ρ.PosSemidef ∧ ρ.trace = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨Matrix.posSemidef_self_mul_conjTranspose s.amplitudeMatrix, s.reducedDensity_trace⟩
  · rintro ⟨hρ,ht⟩
    obtain ⟨B, hB⟩ := PartVPositiveTensor.positive_gram hρ
    let A := Bᴴ
    have hA : A * Aᴴ = ρ := by
      rw [show Aᴴ = B from Matrix.conjTranspose_conjTranspose _]
      exact hB
    have hn : ∑ q : ι × ι, Complex.normSq (A q.1 q.2) = 1 := by
      apply Complex.ofReal_injective
      rw [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_one, ← ht, ← hA, Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj]
    exact ⟨⟨fun q => A q.1 q.2, hn⟩, hA⟩

/-- Every finite density history has a closed snapshot at each word, a canonical
response realization and a unique formal update for each letter. Linear evolution
of the observed matrices through visible input labels exists exactly when relations
are preserved and identical visible labels give identical successor densities. The
snapshot witnesses are chosen separately at each word. -/
theorem density_history_representation {A B ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Type*) (ρ : List A → {m : Operator ι // m.PosSemidef ∧ m.trace = 1})
    (input : A → B) :
    let X : ResponseHistory.State ρ → Operator ι := fun s => (s.val []).val
    (∀ j, ∃ s : BoundaryV2.ClosedGlobalSnapshot ι ι, s.reducedDensity = (ρ j).val) ∧
    (canonical ρ).answer (point ρ []) = ρ ∧
    (canonical ρ).Reachable (point ρ []) ∧ (canonical ρ).Separated ∧
    (∀ (M : Machine A {m : Operator ι // m.PosSemidef ∧ m.trace = 1} S)
      (r : S), M.Reachable r → M.Separated →
      (M.answer r = ρ ↔ ∃! e, M.Relabels (canonical ρ) r (point ρ []) e)) ∧
    (∀ a : A, ∃! L : Formal (ResponseHistory.State ρ) →ₗ[ℂ] Formal (ResponseHistory.State ρ),
      ∀ j, L (label (point ρ j)) = label (point ρ (j ++ [a]))) ∧
    ((∃ D : B → Superoperator ι, ∀ j w : List A,
      act (product D (w.map input)) (ρ j).val = (ρ (j ++ w)).val) ↔
    (∀ a, PreservesRelations X (fun s => X ((canonical ρ).step s a))) ∧
    (∀ a b, input a = input b → ∀ j, (ρ (j ++ [a])).val = (ρ (j ++ [b])).val)) := by
  intro X
  obtain ⟨ha, hr, hs, he⟩ := ResponseHistory.representation (S := S) ρ
  refine ⟨fun j => (density_snapshot_iff _).mpr (ρ j).property,
    ha, hr, hs, he, TransitionLift.canonical_formal_update ρ, ?_⟩
  have read (j : List A) : X (point ρ j) = (ρ j).val := by
    change (ρ (j ++ [])).val = (ρ j).val
    rw [List.append_nil]
  simpa only [read] using TransitionLift.canonical_tables_iff ρ X input

open Part8Draft Part9Draft

/-- Fix a frame and a family of positive trace-one joint matrices indexed by
arbitrary histories. Exactly one family of record densities assembles to these
matrices precisely when the inclusion projection has expectation one at each index.
Compression recovers the full record matrices, including their off-diagonal
entries. -/
theorem record_history_iff {A : Type*} {k L : ℕ} (j : Word k)
    (Y : A → Operator (FutureIndex k L))
    (hy : ∀ a, (Y a).PosSemidef ∧ (Y a).trace = 1) :
    (∃! R : A → Operator (Word L), ∀ a, (R a).PosSemidef ∧ (R a).trace = 1 ∧
      futureAssembly k j L (R a) = Y a) ↔
    ∀ a, Matrix.trace ((futureInclusion k j L * (futureInclusion k j L)ᴴ) * Y a) = 1 := by
  have test := fun a => OAQF.Assembly.unique_record_iff_unit_expectation j (Y a)
    (hy a).1 (hy a).2
  constructor
  · rintro ⟨R,hr,_⟩ a
    apply (test a).mp
    refine ⟨R a, hr a, ?_⟩
    rintro U ⟨_,_,hu⟩
    rw [← OAQF.Assembly.retraction j U, hu, ← (hr a).2.2, OAQF.Assembly.retraction]
  · intro h
    have hall := fun a => (test a).mpr (h a)
    choose R hr using fun a => (hall a).exists
    exact ⟨R, hr, fun U hu => funext fun a => (hall a).unique (hu a) (hr a)⟩

end
end PalomarChallenge.Uniqueness
