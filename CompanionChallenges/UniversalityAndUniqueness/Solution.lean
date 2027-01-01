module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.PriorResults
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.MeasuredLaw
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.RecordingLaw
@[expose] public section

/-!
# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions

## Universality and uniqueness of the algebraic representation of quantum-state transitions

Start with `representation_chain` in Solution/PriorResults.lean. A state after a
finite word need not determine the response to the next input. The canonical
state retains the responses to all continuations. This gives a unique reachable
and separated representation up to relabelling. The linear extension exists on
the free space. A specified finite matrix encoding has its own exact criterion.

## Necessity and uniqueness of the coupled gravitational and particle construction

In the same file, `coupled_law_criterion` characterizes the additional obligations
for a given closure condition and class of realizations. It asks for one marked
witness and requires support advance, agreement on the four child responses,
geometric compatibility and agreement on event probes for every realization.
These obligations remain to be proved for any proposed class.

Solution/Coupling/JointCriterion.lean proves `joint_iff` for trials with a given
table of child responses. The parent recovered from that table supplies both
the geometry and the particle action. See `reciprocal_decoding` and
`reciprocal_scope` in Solution/Coupling/Joint.lean for the distinction between
inverting a parameter consistently and changing an operator on fixed inputs.

The comparison concerns the decoded predictions of every solution of a nonempty
law. The law can be a system of partial differential equations. Equivalent
predictions need not distinguish the equations themselves.

## Proof order

Solution/PriorResults.lean preserves the headings A1–E from the earlier work.
The final two proofs in that file connect A–F, including the comparison of laws.
The following paths are relative to Solution/.

### B. Compare two resolved algebras on every transition unit.
Foundations/Algebras.lean

### B. Why a comparison alone does not establish an ordered reading
Foundations/Boundary.lean

### A. General answers specialized to quantum states and densities
Foundations/StateHistories.lean

### D. What the independent entries determine
Foundations/Coefficients.lean

### E. Separating a single observation from all probes
Foundations/EventTests.lean

### C–D. Fixed ordered input and reciprocal coordinates
Foundations/JointLaw.lean

### C. From measured columns to compatible child loops
Foundations/LoopCriterion.lean

### D. Stationary case and limits of weaker tests
Foundations/Proofs.lean

### A–B. Linear updates and retained action
Foundations/Transitions.lean

### D. The same parent supplies both sectors and geometry
Foundations/VariableColumns.lean

### E–F. Test every permitted output
Foundations/Exclusion.lean

### C. Boundary tests for response data alone
Foundations/IdentityTest.lean

### A–E. Measurements at words of a state history
Foundations/Forward.lean

### A and F. Initial state, arbitrary laws and their images
Foundations/StateInput.lean

### C–F. Recover the window and compare all realizations of one input.
Recovery/Recovery.lean, Recovery/HistoryLaw.lean

### C. Four children of one parent supply the spanning tests.
Recovery/ChildInputs.lean

### D. Reciprocal coordinates and the separate test of a changed parent.
Recovery/OrderedCoupling.lean

### B–F. The joint comparison on every history
Coupling/Joint.lean

### Main challenge. The interface specifies what counts as a realization before testing the output.
Coupling/Joint.lean, PriorResults.lean

### G. Determine support advances from total stationary response records.
Coupling/AdvanceTransport.lean

### H. Recover the parent and geometry from one measured table.
Coupling/MeasuredReplay.lean

### I. Complete a raw trial, distinguish active reflection, and separate unequal predictions on event fibres.
Coupling/TrialBridge.lean, Recording/OrderedLabels.lean

### J. Transport the marked actions and conjugate sectors along the same histories.
Coupling/ParticleTransport.lean, Coupling/JointCriterion.lean

### K. One coupled output per measured history, with a precise converse.
Coupling/JointCriterion.lean

### L. One compatible direction per parent supplies all four branches. D034 is the local frame advance and appended outcome.
Recording/EnsembleOrigin.lean, Recording/MeasurementOrigin.lean

### M. What follows from the full generated states, and what depends on the coherent operation.
Recording/ClosedMeasurement.lean

## Supplementary case of a specified coherent operation

### N. Test a free tensor prediction against every event probe on the histories actually represented.
Coupling/LawPredictions.lean

### O. Require a solution and test every solution on the supplied state history and G008 columns.
Coupling/MeasuredLaw.lean

### P. Four unitary inputs determine the complete recording channel and the ordered representative.
Recording/FourInputs.lean, Recording/RecordingProbes.lean

### Q. One coupled construction for all solutions of every passing law.
Recording/RecordingLaw.lean
-/

namespace PalomarChallenge.GaugeStatements.Moving
open scoped Matrix
/-- The recording map is fixed on every matrix, including before restriction to any sector. -/
theorem matrixRecord_apply (P : WindowOperator) (s : Fin 4) (X : Matrix32) :
    matrixRecord P s X = linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s X)) := rfl
end PalomarChallenge.GaugeStatements.Moving
