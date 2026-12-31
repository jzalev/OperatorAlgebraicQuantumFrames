module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Vocabulary
public import Solution.JointBase
@[expose] public section

/-!
# Which reduced observations separate two candidate tensor records?

Only the comparison predicate is new. The observables, fibres, traces and
snapshots are those of the main library. Tests range over all normalised
positive joint states. No surjectivity claim about a preparation rule is used.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {L : ℕ}

/-- A single-label matrix unit gives a positive trace-one test state. -/
theorem record_probe {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    (E i i).PosSemidef ∧ (E i i).trace = 1 := by
  refine ⟨?_, Matrix.trace_single_eq_same ..⟩
  simpa [E, Matrix.conjTranspose_single, Matrix.single_mul_single_same] using
    Matrix.posSemidef_conjTranspose_mul_self (E i i)

/-- The label probe recovers one record even when several records share an event.
-/
theorem probe_reads_label (m : ℕ) (x : EventQuery L) (η : Word L)
    (t : Copies SourceIndex m) (f : Word L → ℂ) :
    eventNumerator L m (E (η,t) (η,t)) x f {x η} = f η := by
  classical
  simp [eventNumerator, E, Matrix.trace_single_mul, recordLift, Matrix.kroneckerMap_apply,
    eventProjection, recordObservable, Matrix.diagonal_mul_diagonal]

/-- For a fixed event map, two tensor tables agree at all positive-weight events
for every normalized positive joint input exactly when the tables agree record by
record. Varying the input separates labels that a single event reduction can merge.
-/
theorem agreeOnEvents_iff (x : EventQuery L) (F G : Word L → EventMatrix) :
    AgreeOnEvents x F G ↔ F = G := by
  constructor
  · intro h
    funext η
    ext α β
    let t : Copies SourceIndex 0 := ()
    have hw : eventWeight L 0 (E (η,t) (η,t)) x {x η} = 1 :=
      probe_reads_label 0 x η t (fun _ => 1)
    have hp := record_probe (η,t)
    have eq := h 0 _ hp.1 hp.2 (x η) (by rw [hw]; simp) α β
    rw [snapshotValue, snapshotValue, hw, probe_reads_label, probe_reads_label,
      div_one, div_one] at eq
    exact Complex.ofReal_injective eq
  · rintro rfl m ρ _ _ p _ α β
    rfl

/-- Assume the two tensor tables pass the full family of positive-weight event
comparisons. Their unnormalized component sums then agree for every region and
arbitrary joint matrix, including regions of zero weight. -/
theorem region_agreement {x : EventQuery L} {F G : Word L → EventMatrix}
    (h : AgreeOnEvents x F G) (m : ℕ) (ρ : Operator (Word L × Copies SourceIndex m))
    (M : Set EventPoint) (α β : Fin 4) :
    eventNumerator L m ρ x (fun η => (F η α β : ℂ)) M =
    eventNumerator L m ρ x (fun η => (G η α β : ℂ)) M := by
  rw [(agreeOnEvents_iff _ _ _).mp h]

end
end PalomarChallenge.Uniqueness
