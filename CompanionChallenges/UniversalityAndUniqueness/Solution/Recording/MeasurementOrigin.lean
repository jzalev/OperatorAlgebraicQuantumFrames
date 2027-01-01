module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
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

/-- D033 in the same positive functional definition as representation_chain.
Both continuation indices enter the expectation, including off-diagonal records. -/
def recordState (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : QState (Operator (Word n × WindowIndex)) :=
  ⟨{ toFun := fun X => Matrix.trace (X * Omega V k j n)
     map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
     map_smul' := fun c X => by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl },
   by simpa using Omega_trace V hv k j n,
   fun X => by
     change 0 ≤ Matrix.trace (Xᴴ * X * Omega V k j n)
     rw [Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
     exact ((Omega_positive V hv k j n).mul_mul_conjTranspose_same X).trace_nonneg⟩

/-- Equality on the entire record algebra is equivalent to equality of the coherent density.
A single matrix unit reads each entry, including those between distinct histories. -/
theorem recordState_iff (V W : ParentDirections) (hv : UnitaryDirections V)
    (hw : UnitaryDirections W) (k : ℕ) (j : Word k) (n : ℕ) :
    recordState V hv k j n = recordState W hw k j n ↔ Omega V k j n = Omega W k j n := by
  constructor
  · intro h
    ext i l
    have e := congrArg (fun s : QState (Operator (Word n × WindowIndex)) => s.val (E l i)) h
    change Matrix.trace (E l i * Omega V k j n) = Matrix.trace (E l i * Omega W k j n) at e
    simpa only [E, Matrix.trace_single_mul, one_smul] using e
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro X
    change Matrix.trace (X * Omega V k j n) = Matrix.trace (X * Omega W k j n)
    rw [h]

/-- G008 to G012. Read all four blank-register blocks from the parent's one dilation.
Reassemble their complex amplitudes before applying the comparison to the four D032 inputs. -/
def fromDilation (V : ParentDirections) : ChildTable := fun k j =>
  PalomarChallenge.liftWindow k
    (assemble (fun μ => dilationBlock (closedDilation (V k j)) μ 0)) * childInputs k j

/-- All unitary parent families supply the D019 dilation, the C028 complete effects and
the same aligned comparison on the four children. No adjustable algebra queries occur. -/
theorem dilation_forces (V : ParentDirections) (hv : UnitaryDirections V) :
    (∀ k j, IsMatrixUnitary (closedDilation (V k j)) ∧
      (∀ μ, dilationBlock (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ) ∧
      (∀ μ, measurementEffect (V k j) μ = (V k j)ᴴ * pauliLine μ * V k j ∧
        (measurementEffect (V k j) μ).PosSemidef ∧ IsProjection (measurementEffect (V k j) μ)) ∧
      (∑ μ, measurementEffect (V k j) μ) = 1) ∧
    fromDilation V = childOutputs V 0 := by
  constructor
  · intro k j
    have hd := closed_dilation _ (hv k j)
    exact ⟨hd.1,hd.2,measurement_completeness _ (hv k j)⟩
  · funext k j
    have e : (fun μ => dilationBlock (closedDilation (V k j)) μ 0) = recordedBlock (V k j) :=
      funext (closed_dilation _ (hv k j)).2
    rw [fromDilation, e, assemble_recordedBlock, child_outputs_zero V hv]

/-- The measured test has an exact meaning for the original dilation. The Gram and
right-inverse requirements are discharged by the child resolution. An ordered event
realization supplies the loop, leaving only the marked entries to check. -/
theorem dilation_test_iff (V : ParentDirections) (hv : UnitaryDirections V) :
    Tested (fromDilation V) ↔ (∃ g, Fits (columns V) V g) ∧ ∀ k j, MarkedTest (V k j) := by
  rw [(dilation_forces V hv).2,tested_iff]
  constructor
  · rintro ⟨⟨U,g⟩,hu,hm⟩
    have fit := (child_fit_iff V hv _).mp hu
    have h : U = V := fit.decode.symm.trans (decode_columns hv)
    subst U
    exact ⟨⟨g,fit⟩,hm⟩
  · rintro ⟨⟨g,h⟩,hm⟩
    exact ⟨(V,g),(child_fit_iff V hv _).mpr h,hm⟩

/-- Even full D033 state functionals, all C028 effects and all individual branch
operations together need not decide the field identity on the class of ordered fits.
The two parents differ on the coherent recording column and only one passes the
marked test. This comparison makes no assertion that both satisfy the full challenge. -/
theorem recorded_state_separation (p : Arc) :
    let W := RelativePhase.W p
    (∀ k j n, recordState W (RelativePhase.unit p) k j n =
      recordState (parent p) (parent_unitary p) k j n) ∧
    (∀ k j μ, measurementEffect (W k j) μ = measurementEffect (parent p k j) μ) ∧
    (∀ k j L η X, adjointAction (continuation W k j L η) X =
      adjointAction (continuation (parent p) k j L η) X) ∧
    Fits (columns W) W (RelativePhase.G p) ∧
    FieldIdentity (parent p) (geometry p) ∧ ¬ FieldIdentity W (RelativePhase.G p) ∧
    Tested (fromDilation (parent p)) ∧ ¬ Tested (fromDilation W) ∧
    fromDilation W ≠ fromDilation (parent p) := by
  intro W
  have ok : Tested (fromDilation (parent p)) := by
    rw [(dilation_forces _ (parent_unitary p)).2]
    exact tested_original p
  have fail : ¬ Tested (fromDilation W) := fun h =>
    RelativePhase.fails_marked p 0 () (((dilation_test_iff _ (RelativePhase.unit p)).mp h).2 0 ())
  exact ⟨fun k j n => (recordState_iff _ _ _ _ k j n).mpr (RelativePhase.same_density p k j n),
    RelativePhase.same_effects p,RelativePhase.same_operations p,RelativePhase.fits p,
    ArcFamily.field p,RelativePhase.not_field p,ok,fail,fun e => fail (e.symm ▸ ok)⟩

end
end PalomarChallenge.Uniqueness.Joint
