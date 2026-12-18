module
public import PassiveCut
public import CoherentRestriction
public import RecordBridge
public import ConditionalPath
public import PathPartition
public import CarrierBlocks
public import PassiveJoint
@[expose] public section

/-!
# From one passive cut of the global circuit to the observer's submitted state

The unit line P is in the operator space at grade k. The final receiving
line is in the window. They have different indices. The record between
them has all suffix pairs. Neither line is used as a scalar probability.
-/
namespace PalomarChallenge.PassiveConditioning
open Part8Draft Part9Draft Part9Draft.FutureMarginal PassiveCut PresentCircuit
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def origin (k : ℕ) := normalizedCorner (1 : Operator (FrameIndex k))

def selected (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  let C := origin k ⊗ₖ (1 : Operator (Slot L))
  C * in_chart V k j L * C

/-- Pull an observable of the D062 assembly back to its suffix register. -/
def test (k : ℕ) (j : Word k) (L : ℕ) (A : Operator (FutureIndex k L)) :=
  let J := futureInclusion k j L
  (1 : Operator (Coord k)) ⊗ₖ ((Jᴴ * A * J) ⊗ₖ (1 : WindowOperator))

variable (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L : ℕ)
include hV

/-- Equality as operators, including null prefixes and all off-diagonal suffixes. -/
theorem factor :
    selected V k j L = origin k ⊗ₖ (prefixMatrix V k j L ⊗ₖ pauliLine 0) := by
  unfold selected origin
  dsimp only
  rw [passive_joint V hV, CoherentRestriction.split, CoherentRestriction.prefix_eq,
    Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem trace_selected :
    Matrix.trace (selected V k j L) = (historyWeight V 0 () k j : ℂ) :=
  cut_trace V hV k j L

theorem conditioned (hp : 0 < historyWeight V 0 () k j) :
    PartVMeasurementPOVM.normalize (selected V k j L) =
    origin k ⊗ₖ (futureRecord V k j L ⊗ₖ pauliLine 0) := by
  rw [← RecordBridge.receiving_state V k j L hV hp]
  exact joint_by_trace V hV k j L hp

/-- A trace pairing on the global cut gives the actual future assembly. -/
theorem assembly (hp : 0 < historyWeight V 0 () k j)
    (A : Operator (FutureIndex k L)) :
    Matrix.trace (PartVMeasurementPOVM.normalize (selected V k j L) * test k j L A) =
      Matrix.trace (futureState V k j L * A) := by
  obtain ⟨hT,_,hP⟩ := chart_laws V hV k j
  have tr : Matrix.trace (origin k) = 1 := by
    rw [origin, ← hP, Matrix.trace_mul_cycle, hT, Matrix.one_mul, Matrix.trace_single_eq_same]
  rw [conditioned V hV k j L hp, ← RecordBridge.receiving_state V k j L hV hp,
    test, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, tr, one_mul]
  exact (CoherentRestriction.passive_assembly V hV k j L hp A).symm

/-- Uniqueness means equality for all operator tests in this fixed assembly. -/
theorem assembly_iff (hp : 0 < historyWeight V 0 () k j)
    (Y : Operator (FutureIndex k L)) :
    (∀ A, Matrix.trace (Y * A) =
      Matrix.trace (PartVMeasurementPOVM.normalize (selected V k j L) * test k j L A)) ↔
      Y = futureState V k j L := by
  simp_rw [assembly V hV k j L hp]
  exact Matrix.ext_iff_trace_mul_right.symm

theorem unretained (h : ℕ) (ell : Word h) :
    StateMass.mass V h ell k j L 0 = historyWeight V 0 () k j := by
  rw [StateMass.mass,RecordBridge.joint_mass V h ell k j L hV, Complex.ofReal_re]

/-- For zero retained factors the path ratio is precisely the original D033 weight. -/
theorem path_weight (h : ℕ) (ell : Word h) (n : ℕ) (ζ : Word n)
    (hp : 0 < historyWeight V 0 () k j) :
    ConditionalPath.ratio V h ell k j n ζ L 0 = historyWeight V k j n ζ := by
  rw [ConditionalPath.ratio,unretained V hV,unretained V hV,
    NetworkTail.weight_factor V, mul_comm, mul_div_cancel_right₀ _ hp.ne']

theorem record_update (n : ℕ) (ζ : Word n)
    (hp : 0 < historyWeight V 0 () k j) (hq : 0 < historyWeight V k j n ζ) :
    (historyWeight V k j n ζ : ℂ)⁻¹ •
      BranchPath.advance V k j n ζ L 0 (recordLift (n+L) 0 (futureRecord V k j (n+L))) =
        recordLift L 0 (futureRecord V (k+n) (appendWord j n ζ) L) := by
  have hs : 0 < StateMass.mass V 0 () k j (n+L) 0 := by rw [unretained V hV]; exact hp
  have ht : 0 < StateMass.mass V 0 () (k+n) (appendWord j n ζ) L 0 := by
    rw [unretained V hV, NetworkTail.weight_factor V]
    exact mul_pos hp hq
  have hu := ConditionalPath.update V hV 0 () k j n ζ L 0 hs ht
  rw [path_weight V hV k j L 0 () n ζ hp,PartVMeasurementPOVM.normalize,
    PartVMeasurementPOVM.normalize,RecordBridge.normalized_joint V 0 () _ _ _ hV,
    RecordBridge.normalized_joint V 0 () _ _ _ hV] at hu
  exact hu
end
end PalomarChallenge.PassiveConditioning
