module
public import Solution.JointRecordSpectrum
@[expose] public section

/-!
# Exact reproduction of the four measurement effects

A table of four real outputs on each of four branches specifies four
linear combinations of the C028 effects. Requiring those combinations
to give the original effects singles out the indicator table. The same
condition can be tested by traces against the four effects. These tests
do not require a choice of event coordinates, state, or tangent frame.
They concern the full effects rather than a single state's probabilities.
-/
namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U : WindowOperator}

/-- Operator obtained by evaluating a real branch function against C028. -/
def effectReadout (U : WindowOperator) (f : Fin 4 → ℝ) : WindowOperator :=
  ∑ μ, (f μ : ℂ) • measurementEffect U μ

theorem effect_trace_one (hu : IsMatrixUnitary U) (μ : Fin 4) :
    Matrix.trace (measurementEffect U μ) = 1 := by
  have ht (X : WindowOperator) :
      Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
      markedPauliCoordinates_pairing (1 : WindowOperator) X
  rw [((measurement_completeness U hu).1 μ).1, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hu.2, Matrix.one_mul, ← ht, ColumnBridge.line_pauli]
  simp

/-- The μ-th effect extracts precisely the μ-th coefficient. -/
theorem effectReadout_mul (hu : IsMatrixUnitary U) (f : Fin 4 → ℝ) (μ : Fin 4) :
    effectReadout U f * measurementEffect U μ = (f μ : ℂ) • measurementEffect U μ := by
  rw [effectReadout, Finset.sum_mul, Finset.sum_eq_single μ]
  · rw [Matrix.smul_mul, effect_prod hu, ite_eq_left rfl]
  · intro ν _ h
    rw [Matrix.smul_mul, effect_prod hu, ite_eq_right h, smul_zero]
  · simp

theorem effectReadout_trace (hu : IsMatrixUnitary U) (f : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix.trace (effectReadout U f * measurementEffect U μ) = (f μ : ℂ) := by
  rw [effectReadout_mul hu, Matrix.trace_smul, effect_trace_one hu, smul_eq_mul, mul_one]

/-- The effects distinguish all real branch functions. -/
theorem effectReadout_injective (hu : IsMatrixUnitary U) :
    Function.Injective (effectReadout U) := by
  intro f g h
  funext μ
  apply Complex.ofReal_injective
  rw [← effectReadout_trace hu f μ, ← effectReadout_trace hu g μ, h]

def Reproduces (U : WindowOperator) (x : Fin 4 → EventPoint) : Prop :=
  ∀ i, (∑ μ, (x μ i : ℂ) • measurementEffect U μ) = measurementEffect U i

def TraceTest (U : WindowOperator) (x : Fin 4 → EventPoint) (i μ : Fin 4) : Prop :=
  Matrix.trace (effectReadout U (fun ν => x ν i) * measurementEffect U μ) =
    Matrix.trace (measurementEffect U i * measurementEffect U μ)

theorem traceTest_iff (hu : IsMatrixUnitary U) (x : Fin 4 → EventPoint) (i μ : Fin 4) :
    TraceTest U x i μ ↔ x μ i = (Pi.single μ 1 : EventPoint) i := by
  rw [TraceTest, effectReadout_trace hu, effect_prod hu]
  by_cases h : i = μ <;> simp [h,effect_trace_one hu]

theorem reproduces_iff (hu : IsMatrixUnitary U) (x : Fin 4 → EventPoint) :
    Reproduces U x ↔ ∀ μ, x μ = Pi.single μ 1 := by
  constructor
  · intro h μ
    funext i
    apply (traceTest_iff hu x i μ).mp
    unfold TraceTest effectReadout
    rw [h i]
  · intro h i
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro μ _ hμ
      simp [h, Ne.symm hμ]
    · simp

theorem reproduces_iff_traces (hu : IsMatrixUnitary U) (x : Fin 4 → EventPoint) :
    Reproduces U x ↔ ∀ i μ, TraceTest U x i μ := by
  rw [reproduces_iff hu]
  simp only [traceTest_iff hu]
  exact ⟨fun h i μ => congrFun (h μ) i, fun h μ => funext fun i => h i μ⟩

theorem unique_reproducing_table (hu : IsMatrixUnitary U) :
    ∃! x : Fin 4 → EventPoint, Reproduces U x :=
  ⟨fun μ => Pi.single μ 1, (reproduces_iff hu _).mpr (fun _ => rfl),
    fun x h => funext ((reproduces_iff hu x).mp h)⟩

/-- Irredundance within this finite test family, with arbitrary real tables.
Omitting one pair leaves its real entry unconstrained. -/
theorem traceTest_irredundant (hu : IsMatrixUnitary U) (i μ : Fin 4) :
    ∃ x : Fin 4 → EventPoint, (∀ a b, (a,b) ≠ (i,μ) → TraceTest U x a b) ∧
      ¬ TraceTest U x i μ ∧ ¬ Reproduces U x := by
  let x : Fin 4 → EventPoint := fun b a =>
    (Pi.single b 1 : EventPoint) a + if (a,b) = (i,μ) then 1 else 0
  have h : ¬ TraceTest U x i μ := by
    rw [traceTest_iff hu]
    simp [x]
  refine ⟨x,?_,h,fun hr => h ((reproduces_iff_traces hu x).mp hr i μ)⟩
  intro a b hab
  rw [traceTest_iff hu]
  simp only [x,ite_eq_right hab,add_zero]

/-- Express the one-hop spectral rule as exact reproduction of the actual
measurement operators with the candidate coefficients. -/
theorem spectral_iff_reproduces {V : ParentDirections} (hv : UnitaryDirections V)
    (g : EventRepresentation) :
    Spectral V g ↔ ∀ k j, Reproduces (V k j) (fun μ => g.events k j 1 ((),μ)) := by
  rw [spectral_iff hv, calibrated_iff]
  exact forall_congr' fun k => forall_congr' fun j => (reproduces_iff (hv k j) _).symm

theorem spectral_iff_traces {V : ParentDirections} (hv : UnitaryDirections V)
    (g : EventRepresentation) :
    Spectral V g ↔ ∀ k j i μ,
      TraceTest (V k j) (fun ν => g.events k j 1 ((),ν)) i μ := by
  rw [spectral_iff_reproduces hv]
  exact forall_congr' fun k => forall_congr' fun j => reproduces_iff_traces (hv k j) _

end
end PalomarChallenge.Part9Draft.RecordGeometry
