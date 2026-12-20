module
public import Solution.ParentRecovery
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# Reading G012 directly from the closed measurement of G008

Keep the complex record blocks, including their relative phases. Compare
the full dilation with the same recording operation on the identity.
Undoing this fixed readout recovers the parent on every register input.
The outcome label then puts that operator in the receiving Pauli basis.

This statement is about the full closed operator measurement. The
Hilbert-space direction in D016 and an observed outcome label have
different domains from the unitary used here.
-/
namespace PalomarChallenge.MeasurementAdvance
open Part8Draft Part9Draft
open scoped InnerProductSpace Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Dilation := Operator (Fin 4 × WindowIndex)

/-- Fixed readout removed on the left, in the original register basis. -/
def relative (D : Dilation) : Dilation := (closedDilation 1)ᴴ * D

def parentOf (D : Dilation) : WindowOperator := dilationBlock (relative D) 0 0

def branchOf (D : Dilation) (μ : Fin 4) : WindowOperator :=
  windowLeft μ * parentOf D * (windowLeft μ)ᴴ

/-- Undoing the readout gives precisely the parent on each register copy.
This calculation uses the entire matrix, including nonblank columns. -/
theorem full_relative (B : WindowOperator) :
    relative (closedDilation B) = (1 : Operator (Fin 4)) ⊗ₖ B := by
  have factor : closedDilation B =
      closedDilation 1 * ((1 : Operator (Fin 4)) ⊗ₖ B) := by
    ext ⟨μ,a⟩ ⟨ν,b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [closedDilation, Matrix.mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [Matrix.mul_apply]
  have ref := (closed_dilation 1 (by constructor <;> simp)).1
  rw [relative, factor, ← mul_assoc, ref.1, one_mul]

theorem parentOf_closed (B : WindowOperator) : parentOf (closedDilation B) = B := by
  rw [parentOf, full_relative]
  ext a b
  simp [dilationBlock, Matrix.kroneckerMap_apply]

/-- The complex blank column already contains the full relative.
The four outcome probabilities alone are not the input to this theorem. -/
theorem column_agreement (B : WindowOperator) (hB : IsMatrixUnitary B) :
    ParentRecovery.decode (closedColumn B) = parentOf (closedDilation B) := by
  rw [ParentRecovery.decode_closedColumn B hB, parentOf_closed]

/-- Given the aligned predecessor P, take the coherent sum of the four
recorded blocks in parent coordinates. Express the result in the basis
of the chosen outcome. The only new data are the column of D. No new
window or endpoint is an argument of this construction. -/
def endpointFromColumn (k : ℕ) (P : Superoperator (FrameIndex k))
    (D : Dilation) (μ : Fin 4) : Superoperator (FrameIndex (k+1)) :=
  (tensorCoordinates k).symm
    (P ⊗ₖ (windowLeft μ * ParentRecovery.assemble (fun ν => dilationBlock D ν 0)))

/-- The endpoint calculated from the four record blocks is exactly the
one used by the k to k+1 recursion. Equality holds as operators. -/
theorem endpoint_agrees (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    endpointFromColumn k (boundaryAlignment V k j * boundaryEndpoint V k j)
      (closedDilation (V k j)) μ = boundaryEndpoint V (k+1) (j,μ) := by
  have blocks : (fun ν => dilationBlock (closedDilation (V k j)) ν 0) =
      recordedBlock (V k j) := funext (closed_dilation _ (hv k j)).2
  refine (tensorCoordinates k).injective (show
    tensorCoordinates k (endpointFromColumn k (boundaryAlignment V k j * boundaryEndpoint V k j)
      (closedDilation (V k j)) μ) =
      tensorCoordinates k (boundaryEndpoint V (k+1) (j,μ)) from ?_)
  rw [endpointFromColumn, blocks, ParentRecovery.assemble_recordedBlock,
    StarAlgEquiv.apply_symm_apply, boundaryEndpoint, map_mul, map_mul]
  simp only [liftWindow, extendComparison, StarAlgEquiv.apply_symm_apply,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [childWindow, mul_assoc _ (windowLeft μ)ᴴ (windowLeft μ), (windowLeft_unitary μ).1, mul_one]

/-- Identify every action with the aligned relative in the released
recursion. In particular the window in the defect formulas is the factor
read off the same closed operator, in the same basis and phase convention. -/
theorem same_factor (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    let W := branchOf (closedDilation (V k j)) μ
    W = childWindow V k j μ ∧
    alignedChild V k j μ = liftWindow k W ∧
    WindowExhaustion.Preserves k (alignedChild V k j μ) ∧
    ∀ F, alignedChild V k j μ = liftWindow k F → F = W := by
  dsimp only [branchOf]
  rw [parentOf_closed, alignedChild_eq_lift V hv]
  have hu := childWindow_unitary V hv k j μ
  refine ⟨rfl,rfl,?_,fun F he => (WindowExhaustion.window_injective k he).symm⟩
  exact ((WindowExhaustion.unique_window_iff k _).mpr
    ⟨_,⟨hu,rfl⟩,fun _ h => (WindowExhaustion.window_injective k h.2).symm⟩).2

/-- A single measurement, written in the parent coordinates, supplies
the selected operator. Here 1 is the temporal input used in selectedQ. -/
def measured (k : ℕ) (j : Word k) (D : Dilation) (μ : Fin 4) :
    Operator (FrameIndex (k+1)) :=
  Q k j ⊗ₖ act (windowLeft μ * dilationBlock D μ 0) 1

theorem measured_eq (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    measured k j (closedDilation (V k j)) μ = selectedQ V k j μ := by
  unfold measured
  rw [(closed_dilation _ (hv k j)).2 μ, recordedBlock, ← mul_assoc, ← mul_assoc,
    (windowLeft_unitary μ).2, one_mul, act_mul]
  rfl

theorem measured_line (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    ∃ a : ℂ, measured k j (closedDilation (V k j)) μ = a • Q (k+1) (j,μ) := by
  rw [measured_eq V hv]
  refine ⟨(2 : ℂ)⁻¹ * pairing (pauli μ) (act (V k j) 1), ?_⟩
  have h : act (pauliLine μ) (act (V k j) 1) =
      ((2 : ℂ)⁻¹ * pairing (pauli μ) (act (V k j) 1)) • pauli μ :=
    BoundaryV2.pauli_measurement μ (act (V k j) 1)
  rw [selectedQ, h, Matrix.kronecker_smul, Q]

/-- Resolve the actual blank-register block on any supplied operator X.
The input X = E₀₀ tests the zero-extended old support. X = 1 is the
distinct predecessor convention of N003(a). -/
def resolve (k : ℕ) (j : Word k) (D : Dilation) (X : Operator (Fin 2)) (μ : Fin 4) :
    Operator (FrameIndex (k+1)) :=
  Q k j ⊗ₖ act (windowLeft μ * dilationBlock D μ 0) X

theorem resolve_eq (B : WindowOperator) (hB : IsMatrixUnitary B)
    (k : ℕ) (j : Word k) (X : Operator (Fin 2)) (μ : Fin 4) :
    resolve k j (closedDilation B) X μ =
      pauliExtension (Q k j) (act (pauliLine μ) (act B X)) := by
  unfold resolve
  rw [(closed_dilation _ hB).2 μ, recordedBlock, ← mul_assoc, ← mul_assoc,
    (windowLeft_unitary μ).2, one_mul, act_mul]
  rfl

theorem resolve_line (B : WindowOperator) (hB : IsMatrixUnitary B)
    (k : ℕ) (j : Word k) (X : Operator (Fin 2)) (μ : Fin 4) :
    ∃ a : ℂ, resolve k j (closedDilation B) X μ = a • Q (k+1) (j,μ) := by
  rw [resolve_eq B hB]
  refine ⟨(2 : ℂ)⁻¹ * pairing (pauli μ) (act B X), ?_⟩
  have h : act (pauliLine μ) (act B X) =
      ((2 : ℂ)⁻¹ * pairing (pauli μ) (act B X)) • pauli μ :=
    BoundaryV2.pauli_measurement μ (act B X)
  rw [h, map_smul]
  rfl

/-- Each nonzero input produces a nonzero outcome. This makes no
claim that every outcome occurs for the prescribed temporal input. -/
theorem some_outcome (B : WindowOperator) (hB : IsMatrixUnitary B)
    (k : ℕ) (j : Word k) (X : Operator (Fin 2)) (hx : X ≠ 0) :
    ∃ μ, resolve k j (closedDilation B) X μ ≠ 0 := by
  by_contra! h
  have hz (μ : Fin 4) : act (pauliLine μ) (act B X) = 0 := by
    apply pauliExtension_injective _ (Q_ne_zero k j)
    rw [map_zero, ← resolve_eq B hB k j X μ, h]
  have hzero : act B X = 0 := by
    calc
      _ = act (∑ μ, pauliLine μ) (act B X) := by rw [pauliLine_sum, act_one]
      _ = 0 := by rw [act_sum]; simp [hz]
  apply hx
  calc
    _ = act (Bᴴ * B) X := by rw [hB.1, act_one]
    _ = 0 := by
      rw [act_mul, hzero]
      exact (linearAct Bᴴ).map_zero

/-- Feed the four recorded actions back into the geometry and defect
expressions without supplying new window operators. -/
theorem curvature_and_defect (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    let W := branchOf (closedDilation (V k j))
    curvature (W μ) (W ν) = windowCurvature V k j μ ν ∧
    plaquetteDefect (W μ) (W ν) = windowDefect V k j μ ν := by
  dsimp only [branchOf]
  rw [parentOf_closed]
  exact ⟨rfl,rfl⟩

#print axioms endpoint_agrees
#print axioms resolve_line
#print axioms some_outcome
#print axioms curvature_and_defect
#print axioms full_relative
#print axioms parentOf_closed
#print axioms column_agreement
#print axioms same_factor
#print axioms measured_eq
#print axioms measured_line
end
end PalomarChallenge.MeasurementAdvance
end
