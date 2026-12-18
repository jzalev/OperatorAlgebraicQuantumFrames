module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# Recovering an ordered arc from the recording column

The data here are the four complex recording blocks in one fixed Pauli
convention. They retain relative phases. The operator on one initial state
and the four diagonal outcome effects supply different data.

The first inversion works for every unitary parent. The second uses the
specified spatial swap family and its explicit tangent convention.
-/
namespace PalomarChallenge.Part9Draft.ParentRecovery
open Part8Draft ArcFamily
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Column := Matrix (Fin 4 × WindowIndex) WindowIndex ℂ

def block (C : Column) (μ : Fin 4) : WindowOperator := fun a b => C (μ,a) b

def assemble (K : Fin 4 → WindowOperator) : WindowOperator :=
  ∑ μ : Fin 4, windowLeft μ * K μ

theorem assemble_recordedBlock (V : WindowOperator) :
    assemble (recordedBlock V) = V := by
  have cancel (μ : Fin 4) : windowLeft μ * recordedBlock V μ = pauliLine μ * V := by
    rw [recordedBlock, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (windowLeft_unitary μ).2, Matrix.one_mul]
  unfold assemble
  simp only [cancel]
  rw [← Matrix.sum_mul, pauliLine_sum, Matrix.one_mul]

def decode (C : Column) : WindowOperator := assemble (block C)

theorem decode_closedColumn (V : WindowOperator) (hV : IsMatrixUnitary V) :
    decode (closedColumn V) = V := by
  have h : block (closedColumn V) = recordedBlock V := by
    funext μ
    exact (closed_dilation V hV).2 μ
  rw [decode, h, assemble_recordedBlock]

theorem parent_unique {V W : WindowOperator} (hV : IsMatrixUnitary V)
    (hW : IsMatrixUnitary W) (h : closedColumn V = closedColumn W) : V = W :=
  (decode_closedColumn V hV).symm.trans ((congrArg decode h).trans
    (decode_closedColumn W hW))

/-- The input column is taken at the empty word. The family is stationary. -/
def column (p : Arc) : Column := closedColumn (parent p 0 ())

/-- Read entry (y,x) after removing the fixed row and Pauli basis changes. -/
def phaseReading (C : Column) : ℂ :=
  BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
    (windowBoundaryCoordinates (decode C)) 2 1

theorem phaseReading_column (p : Arc) :
    phaseReading (column p) = (phase p : ℂ) := by
  unfold phaseReading column
  rw [decode_closedColumn _ (parent_unitary p 0 ())]
  unfold parent
  rw [StarAlgEquiv.apply_symm_apply, BoundaryV2.spatialSwapParent,
    BoundaryV2.adjointAction_comp, BoundaryV2.windowPauliFrame_unitary.1]
  simp only [BoundaryV2.adjointAction, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one] ; rfl

theorem parameter_of_reading {p q : Arc}
    (h : phaseReading (column p) = phaseReading (column q)) : p = q := by
  rw [phaseReading_column, phaseReading_column] at h
  have ha : p.A = q.A := by
    simpa [phase, Complex.mul_re] using congrArg Complex.re h
  have hb : p.B = q.B := by
    simpa [phase, Complex.mul_im] using congrArg Complex.im h
  rcases p with ⟨a,b,_,_,_⟩
  rcases q with ⟨c,d,_,_,_⟩
  change a = c at ha
  change b = d at hb
  subst c
  subst d
  rfl

theorem parameter_unique {p q : Arc} (h : column p = column q) : p = q :=
  parameter_of_reading (congrArg phaseReading h)

/-- This consequence uses the chosen ordered convention in ArcFamily. -/
theorem same_ordered_geometry {p q : Arc} (h : column p = column q) :
    tangent p = tangent q ∧ transport p = transport q ∧ geometry p = geometry q := by
  have hpq := parameter_unique h
  subst q
  exact ⟨rfl, rfl, rfl⟩

theorem existsUnique_arc (C : Column) (hC : ∃ p : Arc, column p = C) :
    ∃! p : Arc, column p = C := by
  obtain ⟨p,hp⟩ := hC
  exact ⟨p, hp, fun _ hq => parameter_unique (hq.trans hp.symm)⟩

end
end PalomarChallenge.Part9Draft.ParentRecovery
