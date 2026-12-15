module
public import PartVClosedStep
public import PartVSourcePropagation
@[expose] public section

/-! Apply the general identities to the reference unit corner and its
ACTUAL closed refinement. Positivity, trace and rank are derived here;
they are not supplied as new source-state hypotheses. -/
namespace PartVGeneratedState
open BoundaryV2 ChallengeIV MarkedSignatures PartVPropagation PartVReceivingFrame
open PartVLocalRecord
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem reference_positive : (pauliLine 0).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (pauliLine 0)
  simpa only [pauliLine_selfadjoint,pauliLine_product,ite_true] using h

theorem reference_rank : (pauliLine 0).rank=1 := by
  have h := idempotent_trace_rank (show pauliLine 0*pauliLine 0=pauliLine 0 by
    rw [pauliLine_product,ite_eq_left rfl])
  rw [trace_line] at h
  exact_mod_cast h.symm

def state (W : WindowUnitaryFamily) (n : ℕ) : Operator (Word n × Index) :=
  coherent W n (pauliLine 0)

theorem state_positive (W : WindowUnitaryFamily) (n : ℕ) :
    (state W n).PosSemidef := coherent_positive W n _ reference_positive

theorem state_trace (W : WindowUnitaryFamily) (n : ℕ) : (state W n).trace=1 := by
  rw [state,coherent_trace,trace_line]

theorem state_rank (W : WindowUnitaryFamily) (n : ℕ) : (state W n).rank=1 := by
  rw [state,coherent_rank,reference_rank]

theorem state_projector (W : WindowUnitaryFamily) (n : ℕ) :
    state W n * state W n=state W n := by
  simp only [state,coherent_from_column]
  calc
    _ = column W n * (pauliLine 0 * ((column W n)ᴴ*column W n) * pauliLine 0) *
      (column W n)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [column_isometry,mul_one,pauliLine_product,ite_eq_left rfl]

theorem state_current_corner (W : WindowUnitaryFamily) (n : ℕ) :
    state W (n+1)=historyDensity W (n+1) (pauliLine 0) ⊗ₖ pauliLine 0 :=
  current_corner_factor W n _

theorem generated_history_positive (W : WindowUnitaryFamily) (n : ℕ) :
    (historyDensity W n (pauliLine 0)).PosSemidef := history_positive W n _ reference_positive

theorem generated_history_trace (W : WindowUnitaryFamily) (n : ℕ) :
    (historyDensity W n (pauliLine 0)).trace=1 := by
  cases n with
  | zero =>
    have hc : Fintype.card (Word 0)=1 := by rw [word_card]; norm_num
    simp [Matrix.trace,Matrix.diag,historyDensity,historyBlock,path,hc]
    exact trace_line 0
  | succ n => exact (history_trace W n _).trans (trace_line 0)

def diagonalRecord (W : WindowUnitaryFamily) (n : ℕ) : Operator (Word n) :=
  Matrix.diagonal fun η => historyDensity W n (pauliLine 0) η η

theorem diagonal_record_positive (W : WindowUnitaryFamily) (n : ℕ) :
    (diagonalRecord W n).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro η
  exact (generated_history_positive W n).diag_nonneg

theorem diagonal_record_trace (W : WindowUnitaryFamily) (n : ℕ) :
    (diagonalRecord W n).trace=1 := by
  rw [diagonalRecord,Matrix.trace_diagonal]
  exact generated_history_trace W n

theorem diagonal_record_expectation (W : WindowUnitaryFamily) (n : ℕ)
    (A : Word n → ℂ) :
    (diagonalRecord W n * Matrix.diagonal A).trace=
      (historyDensity W n (pauliLine 0) * Matrix.diagonal A).trace := by
  simp only [diagonalRecord,Matrix.trace,Matrix.diag,Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq]

def coefficient (W : WindowUnitaryFamily) (n : ℕ) (η : Word n) : ℂ :=
  (path W n η * pauliLine 0).trace

theorem path_on_reference (W : WindowUnitaryFamily) (n : ℕ) (η : Word n) :
    path W n η * pauliLine 0=coefficient W n η • pauliLine 0 := by
  cases n with
  | zero => simp [path,coefficient,trace_line]
  | succ n =>
    have hl : pauliLine 0*(path W (n+1) η*pauliLine 0)=path W (n+1) η*pauliLine 0 := by
      rw [← Matrix.mul_assoc,receiving_path]
    have hr : (path W (n+1) η*pauliLine 0)*pauliLine 0=path W (n+1) η*pauliLine 0 := by
      simp only [Matrix.mul_assoc,pauliLine_product,ite_true]
    have hc := line_compression 0 (path W (n+1) η*pauliLine 0)
    rw [hl,hr] at hc
    exact hc

theorem history_coefficients (W : WindowUnitaryFamily) (n : ℕ) (η ξ : Word n) :
    historyDensity W n (pauliLine 0) η ξ=coefficient W n η*star (coefficient W n ξ) := by
  have hs := congrArg Matrix.conjTranspose (path_on_reference W n ξ)
  simp only [Matrix.conjTranspose_mul,pauliLine_selfadjoint,
    Matrix.conjTranspose_smul] at hs
  unfold historyDensity historyBlock
  calc
    _ = (path W n η*(pauliLine 0*pauliLine 0)*(path W n ξ)ᴴ).trace := by
      rw [pauliLine_product,ite_eq_left rfl]
    _ = ((path W n η*pauliLine 0)*(pauliLine 0*(path W n ξ)ᴴ)).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [path_on_reference,hs]
      simp [pauliLine_product,Matrix.trace_smul,trace_line,mul_comm]

def historyInPrefix (W : WindowUnitaryFamily) (k n : ℕ) :
    Operator (Word k × Word n) :=
  (historyDensity W (k+n) (pauliLine 0)).submatrix (splitWord k n).symm (splitWord k n).symm

def selectedSuffix (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) : Operator (Word n) :=
  suffix (historyInPrefix W k n) j

theorem selected_positive (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) :
    (selectedSuffix W k n j).PosSemidef :=
  suffix_positive _ _ ((generated_history_positive W (k+n)).submatrix _)

theorem selected_rank_bound (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) :
    (selectedSuffix W k n j).rank≤4^n := history_suffix_bound k n _ j

theorem selected_factorization (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k) :
    prefixSupport j * historyInPrefix W k n * prefixSupport j =
      Matrix.single j j (1:ℂ) ⊗ₖ selectedSuffix W k n j := corner_formula _ _

theorem selected_expectations (W : WindowUnitaryFamily) (k n : ℕ)
    (j : Word k) (A : Operator (Word n)) :
    (selectedSuffix W k n j * A).trace =
      (historyInPrefix W k n * (Matrix.single j j (1:ℂ) ⊗ₖ A)).trace :=
  suffix_expectation _ _ _

theorem selected_unique (W : WindowUnitaryFamily) (k n : ℕ) (j : Word k)
    (σ : Operator (Word n)) :
    (∀ A : Operator (Word n), (σ*A).trace=
      (historyInPrefix W k n * (Matrix.single j j (1:ℂ) ⊗ₖ A)).trace) ↔
        σ=selectedSuffix W k n j := suffix_unique _ _ _

theorem generated_arrival_positive (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) :
    (arrival W n a (pauliLine 0)).PosSemidef := arrival_positive W n a _ reference_positive

theorem generated_arrival_nonzero (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) :
    arrival W n a (pauliLine 0)≠0 ↔ (arrival W n a (pauliLine 0)).trace≠0 :=
  PartVArrivalWeights.arrival_nonzero W n a _ reference_positive

theorem generated_source_arrival_positive (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (x : Index → EventPoint) (q : EventPoint) :
    (arrival W n a (PartVSourcePropagation.sourceEvent x q * pauliLine 0 *
      PartVSourcePropagation.sourceEvent x q)).PosSemidef :=
  PartVSourcePropagation.source_arrival_positive W n a x q _ reference_positive
















end
end PartVGeneratedState
