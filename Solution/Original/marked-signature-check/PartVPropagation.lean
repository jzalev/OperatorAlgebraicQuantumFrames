module
public import PartVLocalRecord
@[expose] public section

/-! All histories of the existing common-parent closed Pauli dilation.
The history operators are its actual Pi_mu V blocks. No transition
probability, discarded coherence, or additional propagation law is supplied. -/
namespace PartVPropagation
open BoundaryV2 ChallengeIV RotatedRecordBaskets WindowPauliDilation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

def parent (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) : U4 :=
  ⟨W.value k j,W.unitary k j⟩

/-- The closed dilation block, expressed in the receiving child's basis.
The Pauli comparison is the one already fixed in II.2/IV.0. -/
def branchStep (V : U4) (μ : Fin 4) : M :=
  (windowBranch μ)ᴴ * effect V μ

theorem branchStep_gram (V : U4) (μ : Fin 4) :
    (branchStep V μ)ᴴ * branchStep V μ = (effect V μ)ᴴ * effect V μ := by
  simp only [branchStep,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (windowBranch μ) (windowBranch μ)ᴴ,
    (windowBranch_unitary μ).2,one_mul]

def path (W : WindowUnitaryFamily) : (n : ℕ) → Word n → M
  | 0, _ => 1
  | n+1, (j,μ) => branchStep (parent W n j) μ * path W n j

theorem one_step_complete (V : U4) :
    (∑ μ : Fin 4, (branchStep V μ)ᴴ * branchStep V μ) = 1 := by
  simp_rw [branchStep_gram,input_effect]
  exact ball_sum V

theorem all_histories_complete (W : WindowUnitaryFamily) (n : ℕ) :
    (∑ η : Word n, (path W n η)ᴴ * path W n η) = 1 := by
  induction n with
  | zero =>
    have hc : Fintype.card (Word 0) = 1 := by rw [word_card]; norm_num
    simp [path,hc]
  | succ n ih =>
    change (∑ η : Word n × Fin 4,
      (branchStep (parent W n η.1) η.2 * path W n η.1)ᴴ *
        (branchStep (parent W n η.1) η.2 * path W n η.1)) = 1
    rw [Fintype.sum_prod_type]
    have he (η : Word n) :
        (∑ μ : Fin 4, (branchStep (parent W n η) μ * path W n η)ᴴ *
          (branchStep (parent W n η) μ * path W n η)) =
            (path W n η)ᴴ * path W n η := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [← Matrix.mul_sum]
      have hm (μ : Fin 4) : (branchStep (parent W n η) μ)ᴴ *
          (branchStep (parent W n η) μ * path W n η) =
            ((branchStep (parent W n η) μ)ᴴ * branchStep (parent W n η) μ) * path W n η :=
        (Matrix.mul_assoc _ _ _).symm
      simp_rw [hm]
      rw [← Matrix.sum_mul,one_step_complete,one_mul]
    simpa only [he] using ih

/-- Coarsening the next record preserves the weight of every already
specified history. No independence or uniform branch weight is assumed. -/
theorem prefix_weight_consistency (W : WindowUnitaryFamily) (n : ℕ)
    (η : Word n) (ρ : M) :
    (∑ μ : Fin 4,
      (path W (n+1) (η,μ) * ρ * (path W (n+1) (η,μ))ᴴ).trace) =
        (path W n η * ρ * (path W n η)ᴴ).trace := by
  have hcycle (T X : M) : (T*X*Tᴴ).trace=(Tᴴ*T*X).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hstep (μ : Fin 4) :
      (path W (n+1) (η,μ) * ρ * (path W (n+1) (η,μ))ᴴ).trace =
      (((branchStep (parent W n η) μ)ᴴ * branchStep (parent W n η) μ) *
        (path W n η * ρ * (path W n η)ᴴ)).trace := by
    change ((branchStep (parent W n η) μ * path W n η) * ρ *
      (branchStep (parent W n η) μ * path W n η)ᴴ).trace = _
    rw [Matrix.conjTranspose_mul]
    have he := hcycle (branchStep (parent W n η) μ)
      (path W n η * ρ * (path W n η)ᴴ)
    simpa only [Matrix.mul_assoc] using he
  simp_rw [hstep]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,one_step_complete,one_mul]

def column (W : WindowUnitaryFamily) (n : ℕ) :
    Matrix (Word n × Index) Index ℂ := fun p q => path W n p.1 p.2 q

theorem column_isometry (W : WindowUnitaryFamily) (n : ℕ) :
    (column W n)ᴴ * column W n = 1 := by
  ext i j
  have h := congrArg (fun A : M => A i j) (all_histories_complete W n)
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    column,Matrix.sum_apply] using h

def coherent (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    Operator (Word n × Index) := fun p q =>
      (path W n p.1 * ρ * (path W n q.1)ᴴ) p.2 q.2

theorem coherent_from_column (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    coherent W n ρ = column W n * ρ * (column W n)ᴴ := by
  ext ⟨η,i⟩ ⟨ξ,j⟩
  simp only [coherent,column,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem coherent_positive (W : WindowUnitaryFamily) (n : ℕ) (ρ : M)
    (h : ρ.PosSemidef) : (coherent W n ρ).PosSemidef := by
  rw [coherent_from_column]
  simpa using h.conjTranspose_mul_mul_same (column W n)ᴴ

theorem coherent_recover (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    (column W n)ᴴ * coherent W n ρ * column W n = ρ := by
  rw [coherent_from_column]
  calc
    _ = ((column W n)ᴴ * column W n) * ρ *
      ((column W n)ᴴ * column W n) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [column_isometry]; simp

theorem coherent_trace (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    (coherent W n ρ).trace = ρ.trace := by
  rw [coherent_from_column,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,column_isometry,one_mul]

theorem coherent_rank (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    (coherent W n ρ).rank = ρ.rank := by
  apply le_antisymm
  · rw [coherent_from_column]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hr := Matrix.rank_mul_le_right ((column W n)ᴴ)
      (coherent W n ρ * column W n)
    have ht := Matrix.rank_mul_le_left (coherent W n ρ) (column W n)
    rw [← Matrix.mul_assoc,coherent_recover] at hr
    exact hr.trans ht

def eventSupport (_W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (M : Set EventPoint) : Operator (Word n × Index) :=
  eventProjector (fun p => pauliFourierEventPosition n a p.1) M

def arrival (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (ρ : M) : Operator (Word n × Index) :=
  eventSupport W n a {0} * coherent W n ρ * eventSupport W n a {0}

theorem arrival_positive (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (ρ : M) (h : ρ.PosSemidef) :
    (arrival W n a ρ).PosSemidef := by
  have hp : (eventSupport W n a {0})ᴴ = eventSupport W n a {0} :=
    eventProjector_selfadjoint _ _
  simpa only [arrival,hp] using
    (coherent_positive W n ρ h).conjTranspose_mul_mul_same (eventSupport W n a {0})

theorem arrival_supported (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (ρ : M) :
    eventSupport W n a {0} * arrival W n a ρ * eventSupport W n a {0} =
      arrival W n a ρ := by
  have hp : eventSupport W n a {0} * eventSupport W n a {0} =
      eventSupport W n a {0} := eventProjector_idempotent _ _
  unfold arrival
  calc
    _ = (eventSupport W n a {0} * eventSupport W n a {0}) * coherent W n ρ *
      (eventSupport W n a {0} * eventSupport W n a {0}) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp]








end
end PartVPropagation
