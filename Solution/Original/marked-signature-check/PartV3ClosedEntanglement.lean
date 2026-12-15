module
public import PartVClosedStep
public import PartVPauliCarrierDilation
public import PartVPureSource
@[expose] public section

/-! V.3(iii): use the existing branch component, in its actual Pauli
coordinates. The extra factor is arbitrary and may be correlated with
the incoming window. It is not assumed to be another four-dimensional
particle or a product state. -/
namespace PartV3ClosedEntanglement
open BoundaryV2 ChallengeIV PartVPropagation PartVLocalRecord PartVPositiveTensor
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option linter.unusedSectionVars false

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem columns_gram : windowPauliColumnsᴴ*windowPauliColumns=(2:ℂ) • (1:M4) := by
  rw [windowPauliColumns_eq_explicit]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_four,Complex.I_sq]

private theorem outer_reindex (μ ν : Fin 4) :
    windowToBoundary (rawOuter (pauli μ) (pauli ν)) =
      windowPauliColumns * boundaryMatrixUnit μ ν * windowPauliColumnsᴴ := by
  ext a b
  have hcol (c : Fin 4) :
      (windowPauliColumns*boundaryMatrixUnit μ ν) a c =
        if c=ν then windowPauliColumns a μ else 0 := by
    by_cases hc : c=ν
    · subst c; simp [boundaryMatrixUnit]
    · rw [ite_eq_right hc,boundaryMatrixUnit,Matrix.mul_single_apply_of_ne _ _ _ _ _ hc]
  change rawOuter (pauli μ) (pauli ν)
    (windowIndexEquiv.symm a) (windowIndexEquiv.symm b) = _
  simp [Matrix.mul_apply,hcol,rawOuter,Matrix.vecMulVec_apply,
    windowPauliColumns,Matrix.conjTranspose_apply]

private theorem reset_window (μ : Fin 4) :
    (windowBranch μ)ᴴ*pauliLine μ = (2:ℂ)⁻¹ • rawOuter (pauli 0) (pauli μ) := by
  have hs : (windowBranch μ)ᴴ=windowBranch μ := by
    simp only [windowBranch,leftAction,twoSided,Matrix.transpose_one,
      Matrix.conjTranspose_kronecker,pauli_selfadjoint,Matrix.conjTranspose_one]
  rw [pauliLine,Matrix.mul_smul,outer_left]
  have ha : act (windowBranch μ)ᴴ (pauli μ)=pauli 0 := by
    rw [hs,windowBranch_apply,pauli_square]
    rfl
  rw [ha]

theorem reset_coordinate (μ : Fin 4) :
    boundaryInPauliCoordinates
      (windowToBoundary ((windowBranch μ)ᴴ * pauliLine μ)) =
        Matrix.single (0:Fin 4) μ (1:ℂ) := by
  rw [reset_window,map_smul,boundaryInPauliCoordinates_eq_half,outer_reindex]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have he : windowPauliColumnsᴴ *
      (windowPauliColumns * boundaryMatrixUnit 0 μ * windowPauliColumnsᴴ) *
      windowPauliColumns =
      (windowPauliColumnsᴴ*windowPauliColumns) * boundaryMatrixUnit 0 μ *
        (windowPauliColumnsᴴ*windowPauliColumns) := by simp only [Matrix.mul_assoc]
  rw [he,columns_gram]
  norm_num [boundaryMatrixUnit,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

def pauliDirection (V : U4) : M4 :=
  boundaryInPauliCoordinates (windowToBoundary (V:M))

def pauliBranch (V : U4) (μ : Fin 4) : M4 :=
  boundaryInPauliCoordinates (windowToBoundary (branchStep V μ))

theorem coordinate_mul (A B : M4) :
    boundaryInPauliCoordinates (A*B)=
      boundaryInPauliCoordinates A * boundaryInPauliCoordinates B := by
  simp only [boundaryInPauliCoordinates, adjointAction,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = windowPauliFrameᴴ*A*(windowPauliFrame*windowPauliFrameᴴ)*B*windowPauliFrame := by
      rw [windowPauliFrame_unitary.2]; simp only [mul_one,Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem pauliBranch_eq (V : U4) (μ : Fin 4) :
    pauliBranch V μ = Matrix.single (0:Fin 4) μ (1:ℂ) * pauliDirection V := by
  unfold pauliBranch branchStep WindowPauliDilation.effect
  rw [← Matrix.mul_assoc, map_mul, coordinate_mul, reset_coordinate]
  rfl

theorem pauliDirection_unitary (V : U4) : IsMatrixUnitary (pauliDirection V) := by
  have he (A : M) : windowToBoundary Aᴴ=(windowToBoundary A)ᴴ := by
    ext i j; rfl
  have hv : IsMatrixUnitary (windowToBoundary (V:M)) := by
    constructor
    · simpa only [map_mul,map_one,he] using
        congrArg windowToBoundary (unitary_eqs V).1
    · simpa only [map_mul,map_one,he] using
        congrArg windowToBoundary (unitary_eqs V).2
  simpa only [pauliDirection,boundaryInPauliCoordinates,adjointAction,
    Matrix.conjTranspose_conjTranspose] using
      isMatrixUnitary_mul
        (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary) hv)
        windowPauliFrame_unitary

def aligned (V : U4) (X : Operator (Fin 4 × κ)) : Operator (Fin 4 × κ) :=
  adjointAction (pauliDirection V ⊗ₖ (1:Operator κ)) X

def block (X : Operator (Fin 4 × κ)) (μ ν : Fin 4) : Operator κ :=
  X.submatrix (fun a => (μ,a)) (fun b => (ν,b))

theorem single_block (X : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    (Matrix.single (0:Fin 4) μ (1:ℂ) ⊗ₖ (1:Operator κ)) * X *
      (Matrix.single (0:Fin 4) ν (1:ℂ) ⊗ₖ (1:Operator κ))ᴴ =
        Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ block X μ ν := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.one_apply,
      block, Matrix.submatrix_apply,hi,hj,eq_comm,apply_ite]

theorem actual_receiving_block (V : U4) (X : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    (pauliBranch V μ ⊗ₖ (1:Operator κ)) * X *
      (pauliBranch V ν ⊗ₖ (1:Operator κ))ᴴ =
        Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ block (aligned V X) μ ν := by
  rw [pauliBranch_eq, pauliBranch_eq]
  have he (a : Fin 4) :
      (Matrix.single (0:Fin 4) a (1:ℂ) * pauliDirection V) ⊗ₖ (1:Operator κ) =
      (Matrix.single (0:Fin 4) a (1:ℂ) ⊗ₖ (1:Operator κ)) *
        (pauliDirection V ⊗ₖ (1:Operator κ)) := by
    rw [← Matrix.mul_kronecker_mul,one_mul]
  rw [he,he,Matrix.conjTranspose_mul]
  change _ = _
  simpa only [aligned,adjointAction,Matrix.mul_assoc] using
    single_block (aligned V X) μ ν

/-- The actual blank-register column, extended to every retained factor. -/
def column (V : U4) : Matrix (Fin 4 × (Fin 4 × κ)) (Fin 4 × κ) ℂ :=
  fun p q => (pauliBranch V p.1 ⊗ₖ (1:Operator κ)) p.2 q

def complete (V : U4) (X : Operator (Fin 4 × κ)) :
    Operator (Fin 4 × (Fin 4 × κ)) := column V * X * (column V)ᴴ

theorem complete_block (V : U4) (X : Operator (Fin 4 × κ))
    (μ ν : Fin 4) (i j : Fin 4) (a b : κ) :
    complete V X (μ,(i,a)) (ν,(j,b)) =
      (Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ block (aligned V X) μ ν) (i,a) (j,b) := by
  have he : complete V X (μ,(i,a)) (ν,(j,b)) =
      ((pauliBranch V μ ⊗ₖ (1:Operator κ))*X*
        (pauliBranch V ν ⊗ₖ (1:Operator κ))ᴴ) (i,a) (j,b) := by
    simp only [complete,column,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [he,actual_receiving_block]

/-- The existing complete unitary, in the Pauli frame and with identity
on the retained factors. This is a coordinate expression of closed V. -/
def closedWithRetained (V : U4) :
    Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × κ)) :=
  fun μ ν => boundaryInPauliCoordinates
    (windowToBoundary (PartVClosedStep.closed V μ ν)) ⊗ₖ (1:Operator κ)

theorem closed_blank_component (V : U4) (μ : Fin 4) :
    closedWithRetained (κ:=κ) V μ 0=pauliBranch V μ ⊗ₖ (1:Operator κ) := by
  simp only [closedWithRetained,PartVClosedStep.blank_step,pauliBranch]

theorem closed_output_block (V : U4) (X : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    (closedWithRetained V * Matrix.single (0:Fin 4) 0 X *
      (closedWithRetained V)ᴴ : Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × κ))) μ ν =
        Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ block (aligned V X) μ ν := by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same,closed_blank_component]
    change _ * (closedWithRetained V ν 0)ᴴ = _
    rw [closed_blank_component,actual_receiving_block]
  · intro i _ hi
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi,zero_mul]
  · simp

def insertTemporal : Matrix (Fin 4 × κ) κ ℂ :=
  fun p a => if p=(0,a) then 1 else 0

theorem insertTemporal_gram :
    (insertTemporal (κ:=κ))ᴴ * (insertTemporal (κ:=κ))=1 := by
  ext a b
  simp [insertTemporal,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Prod.mk.injEq,Matrix.one_apply,eq_comm]

theorem column_eq (V : U4) :
    column (κ:=κ) V =
      ((1:M4) ⊗ₖ (insertTemporal (κ:=κ))) * (pauliDirection V ⊗ₖ (1:Operator κ)) := by
  ext ⟨μ,⟨i,a⟩⟩ ⟨ν,b⟩
  by_cases hi : i=0 <;>
    simp [column,pauliBranch_eq,insertTemporal,Matrix.mul_apply,
      Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.single_apply,
      Prod.mk.injEq,Matrix.one_apply,hi,eq_comm]

theorem column_gram (V : U4) : (column (κ:=κ) V)ᴴ*column (κ:=κ) V=1 := by
  rw [column_eq,Matrix.conjTranspose_mul]
  have hj : (((1:M4) ⊗ₖ (insertTemporal (κ:=κ)))ᴴ *
      ((1:M4) ⊗ₖ (insertTemporal (κ:=κ))))=1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul,insertTemporal_gram,
      Matrix.one_kronecker_one]
  calc
    _ = (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ *
        (((1:M4) ⊗ₖ (insertTemporal (κ:=κ)))ᴴ *
          ((1:M4) ⊗ₖ (insertTemporal (κ:=κ)))) *
        (pauliDirection V ⊗ₖ (1:Operator κ)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hj,mul_one,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
        (pauliDirection_unitary V).1,one_mul,Matrix.one_kronecker_one]

theorem complete_trace (V : U4) (X : Operator (Fin 4 × κ)) :
    (complete V X).trace=X.trace := by
  unfold complete
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,column_gram,one_mul]

theorem complete_rank (V : U4) (X : Operator (Fin 4 × κ)) :
    (complete V X).rank=X.rank := by
  have recover : (column V)ᴴ * complete V X * column V=X := by
    calc
      _ = ((column V)ᴴ*column V)*X*((column V)ᴴ*column V) := by
        simp only [complete,Matrix.mul_assoc]
      _ = X := by rw [column_gram,one_mul,mul_one]
  have hle : (complete V X).rank≤X.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge : ((column V)ᴴ*complete V X*column V).rank≤(complete V X).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [recover] at hge
  exact le_antisymm hle hge

theorem complete_positive (V : U4) (X : Operator (Fin 4 × κ))
    (hX : X.PosSemidef) : (complete V X).PosSemidef := by
  simpa only [complete,Matrix.conjTranspose_conjTranspose] using
    hX.conjTranspose_mul_mul_same (column V)ᴴ









end
end PartV3ClosedEntanglement
