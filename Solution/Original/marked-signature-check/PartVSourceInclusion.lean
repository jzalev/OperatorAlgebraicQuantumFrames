module
public import PartV23Audit
@[expose] public section

/-! The operator-space inclusion supplied by the existing complete closed
dilation. The column is read from its blank input, not supplied as a new
isometry. Its action retains every source and target branch block. -/
namespace PartVSourceInclusion
open BoundaryV2 ChallengeIV PartVPropagation
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

def operatorLift (C : Matrix κ ι ℂ) : Matrix (κ × κ) (ι × ι) ℂ :=
  C ⊗ₖ C.map (starRingEnd ℂ)

theorem conjugate_mul (C : Matrix κ ι ℂ) (D : Matrix ι τ ℂ) :
    (C*D).map (starRingEnd ℂ)=C.map (starRingEnd ℂ)*D.map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.mul_apply,map_sum,map_mul]

theorem operatorLift_mul (C : Matrix κ ι ℂ) (D : Matrix ι τ ℂ) :
    operatorLift (C*D)=operatorLift C*operatorLift D := by
  rw [operatorLift,operatorLift,operatorLift,conjugate_mul,Matrix.mul_kronecker_mul]

theorem operatorLift_star (C : Matrix κ ι ℂ) :
    operatorLift Cᴴ=(operatorLift C)ᴴ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [operatorLift,Matrix.kroneckerMap_apply,Matrix.map_apply,Matrix.conjTranspose_apply]

theorem operatorLift_one : operatorLift (1:Operator ι)=1 := by
  simp [operatorLift]

theorem operatorLift_gram (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) :
    (operatorLift C)ᴴ*operatorLift C=1 := by
  rw [← operatorLift_star,← operatorLift_mul,hC,operatorLift_one]

theorem operatorLift_action (C : Matrix κ ι ℂ) (X : Operator ι) :
    (operatorLift C)*ᵥ vec X=vec (C*X*Cᴴ) := by
  funext ⟨p,q⟩
  simp only [operatorLift,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.map_apply,vec,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change C p j * star (C q i) * X j i = C p j * X j i * star (C q i)
  ring

def closedColumn (V : U4) : Matrix (Fin 4 × Index) Index ℂ :=
  fun p q => branchStep V p.1 p.2 q

theorem closedColumn_blank (V : U4) (μ : Fin 4) (i j : Index) :
    closedColumn V (μ,i) j=PartVClosedStep.closed V μ 0 i j := by
  rw [PartVClosedStep.blank_step]
  rfl

theorem closedColumn_gram (V : U4) : (closedColumn V)ᴴ*closedColumn V=1 := by
  ext i j
  have he := congrArg (fun A : M => A i j) (one_step_complete V)
  simpa only [closedColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.sum_apply,Fintype.sum_prod_type] using he

def sourceInclusion (V : U4) :
    Matrix ((Fin 4 × Index) × (Fin 4 × Index)) (Index × Index) ℂ :=
  operatorLift (closedColumn V)

theorem sourceInclusion_gram (V : U4) :
    (sourceInclusion V)ᴴ*sourceInclusion V=1 :=
  operatorLift_gram _ (closedColumn_gram V)

theorem sourceInclusion_action (V : U4) (X : M) :
    sourceInclusion V*ᵥ vec X=vec (closedColumn V*X*(closedColumn V)ᴴ) :=
  operatorLift_action _ X

theorem full_record_block (V : U4) (X : M) (μ ν : Fin 4) (i j : Index) :
    (closedColumn V*X*(closedColumn V)ᴴ) (μ,i) (ν,j)=
      (PartVClosedStep.closed V * Matrix.single (0:Fin 4) 0 X *
        (PartVClosedStep.closed V)ᴴ : WindowPauliDilation.Block) μ ν i j := by
  rw [PartVClosedStep.full_step_cross]
  simp only [closedColumn,Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- The same inclusion at any finite horizon of the actual common-parent
refinement, with every coherent history retained. -/
def refinementInclusion (W : WindowUnitaryFamily) (n : ℕ) :
    Matrix ((Word n × Index) × (Word n × Index)) (Index × Index) ℂ :=
  operatorLift (column W n)

theorem refinementInclusion_gram (W : WindowUnitaryFamily) (n : ℕ) :
    (refinementInclusion W n)ᴴ*refinementInclusion W n=1 :=
  operatorLift_gram _ (column_isometry W n)

theorem refinementInclusion_action (W : WindowUnitaryFamily) (n : ℕ) (X : M) :
    refinementInclusion W n*ᵥ vec X=vec (coherent W n X) := by
  rw [refinementInclusion,operatorLift_action,coherent_from_column]





end
end PartVSourceInclusion
