module
public import PartVRepresentedSource
public import PartVJointCarrierTransport
@[expose] public section

/-! Factor the actual coherent future at its first step, keeping an
arbitrary correlated retained algebra. The suffix columns are computed
from the same parent tree. They are not supplied as incoming/receiving
maps and the input is not chosen by inverting an unrelated output. -/
namespace PartVGeneratedStepLink
open BoundaryV2 ChallengeIV PartVPropagation PartVHistoryConsistency
open PartVJointCarrierTransport PartVSourceInclusion PartVRepresentedSource
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def tailColumn (W : WindowUnitaryFamily) (n : ℕ) (μ : Fin 4) :
    Matrix ((Word n × Index) × κ) (Index × κ) ℂ :=
  jointColumn (rooted W 1 ((),μ)) n

theorem tailColumn_gram (W : WindowUnitaryFamily) (n : ℕ) (μ : Fin 4) :
    (tailColumn (κ:=κ) W n μ)ᴴ*tailColumn (κ:=κ) W n μ=1 :=
  joint_isometry _ n

theorem column_cross (W Z : WindowUnitaryFamily) (n : ℕ)
    (R : Operator (Index × κ)) (η ξ : Word n) (i j : Index) (a b : κ) :
    (jointColumn W n*R*(jointColumn Z n)ᴴ : Operator ((Word n × Index) × κ))
      ((η,i),a) ((ξ,j),b)=
      ((path W n η ⊗ₖ (1:Operator κ))*R*
        (path Z n ξ ⊗ₖ (1:Operator κ))ᴴ) (i,a) (j,b) := by
  simp only [jointColumn,column,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]

def prefixBlock (W : WindowUnitaryFamily) (n : ℕ) (R : Operator (Index × κ))
    (μ ν : Fin 4) : Operator ((Word n × Index) × κ) :=
  (jointCoherent W (1+n) R).submatrix
    (fun p => ((append 1 n ((),μ) p.1.1,p.1.2),p.2))
    (fun p => ((append 1 n ((),ν) p.1.1,p.1.2),p.2))

theorem first_step_factorization (W : WindowUnitaryFamily) (n : ℕ)
    (R : Operator (Index × κ)) (μ ν : Fin 4) :
    prefixBlock W n R μ ν =
      tailColumn W n μ*
        ((branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))*R*
          (branchStep (parent W 0 ()) ν ⊗ₖ (1:Operator κ))ᴴ)*
        (tailColumn W n ν)ᴴ := by
  ext ⟨⟨η,i⟩,a⟩ ⟨⟨ξ,j⟩,b⟩
  change (jointColumn W (1+n)*R*(jointColumn W (1+n))ᴴ :
    Operator ((Word (1+n) × Index) × κ))
    ((append 1 n ((),μ) η,i),a) ((append 1 n ((),ν) ξ,j),b) = _
  rw [column_cross]
  change _ = (jointColumn (rooted W 1 ((),μ)) n * _ *
    (jointColumn (rooted W 1 ((),ν)) n)ᴴ : Operator ((Word n × Index) × κ))
      ((η,i),a) ((ξ,j),b)
  rw [column_cross]
  have hμ : path W (1+n) (append 1 n ((),μ) η)=
      path (rooted W 1 ((),μ)) n η*branchStep (parent W 0 ()) μ := by
    simpa only [path,Matrix.mul_one] using path_append W 1 n ((),μ) η
  have hν : path W (1+n) (append 1 n ((),ν) ξ)=
      path (rooted W 1 ((),ν)) n ξ*branchStep (parent W 0 ()) ν := by
    simpa only [path,Matrix.mul_one] using path_append W 1 n ((),ν) ξ
  have hk (A B : M) : (A*B) ⊗ₖ (1:Operator κ)=
      (A ⊗ₖ (1:Operator κ))*(B ⊗ₖ (1:Operator κ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [hμ,hν,hk,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def firstClosed (V : U4) : Matrix (Fin 4) (Fin 4) (Operator (Index × κ)) :=
  fun μ ν => PartVClosedStep.closed V μ ν ⊗ₖ (1:Operator κ)

theorem firstClosed_block (V : U4) (R : Operator (Index × κ)) (μ ν : Fin 4) :
    (firstClosed V * Matrix.single (0:Fin 4) 0 R * (firstClosed V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Index × κ))) μ ν =
      (branchStep V μ ⊗ₖ (1:Operator κ))*R*
        (branchStep V ν ⊗ₖ (1:Operator κ))ᴴ := by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same]
    simp only [firstClosed,PartVClosedStep.blank_step,
      Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose]
  · intro i _ hi
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi,zero_mul]
  · simp

theorem generated_closed_step (W : WindowUnitaryFamily) (n : ℕ)
    (R : Operator (Index × κ)) (μ ν : Fin 4) :
    prefixBlock W n R μ ν =
      tailColumn W n μ*
        ((firstClosed (parent W 0 ()) * Matrix.single (0:Fin 4) 0 R *
          (firstClosed (parent W 0 ()))ᴴ :
          Matrix (Fin 4) (Fin 4) (Operator (Index × κ))) μ ν)*
        (tailColumn W n ν)ᴴ := by
  rw [firstClosed_block,first_step_factorization]

theorem source_observable_pullback (W : WindowUnitaryFamily) (n : ℕ)
    (R : Operator (Index × κ)) (μ : Fin 4) (A : Operator (Index × κ)) :
    (prefixBlock W n R μ μ*
      (tailColumn W n μ*A*(tailColumn W n μ)ᴴ)).trace =
      (((branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))*R*
        (branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))ᴴ)*A).trace := by
  rw [← restriction_trace,first_step_factorization]
  have he : restriction (tailColumn W n μ)
      (tailColumn W n μ*
        ((branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))*R*
          (branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))ᴴ)*
        (tailColumn W n μ)ᴴ)=
        (branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))*R*
          (branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))ᴴ := by
    unfold restriction
    calc
      _ = ((tailColumn W n μ)ᴴ*tailColumn W n μ)*
        ((branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))*R*
          (branchStep (parent W 0 ()) μ ⊗ₖ (1:Operator κ))ᴴ)*
        ((tailColumn W n μ)ᴴ*tailColumn W n μ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [tailColumn_gram,Matrix.one_mul,Matrix.mul_one]
  rw [he]





end
end PartVGeneratedStepLink
