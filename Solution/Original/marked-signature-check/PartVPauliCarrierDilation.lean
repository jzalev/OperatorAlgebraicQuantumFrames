module
public import PartVPositiveTensor
@[expose] public section

/-! Recheck the exact Pauli-coordinate block identity against the current
closed dilation, without importing the earlier Part IV representation model.
Source identity: PartIVLinkedRecordVisibilityV2, closedPauliBoundaryBlock_eq. -/
namespace PartVPauliCarrierDilation
open BoundaryV2 ChallengeIV
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def reindex : Operator (WindowIndex × κ) ≃+* Operator (Fin 4 × κ) :=
  Matrix.reindexRingEquiv ℂ (Equiv.prodCongr windowIndexEquiv (Equiv.refl κ))

def alignment : Operator (Fin 4 × κ) := windowPauliFrame ⊗ₖ (1:Operator κ)

private theorem alignment_unitary : IsMatrixUnitary (alignment (κ:=κ)) := by
  constructor <;>
    simp only [alignment,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,windowPauliFrame_unitary.1,windowPauliFrame_unitary.2,
      one_mul,Matrix.one_kronecker_one]

def closedPauliBoundaryBlock (S : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    Operator (Fin 4 × κ) :=
  let e := reindex (κ:=κ)
  let F := alignment (κ:=κ)
  let D := measurementDilationWithSuffix (κ:=κ)
  let X := e.symm (adjointAction F S)
  adjointAction Fᴴ (e ((D * Matrix.single (0:Fin 4) 0 X * Dᴴ :
    Matrix (Fin 4) (Fin 4) (Operator (WindowIndex × κ))) μ ν))

theorem closedPauliBoundaryBlock_eq (S : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    closedPauliBoundaryBlock S μ ν =
      (boundaryMatrixUnit μ μ ⊗ₖ (1:Operator κ)) * S *
        (boundaryMatrixUnit ν ν ⊗ₖ (1:Operator κ)) := by
  let e := reindex (κ:=κ)
  let F := alignment (κ:=κ)
  have hF := alignment_unitary (κ:=κ)
  have hPauli (a : Fin 4) :
      adjointAction Fᴴ (e (pauliLine a ⊗ₖ (1:Operator κ))) =
        boundaryMatrixUnit a a ⊗ₖ (1:Operator κ) := by
    have h := congrArg (fun M : M4 => M ⊗ₖ (1:Operator κ))
      (boundaryInPauliCoordinates_pauliLine a)
    have he : e (pauliLine a ⊗ₖ (1:Operator κ)) =
        windowToBoundary (pauliLine a) ⊗ₖ (1:Operator κ) := rfl
    rw [he]
    simpa only [F,alignment,boundaryInPauliCoordinates,adjointAction,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul,one_mul] using h
  let D := measurementDilationWithSuffix (κ:=κ)
  change adjointAction Fᴴ (e ((D * Matrix.single (0:Fin 4) 0
    (e.symm (adjointAction F S)) * Dᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (WindowIndex × κ))) μ ν)) = _
  rw [measurementDilationWithSuffix_block,map_mul,map_mul,RingEquiv.apply_symm_apply]
  change adjointAction Fᴴ (e (pauliLine μ ⊗ₖ 1) * adjointAction F S *
    e (pauliLine ν ⊗ₖ 1)) = _
  have hmul (A B : Operator (Fin 4 × κ)) :
      adjointAction Fᴴ (A*B) = adjointAction Fᴴ A * adjointAction Fᴴ B := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose,mul_assoc]
    rw [← mul_assoc F Fᴴ (B*F),hF.2,one_mul]
  have hinv : adjointAction Fᴴ (adjointAction F S)=S :=
    congrFun (adjointAction_adjoint_inverse hF).1 S
  rw [hmul,hmul,hPauli,hPauli,hinv]

/-- The entire joint operator, including an arbitrary unresolved carrier
factor, is reconstructed from all source and target blocks. -/
theorem full_joint_recover (S : Operator (Fin 4 × κ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, closedPauliBoundaryBlock S μ ν)=S := by
  have hsum : (∑ a : Fin 4, boundaryMatrixUnit a a ⊗ₖ (1:Operator κ))=1 := by
    calc
      _ = (∑ a : Fin 4, boundaryMatrixUnit a a) ⊗ₖ (1:Operator κ) := by
        ext ⟨a,x⟩ ⟨b,y⟩
        simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
      _ = 1 := by
        rw [show (∑ a : Fin 4, boundaryMatrixUnit a a)=1 from Matrix.sum_single_one,
          Matrix.one_kronecker_one]
  simp only [closedPauliBoundaryBlock_eq,← Matrix.mul_sum,hsum,mul_one,
    ← Matrix.sum_mul,one_mul]

omit [Fintype κ] in
private theorem sum_tensor (F : Fin 4 → WindowOperator) :
    (∑ a : Fin 4, F a ⊗ₖ (1:Operator κ))=(∑ a : Fin 4,F a) ⊗ₖ (1:Operator κ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

theorem full_joint_unitary :
    (measurementDilationWithSuffix (κ:=κ))ᴴ * measurementDilationWithSuffix = 1 ∧
    measurementDilationWithSuffix * (measurementDilationWithSuffix (κ:=κ))ᴴ = 1 := by
  constructor
  · ext μ ν : 1
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose,
      measurementDilationWithSuffix,Matrix.of_apply,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,one_mul]
    rw [sum_tensor]
    have h := congrArg (fun A => A μ ν) measurementDilation_unitary.1
    change (∑ a : Fin 4, (measurementDilation a μ)ᴴ * measurementDilation a ν) = _ at h
    rw [h]
    by_cases he : μ=ν
    · subst ν; simp
    · simp [he]
  · ext μ ν : 1
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose,
      measurementDilationWithSuffix,Matrix.of_apply,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,one_mul]
    rw [sum_tensor]
    have h := congrArg (fun A => A μ ν) measurementDilation_unitary.2
    change (∑ a : Fin 4, measurementDilation μ a * (measurementDilation ν a)ᴴ) = _ at h
    rw [h]
    by_cases he : μ=ν
    · subst ν; simp
    · simp [he]




end
end PartVPauliCarrierDilation
