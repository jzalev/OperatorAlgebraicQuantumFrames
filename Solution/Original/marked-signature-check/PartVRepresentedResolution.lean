module
public import PartVInteractionBalance
@[expose] public section

/-! Complete the already represented type resolution by its orthogonal
complement. The extra projector is a complement of a representation range,
not an additional particle type. Counts are extended by zero there. -/
namespace PartVRepresentedResolution
open BoundaryV2 ChallengeIV PartVInteractionBalance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

def represented (J : Matrix ι κ ℂ) (X : Operator κ) : Operator ι := J*X*Jᴴ

theorem represented_mul (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (X Y : Operator κ) :
    represented J X*represented J Y=represented J (X*Y) := by
  unfold represented
  calc
    _ = J*X*(Jᴴ*J)*Y*Jᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ,Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem represented_one_left (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (X : Operator κ) :
    (J*Jᴴ)*represented J X=represented J X := by
  simpa only [represented,Matrix.mul_one,Matrix.one_mul] using represented_mul J hJ 1 X

theorem represented_one_right (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (X : Operator κ) :
    represented J X*(J*Jᴴ)=represented J X := by
  simpa only [represented,Matrix.mul_one] using represented_mul J hJ X 1

def completedProjector (P : ProjectionResolution α κ) (J : Matrix ι κ ℂ) :
    Option α → Operator ι
  | none => 1-J*Jᴴ
  | some a => represented J (P.proj a)

def complete (P : ProjectionResolution α κ) (hP : P.support=1)
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) : ProjectionResolution (Option α) ι where
  proj := completedProjector P J
  support := 1
  selfadjoint a := by
    cases a with
    | none => simp [completedProjector,Matrix.conjTranspose_sub]
    | some a => simp only [completedProjector,represented,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,P.selfadjoint,Matrix.mul_assoc]
  orthogonal a b := by
    have hS : (J*Jᴴ)*(J*Jᴴ)=J*Jᴴ := by
      calc
        _ = J*(Jᴴ*J)*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ,Matrix.mul_one]
    cases a with
    | none =>
        cases b with
        | none =>
            simp only [completedProjector,ite_true,Matrix.sub_mul,Matrix.mul_sub,
              Matrix.one_mul,Matrix.mul_one,hS]
            abel
        | some b =>
            simp only [completedProjector,reduceCtorEq,ite_false,Matrix.sub_mul,
              Matrix.one_mul,represented_one_left J hJ,sub_self]
    | some a =>
        cases b with
        | none =>
            simp only [completedProjector,reduceCtorEq,ite_false,Matrix.mul_sub,
              Matrix.mul_one,represented_one_right J hJ,sub_self]
        | some b =>
            simp only [completedProjector,represented_mul J hJ,P.orthogonal,
              Option.some.injEq]
            split_ifs <;> simp [represented]
  sum_eq := by
    simp only [Fintype.sum_option,completedProjector,represented]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,P.sum_eq,hP,Matrix.mul_one]
    abel

def completedWeight (n : α → ℂ) : Option α → ℂ
  | none => 0
  | some a => n a

theorem completed_count (P : ProjectionResolution α κ) (hP : P.support=1)
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (n : α → ℂ) :
    weighted (complete P hP J hJ) (completedWeight n)=represented J (weighted P n) := by
  unfold weighted
  simp only [Fintype.sum_option,complete,completedProjector,completedWeight,
    zero_smul,zero_add,represented,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]



end
end PartVRepresentedResolution
