module
public import PartVDependentResolution
@[expose] public section

/-! Finite comparison spaces can be represented by zero extension in a
single finite grade. This extends matrix coordinates, not the source
density operator by a chosen state or a collection of blank particles. -/
namespace PartVFiniteGradeInclusion
open BoundaryV2 ChallengeIV PartVRepresentedSource
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def coordinateColumn (e : ι ↪ κ) : Matrix κ ι ℂ := fun b a => if b=e a then 1 else 0

theorem coordinate_gram (e : ι ↪ κ) : (coordinateColumn e)ᴴ*coordinateColumn e=1 := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coordinateColumn,Matrix.one_apply]
  rw [Finset.sum_eq_single (e a)]
  · simp [e.injective.eq_iff]
  · intro x _ hx
    simp [hx]
  · simp

def grade (ι : Type) [Fintype ι] : ℕ := Fintype.card ι

def gradeEmbedding (ι : Type) [Fintype ι] : ι ↪ Word (grade ι) :=
  (Fintype.equivFin ι).toEmbedding.trans
    ((Fin.castLEEmb (by
      rw [word_card]
      exact (Fintype.card ι).lt_pow_self (by decide : 1<4) |>.le)).trans
        (Fintype.equivFin (Word (grade ι))).symm.toEmbedding)

def column (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix (Word (grade ι)) ι ℂ :=
  coordinateColumn (gradeEmbedding ι)

theorem column_gram : (column ι)ᴴ*column ι=1 := coordinate_gram _

def represented (A : Operator ι) : Operator (Word (grade ι)) :=
  column ι*A*(column ι)ᴴ

def restricted (R : Operator (Word (grade ι))) : Operator ι :=
  (column ι)ᴴ*R*column ι

theorem exact_pairing (R : Operator (Word (grade ι))) (A : Operator ι) :
    (restricted R*A).trace=(R*represented A).trace := restriction_trace _ _ _

theorem unique_restriction (R : Operator (Word (grade ι))) (Q : Operator ι) :
    (∀ A : Operator ι,(Q*A).trace=(R*represented A).trace) ↔ Q=restricted R :=
  restriction_unique _ _ _

theorem recovery (A : Operator ι) : restricted (represented A)=A := by
  unfold restricted represented
  calc
    _ = ((column ι)ᴴ*column ι)*A*((column ι)ᴴ*column ι) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [column_gram]; simp

theorem restricted_positive (R : Operator (Word (grade ι))) (hR : R.PosSemidef) :
    (restricted R).PosSemidef := restriction_positive _ _ hR

theorem complete_unitary (U : Matrix.unitaryGroup ι ℂ) :
    IsMatrixUnitary (represented (U:Operator ι)+(1-column ι*(column ι)ᴴ)) := by
  let J := column ι
  have hJ : Jᴴ*J=1 := column_gram
  have hu1 : (U:Operator ι)ᴴ*(U:Operator ι)=1 := (Unitary.mem_iff.mp U.property).1
  have hu2 : (U:Operator ι)*(U:Operator ι)ᴴ=1 := (Unitary.mem_iff.mp U.property).2
  have hc : (1-J*Jᴴ)ᴴ=1-J*Jᴴ := by simp
  have hm (A B : Operator ι) : (J*A*Jᴴ)*(J*B*Jᴴ)=J*(A*B)*Jᴴ := by
    calc
      _ = J*A*(Jᴴ*J)*B*Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ]; simp only [Matrix.mul_one,Matrix.mul_assoc]
  have hr (A : Operator ι) : (J*A*Jᴴ)*(1-J*Jᴴ)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    have he : (J*A*Jᴴ)*(J*Jᴴ)=J*A*Jᴴ := by
      calc
        _ = J*A*(Jᴴ*J)*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ,Matrix.mul_one]
    rw [he,sub_self]
  have hl (A : Operator ι) : (1-J*Jᴴ)*(J*A*Jᴴ)=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    have he : (J*Jᴴ)*(J*A*Jᴴ)=J*A*Jᴴ := by
      calc
        _ = J*(Jᴴ*J)*A*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ,Matrix.mul_one]
    rw [he,sub_self]
  have hcc : (1-J*Jᴴ)*(1-J*Jᴴ)=1-J*Jᴴ := by
    have he : J*Jᴴ*(J*Jᴴ)=J*Jᴴ := by
      calc
        _ = J*(Jᴴ*J)*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ,Matrix.mul_one]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,he,sub_self,
      sub_zero]
  constructor
  · change (J*(U:Operator ι)*Jᴴ+(1-J*Jᴴ))ᴴ*
      (J*(U:Operator ι)*Jᴴ+(1-J*Jᴴ))=1
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hc]
    rw [← Matrix.mul_assoc J (U:Operator ι)ᴴ Jᴴ]
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hm,hr,hl,hcc,hu1]
    simp
  · change (J*(U:Operator ι)*Jᴴ+(1-J*Jᴴ))*
      (J*(U:Operator ι)*Jᴴ+(1-J*Jᴴ))ᴴ=1
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hc]
    rw [← Matrix.mul_assoc J (U:Operator ι)ᴴ Jᴴ]
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hm,hr,hl,hcc,hu2]
    simp






end
end PartVFiniteGradeInclusion
