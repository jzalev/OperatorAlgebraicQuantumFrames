module
public import ChallengeIV.IV3Curvature
public import ChallengeIV.IV3Quadratic
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder

theorem act_matrix_unit_entry (T : EndM) (a : Index × Index) (i j : Index) :
    act T (E a.1 a.2) i j=T (i,j) a := by
  have hv : vec (E a.1 a.2 : M)=Pi.single a 1 := by
    funext p
    rcases a with ⟨a,b⟩
    rcases p with ⟨i,j⟩
    have he : (a=i ∧ b=j) ↔ (i=a ∧ j=b) := and_congr eq_comm eq_comm
    simp [vec,E,Pi.single_apply,Matrix.single_apply,Prod.mk.injEq,he]
  change (T *ᵥ vec (E a.1 a.2)) (i,j)=_
  rw [hv,Matrix.mulVec_single]
  simp

def sampleLeftGram (T : EndM) : M :=
  ∑ a : Index × Index, act T (E a.1 a.2)*(act T (E a.1 a.2))ᴴ

def sampleRightGram (T : EndM) : M :=
  ∑ a : Index × Index, (act T (E a.1 a.2))ᴴ*act T (E a.1 a.2)

theorem sample_left_entry (T : EndM) (i j : Index) :
    sampleLeftGram T i j = ∑ b : Index, (T*Tᴴ) (i,b) (j,b) := by
  simp only [sampleLeftGram,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,act_matrix_unit_entry]
  exact Finset.sum_comm

theorem sample_right_entry (T : EndM) (i j : Index) :
    sampleRightGram T i j = ∑ b : Index, (T*Tᴴ) (b,j) (b,i) := by
  simp only [sampleRightGram,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,act_matrix_unit_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem right_unitary_gram (T S : EndM) (hS : IsMatrixUnitary S) :
    sampleLeftGram (T*S)=sampleLeftGram T ∧ sampleRightGram (T*S)=sampleRightGram T := by
  have hh : (T*S)*(T*S)ᴴ=T*Tᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = T*(S*Sᴴ)*Tᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS.2,Matrix.mul_one]
  constructor
  · ext i j
    rw [sample_left_entry,sample_left_entry,hh]
  · ext i j
    rw [sample_right_entry,sample_right_entry,hh]

def orderedCurvature (V : U4) (μ ν : Fin 4) : EndM :=
  barredUnitary (child V μ)*barredUnitary (child V ν) -
    barredUnitary (child V ν)*barredUnitary (child V μ)

theorem selected_defect_curvature_grams (V : U4) (P : EndM) (μ ν : Fin 4) :
    sampleLeftGram (P*defect V μ ν)=sampleLeftGram (P*orderedCurvature V μ ν) ∧
    sampleRightGram (P*defect V μ ν)=sampleRightGram (P*orderedCurvature V μ ν) := by
  let S := (barredUnitary (child V μ))ᴴ*(barredUnitary (child V ν))ᴴ
  have hS : IsMatrixUnitary S := isMatrixUnitary_mul
    (isMatrixUnitary_adjoint (barredUnitary_unitary (child_unitary V μ)))
    (isMatrixUnitary_adjoint (barredUnitary_unitary (child_unitary V ν)))
  have he : P*defect V μ ν = (P*orderedCurvature V μ ν)*S := by
    rw [actual_defect_factor]
    simp only [orderedCurvature,S,Matrix.mul_assoc]
  rw [he]
  exact right_unitary_gram _ _ hS

theorem sample_left_positive (T : EndM) : (sampleLeftGram T).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a _
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem sample_right_positive (T : EndM) : (sampleRightGram T).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a _
  exact Matrix.posSemidef_conjTranspose_mul_self _

end
end ChallengeIV
