module
public import Solution.JointBase
@[expose] public section

/-!
# S.V.3(iii) in the actual G008 and D054 coordinates

For an arbitrary incoming operator on a boundary window and remaining
factors, the complete blank-input column carries the rotated Pauli blocks
into the record. Each block has the same internal temporal line. No
factorization of the incoming operator and no dephasing are required.
-/
namespace PalomarChallenge.PassiveJoint
open Part8Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private theorem unrotate (μ : Fin 4) :
    (windowLeft μ)ᴴ *ᵥ vec (pauli μ) = vec (pauli 0) := by
  funext ⟨a,b⟩
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [windowLeft, leftAction, twoSided, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, vec, pauli, Matrix.one_apply, Complex.star_def]

theorem reset (μ : Fin 4) (a b : WindowIndex) :
    ((windowLeft μ)ᴴ * pauliLine μ) a b =
      vec (normalizedPauli 0) a * pauliCoordinates μ b := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (2:ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow]
    norm_num
  rw [pauliLine, rawOuter, Matrix.mul_smul, Matrix.mul_vecMulVec, unrotate]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply,
    normalizedPauli, vec, pauliCoordinates]
  rw [← h]
  ring

/-- A direct identity on the compact D054 column, including all window inputs. -/
theorem column_entry (V : WindowOperator) (μ : Fin 4) (a b : WindowIndex) :
    closedColumn V (μ,a) b =
      vec (normalizedPauli 0) a * (pauliCoordinates * V) μ b := by
  simp only [closedColumn, closedDilation, sub_zero]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [reset,mul_assoc]

theorem temporal_entry (a b : WindowIndex) :
    pauliLine 0 a b = vec (normalizedPauli 0) a * star (vec (normalizedPauli 0) b) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (2:ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow]
    norm_num
  simp [normalizedPauli, vec, pauliLine, rawOuter, Matrix.vecMulVec_apply]
  rw [← h]
  ring

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Output in register, internal boundary, remaining-factor order. -/
def joint (V : WindowOperator) (R : Operator (WindowIndex × κ)) :=
  (closedColumn V ⊗ₖ (1 : Operator κ)) * R * (closedColumn V ⊗ₖ (1 : Operator κ))ᴴ

/-- The original joint operator after the parent action, in Pauli coordinates. -/
def rotated (V : WindowOperator) (R : Operator (WindowIndex × κ)) :=
  (pauliCoordinates ⊗ₖ (1 : Operator κ)) *
    adjointAction (V ⊗ₖ (1 : Operator κ)) R * (pauliCoordinates ⊗ₖ (1 : Operator κ))ᴴ

theorem rotated_eq (V : WindowOperator) (R : Operator (WindowIndex × κ)) :
    rotated V R = ((pauliCoordinates * V) ⊗ₖ (1 : Operator κ)) *
      R * ((pauliCoordinates * V) ⊗ₖ (1 : Operator κ))ᴴ := by
  have e : ((pauliCoordinates * V) ⊗ₖ (1 : Operator κ)) =
      (pauliCoordinates ⊗ₖ (1 : Operator κ)) * (V ⊗ₖ (1 : Operator κ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [rotated,adjointAction,e,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype κ] in
private theorem col (V : WindowOperator) (μ : Fin 4) (a : WindowIndex)
    (i : κ) (x : WindowIndex × κ) :
    (closedColumn V ⊗ₖ (1 : Operator κ)) ((μ,a),i) x =
      vec (normalizedPauli 0) a * ((pauliCoordinates * V) ⊗ₖ (1 : Operator κ)) (μ,i) x := by
  simp only [Matrix.kroneckerMap_apply, column_entry, mul_assoc]

/-- Every matrix entry, including μ ≠ ν and arbitrary remaining indices. -/
theorem joint_entry (V : WindowOperator) (R : Operator (WindowIndex × κ))
    (μ ν : Fin 4) (a b : WindowIndex) (i j : κ) :
    joint V R ((μ,a),i) ((ν,b),j) = pauliLine 0 a b * rotated V R (μ,i) (ν,j) := by
  rw [joint,rotated_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, col, star_mul,
    temporal_entry, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

def atLabel (μ : Fin 4) (p : WindowIndex × κ) : (Fin 4 × WindowIndex) × κ :=
  ((μ,p.1),p.2)

/-- S.V.3(iii), with the same residual factor on both sides. -/
theorem joint_block (V : WindowOperator) (R : Operator (WindowIndex × κ))
    (μ ν : Fin 4) :
    (joint V R).submatrix (atLabel μ) (atLabel ν) =
      pauliLine 0 ⊗ₖ ((rotated V R).submatrix (fun i : κ => (μ,i)) (fun j : κ => (ν,j))) := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  exact joint_entry V R μ ν a b i j

/-- Insertion of the blank register in the exact ordering of D054. -/
def insertBlank : Matrix ((Fin 4 × WindowIndex) × κ) (WindowIndex × κ) ℂ :=
  fun q p => if q = atLabel 0 p then 1 else 0

theorem blank_column (V : WindowOperator) :
    (closedDilation V ⊗ₖ (1 : Operator κ)) * insertBlank =
      closedColumn V ⊗ₖ (1 : Operator κ) := by
  ext ⟨⟨μ,a⟩,i⟩ ⟨b,j⟩ : 1
  rw [Matrix.mul_apply]
  simp only [insertBlank, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem blank_input (R : Operator (WindowIndex × κ)) :
    insertBlank * R * insertBlankᴴ =
      (E (0 : Fin 4) 0 ⊗ₖ R).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨μ,a⟩,i⟩ ⟨⟨ν,b⟩,j⟩ : 1
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,insertBlank,atLabel,Prod.mk.injEq,
      Fintype.sum_prod_type,Matrix.submatrix_apply,E,Matrix.kroneckerMap_apply,
      apply_ite (starRingEnd ℂ),hμ,hν,ite_and,eq_comm]

/-- The full closed G008 action with an actual blank register. -/
theorem closed_image (V : WindowOperator) (R : Operator (WindowIndex × κ)) :
    adjointAction (closedDilation V ⊗ₖ (1 : Operator κ))
      ((E (0 : Fin 4) 0 ⊗ₖ R).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      joint V R := by
  rw [← blank_input, joint, ← blank_column, Matrix.conjTranspose_mul, adjointAction]
  simp only [Matrix.mul_assoc]

theorem column_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (closedColumn V)ᴴ * closedColumn V = 1 := by
  have h : closedColumn V =
      (closedDilation V).submatrix id (fun a => (0,a)) := rfl
  rw [h, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id, (closed_dilation V hV).1.1]
  ext a b : 1
  simp [Matrix.submatrix_apply,Matrix.one_apply]

theorem recover (V : WindowOperator) (hV : IsMatrixUnitary V)
    (R : Operator (WindowIndex × κ)) :
    (closedColumn V ⊗ₖ (1 : Operator κ))ᴴ * joint V R *
      (closedColumn V ⊗ₖ (1 : Operator κ)) = R := by
  let C := closedColumn V ⊗ₖ (1 : Operator κ)
  have hs : Cᴴ * C = 1 := by
    unfold C
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, column_gram V hV, Matrix.one_kronecker_one]
  change Cᴴ * (C * R * Cᴴ) * C = R
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs, Matrix.one_mul, Matrix.mul_assoc,
    hs, Matrix.mul_one]

#print axioms column_entry
#print axioms joint_block
#print axioms closed_image
#print axioms recover
end
end PalomarChallenge.PassiveJoint
