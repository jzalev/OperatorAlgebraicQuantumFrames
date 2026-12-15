module
public import ChallengeIV.IV1Gram
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
def projectedOnePlaquetteLeftGram
    (P Q W : M) : M :=
  ∑ a : Index, ∑ b : Index,
    let D := onePlaquetteDifference W (standardMUnit (a, b))
    (P * D * Q) * (P * D * Q)ᴴ

def projectedOnePlaquetteRightGram
    (P Q W : M) : M :=
  ∑ a : Index, ∑ b : Index,
    let D := onePlaquetteDifference W (standardMUnit (a, b))
    (P * D * Q)ᴴ * (P * D * Q)

theorem projectedOnePlaquetteLeftGram_formula
    (P Q W : M)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    projectedOnePlaquetteLeftGram P Q W =
      (Matrix.trace (Wᴴ * Q * Q * W)) • (P * W * Wᴴ * P) -
      (Matrix.trace (Wᴴ * Q * Q)) • (P * W * P) -
      (Matrix.trace (Q * Q * W)) • (P * Wᴴ * P) +
      (Matrix.trace (Q * Q)) • (P * P) := by
  classical
  have hterm (E : M) :
      let D := onePlaquetteDifference W E
      (P * D * Q) * (P * D * Q)ᴴ =
        P * W * E * Wᴴ * Q * Q * W * Eᴴ * Wᴴ * P -
        P * W * E * Wᴴ * Q * Q * Eᴴ * P -
        P * E * Q * Q * W * Eᴴ * Wᴴ * P +
        P * E * Q * Q * Eᴴ * P := by
    simp only [onePlaquetteDifference, adjointAction,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hP, hQ,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [mul_assoc]
    abel
  simp only [projectedOnePlaquetteLeftGram]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 :
      (∑ a : Index, ∑ b : Index,
        P * W * standardMUnit (a, b) * Wᴴ * Q * Q * W *
          (standardMUnit (a, b))ᴴ * Wᴴ * P) =
        (Matrix.trace (Wᴴ * Q * Q * W)) • (P * W * Wᴴ * P) := by
    simp_rw [standardMUnit_adjoint]
    calc
      _ = P * W *
          (∑ a : Index, ∑ b : Index,
            standardMUnit (a, b) * (Wᴴ * Q * Q * W) *
              standardMUnit (b, a)) * Wᴴ * P := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = P * W * Matrix.scalar Index
          (Matrix.trace (Wᴴ * Q * Q * W)) * Wᴴ * P := by
            rw [matrixUnit_sandwich_sum_swapped]
      _ = _ := by
            change P * W * Matrix.diagonal
              (fun _ : Index => Matrix.trace (Wᴴ * Q * Q * W)) * Wᴴ * P = _
            rw [← Matrix.smul_eq_mul_diagonal]
            simp only [Matrix.smul_mul]
  have h2 :
      (∑ a : Index, ∑ b : Index,
        P * W * standardMUnit (a, b) * Wᴴ * Q * Q *
          (standardMUnit (a, b))ᴴ * P) =
        (Matrix.trace (Wᴴ * Q * Q)) • (P * W * P) := by
    simp_rw [standardMUnit_adjoint]
    calc
      _ = P * W *
          (∑ a : Index, ∑ b : Index,
            standardMUnit (a, b) * (Wᴴ * Q * Q) *
              standardMUnit (b, a)) * P := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = P * W * Matrix.scalar Index
          (Matrix.trace (Wᴴ * Q * Q)) * P := by
            rw [matrixUnit_sandwich_sum_swapped]
      _ = _ := by
            change P * W * Matrix.diagonal
              (fun _ : Index => Matrix.trace (Wᴴ * Q * Q)) * P = _
            rw [← Matrix.smul_eq_mul_diagonal]
            simp only [Matrix.smul_mul]
  have h3 :
      (∑ a : Index, ∑ b : Index,
        P * standardMUnit (a, b) * Q * Q * W *
          (standardMUnit (a, b))ᴴ * Wᴴ * P) =
        (Matrix.trace (Q * Q * W)) • (P * Wᴴ * P) := by
    simp_rw [standardMUnit_adjoint]
    calc
      _ = P *
          (∑ a : Index, ∑ b : Index,
            standardMUnit (a, b) * (Q * Q * W) *
              standardMUnit (b, a)) * Wᴴ * P := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = P * Matrix.scalar Index
          (Matrix.trace (Q * Q * W)) * Wᴴ * P := by
            rw [matrixUnit_sandwich_sum_swapped]
      _ = _ := by
            change P * Matrix.diagonal
              (fun _ : Index => Matrix.trace (Q * Q * W)) * Wᴴ * P = _
            rw [← Matrix.smul_eq_mul_diagonal]
            simp only [Matrix.smul_mul]
  have h4 :
      (∑ a : Index, ∑ b : Index,
        P * standardMUnit (a, b) * Q * Q *
          (standardMUnit (a, b))ᴴ * P) =
        (Matrix.trace (Q * Q)) • (P * P) := by
    simp_rw [standardMUnit_adjoint]
    calc
      _ = P *
          (∑ a : Index, ∑ b : Index,
            standardMUnit (a, b) * (Q * Q) *
              standardMUnit (b, a)) * P := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = P * Matrix.scalar Index (Matrix.trace (Q * Q)) * P := by
            rw [matrixUnit_sandwich_sum_swapped]
      _ = _ := by
            change P * Matrix.diagonal
              (fun _ : Index => Matrix.trace (Q * Q)) * P = _
            rw [← Matrix.smul_eq_mul_diagonal]
            simp only [Matrix.smul_mul]
  rw [h1, h2, h3, h4]

theorem projectedOnePlaquetteRightGram_eq_leftGram
    (P Q W : M)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    projectedOnePlaquetteRightGram P Q W =
      projectedOnePlaquetteLeftGram Q P W := by
  classical
  rw [projectedOnePlaquetteRightGram, projectedOnePlaquetteLeftGram,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp only [onePlaquetteDifference, adjointAction,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, hP, hQ,
    standardMUnit_adjoint, mul_assoc]

theorem projectedOnePlaquetteRightGram_formula
    (P Q W : M)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    projectedOnePlaquetteRightGram P Q W =
      (Matrix.trace (Wᴴ * P * P * W)) • (Q * W * Wᴴ * Q) -
      (Matrix.trace (Wᴴ * P * P)) • (Q * W * Q) -
      (Matrix.trace (P * P * W)) • (Q * Wᴴ * Q) +
      (Matrix.trace (P * P)) • (Q * Q) := by
  rw [projectedOnePlaquetteRightGram_eq_leftGram P Q W hP hQ,
    projectedOnePlaquetteLeftGram_formula Q P W hQ hP]




end
end ChallengeIV
