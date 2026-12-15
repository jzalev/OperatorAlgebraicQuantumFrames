module
public import ChallengeIV.IV1Fixed
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder

def standardMUnit (a : Index × Index) : M := Matrix.single a.1 a.2 1
theorem matrixUnit_sandwich_sum (A : M) :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (b, a) * A *
        standardMUnit (a, b)) =
      Matrix.scalar Index (Matrix.trace A) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [standardMUnit, Matrix.trace,
      Matrix.scalar_apply, Matrix.single_apply]
  · have hnone (c : Index) : ¬(c = i ∧ c = j) := by
      rintro ⟨rfl, h⟩
      exact hij h
    simp [standardMUnit, Matrix.trace,
      Matrix.scalar_apply, hnone, hij]

theorem matrixUnit_sandwich_sum_swapped (A : M) :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (a, b) * A *
        standardMUnit (b, a)) =
      Matrix.scalar Index (Matrix.trace A) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [standardMUnit, Matrix.trace,
      Matrix.scalar_apply, Matrix.single_apply]
  · have hnone (c : Index) : ¬(c = i ∧ c = j) := by
      rintro ⟨rfl, h⟩
      exact hij h
    simp [standardMUnit, Matrix.trace,
      Matrix.scalar_apply, hnone, hij]

theorem matrixUnit_resolution :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (b, a) *
        standardMUnit (a, b)) =
      (4 : ℂ) • (1 : M) := by
  calc
    _ = Matrix.scalar Index (Matrix.trace (1 : M)) := by
      simpa only [mul_one] using matrixUnit_sandwich_sum (1 : M)
    _ = (4 : ℂ) • (1 : M) := by
      classical
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

theorem matrixUnit_resolution_swapped :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (a, b) *
        standardMUnit (b, a)) =
      (4 : ℂ) • (1 : M) := by
  calc
    _ = Matrix.scalar Index (Matrix.trace (1 : M)) := by
      simpa only [mul_one] using
        matrixUnit_sandwich_sum_swapped (1 : M)
    _ = (4 : ℂ) • (1 : M) := by
      classical
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

@[simp] theorem standardMUnit_adjoint (a b : Index) :
    (standardMUnit (a, b))ᴴ =
      standardMUnit (b, a) := by
  simp [standardMUnit, Matrix.conjTranspose_single]

theorem left_mul_matrixUnit_sandwich_sum (W A : M) :
    (∑ a : Index, ∑ b : Index,
      W * standardMUnit (b, a) * A *
        standardMUnit (a, b)) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = W * (∑ a : Index, ∑ b : Index,
        standardMUnit (b, a) * A *
          standardMUnit (a, b)) := by
            simp only [Finset.mul_sum, mul_assoc]
    _ = W * Matrix.scalar Index (Matrix.trace A) := by
          rw [matrixUnit_sandwich_sum]
    _ = (Matrix.trace A) • W := by
          change W * Matrix.diagonal (fun _ : Index => Matrix.trace A) = _
          exact (Matrix.smul_eq_mul_diagonal W (Matrix.trace A)).symm

theorem right_mul_matrixUnit_sandwich_sum (A W : M) :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (b, a) * A *
        standardMUnit (a, b) * W) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = (∑ a : Index, ∑ b : Index,
        standardMUnit (b, a) * A *
          standardMUnit (a, b)) * W := by
            simp only [Finset.sum_mul, mul_assoc]
    _ = Matrix.scalar Index (Matrix.trace A) * W := by
          rw [matrixUnit_sandwich_sum]
    _ = (Matrix.trace A) • W := by
          change Matrix.diagonal (fun _ : Index => Matrix.trace A) * W = _
          exact (Matrix.smul_eq_diagonal_mul W (Matrix.trace A)).symm

theorem left_mul_matrixUnit_sandwich_sum_swapped (W A : M) :
    (∑ a : Index, ∑ b : Index,
      W * standardMUnit (a, b) * A *
        standardMUnit (b, a)) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = W * (∑ a : Index, ∑ b : Index,
        standardMUnit (a, b) * A *
          standardMUnit (b, a)) := by
            simp only [Finset.mul_sum, mul_assoc]
    _ = W * Matrix.scalar Index (Matrix.trace A) := by
          rw [matrixUnit_sandwich_sum_swapped]
    _ = (Matrix.trace A) • W := by
          change W * Matrix.diagonal (fun _ : Index => Matrix.trace A) = _
          exact (Matrix.smul_eq_mul_diagonal W (Matrix.trace A)).symm

theorem right_mul_matrixUnit_sandwich_sum_swapped (A W : M) :
    (∑ a : Index, ∑ b : Index,
      standardMUnit (a, b) * A *
        standardMUnit (b, a) * W) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = (∑ a : Index, ∑ b : Index,
        standardMUnit (a, b) * A *
          standardMUnit (b, a)) * W := by
            simp only [Finset.sum_mul, mul_assoc]
    _ = Matrix.scalar Index (Matrix.trace A) * W := by
          rw [matrixUnit_sandwich_sum_swapped]
    _ = (Matrix.trace A) • W := by
          change Matrix.diagonal (fun _ : Index => Matrix.trace A) * W = _
          exact (Matrix.smul_eq_diagonal_mul W (Matrix.trace A)).symm

theorem conjugated_matrixUnit_resolution
    (W : M) (hW : IsMatrixUnitary W) :
    (∑ a : Index, ∑ b : Index,
      W * standardMUnit (b, a) *
        standardMUnit (a, b) * Wᴴ) =
      (4 : ℂ) • (1 : M) := by
  classical
  calc
    _ = W * (∑ a : Index, ∑ b : Index,
        standardMUnit (b, a) *
          standardMUnit (a, b)) * Wᴴ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = W * ((4 : ℂ) • (1 : M)) * Wᴴ := by
          rw [matrixUnit_resolution]
    _ = (4 : ℂ) • (W * Wᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
    _ = (4 : ℂ) • (1 : M) := by rw [hW.2]

theorem conjugated_matrixUnit_resolution_swapped
    (W : M) (hW : IsMatrixUnitary W) :
    (∑ a : Index, ∑ b : Index,
      W * standardMUnit (a, b) *
        standardMUnit (b, a) * Wᴴ) =
      (4 : ℂ) • (1 : M) := by
  classical
  calc
    _ = W * (∑ a : Index, ∑ b : Index,
        standardMUnit (a, b) *
          standardMUnit (b, a)) * Wᴴ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = W * ((4 : ℂ) • (1 : M)) * Wᴴ := by
          rw [matrixUnit_resolution_swapped]
    _ = (4 : ℂ) • (W * Wᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
    _ = (4 : ℂ) • (1 : M) := by rw [hW.2]

def onePlaquetteDifference (W X : M) : M :=
  adjointAction W X - X

def onePlaquetteQuadratic (W : M) : M :=
  ∑ a : Index, ∑ b : Index,
    let D := onePlaquetteDifference W (standardMUnit (a, b))
    Dᴴ * D + D * Dᴴ

theorem onePlaquetteQuadratic_term
    (W E : M) (hW : IsMatrixUnitary W) :
    let D := onePlaquetteDifference W E
    Dᴴ * D + D * Dᴴ =
      W * Eᴴ * E * Wᴴ - W * Eᴴ * Wᴴ * E -
        Eᴴ * W * E * Wᴴ + Eᴴ * E +
      (W * E * Eᴴ * Wᴴ - W * E * Wᴴ * Eᴴ -
        E * W * Eᴴ * Wᴴ + E * Eᴴ) := by
  simp only [onePlaquetteDifference, adjointAction,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = W * Eᴴ * (Wᴴ * W) * E * Wᴴ - W * Eᴴ * Wᴴ * E -
          Eᴴ * W * E * Wᴴ + Eᴴ * E +
        (W * E * (Wᴴ * W) * Eᴴ * Wᴴ - W * E * Wᴴ * Eᴴ -
          E * W * Eᴴ * Wᴴ + E * Eᴴ) := by
            noncomm_ring
    _ = _ := by rw [hW.1]; simp

theorem onePlaquetteQuadratic_formula
    (W : M) (hW : IsMatrixUnitary W) :
    onePlaquetteQuadratic W =
      (16 : ℂ) • (1 : M) -
        (2 : ℂ) •
          ((Matrix.trace Wᴴ) • W + (Matrix.trace W) • Wᴴ) := by
  classical
  simp only [onePlaquetteQuadratic]
  simp_rw [onePlaquetteQuadratic_term W _ hW]
  simp only [standardMUnit_adjoint,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [conjugated_matrixUnit_resolution W hW,
    left_mul_matrixUnit_sandwich_sum W Wᴴ,
    right_mul_matrixUnit_sandwich_sum W Wᴴ,
    matrixUnit_resolution,
    conjugated_matrixUnit_resolution_swapped W hW,
    left_mul_matrixUnit_sandwich_sum_swapped W Wᴴ,
    right_mul_matrixUnit_sandwich_sum_swapped W Wᴴ,
    matrixUnit_resolution_swapped]
  module


end
end ChallengeIV
