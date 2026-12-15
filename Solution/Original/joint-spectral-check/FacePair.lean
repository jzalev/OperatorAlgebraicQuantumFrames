module
public import ChallengeIV.FaceGrams
public import ChallengeIV.PauliLabels
public import ChallengeIV.SpectralResolution
@[expose] public section

namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

/-- These are the two terms whose product is the plaquette. -/
theorem swap_children (V : U4) (a b : Fin 4) :
    let J := windowBranch (pauliProductLabel a b)
    adjointAction J (child V a) = child V b ∧
    adjointAction J (child V b) = child V a := by
  have ht : ∀ x y : Fin 4, pauliProductLabel (pauliProductLabel x y) x = y ∧
      pauliProductLabel (pauliProductLabel x y) y = x := by decide
  simp only [child_receiving, (ht a b).1, (ht a b).2, and_self]

theorem branch_properties (a b : Fin 4) (hab : a ≠ b) :
    let J := windowBranch (pauliProductLabel a b)
    Jᴴ = J ∧ J * J = 1 ∧ Matrix.trace J = 0 := by
  let d := pauliProductLabel a b
  have hd : d ≠ 0 := fun h => hab ((receiving_label_temporal a b).mp h).symm
  have hs : (windowBranch d)ᴴ = windowBranch d := by
    simp only [windowBranch, leftAction, twoSided_adjoint, pauli_selfadjoint, Matrix.conjTranspose_one]
  refine ⟨hs, ?_, ?_⟩
  · simpa only [hs] using (windowBranch_unitary d).1
  · change Matrix.trace (windowBranch d) = 0
    clear_value d
    fin_cases d <;> norm_num [windowBranch, leftAction, twoSided, Matrix.trace,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauli, Matrix.kroneckerMap_apply] at *

theorem trace_conj (A : M) (ha : IsMatrixUnitary A) (X : M) :
    Matrix.trace (A * X * Aᴴ) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ha.1, Matrix.one_mul]

theorem face_factorization (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    ∃ J K : M, Jᴴ = J ∧ Kᴴ = K ∧ J * J = 1 ∧ K * K = 1 ∧
      Matrix.trace J = 0 ∧ Matrix.trace K = 0 ∧ plaquette V a b = K * J := by
  let J := windowBranch (pauliProductLabel a b)
  let C := child V a * child V b
  have hc : IsMatrixUnitary C := isMatrixUnitary_mul (child_unitary V a) (child_unitary V b)
  obtain ⟨hs, hj, ht⟩ := branch_properties a b hab
  change Jᴴ = J at hs
  change J * J = 1 at hj
  have hs1 : J * child V a * J = child V b := by
    simpa only [adjointAction, show windowBranch (pauliProductLabel a b) = J from rfl, hs]
      using (swap_children V a b).1
  have hs2 : J * child V b * J = child V a := by
    simpa only [adjointAction, show windowBranch (pauliProductLabel a b) = J from rfl, hs]
      using (swap_children V a b).2
  have hc' : J * C * J = child V b * child V a := by
    calc
      _ = (J * child V a * J) * (J * child V b * J) := by
          simp only [C, Matrix.mul_assoc, show ∀ X : M, J * (J * X) = X from
            fun X => by rw [← Matrix.mul_assoc, hj, Matrix.one_mul]]
      _ = _ := by rw [hs1, hs2]
  refine ⟨J, C * J * Cᴴ, hs, ?_, hj, ?_, ht, (trace_conj C hc J).trans ht, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, Matrix.mul_assoc]
  · have hcancel (X : M) : Cᴴ * (C * X) = X := by
      rw [← Matrix.mul_assoc, hc.1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hcancel]
    rw [← Matrix.mul_assoc J, hj, Matrix.one_mul, hc.2]
  · have h := congrArg Matrix.conjTranspose hc'
    simp only [Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc] at h
    calc
      _ = C * ((child V a)ᴴ * (child V b)ᴴ) := by
        simp only [plaquette, matrixPlaquette, C, Matrix.mul_assoc]
      _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]

theorem trace_pair (J K : M) (hj : J*J=1) (hk : K*K=1)
    (tj : Matrix.trace J = 0) (tk : Matrix.trace K = 0) :
    Matrix.trace (J+K) = 0 ∧ Matrix.trace ((J+K)*(J+K)*(J+K)) = 0 := by
  have h1 : Matrix.trace (J*K*J) = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hj, Matrix.one_mul, tk]
  have h2 : Matrix.trace (K*J*K) = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul, tj]
  simp only [Matrix.add_mul, Matrix.mul_add, hj, hk, Matrix.one_mul, Matrix.trace_add,
    h1, h2, show J*K*K = J by rw [Matrix.mul_assoc,hk,Matrix.mul_one],
    show K*J*J = K by rw [Matrix.mul_assoc,hj,Matrix.mul_one], tj,tk,add_zero,and_self]

/-- Expansion uses all sixteen matrix units, with no normalization or selected input. -/
theorem gram_formula (V : U4) (a b : Fin 4) :
    sampleLeftGram (defect V a b) =
      (8:ℂ) • (1:M) - (plaquette V a b)ᴴ.trace • plaquette V a b -
        (plaquette V a b).trace • (plaquette V a b)ᴴ := by
  have hp : sampleLeftGram (defect V a b) =
      projectedOnePlaquetteLeftGram 1 1 (plaquette V a b) := by
    simp only [sampleLeftGram,projectedOnePlaquetteLeftGram,Fintype.sum_prod_type,
      defect_apply,onePlaquetteDifference,standardMUnit,E,Matrix.one_mul,Matrix.mul_one]
  rw [hp, projectedOnePlaquetteLeftGram_formula _ _ _ Matrix.conjTranspose_one
      Matrix.conjTranspose_one]
  have t : Matrix.trace (1:M) = (4:ℂ) := by norm_num [Matrix.trace, Fintype.card_prod]
  simp only [Matrix.mul_one, Matrix.one_mul, (plaquette_unitary V a b).1,
    (plaquette_unitary V a b).2,t]
  module

theorem gram_square (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    ∃ (H : M) (r : ℂ), H.IsHermitian ∧ H.trace = 0 ∧ (H*H*H).trace = 0 ∧
    sampleLeftGram (defect V a b) = (8+2*r) • (1:M) - r • (H*H) := by
  rw [gram_formula]
  obtain ⟨J,K,hjs,hks,hj,hk,tj,tk,hw⟩ := face_factorization V a b hab
  obtain ⟨t1,t3⟩ := trace_pair J K hj hk tj tk
  refine ⟨J+K, (K*J).trace, ?_, t1, t3, ?_⟩
  · show (J+K)ᴴ = J+K
    rw [Matrix.conjTranspose_add,hjs,hks]
  · rw [hw, Matrix.conjTranspose_mul, hjs,hks,Matrix.trace_mul_comm J K]
    simp only [Matrix.add_mul,Matrix.mul_add,hj,hk]
    module


end
end ActualJointSpectrum
