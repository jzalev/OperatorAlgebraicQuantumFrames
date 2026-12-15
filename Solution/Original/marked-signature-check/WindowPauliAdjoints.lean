module
public import ChallengeIV.Core
@[expose] public section

/-! The canonical Pauli involutions on the four-dimensional operator
window, distinguished from one-sided branch maps and from quadratic
defect observables. No parent, spectrum, or partition is prescribed. -/
namespace WindowPauliAdjoints
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def conjugation (mu : Fin 4) : WindowOperator := barredUnitary (pauli mu)

def signs (mu a : Fin 4) : ℂ := if mu = 0 ∨ a = 0 ∨ mu = a then 1 else -1

theorem selfadjoint (mu : Fin 4) : (conjugation mu)ᴴ = conjugation mu := by
  rw [conjugation, barredUnitary_adjoint, pauli_selfadjoint]

theorem square (mu : Fin 4) : conjugation mu * conjugation mu = 1 := by
  rw [conjugation, barredUnitary_mul, pauli_square, barredUnitary_one]

theorem expansion (mu : Fin 4) :
    conjugation mu = ∑ a : Fin 4, signs mu a • pauliLine a := by
  fin_cases mu <;> ext ⟨i,j⟩ ⟨a,b⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [conjugation, barredUnitary, twoSided, pauli, signs,
      pauliLine, rawOuter, vec, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem multiply_diagonal (mu nu : Fin 4) :
    conjugation mu * conjugation nu =
      ∑ a : Fin 4, (signs mu a * signs nu a) • pauliLine a := by
  rw [expansion, expansion]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pauliLine_product]
  simp [smul_smul, mul_comm]

theorem commute (mu nu : Fin 4) : Commute (conjugation mu) (conjugation nu) := by
  show _ = _
  rw [multiply_diagonal, multiply_diagonal]
  simp only [mul_comm]

theorem two_generators : conjugation 1 * conjugation 3 = conjugation 2 := by
  rw [multiply_diagonal, expansion]
  apply Finset.sum_congr rfl
  intro a _
  fin_cases a <;> norm_num [signs]

theorem trace_product (a b : Fin 4) :
    Matrix.trace (pauli a * pauli b) = if a = b then 2 else 0 := by
  simpa only [pauli_selfadjoint] using pauli_trace_inner a b

theorem orthogonal (mu nu : Fin 4) :
    Matrix.trace ((conjugation mu)ᴴ * conjugation nu) = if mu = nu then 4 else 0 := by
  rw [selfadjoint, conjugation, conjugation, barredUnitary_mul]
  simp only [barredUnitary, twoSided, Matrix.trace_kronecker, Matrix.trace_transpose,
    Matrix.conjTranspose_mul, pauli_selfadjoint, trace_product]
  by_cases h : mu = nu <;> norm_num [h, Ne.symm]

theorem binary_resolution (a : Fin 4) :
    pauliLine a = (1/4 : ℂ) •
      ((1 + signs 1 a • conjugation 1) * (1 + signs 3 a • conjugation 3)) := by
  fin_cases a <;> ext ⟨i,j⟩ ⟨a,b⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [conjugation, barredUnitary, twoSided, pauli, signs,
      pauliLine, rawOuter, vec, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Fin.sum_univ_four, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem fourier_inverse (a : Fin 4) :
    pauliLine a = (1/4 : ℂ) • ∑ mu : Fin 4, signs mu a • conjugation mu := by
  fin_cases a <;> ext ⟨i,j⟩ ⟨a,b⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [conjugation, barredUnitary, twoSided, pauli, signs,
      pauliLine, rawOuter, vec, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.one_apply]

/-- The full sixteen-element Pauli basis one operator level higher. -/
def actionBasis (ab : Fin 4 × Fin 4) : WindowOperator :=
  twoSided (pauli ab.1) (pauli ab.2)

theorem action_pairing (ab cd : Fin 4 × Fin 4) :
    Matrix.trace ((actionBasis ab)ᴴ * actionBasis cd) = if ab = cd then 4 else 0 := by
  unfold actionBasis
  rw [twoSided_adjoint, pauli_selfadjoint, pauli_selfadjoint, twoSided_mul]
  simp only [twoSided, Matrix.trace_kronecker, Matrix.trace_transpose, trace_product]
  by_cases ha : ab.1 = cd.1 <;> by_cases hb : ab.2 = cd.2 <;>
    norm_num [ha, hb, Ne.symm, Prod.ext_iff]

theorem action_independent : LinearIndependent ℂ actionBasis := by
  rw [linearIndependent_iff']
  intro indices coefficients hsum i hi
  have h := congrArg (fun X : WindowOperator => Matrix.trace ((actionBasis i)ᴴ * X)) hsum
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    action_pairing, mul_zero, Matrix.trace_zero] at h
  rw [Finset.sum_eq_single i] at h
  · simpa [smul_eq_mul] using h
  · intro j _ hji
    simp [Ne.symm hji]
  · exact fun h => (h hi).elim

def fullBasis : Module.Basis (Fin 4 × Fin 4) ℂ WindowOperator :=
  basisOfLinearIndependentOfCardEqFinrank action_independent (by
    simp [WindowOperator, Superoperator, Module.finrank_matrix])








end
end WindowPauliAdjoints
