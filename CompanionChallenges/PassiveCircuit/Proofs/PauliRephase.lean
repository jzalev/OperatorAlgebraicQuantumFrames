module
public import Solution.JointBase
@[expose] public section

/-!
# Passive change of the Pauli–Fourier modes

The word basis is the basis of Hilbert–Schmidt operators at a common
grade. The character is exactly D057(b). The identity is on the whole
operator space, before any selection or weighting.
-/
namespace PalomarChallenge.PauliRephase
open Part8Draft Part9Draft
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem letter (s j : Fin 4) :
    pauli s * pauli j = (pauliCharacter s j : ℂ) • (pauli j * pauli s) := by
  ext a b
  fin_cases s <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauliCharacter, pauli, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

theorem commute_word (k : ℕ) (s j : Word k) :
    Q k s * Q k j = (fourierKernel k s j : ℂ) • (Q k j * Q k s) := by
  induction k with
  | zero => simp [Q, fourierKernel]
  | succ k ih =>
    obtain ⟨s,σ⟩ := s
    obtain ⟨j,μ⟩ := j
    change (Q k s ⊗ₖ pauli σ) * (Q k j ⊗ₖ pauli μ) =
      (↑(fourierKernel k s j * pauliCharacter σ μ) : ℂ) •
        ((Q k j ⊗ₖ pauli μ) * (Q k s ⊗ₖ pauli σ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ih s j, letter σ μ,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul]

theorem eigenword (k : ℕ) (s j : Word k) :
    act (barred (Q k s)) (Q k j) = (fourierKernel k s j : ℂ) • Q k j := by
  rw [barred_apply, adjointAction, commute_word k s j, Matrix.smul_mul, Matrix.mul_assoc,
    (Q_involution k s).1, (Q_involution k s).2, Matrix.mul_one]

theorem fixes_identity (k : ℕ) (s : Word k) :
    act (barred (Q k s)) 1 = 1 := by
  rw [barred_apply, adjointAction, Matrix.mul_one, (Q_involution k s).1, (Q_involution k s).2]

theorem rephase (k : ℕ) (s j : Word k) :
    (leftAction (Q k j))ᴴ * barred (Q k s) * leftAction (Q k j) =
      (fourierKernel k s j : ℂ) • barred (Q k s) := by
  have h : (Q k j)ᴴ * Q k s * Q k j = (fourierKernel k s j : ℂ) • Q k s := by
    rw [Matrix.mul_assoc, commute_word k s j, Matrix.mul_smul, ← Matrix.mul_assoc,
      (Q_involution k j).1, (Q_involution k j).2, Matrix.one_mul]
  unfold leftAction barred
  rw [twoSided_adjoint, Matrix.conjTranspose_one]
  unfold twoSided
  rw [Matrix.transpose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h, Matrix.smul_kronecker]

theorem eigenline (k : ℕ) (s j : Word k) :
    barred (Q k s) * frameCorner k j =
      (fourierKernel k s j : ℂ) • frameCorner k j := by
  have h : barred (Q k s) *ᵥ vec (Q k j) = (fourierKernel k s j : ℂ) • vec (Q k j) := by
    funext p
    exact congrArg (fun M => M p.1 p.2) (eigenword k s j)
  rw [frameCorner, frameElement, rawOuter, Matrix.mul_smul, Matrix.mul_vecMulVec, h]
  ext x y
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

#print axioms rephase
#print axioms eigenline
end
end PalomarChallenge.PauliRephase
