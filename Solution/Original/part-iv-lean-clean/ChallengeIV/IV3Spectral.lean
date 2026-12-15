module
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem hermitianSpectralProjector_weighted_sum
    {A : Operator ι} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    ∑ lambda ∈ Finset.univ.image hA.eigenvalues, f lambda • hermitianSpectralProjector hA lambda =
      adjointAction (hA.eigenvectorUnitary : Operator ι)
        (Matrix.diagonal (fun i => f (hA.eigenvalues i))) := by
  classical
  have hdiag : (∑ lambda ∈ Finset.univ.image hA.eigenvalues,
      f lambda • diagonalSpectralProjector hA.eigenvalues lambda) =
        Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonalSpectralProjector,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [Finset.sum_eq_single (hA.eigenvalues i)]
      · simp
      · intro lambda _ hne
        simp [Ne.symm hne]
      · intro hn
        exact (hn (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
    · simp [diagonalSpectralProjector, hij]
  let U : Operator ι := hA.eigenvectorUnitary
  calc
    _ = ∑ lambda ∈ Finset.univ.image hA.eigenvalues,
        U * (f lambda • diagonalSpectralProjector hA.eigenvalues lambda) * Uᴴ := by
      apply Finset.sum_congr rfl
      intro lambda _
      simp only [hermitianSpectralProjector, U, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [adjointAction, ← Matrix.sum_mul, ← Matrix.mul_sum, hdiag]

def spectralRestMomentum (A : Operator ι) (hA : A.PosSemidef) : Operator ι :=
  adjointAction (hA.isHermitian.eigenvectorUnitary : Operator ι)
    (Matrix.diagonal fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ))

theorem spectralRestMomentum_eq_sum (A : Operator ι) (hA : A.PosSemidef) :
    spectralRestMomentum A hA =
      ∑ lambda ∈ Finset.univ.image hA.isHermitian.eigenvalues,
        (Real.sqrt lambda : ℂ) • hermitianSpectralProjector hA.isHermitian lambda := by
  classical
  exact (hermitianSpectralProjector_weighted_sum hA.isHermitian
    (fun lambda => (Real.sqrt lambda : ℂ))).symm

theorem spectralRestMomentum_sq (A : Operator ι) (hA : A.PosSemidef) :
    spectralRestMomentum A hA * spectralRestMomentum A hA = A := by
  let U : Operator ι := hA.isHermitian.eigenvectorUnitary
  have hU : IsMatrixUnitary U :=
    ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  let D := Matrix.diagonal (fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ))
  change adjointAction U D * adjointAction U D = A
  have hmul : adjointAction U D * adjointAction U D = adjointAction U (D * D) := by
    unfold adjointAction
    calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hU.1, mul_one, mul_assoc U D D]
  rw [hmul]
  have hD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) = (hA.isHermitian.eigenvalues i : ℂ)
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hD]
  exact hA.isHermitian.spectral_theorem.symm

theorem spectralRestMomentum_selfadjoint (A : Operator ι) (hA : A.PosSemidef) :
    (spectralRestMomentum A hA).IsHermitian := by
  change (spectralRestMomentum A hA)ᴴ = spectralRestMomentum A hA
  have hstar : star (fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ)) =
      fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ) := by
    funext g
    simp
  simp only [spectralRestMomentum, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hstar, Matrix.mul_assoc]

theorem hermitianSpectralProjector_orthogonal
    {A : Operator ι} (hA : A.IsHermitian) {lambda lambda' : ℝ}
    (hne : lambda ≠ lambda') :
    hermitianSpectralProjector hA lambda * hermitianSpectralProjector hA lambda' = 0 := by
  let U : Operator ι := hA.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : diagonalSpectralProjector hA.eigenvalues lambda *
      diagonalSpectralProjector hA.eigenvalues lambda' = 0 := by
    rw [diagonalSpectralProjector, diagonalSpectralProjector,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hA.eigenvalues i = lambda
      · simp [hi, hne]
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  change (U * diagonalSpectralProjector hA.eigenvalues lambda * Uᴴ) *
    (U * diagonalSpectralProjector hA.eigenvalues lambda' * Uᴴ) = 0
  calc
    _ = U * (diagonalSpectralProjector hA.eigenvalues lambda * (Uᴴ * U) *
        diagonalSpectralProjector hA.eigenvalues lambda') * Uᴴ := by
      simp only [mul_assoc]
    _ = 0 := by rw [hU, mul_one, hdiag, mul_zero, zero_mul]


end
end ChallengeIV
