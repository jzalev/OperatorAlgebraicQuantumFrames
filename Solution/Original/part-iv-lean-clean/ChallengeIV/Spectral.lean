module
public import ChallengeIV.IV1Algebra
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
def quadraticDefectMatrix {κ ι : Type*} [Fintype κ] [Fintype ι]
    (X : κ → Operator ι) : Operator ι :=
  ∑ s, ((X s)ᴴ * X s + X s * (X s)ᴴ)

theorem quadraticDefectMatrix_posSemidef {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) : (quadraticDefectMatrix X).PosSemidef := by
  classical
  rw [quadraticDefectMatrix]
  apply Matrix.posSemidef_sum Finset.univ
  intro s _
  exact (Matrix.posSemidef_conjTranspose_mul_self (X s)).add
    (Matrix.posSemidef_self_mul_conjTranspose (X s))

theorem quadraticDefectMatrix_selfadjoint {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) :
    (quadraticDefectMatrix X)ᴴ = quadraticDefectMatrix X := by
  exact (quadraticDefectMatrix_posSemidef X).isHermitian.eq

/-- Reversing every oriented defect by adjunction leaves the complete
two-sided quadratic operator unchanged. -/
theorem quadraticDefectMatrix_adjoint {κ ι : Type*}
    [Fintype κ] [Fintype ι]
    (X : κ → Operator ι) :
    quadraticDefectMatrix (fun s => (X s)ᴴ) = quadraticDefectMatrix X := by
  classical
  simp only [quadraticDefectMatrix, Matrix.conjTranspose_conjTranspose]
  apply Finset.sum_congr rfl
  intro s _
  exact add_comm _ _

theorem quadraticDefectMatrix_adjoint_charpoly {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) :
    (quadraticDefectMatrix (fun s => (X s)ᴴ)).charpoly =
      (quadraticDefectMatrix X).charpoly := by
  rw [quadraticDefectMatrix_adjoint]

theorem quadraticDefectMatrix_adjoint_roots {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) :
    (quadraticDefectMatrix (fun s => (X s)ᴴ)).charpoly.roots =
      (quadraticDefectMatrix X).charpoly.roots := by
  rw [quadraticDefectMatrix_adjoint]

/-- The three roots of the positive quadratic operator are the three real,
nonnegative Hermitian eigenvalues, counted with multiplicity. -/
theorem quadraticDefectMatrix_three_roots {κ : Type*} [Fintype κ]
    (X : κ → Operator (Fin 3)) :
    (quadraticDefectMatrix X).charpoly.roots =
      Multiset.map
        (RCLike.ofReal ∘ (quadraticDefectMatrix_posSemidef X).isHermitian.eigenvalues)
        Finset.univ.val := by
  let hpos := quadraticDefectMatrix_posSemidef X
  exact hpos.isHermitian.roots_charpoly_eq_eigenvalues

theorem quadraticDefectMatrix_eigenvalues_nonneg {κ : Type*} [Fintype κ]
    (X : κ → Operator (Fin 3)) (g : Fin 3) :
    0 ≤ (quadraticDefectMatrix_posSemidef X).isHermitian.eigenvalues g := by
  exact (quadraticDefectMatrix_posSemidef X).eigenvalues_nonneg g

theorem quadraticDefectMatrix_root_count {κ : Type*} [Fintype κ]
    (X : κ → Operator (Fin 3)) :
    (quadraticDefectMatrix X).charpoly.roots.card = 3 := by
  exact three_dimensional_characteristic_root_count (quadraticDefectMatrix X)

def diagonalEigenvalueMatrix {ι : Type*} [DecidableEq ι]
    (eigenvalue : ι → ℝ) : Operator ι :=
  Matrix.diagonal fun i => (eigenvalue i : ℂ)

/-- The complete diagonal projector for an eigenvalue.  Every repeated copy
of `lambda` is retained. -/
def diagonalSpectralProjector {ι : Type*} [DecidableEq ι]
    (eigenvalue : ι → ℝ) (lambda : ℝ) : Operator ι :=
  Matrix.diagonal fun i => if eigenvalue i = lambda then 1 else 0

theorem diagonalSpectralProjector_selfadjoint {ι : Type*} [DecidableEq ι]
    (eigenvalue : ι → ℝ) (lambda : ℝ) :
    (diagonalSpectralProjector eigenvalue lambda)ᴴ =
      diagonalSpectralProjector eigenvalue lambda := by
  ext i n
  by_cases h : i = n
  · subst n
    simp [diagonalSpectralProjector, Matrix.conjTranspose_apply]
  · simp [diagonalSpectralProjector, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem diagonalSpectralProjector_idempotent {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (eigenvalue : ι → ℝ) (lambda : ℝ) :
    diagonalSpectralProjector eigenvalue lambda *
        diagonalSpectralProjector eigenvalue lambda =
      diagonalSpectralProjector eigenvalue lambda := by
  rw [diagonalSpectralProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : eigenvalue i = lambda <;> simp [hi]

theorem diagonalSpectralProjector_sandwich {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (eigenvalue : ι → ℝ) (lambda : ℝ) :
    diagonalSpectralProjector eigenvalue lambda *
          diagonalEigenvalueMatrix eigenvalue *
          diagonalSpectralProjector eigenvalue lambda =
      (lambda : ℂ) • diagonalSpectralProjector eigenvalue lambda := by
  rw [diagonalSpectralProjector, diagonalEigenvalueMatrix,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i n
  by_cases h : i = n
  · subst n
    by_cases hi : eigenvalue i = lambda <;> simp [hi]
  · simp [h]

/-- Spectral projector transported from the diagonal eigenbasis back to the
original Hermitian frame. -/
def hermitianSpectralProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) : Operator ι :=
  (hA.eigenvectorUnitary : Operator ι) *
    diagonalSpectralProjector hA.eigenvalues lambda *
    (hA.eigenvectorUnitary : Operator ι)ᴴ

theorem hermitianSpectralProjector_selfadjoint {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) :
    (hermitianSpectralProjector hA lambda)ᴴ =
      hermitianSpectralProjector hA lambda := by
  simp only [hermitianSpectralProjector, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonalSpectralProjector_selfadjoint,
    mul_assoc]

theorem hermitianSpectralProjector_idempotent {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) :
    hermitianSpectralProjector hA lambda *
        hermitianSpectralProjector hA lambda =
      hermitianSpectralProjector hA lambda := by
  let U : Operator ι := hA.eigenvectorUnitary
  let P := diagonalSpectralProjector hA.eigenvalues lambda
  have hU :
      Uᴴ * U = 1 := by
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  change (U * P * Uᴴ) * (U * P * Uᴴ) = U * P * Uᴴ
  calc
    (U * P * Uᴴ) * (U * P * Uᴴ) =
        U * P * (Uᴴ * U) * P * Uᴴ := by simp only [mul_assoc]
    _ = U * (P * P) * Uᴴ := by rw [hU]; simp only [mul_one, mul_assoc]
    _ = U * P * Uᴴ := by
      rw [show P * P = P from diagonalSpectralProjector_idempotent _ _]

theorem hermitianSpectralProjector_sandwich {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) :
    hermitianSpectralProjector hA lambda * A *
        hermitianSpectralProjector hA lambda =
      (lambda : ℂ) • hermitianSpectralProjector hA lambda := by
  let P := hermitianSpectralProjector hA lambda
  let U : Operator ι := hA.eigenvectorUnitary
  let D := diagonalEigenvalueMatrix hA.eigenvalues
  have hU : Uᴴ * U = 1 := by
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * Uᴴ := by
    calc
      A = Unitary.conjStarAlgAut ℂ (Operator ι) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
      _ = U * D * Uᴴ := by rfl
  calc
    P * A * P = P * (U * D * Uᴴ) * P :=
      congrArg (fun Z : Operator ι => P * Z * P) hspec
    _ = (U * diagonalSpectralProjector hA.eigenvalues lambda * Uᴴ) *
          (U * D * Uᴴ) *
          (U * diagonalSpectralProjector hA.eigenvalues lambda * Uᴴ) := by
      rfl
    _ = U * diagonalSpectralProjector hA.eigenvalues lambda *
          (Uᴴ * U) * D * (Uᴴ * U) *
          diagonalSpectralProjector hA.eigenvalues lambda * Uᴴ := by
      simp only [mul_assoc]
    _ = U *
          (diagonalSpectralProjector hA.eigenvalues lambda * D *
            diagonalSpectralProjector hA.eigenvalues lambda) * Uᴴ := by
      rw [hU]
      simp only [mul_one, mul_assoc]
    _ = U * ((lambda : ℂ) •
          diagonalSpectralProjector hA.eigenvalues lambda) * Uᴴ := by
      rw [diagonalSpectralProjector_sandwich]
    _ = (lambda : ℂ) • P := by
      simp only [P, hermitianSpectralProjector, U, Matrix.mul_smul,
        Matrix.smul_mul]

/-- Positive local weight of a spectral sector. -/
def spectralWeight {ι : Type*} [Fintype ι]
    (rho P : Operator ι) : ℂ :=
  Matrix.trace (rho * P)

/-- Quadratic weight of the same sector. -/
def spectralQuadraticWeight {ι : Type*} [Fintype ι]
    (rho P A : Operator ι) : ℂ :=
  Matrix.trace (rho * (P * A * P))

/-- The ratio identity is forced by the spectral-projector equation
`P A P = lambda P`; no probability weight or mass value is inserted. -/
theorem spectralQuadraticWeight_eq {ι : Type*} [Fintype ι]
    (rho P A : Operator ι) (lambda : ℂ)
    (hspectral : P * A * P = lambda • P) :
    spectralQuadraticWeight rho P A =
      lambda * spectralWeight rho P := by
  rw [spectralQuadraticWeight, spectralWeight, hspectral, Matrix.mul_smul,
    Matrix.trace_smul]
  rfl

theorem spectral_ratio_eq {ι : Type*} [Fintype ι]
    (rho P A : Operator ι) (lambda : ℂ)
    (hspectral : P * A * P = lambda • P)
    (hnonzero : spectralWeight rho P ≠ 0) :
    spectralQuadraticWeight rho P A / spectralWeight rho P = lambda := by
  rw [spectralQuadraticWeight_eq rho P A lambda hspectral]
  exact mul_div_cancel_right₀ lambda hnonzero

/-- For a Hermitian operator, the repeated-eigenvalue spectral sector constructed
above satisfies the quadratic-weight identity without supplying a projector as
additional data. -/
theorem hermitianSpectralQuadraticWeight_eq {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (rho A : Operator ι) (hA : A.IsHermitian) (lambda : ℝ) :
    spectralQuadraticWeight rho (hermitianSpectralProjector hA lambda) A =
      (lambda : ℂ) *
        spectralWeight rho (hermitianSpectralProjector hA lambda) := by
  exact spectralQuadraticWeight_eq rho
    (hermitianSpectralProjector hA lambda) A (lambda : ℂ)
    (hermitianSpectralProjector_sandwich hA lambda)

/-- The corresponding nonzero local weight returns the Hermitian eigenvalue;
its multiplicity is retained by `hermitianSpectralProjector`. -/
theorem hermitianSpectral_ratio_eq {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (rho A : Operator ι) (hA : A.IsHermitian) (lambda : ℝ)
    (hnonzero :
      spectralWeight rho (hermitianSpectralProjector hA lambda) ≠ 0) :
    spectralQuadraticWeight rho (hermitianSpectralProjector hA lambda) A /
        spectralWeight rho (hermitianSpectralProjector hA lambda) =
      (lambda : ℂ) := by
  exact spectral_ratio_eq rho (hermitianSpectralProjector hA lambda) A
    (lambda : ℂ) (hermitianSpectralProjector_sandwich hA lambda) hnonzero

/-- Finite event restriction of the spectral weight. -/
def pushedSpectralWeight {e ι : Type*} [Fintype e] [Fintype ι]
    (M : Finset e) (rho : e → Operator ι) (P : Operator ι) : ℂ :=
  ∑ a ∈ M, spectralWeight (rho a) P

/-- Finite event restriction of the quadratic spectral weight. -/
def pushedSpectralQuadraticWeight {e ι : Type*} [Fintype e] [Fintype ι]
    (M : Finset e) (rho : e → Operator ι) (P A : Operator ι) : ℂ :=
  ∑ a ∈ M, spectralQuadraticWeight (rho a) P A

/-- Linearity forces the spectral ratio identity on every finite event region. -/
theorem pushedSpectralQuadraticWeight_eq {e ι : Type*}
    [Fintype e] [Fintype ι]
    (M : Finset e) (rho : e → Operator ι) (P A : Operator ι) (lambda : ℂ)
    (hspectral : P * A * P = lambda • P) :
    pushedSpectralQuadraticWeight M rho P A =
      lambda * pushedSpectralWeight M rho P := by
  simp only [pushedSpectralQuadraticWeight, pushedSpectralWeight,
    spectralQuadraticWeight_eq _ _ _ lambda hspectral, Finset.mul_sum]

theorem pushedSpectral_ratio_eq {e ι : Type*}
    [Fintype e] [Fintype ι]
    (M : Finset e) (rho : e → Operator ι) (P A : Operator ι) (lambda : ℂ)
    (hspectral : P * A * P = lambda • P)
    (hnonzero : pushedSpectralWeight M rho P ≠ 0) :
    pushedSpectralQuadraticWeight M rho P A /
        pushedSpectralWeight M rho P = lambda := by
  rw [pushedSpectralQuadraticWeight_eq M rho P A lambda hspectral]
  exact mul_div_cancel_right₀ lambda hnonzero

/-- The same forced ratio holds after finite event restriction for the spectral
projector constructed from a Hermitian operator. -/
theorem pushedHermitianSpectral_ratio_eq {e ι : Type*}
    [Fintype e] [Fintype ι] [DecidableEq ι]
    (M : Finset e) (rho : e → Operator ι)
    (A : Operator ι) (hA : A.IsHermitian) (lambda : ℝ)
    (hnonzero :
      pushedSpectralWeight M rho (hermitianSpectralProjector hA lambda) ≠ 0) :
    pushedSpectralQuadraticWeight M rho
        (hermitianSpectralProjector hA lambda) A /
        pushedSpectralWeight M rho (hermitianSpectralProjector hA lambda) =
      (lambda : ℂ) := by
  exact pushedSpectral_ratio_eq M rho
    (hermitianSpectralProjector hA lambda) A (lambda : ℂ)
    (hermitianSpectralProjector_sandwich hA lambda) hnonzero

end
end ChallengeIV
