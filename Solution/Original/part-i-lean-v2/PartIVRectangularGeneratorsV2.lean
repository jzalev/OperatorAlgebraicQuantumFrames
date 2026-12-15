module
public import PartIVRectangularSymmetryV2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
@[expose] public section

/-!
# Part IV: rectangular-sector generators

This module proves the real dimension of the Hermitian generator space, removes
the one-dimensional common scalar kernel, and verifies that the relative central
generator is Hilbert--Schmidt orthogonal to that removed line.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise ComplexStarModule

section RealImaginary

variable {A : Type*}
variable [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

def realImaginaryEquivSelfAdjoint :
    A ≃ₗ[ℝ] selfAdjoint A × selfAdjoint A where
  toFun a := (realPart a, imaginaryPart a)
  invFun p := (p.1 : A) + Complex.I • (p.2 : A)
  left_inv a := realPart_add_I_smul_imaginaryPart a
  right_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext
    · simp
    · simp
  map_add' a b := by
    ext <;> simp
  map_smul' r a := by
    ext <;> simp

end RealImaginary

variable {L : Type*} [Fintype L]

noncomputable instance selfAdjointMatrixFiniteDimensional :
    FiniteDimensional ℝ (selfAdjoint (Matrix L L ℂ)) :=
  FiniteDimensional.of_injective
    (selfAdjoint.submodule ℝ (Matrix L L ℂ)).subtype
    (Submodule.injective_subtype _)

theorem finrank_selfAdjoint_matrix :
    Module.finrank ℝ (selfAdjoint (Matrix L L ℂ)) =
      Fintype.card L * Fintype.card L := by
  have hEquiv := LinearEquiv.finrank_eq
    (realImaginaryEquivSelfAdjoint (A := Matrix L L ℂ))
  rw [Module.finrank_prod, finrank_real_of_complex,
    Module.finrank_matrix] at hEquiv
  simp only [Module.finrank_self] at hEquiv
  omega

variable [DecidableEq L]
variable {R : Type*} [Fintype R] [DecidableEq R]

def commonScalarGeneratorMap :
    ℝ →ₗ[ℝ]
      selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ) where
  toFun θ :=
    (⟨θ • (1 : Matrix L L ℂ), by simp [selfAdjoint.mem_iff]⟩,
      ⟨θ • (1 : Matrix R R ℂ), by simp [selfAdjoint.mem_iff]⟩)
  map_add' θ φ := by
    ext <;> simp [add_smul]
  map_smul' a θ := by
    ext <;> simp [mul_assoc]

theorem commonScalarGeneratorMap_injective
    [Nonempty L] :
    Function.Injective (commonScalarGeneratorMap (L := L) (R := R)) := by
  intro θ φ h
  let i₀ : L := Classical.choice (inferInstance : Nonempty L)
  have hentry := congrArg
    (fun p : selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ) =>
      (p.1 : Matrix L L ℂ) i₀ i₀) h
  simpa [commonScalarGeneratorMap] using hentry

def commonScalarGeneratorSubmodule :
    Submodule ℝ
      (selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ)) :=
  LinearMap.range (commonScalarGeneratorMap (L := L) (R := R))

theorem finrank_commonScalarGeneratorSubmodule
    [Nonempty L] :
    Module.finrank ℝ (commonScalarGeneratorSubmodule (L := L) (R := R)) = 1 := by
  rw [commonScalarGeneratorSubmodule,
    LinearMap.finrank_range_of_inj
      (commonScalarGeneratorMap_injective (L := L) (R := R))]
  simp

theorem finrank_rectangularGeneratorQuotient
    [Nonempty L] :
    Module.finrank ℝ
        ((selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ)) ⧸
          commonScalarGeneratorSubmodule (L := L) (R := R)) =
      Fintype.card L * Fintype.card L +
        Fintype.card R * Fintype.card R - 1 := by
  have hTotal :
      Module.finrank ℝ
          (selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ)) =
        Fintype.card L * Fintype.card L +
          Fintype.card R * Fintype.card R := by
    rw [Module.finrank_prod, finrank_selfAdjoint_matrix,
      finrank_selfAdjoint_matrix]
  have hQuotient :=
    (commonScalarGeneratorSubmodule (L := L) (R := R)).finrank_quotient_add_finrank
  rw [finrank_commonScalarGeneratorSubmodule (L := L) (R := R), hTotal] at hQuotient
  omega

def directSumHilbertSchmidtPair
    (H K : selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ)) : ℂ :=
  Matrix.trace ((H.1 : Matrix L L ℂ)ᴴ * (K.1 : Matrix L L ℂ)) +
    Matrix.trace ((H.2 : Matrix R R ℂ)ᴴ * (K.2 : Matrix R R ℂ))

def relativeCentralGenerator :
    selfAdjoint (Matrix L L ℂ) × selfAdjoint (Matrix R R ℂ) :=
  (⟨(Fintype.card R : ℝ) • (1 : Matrix L L ℂ),
      by simp [selfAdjoint.mem_iff]⟩,
    ⟨-(Fintype.card L : ℝ) • (1 : Matrix R R ℂ),
      by simp [selfAdjoint.mem_iff]⟩)

theorem relativeCentralGenerator_orthogonal_commonScalar
    (θ : ℝ) :
    directSumHilbertSchmidtPair
        (relativeCentralGenerator (L := L) (R := R))
        (commonScalarGeneratorMap (L := L) (R := R) θ) = 0 := by
  simp [directSumHilbertSchmidtPair, relativeCentralGenerator,
    commonScalarGeneratorMap, Matrix.trace]
  ring





end
end BoundaryV2
