module
public import ChallengeIV.IV4Generators
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
variable {κ L R ι : Type*} [Fintype κ] [Fintype L] [Fintype R] [Fintype ι]
def generatorVariationMatrix
    (X : κ → Matrix L R ℂ) (HL : ι → Matrix L L ℂ) (HR : ι → Matrix R R ℂ) :
    Matrix (κ × L × R × Fin 2) ι ℝ :=
  Matrix.of fun p a =>
    if p.2.2.2 = 0 then (generatorDifference (HL a) (HR a) (X p.1) p.2.1 p.2.2.1).re
    else (generatorDifference (HL a) (HR a) (X p.1) p.2.1 p.2.2.1).im

theorem generatorVariation_gram_posSemidef
    (X : κ → Matrix L R ℂ) (HL : ι → Matrix L L ℂ) (HR : ι → Matrix R R ℂ) :
    ((generatorVariationMatrix X HL HR)ᵀ * generatorVariationMatrix X HL HR).PosSemidef := by
  let M := generatorVariationMatrix X HL HR
  change (Mᵀ * M).PosSemidef
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (Mᵀ * M)ᴴ = Mᵀ * M
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  · intro v
    change 0 ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

theorem generatorVariation_gram_eq_response
    (X : κ → Matrix L R ℂ) (HL : ι → Matrix L L ℂ) (HR : ι → Matrix R R ℂ)
    (v : ι → ℝ) :
    v ⬝ᵥ (((generatorVariationMatrix X HL HR)ᵀ * generatorVariationMatrix X HL HR) *ᵥ v) =
      generatorResponse X (∑ a, v a • HL a) (∑ a, v a • HR a) := by
  classical
  have hsum (s : κ) :
      generatorDifference (∑ a, v a • HL a) (∑ a, v a • HR a) (X s) =
        ∑ a, v a • generatorDifference (HL a) (HR a) (X s) := by
    simp only [generatorDifference, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Finset.sum_sub_distrib, smul_sub]
  have hreal (s : κ) (i : L) (j : R) :
      (generatorVariationMatrix X HL HR *ᵥ v) (s, i, j, 0) =
        (generatorDifference (∑ a, v a • HL a) (∑ a, v a • HR a) (X s) i j).re := by
    rw [Matrix.mulVec, hsum, Matrix.sum_apply, Complex.re_sum]
    simp [dotProduct, generatorVariationMatrix, mul_comm]
  have himag (s : κ) (i : L) (j : R) :
      (generatorVariationMatrix X HL HR *ᵥ v) (s, i, j, 1) =
        (generatorDifference (∑ a, v a • HL a) (∑ a, v a • HR a) (X s) i j).im := by
    rw [Matrix.mulVec, hsum, Matrix.sum_apply, Complex.im_sum]
    simp [dotProduct, generatorVariationMatrix, mul_comm]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hreal, himag,
    generatorResponse, hilbertSchmidtNormSq, Complex.normSq_apply]

theorem generatorVariation_gram_eigenvalues_nonneg [DecidableEq ι]
    (X : κ → Matrix L R ℂ) (HL : ι → Matrix L L ℂ) (HR : ι → Matrix R R ℂ) (a : ι) :
    0 ≤ (generatorVariation_gram_posSemidef X HL HR).isHermitian.eigenvalues a :=
  (generatorVariation_gram_posSemidef X HL HR).eigenvalues_nonneg a

theorem generatorVariation_gram_kernel
    (X : κ → Matrix L R ℂ) (HL : ι → Matrix L L ℂ) (HR : ι → Matrix R R ℂ)
    (v : ι → ℝ) :
    ((generatorVariationMatrix X HL HR)ᵀ * generatorVariationMatrix X HL HR) *ᵥ v = 0 ↔
      ∀ s, (∑ a, v a • HL a) * X s = X s * (∑ a, v a • HR a) := by
  let M := generatorVariationMatrix X HL HR
  have hresponse := generatorVariation_gram_eq_response X HL HR v
  change v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = _ at hresponse
  change (Mᵀ * M) *ᵥ v = 0 ↔ _
  rw [← generatorResponse_eq_zero_iff, ← hresponse]
  constructor
  · intro h
    simp [h]
  · intro h
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec] at h
    have hMv : M *ᵥ v = 0 := by
      rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at h
      funext p
      exact mul_self_eq_zero.mp (h p (Finset.mem_univ p))
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]

end
end ChallengeIV
