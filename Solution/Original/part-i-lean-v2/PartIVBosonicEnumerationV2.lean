module
public import PartIVBosonicSpinV2
public import PartIVForcesV2
public import PartIVRank32SymmetryV2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Sym
@[expose] public section

/-!
# Part IV: bosonic generator and composite counts

These counts concern the complete local rectangular action and the symmetric
square of a space of generator labels. Realizing either space as an occupied
stationary sector requires the corresponding action in the closed system.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

section GeneratorCounts

variable {L : Type*} [Fintype L] [DecidableEq L]

def hermitianTrace : selfAdjoint (Matrix L L ℂ) →ₗ[ℝ] ℝ where
  toFun H := (Matrix.trace (H : Matrix L L ℂ)).re
  map_add' H K := by
    change (Matrix.trace ((H : Matrix L L ℂ) + (K : Matrix L L ℂ))).re = _
    simp [Matrix.trace_add]
  map_smul' a H := by
    change (Matrix.trace (a • (H : Matrix L L ℂ))).re = _
    simp [Matrix.trace_smul]

theorem finrank_tracelessHermitian [Nonempty L] :
    Module.finrank ℝ (hermitianTrace (L := L)).ker =
      Fintype.card L * Fintype.card L - 1 := by
  have hsurj : Function.Surjective (hermitianTrace (L := L)) := by
    intro z
    refine ⟨⟨(z / Fintype.card L) • (1 : Matrix L L ℂ), ?_⟩, ?_⟩
    · simp [selfAdjoint.mem_iff]
    · change (Matrix.trace ((z / (Fintype.card L : ℝ)) • (1 : Matrix L L ℂ))).re = z
      rw [Matrix.trace_smul, Matrix.trace_one]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      exact div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := L)).ne')
  have h := (hermitianTrace (L := L)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_selfAdjoint_matrix] at h
  omega

/-- The trace-free left and right directions of the complete local action,
together with the one relative scalar direction of its quotient. -/
theorem rank32_bosonicGeneratorCounts :
    Module.finrank ℝ (hermitianTrace (L := Fin 3)).ker = 8 ∧
    Module.finrank ℝ (hermitianTrace (L := Fin 2)).ker = 3 ∧
    Module.finrank ℝ
        ((selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) ×
          selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ⧸
          commonScalarGeneratorSubmodule (L := Fin 3) (R := Fin 2)) = 8 + 3 + 1 := by
  simp [finrank_tracelessHermitian, finrank_rectangularGeneratorQuotient]

end GeneratorCounts

section ExteriorGenerators

/-- The even bilinear induced by a one-defect endomorphism on the two-mode
exterior space. The adjoint in each summand is the annihilation operator. -/
def exteriorOneBody (H : Operator (Fin 2)) : Operator (Fin 4) :=
  ∑ p, ∑ q, H p q • (exteriorTwoModeCreation p * (exteriorTwoModeCreation q)ᴴ)

/-- The vacuum, one-defect and two-defect blocks are 0, H and trace H. -/
theorem exteriorOneBody_blocks (H : Operator (Fin 2)) :
    exteriorOneBody H =
      !![0, 0, 0, 0;
        0, H 0 0, H 0 1, 0;
        0, H 1 0, H 1 1, 0;
        0, 0, 0, Matrix.trace H] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [exteriorOneBody, exteriorTwoModeCreation, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.trace_fin_two] <;> norm_num

theorem exteriorOneBody_commutator (H K : Operator (Fin 2)) :
    matrixCommutator (exteriorOneBody H) (exteriorOneBody K) =
      exteriorOneBody (matrixCommutator H K) := by
  have htrace : Matrix.trace (matrixCommutator H K) = 0 := by
    simp only [matrixCommutator, Matrix.trace_sub, Matrix.trace_mul_comm H K, sub_self]
  rw [exteriorOneBody_blocks (matrixCommutator H K), htrace, exteriorOneBody_blocks H,
    exteriorOneBody_blocks K]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matrixCommutator, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> norm_num [mul_comm (Matrix.trace H) (Matrix.trace K)]

/-- The product of the two creation operators maps the vacuum to the
top exterior component and vanishes on all other grades. -/
theorem exteriorPairCreation_eq :
    exteriorTwoModeCreation 0 * exteriorTwoModeCreation 1 =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [exteriorTwoModeCreation, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The nonzero even pair is a singlet for the trace-free action. Its only
generator charge is the trace of the one-defect generator. -/
theorem exteriorPairCreation_commutator (H : Operator (Fin 2)) :
    matrixCommutator (exteriorOneBody H) (exteriorTwoModeCreation 0 * exteriorTwoModeCreation 1) =
      Matrix.trace H • (exteriorTwoModeCreation 0 * exteriorTwoModeCreation 1) := by
  rw [exteriorOneBody_blocks, exteriorPairCreation_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matrixCommutator, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_four, smul_eq_mul] <;> norm_num

end ExteriorGenerators

section SymmetricPairs

variable {ι : Type*}

/-- The exchange-fixed part of the two-label tensor product in product
coordinates. This is the symmetric square, prior to any stationary selection. -/
def symmetricPairSpace (ι : Type*) : Submodule ℂ (ι × ι → ℂ) where
  carrier := {X | ∀ i j, X (i, j) = X (j, i)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j
    change X (i, j) + Y (i, j) = X (j, i) + Y (j, i)
    rw [hX i j, hY i j]
  smul_mem' := by
    intro a X hX i j
    change a * X (i, j) = a * X (j, i)
    rw [hX i j]

/-- Every unordered pair, including a repeated label, contributes exactly
one coordinate. -/
def symmetricPairEquiv : symmetricPairSpace ι ≃ₗ[ℂ] (Sym2 ι → ℂ) where
  toFun X := Sym2.lift ⟨fun i j => X.val (i, j), X.prop⟩
  invFun f := ⟨fun p => f (Sym2.mk p.1 p.2), by
    intro i j
    exact congrArg f (Sym2.eq_swap (a := i) (b := j))⟩
  left_inv X := by
    apply Subtype.ext
    funext p
    rcases p with ⟨i, j⟩
    rfl
  right_inv f := by
    funext p
    exact Sym2.inductionOn p fun _ _ => rfl
  map_add' X Y := by
    funext p
    exact Sym2.inductionOn p fun _ _ => rfl
  map_smul' a X := by
    funext p
    exact Sym2.inductionOn p fun _ _ => rfl

theorem finrank_symmetricPairSpace [Fintype ι] :
    Module.finrank ℂ (symmetricPairSpace ι) = (Fintype.card ι + 1).choose 2 := by
  classical
  rw [LinearEquiv.finrank_eq (symmetricPairEquiv (ι := ι)), Module.finrank_fintype_fun_eq_card]
  change (Finset.univ : Finset (Sym2 ι)).card = ((Finset.univ : Finset ι).card + 1).choose 2
  rw [← Finset.sym2_univ]
  exact Finset.card_sym2 _

theorem rank32_symmetricPairCount :
    Module.finrank ℂ (symmetricPairSpace (Fin 12)) = 78 := by
  rw [finrank_symmetricPairSpace, Fintype.card_fin]
  decide

end SymmetricPairs

section GeneratorProducts

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The two one-sided operators in the complexified generator space commute.
Their product represents `X ↦ A X B` on the same rectangle. -/
theorem rectangular_mixedGeneratorProduct (A : Operator L) (B : Operator R) :
    let left := rectangularEffectiveGenerator A (0 : Operator R)
    let right := rectangularEffectiveGenerator (0 : Operator L) (-B)
    Commute left right ∧ left * right = A ⊗ₖ Bᵀ := by
  intro left right
  have hleft : left = A ⊗ₖ (1 : Operator R) := by
    simp [left, rectangularEffectiveGenerator]
  have hright : right = (1 : Operator L) ⊗ₖ Bᵀ := by
    ext i j
    simp [right, rectangularEffectiveGenerator, Matrix.kroneckerMap_apply]
  have hab : left * right = A ⊗ₖ Bᵀ := by
    rw [hleft, hright, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hba : right * left = A ⊗ₖ Bᵀ := by
    rw [hleft, hright, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  exact ⟨hab.trans hba.symm, hab⟩

/-- The mixed products span the full operator algebra on the rectangle.
This is a count of composed maps, independently of two-excitation occupancy. -/
theorem rectangular_mixedGeneratorProducts_span :
    Submodule.span ℂ {Z : Operator (L × R) | ∃ A : Operator L, ∃ B : Operator R,
      Z = rectangularEffectiveGenerator A (0 : Operator R) *
        rectangularEffectiveGenerator (0 : Operator L) (-B)} = ⊤ := by
  apply top_unique
  intro Z _
  nth_rw 1 [Matrix.matrix_eq_sum_single Z]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  have hunit : Matrix.single x y (1 : ℂ) ∈ Submodule.span ℂ
      {Z : Operator (L × R) | ∃ A : Operator L, ∃ B : Operator R,
        Z = rectangularEffectiveGenerator A (0 : Operator R) *
          rectangularEffectiveGenerator (0 : Operator L) (-B)} := by
    apply Submodule.subset_span
    refine ⟨Matrix.single x.1 y.1 1, Matrix.single y.2 x.2 1, ?_⟩
    rw [(rectangular_mixedGeneratorProduct _ _).2, Matrix.transpose_single,
      Matrix.single_kronecker_single, one_mul]
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    (Submodule.smul_mem _ (Z x y) hunit)

end GeneratorProducts

section GeneratorSpectrum

variable {κ L R ι : Type*} [Fintype κ] [Fintype L] [Fintype R] [Fintype ι]

/-- Real and imaginary coordinates of each represented generator variation.
With an orthonormal basis of the effective generators as columns, its Gram
matrix is the matrix of the quadratic response of IV.4(iv). -/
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

end GeneratorSpectrum














end
end BoundaryV2
