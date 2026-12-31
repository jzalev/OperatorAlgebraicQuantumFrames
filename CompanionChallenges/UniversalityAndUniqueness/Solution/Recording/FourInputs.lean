module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section
namespace PalomarChallenge.Uniqueness.Joint
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Four incoming unitary directions. Each spatial direction has nonzero
overlap with the identity, linking its phase to the same reference. -/
def probeInput (μ : Fin 4) : Operator (Fin 2) :=
  if μ = 0 then 1 else ((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • pauli μ)

private theorem sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- All four comparisons use directions in the original two-copy unitary group. -/
theorem probeInput_unitary (μ : Fin 4) : IsMatrixUnitary (probeInput μ) := by
  by_cases h : μ = 0
  · simp [probeInput,h,IsMatrixUnitary]
  have hm : (pauli μ)ᴴ = pauli μ := BoundaryV2.pauli_selfadjoint μ
  have hs : pauli μ * pauli μ = 1 := BoundaryV2.pauli_square μ
  let P := Complex.I • pauli μ
  have hp : Pᴴ = -P := by
    simp only [P,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,hm,neg_smul]
  have sq : P * P = -1 := by
    rw [show P = Complex.I • pauli μ from rfl,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Complex.I_mul_I,hs,neg_smul,one_smul]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat]
  have qa : (1 + -P) * (1 + P) = (2 : ℂ) • (1 : Operator (Fin 2)) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.neg_mul,sq,neg_neg,two_smul]
    abel
  have qb : (1 + P) * (1 + -P) = (2 : ℂ) • (1 : Operator (Fin 2)) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_neg,sq,neg_neg,two_smul]
    abel
  unfold probeInput IsMatrixUnitary
  rw [ite_eq_right h,show Complex.I • pauli μ = P from rfl]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,hp,Matrix.smul_mul,Matrix.mul_smul,qa,qb]
  constructor <;> rw [smul_smul,h2,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), one_smul]

private theorem probe_trace (X : Operator (Fin 2)) :
    star (vec (probeInput 0)) ⬝ᵥ vec X = X.trace := by
  simp [probeInput,vec,dotProduct, Fintype.sum_prod_type,Matrix.one_apply,Matrix.trace]

/-- The identity overlaps every input. Consequently a comparison of output
rays cannot choose a different scalar for each incoming direction. -/
theorem probeInput_overlap (μ : Fin 4) :
    star (vec (probeInput 0)) ⬝ᵥ vec (probeInput μ) ≠ 0 := by
  rw [probe_trace]
  by_cases h : μ = 0
  · simp [probeInput,h]
  have tr : (pauli μ).trace = 0 := by
    have ht := BoundaryV2.pauli_trace_inner 0 μ
    change ((1 : Operator (Fin 2))ᴴ * pauli μ).trace = _ at ht
    simpa [Ne.symm h] using ht
  simp [probeInput,h,Matrix.trace_add,Matrix.trace_smul,tr]

/-- Agreement on the four inputs implies agreement on every incoming
operator, by the original Pauli span theorem. -/
theorem probeInput_ext {X Y : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ}
    (h : ∀ μ, X *ᵥ vec (probeInput μ) = Y *ᵥ vec (probeInput μ)) : X = Y := by
  let T (M : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ) :
      Operator (Fin 2) →ₗ[ℂ] ((Fin 4 × WindowIndex) → ℂ) :=
    { toFun := fun A => M *ᵥ vec A
      map_add' := fun A B => Matrix.mulVec_add M (vec A) (vec B)
      map_smul' := fun c A => Matrix.mulVec_smul M c (vec A) }
  have ht (μ : Fin 4) : T X (probeInput μ) = T Y (probeInput μ) := h μ
  have unit : T X 1 = T Y 1 := by simpa [probeInput] using ht 0
  have e : T X = T Y := by
    apply LinearMap.ext_on pauli_span
    rintro _ ⟨μ,rfl⟩
    by_cases hμ : μ = 0
    · subst μ; exact unit
    have he := ht μ
    rw [probeInput,ite_eq_right hμ,map_smul,map_smul,map_add,map_add,map_smul,map_smul,unit] at he
    exact smul_right_injective _ Complex.I_ne_zero (add_left_cancel
      (smul_right_injective _ (inv_ne_zero sqrt_ne) he))
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  exact DFunLike.congr_fun e (fun a b => v (a,b))

end
end PalomarChallenge.Uniqueness.Joint
