module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section
namespace PalomarChallenge.Uniqueness.Joint
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Four probes with nonzero overlap against the first fix a single common phase.
The two recording isometries can have arbitrary input and output dimensions. -/
theorem shared_phase {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (C D : Matrix κ ι ℂ) (hc : Cᴴ * C = 1) (hd : Dᴴ * D = 1)
    (v : Fin 4 → ι → ℂ) (hn : ∀ μ, star (v 0) ⬝ᵥ v μ ≠ 0)
    (h : ∀ μ, Matrix.vecMulVec (C *ᵥ v μ) (star (C *ᵥ v μ)) =
      Matrix.vecMulVec (D *ᵥ v μ) (star (D *ᵥ v μ))) :
    ∃ c : ℂ, star c * c = 1 ∧ ∀ μ, C *ᵥ v μ = c • (D *ᵥ v μ) := by
  have gram (A : Matrix κ ι ℂ) (ha : Aᴴ * A = 1) (μ : Fin 4) :
      star (A *ᵥ v 0) ⬝ᵥ (A *ᵥ v μ) = star (v 0) ⬝ᵥ v μ := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ha, Matrix.vecMul_one]
  have recover (μ : Fin 4) : star (C *ᵥ v μ) =
      ((star (v 0) ⬝ᵥ v μ)⁻¹ * (star (C *ᵥ v 0) ⬝ᵥ (D *ᵥ v μ))) • star (D *ᵥ v μ) := by
    have e := congrArg (fun P => star (C *ᵥ v 0) ᵥ* P) (h μ)
    rw [Matrix.vecMul_vecMulVec, Matrix.vecMul_vecMulVec, gram C hc] at e
    rw [mul_smul, ← e, inv_smul_smul₀ (hn μ)]
  let d := (star (v 0) ⬝ᵥ v 0)⁻¹ * (star (C *ᵥ v 0) ⬝ᵥ (D *ᵥ v 0))
  have first : star (C *ᵥ v 0) = d • star (D *ᵥ v 0) := recover 0
  have all (μ : Fin 4) : C *ᵥ v μ = star d • (D *ᵥ v μ) := by
    have e := recover μ
    rw [first, smul_dotProduct, gram D hd, smul_eq_mul, mul_comm d,
      ← mul_assoc, inv_mul_cancel₀ (hn μ), one_mul] at e
    simpa only [star_star, star_smul] using congrArg star e
  refine ⟨star d, ?_, all⟩
  apply mul_right_cancel₀ (hn 0)
  have e := gram C hc 0
  rw [all 0, star_smul, smul_dotProduct, dotProduct_smul, gram D hd, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at e
  exact e.trans (one_mul _).symm

end
end PalomarChallenge.Uniqueness.Joint
