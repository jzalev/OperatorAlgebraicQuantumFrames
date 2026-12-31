module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section
namespace PalomarChallenge.Uniqueness.Joint
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem states_separate {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (h : ∀ ω : QState (Operator ι), ω.val A = ω.val B) : A = B := by
  have diag (v : ι → ℂ) : star v ⬝ᵥ ((A - B) *ᵥ v) = 0 := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : star v ⬝ᵥ v ≠ 0 := mt dotProduct_star_self_eq_zero.mp hv
    let ω : QState (Operator ι) :=
      ⟨{ toFun := fun X => (star v ⬝ᵥ (X *ᵥ v)) / (star v ⬝ᵥ v)
         map_add' := fun X Y => by rw [Matrix.add_mulVec, dotProduct_add, add_div]
         map_smul' := fun c X => by
           rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
           rfl },
       by
         change (star v ⬝ᵥ ((1 : Operator ι) *ᵥ v)) / (star v ⬝ᵥ v) = 1
         rw [Matrix.one_mulVec, div_self hn],
       fun X => div_nonneg ((Matrix.posSemidef_conjTranspose_mul_self X).dotProduct_mulVec_nonneg v)
         (dotProduct_star_self_nonneg v)⟩
    exact (div_eq_zero_iff.mp ((map_sub ω.val A B).trans (sub_eq_zero.mpr (h ω)))).resolve_right hn
  have full (x y : ι → ℂ) : star x ⬝ᵥ ((A - B) *ᵥ y) = 0 := by
    have xy := diag (x + y)
    have xiy := diag (x + Complex.I • y)
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    simp only [star_add, star_smul, hi, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, diag] at xy xiy
    apply mul_left_cancel₀ (show (2 : ℂ) * Complex.I ≠ 0 from
      mul_ne_zero two_ne_zero Complex.I_ne_zero)
    linear_combination Complex.I * xy + xiy
  apply sub_eq_zero.mp
  ext i j
  simpa only [Pi.star_single, star_one, Matrix.mulVec_single_one, single_dotProduct, one_mul,
    Matrix.zero_apply, Matrix.col_apply]
    using full (Pi.single i 1) (Pi.single j 1)

/-- Trace duality and polarization identify equality of the full matrix actions
with equality of every output expectation for every normalized positive input state. -/
theorem state_channel_iff {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C D : Matrix κ ι ℂ) :
    (∀ (ρ : Operator ι), C * ρ * Cᴴ = D * ρ * Dᴴ) ↔
    ∀ (ω : QState (Operator ι)) (X : Operator κ),
      ω.val (Cᴴ * X * C) = ω.val (Dᴴ * X * D) := by
  have dual (M : Matrix κ ι ℂ) (ρ : Operator ι) (X : Operator κ) :
      Matrix.trace (X * (M * ρ * Mᴴ)) = Matrix.trace (ρ * (Mᴴ * X * M)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc M ρ Mᴴ, Matrix.mul_assoc M,
      Matrix.trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  constructor
  · intro h ω X
    apply congrArg ω.val
    ext i j
    have e := congrArg (fun A => Matrix.trace (X * A)) (h (E j i))
    rw [dual, dual] at e
    simpa only [E, Matrix.trace_single_mul, one_smul] using e
  · intro h ρ
    have he (X : Operator κ) : Cᴴ * X * C = Dᴴ * X * D := states_separate (fun ω => h ω X)
    ext i j
    have e := congrArg (fun A => Matrix.trace (ρ * A)) (he (E j i))
    rw [← dual, ← dual] at e
    simpa only [E, Matrix.trace_single_mul, one_smul] using e

end
end PalomarChallenge.Uniqueness.Joint
