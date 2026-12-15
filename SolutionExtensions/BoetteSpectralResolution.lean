module
public import BoetteInterpolation
@[expose] public section

/-! The CFC generator is exactly the finite spectral-projector sum
displayed in II.1(iv)(c), with one whole projector for each distinct phase. -/
namespace BoetteSpectralResolution
open BoetteInterpolation
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def angles (U : Matrix.unitaryGroup ι ℂ) : Finset ℝ :=
  ((Matrix.finite_spectrum (U:Matrix ι ι ℂ)).image phase).toFinset

theorem angle_mem (U : Matrix.unitaryGroup ι ℂ) {z : ℂ}
    (hz : z∈spectrum ℂ (U:Matrix ι ι ℂ)) : phase z∈angles U := by
  simp only [angles,Set.Finite.mem_toFinset]
  exact ⟨z,hz,rfl⟩

def projector (U : Matrix.unitaryGroup ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  cfc (fun z : ℂ => if phase z=θ then (1:ℂ) else 0) (U:Matrix ι ι ℂ)

theorem projector_hermitian (U : Matrix.unitaryGroup ι ℂ) (θ : ℝ) :
    (projector U θ).IsHermitian := by
  change star (projector U θ)=projector U θ
  unfold projector
  rw [← cfc_star]
  apply cfc_congr
  intro z _
  dsimp only
  split_ifs <;> simp

theorem projector_product (U : Matrix.unitaryGroup ι ℂ) (θ φ : ℝ) :
    projector U θ*projector U φ=if θ=φ then projector U θ else 0 := by
  have hc (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ (U:Matrix ι ι ℂ)) :=
    (Matrix.finite_spectrum (U:Matrix ι ι ℂ)).continuousOn f
  unfold projector
  rw [← cfc_mul _ _ _ (hc _) (hc _)]
  by_cases h : θ=φ
  · subst φ
    rw [ite_eq_left rfl]
    apply cfc_congr
    intro z _
    dsimp only
    split_ifs <;> simp
  · rw [ite_eq_right h,← cfc_zero (R:=ℂ) (U:Matrix ι ι ℂ)]
    apply cfc_congr
    intro z _
    by_cases hz : phase z=θ
    · simp [hz,h]
    · simp [hz]

theorem projector_sum (U : Matrix.unitaryGroup ι ℂ) :
    (∑ θ∈angles U,projector U θ)=1 := by
  unfold projector
  rw [← cfc_sum _ _ _ (fun _ _ =>
    (Matrix.finite_spectrum (U:Matrix ι ι ℂ)).continuousOn _)]
  calc
    _ = cfc (fun _ : ℂ => (1:ℂ)) (U:Matrix ι ι ℂ) := by
      apply cfc_congr
      intro z hz
      simp only [Finset.sum_apply]
      simp [angle_mem U hz]
    _ = _ := cfc_one ℂ _

theorem generator_finite_sum (U : Matrix.unitaryGroup ι ℂ) :
    generator U=∑ θ∈angles U,(θ:ℂ) • projector U θ := by
  have hc (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ (U:Matrix ι ι ℂ)) :=
    (Matrix.finite_spectrum (U:Matrix ι ι ℂ)).continuousOn f
  unfold generator projector
  symm
  simp_rw [← cfc_smul _ _ _ (hc _)]
  rw [← cfc_sum _ _ _ (fun _ _ => hc _)]
  apply cfc_congr
  intro z hz
  simp only [Finset.sum_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp [angle_mem U hz]

end
end BoetteSpectralResolution
