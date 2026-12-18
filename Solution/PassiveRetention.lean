module
public import Solution.InheritedAction
@[expose] public section

/-!
# When does retaining old answers force the entire old action?

For a chosen old line, one and the same binary test must still give
certainty on that line and zero on every perpendicular old input after
any number of forward moves. Its test subspace may depend on the line.
There is no assumed relation between the tests for different questions.
Only binary weights are specified. The ambient representation, its products
and adjoints, and transport of the action are consequences.

This is a condition on what is retained across copies. A different test for
each age would be automatic for any unitary and would have no such force.
It does not prescribe a probability law for selecting a history.
-/
namespace BoundaryV2.InheritedAction
open scoped InnerProductSpace BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H}

def Retains (V : H ≃ₗᵢ[ℂ] H) (w : S) : Prop :=
  ∃ (K : Submodule ℂ H) (h : K.HasOrthogonalProjection), letI := h
    ∀ n : ℕ, ‖K.starProjection ((V ^ n) (w : H))‖ ^ 2 = ‖(V ^ n) (w : H)‖ ^ 2 ∧
      ∀ x : S, ⟪w,x⟫_ℂ = 0 → ‖K.starProjection ((V ^ n) (x : H))‖ ^ 2 = 0

omit [CompleteSpace H] in
private theorem move_inner (V : H ≃ₗᵢ[ℂ] H) (m n : ℤ) (x y : H) :
    ⟪(V ^ m) x, (V ^ n) y⟫_ℂ = ⟪(V ^ (m-n)) x, y⟫_ℂ := by
  rw [← (V ^ n).inner_map_map ((V ^ (m-n)) x) y]
  have h : (V ^ n) ((V ^ (m-n)) x) = (V ^ m) x := by
    change (V ^ n * V ^ (m-n)) x = _
    rw [← zpow_add, show n + (m-n) = m by omega]
  rw [h]

/-- No negative-age test is needed. The difference between two forward
ages supplies any integer translate. -/
theorem retains_iff {w : S} : Retains V w ↔ Separated V w := by
  constructor
  · rintro ⟨K,hK,h⟩ x hx z
    let _ := hK
    let m := z.toNat
    let n := (-z).toNat
    have he : z = (m : ℤ) - (n : ℤ) := by dsimp [m,n]; omega
    rw [he, ← move_inner, zpow_natCast, zpow_natCast]
    have hm := (K.mem_iff_norm_starProjection ((V ^ m) (w : H))).mpr
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h m).1)
    have hn : K.starProjection ((V ^ n) (x : H)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((h n).2 x hx))
    have hz := K.sub_starProjection_mem_orthogonal ((V ^ n) (x : H))
    rw [hn,sub_zero] at hz
    exact hz _ hm
  · intro h
    let K := (unseen V (w : H))ᗮ
    refine ⟨K,inferInstance,?_⟩
    intro n
    constructor
    · have hw : (V ^ n) (w : H) ∈ K := by
        intro y hy
        rw [inner_eq_zero_symm]
        simpa only [zpow_natCast] using hy (n : ℤ)
      rw [Submodule.starProjection_eq_self_iff.mpr hw]
    · intro x hx
      have hu : (V ^ n) (x : H) ∈ unseen V (w : H) := by
        intro m
        rw [← zpow_natCast, move_inner]
        exact h x hx _
      have hz : K.starProjection ((V ^ n) (x : H)) = 0 := by
        apply Submodule.eq_starProjection_of_mem_orthogonal (K.zero_mem)
        rw [sub_zero]
        exact (unseen V (w : H)).le_orthogonal_orthogonal hu
      rw [hz,norm_zero,zero_pow (by decide)]

variable [Fintype ι] [FiniteDimensional ℂ S]
def RetainedQuestions (b : OrthonormalBasis ι ℂ S) (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ i, Retains V (b i)) ∧ Retains V (∑ i, b i)

omit [FiniteDimensional ℂ S] in
theorem questions_iff (b : OrthonormalBasis ι ℂ S) :
    RetainedQuestions b V ↔ OrbitTests b V := by
  simp only [RetainedQuestions, OrbitTests, retains_iff]

theorem questions_iff_step (b : OrthonormalBasis ι ℂ S) (hg : Generated S V) :
    RetainedQuestions b V ↔ Nonempty (WholeFrameStep S V) :=
  (questions_iff b).trans (orbit_iff_step b hg)

theorem forced_by_answers (b : OrthonormalBasis ι ℂ S) (hg : Generated S V)
    (h : RetainedQuestions b V) :
    (∃! ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ A, Carries ρ V A) ∧
    (continuousInnovation S V ≠ 0 →
      Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S) :=
  ⟨representation_of_orbits b hg ((questions_iff b).mp h),
   orbits_double b hg ((questions_iff b).mp h)⟩

end
end BoundaryV2.InheritedAction
