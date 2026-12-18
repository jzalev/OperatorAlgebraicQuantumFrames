module
public import Solution.AdjacentRetention
public import Solution.PartialInnovation
@[expose] public section

/-! Two quantifier checks. A new question allowed at every age can be
manufactured by any unitary. A question carried without changing its
meaning constrains the motion. At the rank-one start the adjacent
condition is automatic. At the next grade it can fail, even in the
original stationary ensemble. -/
namespace BoundaryV2.InheritedAction
open scoped InnerProductSpace BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H}

/- Allowing a new subspace at each age can never reject a unitary. -/
omit [CompleteSpace H] in
theorem changed_question (V : H ≃ₗᵢ[ℂ] H) (w : S) (n : ℕ) :
    ∃ (K : Submodule ℂ H) (h : K.HasOrthogonalProjection), letI := h
      ‖K.starProjection ((V ^ n) (w : H))‖ ^ 2 = ‖(V ^ n) (w : H)‖ ^ 2 ∧
      ∀ x : S, ⟪w,x⟫_ℂ = 0 → ‖K.starProjection ((V ^ n) (x : H))‖ ^ 2 = 0 := by
  let K := ℂ ∙ ((V ^ n) (w : H))
  have hw : (V ^ n) (w : H) ∈ K := Submodule.mem_span_singleton_self _
  refine ⟨K,inferInstance,?_⟩
  refine ⟨by rw [Submodule.starProjection_eq_self_iff.mpr hw], ?_⟩
  intro x hx
  have hp : K.starProjection ((V ^ n) (x : H)) = 0 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem
    rw [sub_zero]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [(V ^ n).inner_map_map]; exact hx)
  rw [hp,norm_zero,zero_pow (by decide)]

variable [FiniteDimensional ℂ S] [Fintype ι]

omit [CompleteSpace H] in
theorem root_returns (one : Module.finrank ℂ S = 1) (V : H ≃ₗᵢ[ℂ] H) :
    ScalarReturns S V := by
  obtain ⟨u,_,hu⟩ := finrank_eq_one_iff'.mp one
  intro n
  obtain ⟨c,hc⟩ := hu (S.orthogonalProjectionOnto ((V ^ n) (u : H)))
  refine ⟨c,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := hu x
  rw [Submodule.coe_smul_of_tower, map_smul, map_smul, ← hc, smul_comm]

theorem root_retention (one : Module.finrank ℂ S = 1) (V : H ≃ₗᵢ[ℂ] H)
    (b : OrthonormalBasis ι ℂ S) : RetainedQuestions b V :=
  (questions_iff b).mpr ((orbit_iff_scalar b).mpr (root_returns one V))

theorem root_refines (one : Module.finrank ℂ S = 1) (V : H ≃ₗᵢ[ℂ] H)
    (grow : continuousInnovation S V ≠ 0) :
    Module.finrank ℂ (forwardSupport S V) = 2 := by
  let b := stdOrthonormalBasis ℂ S
  have h := root_retention one V b
  have adj : AdjacentQuestions b V := ⟨fun i => (h.1 i).adjacent,h.2.adjacent⟩
  simpa only [one,mul_one] using (adjacent_forces_copy b adj grow).2

theorem rank_three_loses_question (b : OrthonormalBasis ι ℂ S)
    (two : Module.finrank ℂ S = 2)
    (three : Module.finrank ℂ (forwardSupport S V) = 3) :
    (∃ i, ¬ Adjacent V (b i)) ∨ ¬ Adjacent V (∑ i, b i) := by
  by_contra! all
  exact (PartialInnovation.rank_two_three S V two three).2.2.1
    ((adjacent_iff b).mp all).disjoint

omit [CompleteSpace H] in
theorem adjacent_all_iff (b : OrthonormalBasis ι ℂ S) :
    AdjacentQuestions b V ↔ ∀ w : S, Adjacent V w :=
  ⟨fun h w => ((adjacent_iff b).mp h).adjacent w,fun h => ⟨fun _ => h _,h _⟩⟩

end
end BoundaryV2.InheritedAction
