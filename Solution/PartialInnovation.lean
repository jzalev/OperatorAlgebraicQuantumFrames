module
public import Solution.CopyResponse
@[expose] public section

/-!
# A stationary ensemble with a partial innovation

The unrestricted example from Part I is retained, with all the other
completions free. At its second advance two orthogonal old inputs can
give the same nonzero innovation. Their old distinguishing projection
therefore admits no common extension to the two copies. This example
separates stationarity from the extra condition of whole-frame inheritance.
-/
namespace BoundaryV2.PartialInnovation
open DisjointRefinement
open scoped InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

section Failure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H)

/-- A second step from two to three gives a rank-one innovation. The
witness includes a pair and an old projection that cannot be carried. -/
def Failure : Prop :=
  let D := continuousInnovation S V
  Module.finrank ℂ (innovationMap S V).range = 1 ∧ D ≠ 0 ∧
  ¬ DisjointResponses D ∧
  (∃ x y : S, inner ℂ x y = 0 ∧ D x = D y ∧ D x ≠ 0 ∧
    inner ℂ (D x) (D y) ≠ 0 ∧
    ¬ ∃ B, CopiesAction S V (ℂ ∙ x).starProjection B) ∧
  (¬ ∀ A, ∃ B, ExtendsBoth S V A B) ∧ ¬ Nonempty (WholeFrameStep S V)

theorem rank_two_three (two : Module.finrank ℂ S = 2)
    (three : Module.finrank ℂ (forwardSupport S V) = 3) : Failure S V := by
  let D := continuousInnovation S V
  have one : Module.finrank ℂ (innovationMap S V).range = 1 := by
    rw [forwardSupport_rank] at three
    omega
  have hn : D ≠ 0 := by
    intro zero
    have hz : innovationMap S V = 0 := by
      apply LinearMap.ext
      intro z
      change D z = 0
      rw [zero]
      rfl
    rw [hz,LinearMap.range_zero,finrank_bot] at one
    contradiction
  have hd : ¬ DisjointResponses D := by
    intro good
    have four := advance S V good hn
    omega
  have noAction : ¬ ∀ A, ∃ B, ExtendsBoth S V A B :=
    fun h => hd (disjoint_of_actions S V h)
  have noStep : ¬ Nonempty (WholeFrameStep S V) := by
    rintro ⟨m⟩
    exact hd (inherited S V m)
  refine ⟨one,hn,hd,?_,noAction,noStep⟩
  unfold DisjointResponses at hd
  push Not at hd
  obtain ⟨x,z,hxz,bad⟩ := hd
  have hx : D x ≠ 0 := fun e => bad (by rw [e, inner_zero_left])
  have hz : D z ≠ 0 := fun e => bad (by rw [e, inner_zero_right])
  have line : (innovationMap S V).range = ℂ ∙ D z :=
    eq_span_singleton_of_mem_of_finrank_eq_one one ⟨z,rfl⟩ hz
  have hm : D x ∈ ℂ ∙ D z := by rw [← line]; exact ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  let y := a • z
  have hxy : inner ℂ x y = 0 := by rw [show y = a • z from rfl,inner_smul_right,hxz,mul_zero]
  have same : D x = D y := by rw [show y = a • z from rfl,map_smul,ha]
  refine ⟨x,y,hxy,same,hx,by rw [← same]; exact inner_self_ne_zero.mpr hx,?_⟩
  rintro ⟨B,hB⟩
  have px : (ℂ ∙ x).starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
  have py : (ℂ ∙ x).starProjection y = 0 := by
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxy)]
    rfl
  have select : B (D x) = D ((ℂ ∙ x).starProjection x) := hB.2 x
  have reject : B (D y) = D ((ℂ ∙ x).starProjection y) := hB.2 y
  rw [px, same, reject, py, map_zero] at select
  exact hx (same.trans select.symm)

end Failure

/-- All old compressions agree, and every updated compression plus its
remainder is the same full completion. These are identities for each
completion, in addition to the stationary identity on the ensemble. -/
def Preserves (R : Submodule ℂ (positionHilbert ℕ))
    (U : HSColumns ℕ ≃ₗᵢ[ℂ] HSColumns ℕ)
    (V : CompatibleCompletion R U → positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ) : Prop :=
  (∀ X, (ensembleAction V).symm (ensembleAction V X) = X) ∧
  (∀ X s j, ((ensembleAction V X) s) j = V s ((X s) j)) ∧
  ∀ s : CompatibleCompletion R U,
    let U' := s.val.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (supportedColumns R).starProjection
    let P' := (supportedColumns (forwardSupport R (V s))).starProjection
    P * U' * P = P * U.toContinuousLinearEquiv.toContinuousLinearMap * P ∧
    P' * U' * P' = P * U' * P + P' * (U' - P * U' * P) * P' ∧
    P' * U' * P' + (U' - P' * U' * P') = U'

/-- The same two-step witness works for every compatible completion
problem U and every assignment of moves on the remaining copies. -/
theorem closed_counterexample :
    ∃ (S : Submodule ℂ (positionHilbert ℕ)) (V₀ : positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
      let R := forwardSupport S V₀
      Module.finrank ℂ S = 1 ∧ ∃ two : Module.finrank ℂ R = 2,
      letI : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by rw [two]; decide)
      ∀ (U : HSColumns ℕ ≃ₗᵢ[ℂ] HSColumns ℕ)
        (others : CompatibleCompletion R U → positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
        ∃ V : CompatibleCompletion R U → positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ,
          (∀ s, s ≠ selfCompletion R U → V s = others s) ∧ Preserves R U V ∧
          Module.finrank ℂ (forwardSupport R (V (selfCompletion R U))) = 3 ∧
          Failure R (V (selfCompletion R U)) := by
  obtain ⟨S,V₀,one,two,h⟩ := partial_innovation_in_closed_ensemble
  let _ : FiniteDimensional ℂ (forwardSupport S V₀) := Module.finite_of_finrank_pos (by rw [two]; decide)
  refine ⟨S,V₀,one,two,?_⟩
  intro U others
  obtain ⟨V,rest,_,three⟩ := h U others
  exact ⟨V,rest,ensemble_forward_step _ U V,three,rank_two_three _ _ two three⟩

end
end BoundaryV2.PartialInnovation
