module
public import Solution.DisjointRefinement
@[expose] public section
/-!
# Reconstructing the response on the two supported copies

A local response and its adjoint are required to have the same action on
the original and innovating copies. The action outside their span is
irrelevant. No independent representation of the full old algebra is input.
-/
namespace BoundaryV2.DisjointRefinement
noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H)

def CopiesAction (A : S →L[ℂ] S) (B : H →L[ℂ] H) : Prop :=
  (∀ x : S, B (x : H) = (A x : H)) ∧
  ∀ x : S, B (continuousInnovation S V x) = continuousInnovation S V (A x)

def ExtendsBoth (A : S →L[ℂ] S) (B : H →L[ℂ] H) : Prop :=
  CopiesAction S V A B ∧ CopiesAction S V A.adjoint B.adjoint

omit [CompleteSpace H] in
/-- Any two such extensions agree throughout the smallest common support.
This also applies to completely different ambient completions of that action. -/
theorem same_on_support {A : S →L[ℂ] S} {B C : H →L[ℂ] H}
    (h : CopiesAction S V A B) (g : CopiesAction S V A C) (x : H)
    (hx : x ∈ forwardSupport S V) : B x = C x := by
  rw [forwardSupport_eq_sup_innovation] at hx
  obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add]
  exact congrArg₂ (· + ·) ((h.1 ⟨y,hy⟩).trans (g.1 ⟨y,hy⟩).symm) ((h.2 z).trans (g.2 z).symm)

private def extend (c : ℝ) (A : S →L[ℂ] S) : H →L[ℂ] H :=
  let D := continuousInnovation S V
  S.subtypeL.comp (A.comp S.orthogonalProjectionOnto) + (c : ℂ)⁻¹ • D.comp (A.comp D.adjoint)

private theorem extend_star (c : ℝ) (A : S →L[ℂ] S) :
    (extend S V c A).adjoint = extend S V c A.adjoint := by
  simp only [extend, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.adjoint_adjoint, map_inv₀, Complex.conj_ofReal]
  rfl

theorem all_actions (hn : continuousInnovation S V ≠ 0)
    (hd : DisjointResponses (continuousInnovation S V)) :
    ∀ A : S →L[ℂ] S, ∃ B : H →L[ℂ] H, ExtendsBoth S V A B := by
  obtain ⟨c,hc,hg⟩ := scalar_gram _ hd hn
  have hh (A : S →L[ℂ] S) : CopiesAction S V A (extend S V c A) := by
    obtain ⟨ho,hi⟩ := inherited_action_of_visible_compression S V c hc.ne'
      ((uniform_iff_visible_compression S V c).mp hg) A
    exact ⟨ho,fun x => congrArg (fun F : S →L[ℂ] H => F x) hi.symm⟩
  exact fun A => ⟨extend S V c A, hh A, by rw [extend_star]; exact hh _⟩

/-- Conversely, the old record that separates a pair of orthogonal inputs
separates their innovations. The criterion uses no chosen basis. -/
theorem disjoint_of_actions
    (h : ∀ A : S →L[ℂ] S, ∃ B : H →L[ℂ] H, ExtendsBoth S V A B) :
    DisjointResponses (continuousInnovation S V) := by
  intro x y hxy
  let L := ℂ ∙ x
  have hx : L.starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
  have hy : L.starProjection y = 0 := by
    rw [Submodule.starProjection_apply, L.orthogonalProjectionOnto_eq_zero_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxy)]
    rfl
  have hL : L.starProjection.adjoint = L.starProjection := isSelfAdjoint_starProjection L
  obtain ⟨B,hb,hb'⟩ := h L.starProjection
  have hy' := hb'.2 y
  rw [hL,hy,map_zero] at hy'
  have hx' := hb.2 x
  rw [hx] at hx'
  rw [← hx', ← B.adjoint_inner_right, hy', inner_zero_right]

theorem copies_iff (hn : continuousInnovation S V ≠ 0) :
    (∀ A : S →L[ℂ] S, ∃ B : H →L[ℂ] H, ExtendsBoth S V A B) ↔
      DisjointResponses (continuousInnovation S V) :=
  ⟨disjoint_of_actions S V, all_actions S V hn⟩

end
end BoundaryV2.DisjointRefinement
