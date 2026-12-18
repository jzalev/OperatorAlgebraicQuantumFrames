module
public import EnsemblePartI
@[expose] public section

/-!
# What excludes an intermediate support rank?

The two directions are deliberately separate. For ranks alone the exact
criterion is that no nonzero old input be lost by the innovation map.
For a common copy scale and a matched orthogonal copy, the exact criterion
is preservation of orthogonality in the innovation. This condition quantifies
over all disjoint old directions, including their superpositions.
-/
namespace BoundaryV2.DisjointRefinement
noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def DisjointResponses (D : E →L[ℂ] H) : Prop :=
  ∀ x y : E, ⟪x,y⟫_ℂ = 0 → ⟪D x,D y⟫_ℂ = 0

private theorem line (D : E →L[ℂ] H) (h : DisjointResponses D) (x : E) :
    ∃ a : ℂ, a • x = D.adjoint (D x) := by
  apply Submodule.mem_span_singleton.mp
  rw [← Submodule.orthogonal_orthogonal (ℂ ∙ x)]
  intro y hy
  rw [D.adjoint_inner_right]
  exact h y x (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy)

/-- The same scale follows on every direction by also testing disjoint
linear combinations. There is no prescribed inherited action on H. -/
theorem scalar_gram (D : E →L[ℂ] H) (h : DisjointResponses D) (hn : D ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ D.adjoint.comp D = (c : ℂ) • ContinuousLinearMap.id ℂ E := by
  obtain ⟨x,hx⟩ : ∃ x : E, D x ≠ 0 := by
    by_contra! hz
    exact hn (ContinuousLinearMap.ext hz)
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => hx (e ▸ D.map_zero))
  let e := ((‖x‖ : ℂ)⁻¹) • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ nx]
  have hne : D e ≠ 0 := by
    unfold e
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero (by exact_mod_cast nx)) hx
  let c := ‖D e‖^2
  have id : D.adjoint (D e) = (c : ℂ) • e := by
    obtain ⟨a,ha⟩ := line D h e
    have hl := congrArg (fun z => ⟪e,z⟫_ℂ) ha
    simp only [inner_smul_right, D.adjoint_inner_right, inner_self_eq_norm_sq_to_K, he] at hl
    change a * (↑(1 : ℝ) : ℂ) ^ 2 = (‖D e‖ : ℂ)^2 at hl
    rw [Complex.ofReal_one,one_pow,mul_one] at hl
    rw [← ha, hl, show (c : ℂ) = (‖D e‖ : ℂ)^2 by simp [c]]
  have common (v : E) (hv : ⟪e,v⟫_ℂ ≠ 0) : D.adjoint (D v) = (c : ℂ) • v := by
    obtain ⟨a,ha⟩ := line D h v
    have heq : ⟪e,D.adjoint (D v)⟫_ℂ = ⟪D.adjoint (D e),v⟫_ℂ := by
      rw [D.adjoint_inner_right, D.adjoint_inner_left]
    rw [← ha, id, inner_smul_left e v (c : ℂ), inner_smul_right e v a, Complex.conj_ofReal] at heq
    rw [← ha, mul_right_cancel₀ hv heq]
  refine ⟨c,sq_pos_of_pos (norm_pos_iff.mpr hne),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change D.adjoint (D v) = (c : ℂ) • v
  by_cases hv : ⟪e,v⟫_ℂ = 0
  · have ht := common (e + v) (by
      rw [inner_add_right, hv, inner_self_eq_norm_sq_to_K, he]; simp)
    rw [map_add,map_add,id,smul_add] at ht
    exact add_left_cancel ht
  · exact common v hv

theorem disjoint_iff (D : E →L[ℂ] H) (hn : D ≠ 0) :
    DisjointResponses D ↔
      ∃ c : ℝ, 0 < c ∧ D.adjoint.comp D = (c : ℂ) • ContinuousLinearMap.id ℂ E := by
  refine ⟨fun h => scalar_gram D h hn, ?_⟩
  rintro ⟨c,_,hc⟩ x y he
  have ha : D.adjoint (D y) = (c : ℂ) • y :=
    congrArg (fun A : E →L[ℂ] E => A y) hc
  rw [← D.adjoint_inner_right, ha, inner_smul_right, he, mul_zero]

theorem advance (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H)
    (h : DisjointResponses (continuousInnovation S V)) (hn : continuousInnovation S V ≠ 0) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S := by
  obtain ⟨c,hc,hg⟩ := scalar_gram _ h hn
  exact uniform_growing_doubles S V c (by exact_mod_cast hc.ne') hg

theorem inherited (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H)
    (w : WholeFrameStep S V) : DisjointResponses (continuousInnovation S V) := by
  by_cases hz : continuousInnovation S V = 0
  · rw [hz]
    intro x y _
    simp
  · exact (disjoint_iff _ hz).mpr (w.positive_gram hz)

variable (root : Submodule ℂ H) [FiniteDimensional ℂ root]
  (V : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H)

omit [CompleteSpace H] in
/-- Exact global criterion for all ranks. No whole-frame action or scalar
Gram hypothesis is supplied. This concerns ranks, not the comparison maps. -/
theorem ranks_iff (one : Module.finrank ℂ root = 1) :
    (∀ n (p : MeasuredPath n), Module.finrank ℂ (measuredPhysicalSupport root V n p) = 2^n) ↔
    ∀ n (p : MeasuredPath n) o, Function.Injective
      (innovationMap (measuredPhysicalSupport root V n p) (V n p o)) := by
  constructor
  · intro hh n p o
    rw [← forwardSupport_doubles_iff, hh]
    have he := hh (n+1) (p,o)
    rw [pow_succ, Nat.mul_comm] at he
    exact he
  · intro hall n p
    induction n with
    | zero => exact one
    | succ n ih =>
      obtain ⟨q,o⟩ := p
      change Module.finrank ℂ (forwardSupport (measuredPhysicalSupport root V n q) (V n q o)) = _
      rw [(forwardSupport_doubles_iff _ _).mpr (hall n q o), ih q, pow_succ, Nat.mul_comm]

/-- Apply the disjointness criterion to every growing history in Part I.
The 4^k counts the quotient of the given resolved Pauli channel. -/
theorem disjoint_refinement (one : Module.finrank ℂ root = 1)
    (disjoint : ∀ n (p : MeasuredPath n) o,
      DisjointResponses (continuousInnovation (measuredPhysicalSupport root V n p) (V n p o)))
    (growing : ∀ n (p : MeasuredPath n) o,
      continuousInnovation (measuredPhysicalSupport root V n p) (V n p o) ≠ 0) (k : ℕ) :
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k ∧
    ∀ p : MeasuredPath k, let w := measuredWord k p
      (rawOuter (Q k w) (Q k w)).rank = 1 ∧
      Module.finrank ℂ (measuredRecord k p).2.range = k+1 ∧
      Module.finrank ℂ (measuredPhysicalSupport root V k p) = 2^k := by
  apply measured_generated_refinement k root one V
  intro n _ p o
  obtain ⟨c,hc,hg⟩ := scalar_gram _ (disjoint n p o) (growing n p o)
  exact ⟨c,hc,(uniform_iff_visible_compression _ _ c).mp hg⟩

end
end BoundaryV2.DisjointRefinement
