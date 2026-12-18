module
public import Solution.PassiveRetention
public import Solution.CopyResponse
@[expose] public section

/-!
# The exact adjacent-copy test

A question can be asked before or after the same move. In the two
positions the same sharp test must still accept its line with full weight
and reject its entire perpendicular subspace. Neither arbitrary returns
nor a generated ambient space is assumed. The coherent sum is one extra
question in addition to the d basis questions. Each question tests all
its negative inputs. These are mathematical identities on the old support,
not a claim of access from one fixed preparation.
-/
namespace BoundaryV2.InheritedAction
open scoped InnerProductSpace BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H}

def Adjacent (V : H ≃ₗᵢ[ℂ] H) (w : S) : Prop :=
  ∃ (K : Submodule ℂ H) (h : K.HasOrthogonalProjection), letI := h
    ‖K.starProjection (w : H)‖ ^ 2 = ‖(w : H)‖ ^ 2 ∧
    ‖K.starProjection (V (w : H))‖ ^ 2 = ‖V (w : H)‖ ^ 2 ∧
    ∀ x : S, ⟪w,x⟫_ℂ = 0 →
      ‖K.starProjection (x : H)‖ ^ 2 = 0 ∧ ‖K.starProjection (V (x : H))‖ ^ 2 = 0

omit [CompleteSpace H] in
theorem Retains.adjacent {w : S} (h : Retains V w) : Adjacent V w := by
  obtain ⟨K,hK,ha⟩ := h
  refine ⟨K,hK,?_⟩
  simpa only [pow_zero,pow_one,LinearIsometryEquiv.coe_one,id_eq] using
    And.intro (ha 0).1 (And.intro (ha 1).1
      (fun x hx => And.intro ((ha 0).2 x hx) ((ha 1).2 x hx)))

variable [FiniteDimensional ℂ S]
def Compression (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ c : ℂ, ∀ x : S, S.orthogonalProjectionOnto (V (x : H)) = c • x

omit [CompleteSpace H] in
theorem Adjacent.eigen {w : S} (h : Adjacent V w) :
    ∃ c : ℂ, c • w = S.orthogonalProjectionOnto (V (w : H)) := by
  obtain ⟨K,hK,_,hp,hz⟩ := h
  let _ := hK
  have hw := (K.mem_iff_norm_starProjection (V (w : H))).mpr
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hp)
  apply Submodule.mem_span_singleton.mp
  rw [← Submodule.orthogonal_orthogonal (ℂ ∙ w)]
  intro x hx
  have e : K.starProjection (x : H) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (hz x (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx)).1)
  have hx' := K.sub_starProjection_mem_orthogonal (x : H)
  rw [e, sub_zero] at hx'
  rw [inner_eq_zero_symm, S.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact hx' _ hw

omit [CompleteSpace H] in
theorem Compression.adjacent (h : Compression S V) (w : S) : Adjacent V w := by
  obtain ⟨c,hc⟩ := h
  let K := Submodule.span ℂ ({(w : H), V (w : H)} : Set H)
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _ |>.insert _)
  have hw : (w : H) ∈ K := Submodule.subset_span (by simp)
  have hv : V (w : H) ∈ K := Submodule.subset_span (by simp)
  have hz (v : H) (a : ⟪(w : H),v⟫_ℂ = 0) (b : ⟪V (w : H),v⟫_ℂ = 0) :
      ‖K.starProjection v‖ ^ 2 = 0 := by
    have hi : K ≤ (ℂ ∙ v)ᗮ := by
      apply Submodule.span_le.mpr
      intro x hx
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rcases (show x = (w : H) ∨ x = V (w : H) by simpa using hx) with rfl|rfl
      · exact a
      · exact b
    have hp : K.starProjection v = 0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem
      rw [sub_zero]
      exact fun y hy => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hi hy)
    rw [hp, norm_zero, zero_pow (by decide)]
  refine ⟨K,inferInstance,?_⟩
  refine ⟨by rw [Submodule.starProjection_eq_self_iff.mpr hw],
    by rw [Submodule.starProjection_eq_self_iff.mpr hv], ?_⟩
  intro x hx
  constructor
  · apply hz (x : H) hx
    rw [← S.inner_orthogonalProjectionOnto_eq_of_mem_right x, hc, inner_smul_left, hx, mul_zero]
  · apply hz
    · rw [← S.inner_orthogonalProjectionOnto_eq_of_mem_left w, hc, inner_smul_right, hx, mul_zero]
    · rw [V.inner_map_map]
      exact hx

variable [Fintype ι]
def AdjacentQuestions (b : OrthonormalBasis ι ℂ S) (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ i, Adjacent V (b i)) ∧ Adjacent V (∑ i, b i)

omit [CompleteSpace H] in
theorem adjacent_iff (b : OrthonormalBasis ι ℂ S) :
    AdjacentQuestions b V ↔ Compression S V := by
  classical
  constructor
  · intro h
    let L : S →L[ℂ] S := S.orthogonalProjectionOnto.comp
      (V.toContinuousLinearEquiv.toContinuousLinearMap.comp S.subtypeL)
    choose a ha using fun i => (h.1 i).eigen
    obtain ⟨c,hc⟩ := h.2.eigen
    change ∀ i, a i • b i = L (b i) at ha
    change c • ∑ i, b i = L (∑ i, b i) at hc
    rw [map_sum] at hc
    simp_rw [← ha] at hc
    have eq (i : ι) : c = a i := by
      have e := congrArg (fun v : S => ⟪b i, v⟫_ℂ) hc
      simpa only [inner_smul_right,inner_sum,b.inner_eq_ite,mul_ite,mul_zero,
        mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using e
    refine ⟨c,fun x => ?_⟩
    change L x = c • x
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    simp_rw [map_smul, ← ha, ← eq, smul_comm _ c]
    rw [← Finset.smul_sum, b.sum_repr']
  · exact fun h => ⟨fun _ => h.adjacent _,h.adjacent _⟩

open DisjointRefinement

omit [CompleteSpace H] in
theorem Compression.disjoint (h : Compression S V) :
    DisjointResponses (continuousInnovation S V) := by
  obtain ⟨c,hc⟩ := h
  intro x y hx
  change ⟪V (x : H) - (S.orthogonalProjectionOnto (V (x : H)) : H),
    V (y : H) - (S.orthogonalProjectionOnto (V (y : H)) : H)⟫_ℂ = 0
  rw [inner_sub_left, inner_sub_right, inner_sub_right, V.inner_map_map,
    ← S.inner_orthogonalProjectionOnto_eq_of_mem_right (S.orthogonalProjectionOnto (V (y : H))),
    ← S.inner_orthogonalProjectionOnto_eq_of_mem_left (S.orthogonalProjectionOnto (V (x : H)))]
  change ⟪x,y⟫_ℂ - _ - (_ - ⟪S.orthogonalProjectionOnto (V (x : H)),
    S.orthogonalProjectionOnto (V (y : H))⟫_ℂ) = 0
  simp only [hc, inner_smul_left, inner_smul_right, hx, mul_zero, sub_zero]

theorem adjacent_forces_copy (b : OrthonormalBasis ι ℂ S) (h : AdjacentQuestions b V)
    (grow : continuousInnovation S V ≠ 0) :
    (∀ A : S →L[ℂ] S, ∃ B : H →L[ℂ] H, ExtendsBoth S V A B) ∧
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S := by
  have hd := ((adjacent_iff b).mp h).disjoint
  exact ⟨(copies_iff S V grow).mpr hd, advance S V hd grow⟩

/-- Different supports can use different questions. There is no assumed
common ambient algebra map. The history quotient uses the Pauli reading
of the submitted system. Distinguish its cardinal, the instantaneous
corner rank, the retained prefix rank, and the support dimension. -/
theorem adjacent_refinement (root : Submodule ℂ H) [FiniteDimensional ℂ root]
    (moves : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H)
    (one : Module.finrank ℂ root = 1)
    (tests : ∀ n (p : MeasuredPath n) o, AdjacentQuestions
      (stdOrthonormalBasis ℂ (measuredPhysicalSupport root moves n p)) (moves n p o))
    (growing : ∀ n (p : MeasuredPath n) o,
      continuousInnovation (measuredPhysicalSupport root moves n p) (moves n p o) ≠ 0) (k : ℕ) :
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k ∧
    ∀ p : MeasuredPath k, let w := measuredWord k p
      (rawOuter (Q k w) (Q k w)).rank = 1 ∧
      Module.finrank ℂ (measuredRecord k p).2.range = k+1 ∧
      Module.finrank ℂ (measuredPhysicalSupport root moves k p) = 2^k :=
  disjoint_refinement root moves one (fun n p o =>
    ((adjacent_iff _).mp (tests n p o)).disjoint) growing k

end
end BoundaryV2.InheritedAction
