module
public import BoundaryV2.Refinement
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
@[expose] public section
/-!
# Part I §1(ii) · Moving the whole old frame

In matched coordinates the old algebra acts identically on the copies.
Transport from one copy to the next preserves that action (Responses 179–182).
The displacement, its scalar Gram operator, and the dimensions are consequences.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators

section CommonAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The old matrix algebra acts on every copy. Restriction recovers its
original action, and changing the copy preserves that action. -/
structure WholeFrameStep (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H) where
  inherit : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)
  onOld : ∀ A, (inherit A).comp S.subtypeL = S.subtypeL.comp A
  transport : ∀ A, V.toContinuousLinearEquiv.toContinuousLinearMap.comp (inherit A) =
    (inherit A).comp V.toContinuousLinearEquiv.toContinuousLinearMap

theorem WholeFrameStep.intertwines {S : Submodule ℂ H} [FiniteDimensional ℂ S]
    {V : H ≃ₗᵢ[ℂ] H} (step : WholeFrameStep S V) (A : S →L[ℂ] S) :
    (continuousInnovation S V).comp A = (step.inherit A).comp (continuousInnovation S V) := by
  have starLaw (B : S →L[ℂ] S) : step.inherit B.adjoint = (step.inherit B).adjoint :=
    map_star step.inherit B
  have dual := congrArg ContinuousLinearMap.adjoint (step.onOld A.adjoint)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,S.adjoint_subtypeL,
    starLaw,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_adjoint] at dual
  have old (x : S) : step.inherit A (x : H) = (A x : H) :=
    congrArg (fun M : S →L[ℂ] H => M x) (step.onOld A)
  have commutes (x : H) : S.starProjection (step.inherit A x) =
      step.inherit A (S.starProjection x) := by
    have h := congrArg (fun M : H →L[ℂ] S => M x) dual
    change (S.orthogonalProjectionOnto (step.inherit A x) : H) = _
    rw [show S.orthogonalProjectionOnto (step.inherit A x) = A (S.orthogonalProjectionOnto x) from h]
    exact (old (S.orthogonalProjectionOnto x)).symm
  apply ContinuousLinearMap.ext
  intro x
  have move := congrArg (fun M : H →L[ℂ] H => M (x : H)) (step.transport A)
  change V (step.inherit A (x : H)) = step.inherit A (V (x : H)) at move
  change V (A x : H) - S.starProjection (V (A x : H)) =
    step.inherit A (V (x : H) - S.starProjection (V (x : H)))
  rw [← old,move,commutes,map_sub]

/-- A growing whole-frame move has one positive innovation scale. No
hypothesis on the singular values or the next support is needed. -/
theorem WholeFrameStep.positive_gram {S : Submodule ℂ H} [FiniteDimensional ℂ S]
    {V : H ≃ₗᵢ[ℂ] H} (step : WholeFrameStep S V) (grows : continuousInnovation S V ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (continuousInnovation S V).adjoint.comp (continuousInnovation S V) =
      (c : ℂ) • ContinuousLinearMap.id ℂ S := by
  let D := continuousInnovation S V
  obtain ⟨x,hx⟩ : ∃ x : S, D x ≠ 0 := by
    by_contra! hz
    exact grows (ContinuousLinearMap.ext hz)
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hx (h ▸ D.map_zero))
  let e : S := ((‖x‖ : ℂ)⁻¹) • x
  have ne : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast nx
  have he : ‖e‖ = 1 := by
    change ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x),inv_mul_cancel₀ nx]
  have hD : D e ≠ 0 := by
    change D (((‖x‖ : ℂ)⁻¹) • x) ≠ 0
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero ne) hx
  exact ⟨‖D e‖^2,sq_pos_of_pos (norm_pos_iff.mpr hD),
    uniform_gram_from_inherited_action S D e he step.inherit (map_star step.inherit)
      step.intertwines⟩

theorem WholeFrameStep.doubles {S : Submodule ℂ H} [FiniteDimensional ℂ S]
    {V : H ≃ₗᵢ[ℂ] H} (step : WholeFrameStep S V) (grows : continuousInnovation S V ≠ 0) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S := by
  obtain ⟨c,hc,gram⟩ := step.positive_gram grows
  exact uniform_growing_doubles S V c (by exact_mod_cast hc.ne') gram

end CommonAction

section CopyCoordinates

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (ι : Type*) [Fintype ι]

/-- The old frame has coordinate index ι. Each old coordinate uses the same
copy subspace L of K, whose dimension is unrestricted. -/
def frameCopies (L : Submodule ℂ K) : Submodule ℂ (PiLp 2 (fun _ : ι => K)) where
  carrier := {x | ∀ i, x i ∈ L}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := L.zero_mem
  smul_mem' a _ hx i := Submodule.smul_mem L a (hx i)

abbrev copyMotion (W : K ≃ₗᵢ[ℂ] K) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ι => W)

/-- Entrywise commutation of I ⊗ W with every old matrix A ⊗ I, including
the off-diagonal matrix units, for an arbitrary unitary W on the copy index. -/
theorem copy_motion_carries_matrix (W : K ≃ₗᵢ[ℂ] K) (A : Operator ι)
    (x : PiLp 2 (fun _ : ι => K)) (i : ι) :
    copyMotion ι W (WithLp.toLp 2 (fun a => ∑ b, A a b • x b)) i =
      ∑ b, A i b • (copyMotion ι W x) b := by
  change W (∑ b, A i b • x b) = ∑ b, A i b • W (x b)
  simp

private def frameCopiesEquiv (L : Submodule ℂ K) : frameCopies ι L ≃ₗ[ℂ] (ι → L) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun f := ⟨WithLp.toLp 2 (fun i => (f i : K)),fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem frameCopies_dimension (L : Submodule ℂ K) [FiniteDimensional ℂ L] :
    Module.finrank ℂ (frameCopies ι L) = Fintype.card ι * Module.finrank ℂ L := by
  rw [(frameCopiesEquiv ι L).finrank_eq,Module.finrank_pi_fintype]
  simp

omit [Fintype ι] in
private theorem frameCopies_sup (L M : Submodule ℂ K) :
    frameCopies ι (L ⊔ M) = frameCopies ι L ⊔ frameCopies ι M := by
  apply le_antisymm
  · intro x hx
    have parts (i : ι) := Submodule.mem_sup.mp (hx i)
    choose a ha b hb eq using parts
    exact Submodule.mem_sup.mpr ⟨WithLp.toLp 2 a,ha,WithLp.toLp 2 b,hb,by
      apply WithLp.ofLp_injective
      funext i
      exact eq i⟩
  · apply sup_le
    · exact fun _ hx i => Submodule.mem_sup_left (hx i)
    · exact fun _ hx i => Submodule.mem_sup_right (hx i)

private theorem frameCopies_map (L : Submodule ℂ K) (W : K ≃ₗᵢ[ℂ] K) :
    (frameCopies ι L).map (copyMotion ι W : _ →ₗ[ℂ] _) =
      frameCopies ι (L.map (W : K →ₗ[ℂ] K)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩ i
    exact ⟨x i,hx i,rfl⟩
  · intro x hx
    refine ⟨(copyMotion ι W).symm x,?_,(copyMotion ι W).apply_symm_apply x⟩
    intro i
    obtain ⟨y,hy,e⟩ := hx i
    change W.symm (x i) ∈ L
    change W y = x i at e
    rw [← e,W.symm_apply_apply]
    exact hy

/-- The least support of the old copy and its image spans exactly the two
copy lines. K can itself be infinite-dimensional. -/
theorem generated_copy_support (ξ : K) (W : K ≃ₗᵢ[ℂ] K) :
    forwardSupport (frameCopies ι (ℂ ∙ ξ)) (copyMotion ι W) =
      frameCopies ι ((ℂ ∙ ξ) ⊔ (ℂ ∙ W ξ)) := by
  rw [forwardSupport,frameCopies_map,Submodule.map_span,Set.image_singleton,frameCopies_sup]
  rfl

/-- From every nonzero original copy and any unitary on the copy coordinate,
the minimal support is stationary or doubles according as the copy line is
preserved or changes. There is no assumed two-dimensional factor. -/
theorem rank_of_copy_motion (ξ : K) (hξ : ξ ≠ 0) (W : K ≃ₗᵢ[ℂ] K) :
    let S := frameCopies ι (ℂ ∙ ξ)
    let next := forwardSupport S (copyMotion ι W)
    (W ξ ∈ ℂ ∙ ξ → next = S) ∧
    (W ξ ∉ ℂ ∙ ξ → Module.finrank ℂ next = 2 * Module.finrank ℂ S) := by
  dsimp only
  rw [generated_copy_support]
  constructor
  · intro h
    have le : (ℂ ∙ W ξ) ≤ ℂ ∙ ξ := by rwa [Submodule.span_singleton_le_iff_mem]
    rw [sup_eq_left.mpr le]
  · intro h
    have hW : W ξ ≠ 0 := fun eq => hξ (W.injective (eq.trans W.map_zero.symm))
    have dim := (ℂ ∙ ξ).finrank_sup_add_finrank_inf_eq (ℂ ∙ W ξ)
    rw [(Submodule.disjoint_span_singleton_of_notMem h).eq_bot,finrank_span_singleton hξ,
      finrank_span_singleton hW] at dim
    simp only [finrank_bot,add_zero] at dim
    rw [frameCopies_dimension,frameCopies_dimension,dim,finrank_span_singleton hξ]
    omega

end CopyCoordinates

/-- The rank-three control tests the unrestricted support rule. For any
whole-frame move from rank two the generated support is stationary or has
rank four. This also covers a move with zero innovation. -/
theorem rank_three_excludes_whole_frame_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) (old : Module.finrank ℂ S = 2)
    (next : Module.finrank ℂ (forwardSupport S V) = 3) : ¬ Nonempty (WholeFrameStep S V) := by
  rintro ⟨step⟩
  by_cases hz : continuousInnovation S V = 0
  · have zeroMap : innovationMap S V = 0 := by
      apply LinearMap.ext
      intro x
      change (continuousInnovation S V) x = 0
      rw [hz]
      rfl
    rw [forwardSupport_rank,zeroMap,LinearMap.range_zero,finrank_bot,old] at next
    contradiction
  · have dims := step.doubles hz
    omega

/-- Count the elementary corners of an exhaustive disjoint resolution by their
ranges. The index type can be arbitrary, and the range generators are unscaled. -/
private theorem card_of_rank_one_resolution {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : ι → Module.End ℂ X) (one : ∀ i, Module.finrank ℂ (p i).range = 1)
    (idempotent : ∀ i, (p i).comp (p i) = p i)
    (disjoint : ∀ i j, i ≠ j → (p i).comp (p j) = 0)
    (complete : (⨆ i, (p i).range) = ⊤) :
    Nat.card ι = Module.finrank ℂ X := by
  classical
  have generators (i : ι) : ∃ x ∈ (p i).range, x ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hz
    have h := one i
    rw [show (p i).range = ⊥ from hz, finrank_bot] at h
    exact Nat.zero_ne_one h
  choose x hx nonzero using generators
  have line (i : ι) : (p i).range = ℂ ∙ x i :=
    eq_span_singleton_of_mem_of_finrank_eq_one (one i) (hx i) (nonzero i)
  have action (i j : ι) : p i (x j) = if i = j then x j else 0 := by
    obtain ⟨y,hy⟩ := hx j
    rw [← hy]
    split_ifs with h
    · subst j
      exact LinearMap.congr_fun (idempotent i) y
    · exact LinearMap.congr_fun (disjoint i j h) y
  have independent : LinearIndependent ℂ x := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have projected := congrArg (p i) h
    simp only [map_sum, map_smul, map_zero, action] at projected
    have reduced : c i • x i = 0 := by
      simpa [Finset.sum_ite_eq, hi] using projected
    exact (smul_eq_zero.mp reduced).resolve_right (nonzero i)
  have spans : ⊤ ≤ Submodule.span ℂ (Set.range x) := by
    rw [← complete]
    refine iSup_le fun i => ?_
    rw [line, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨i,rfl⟩
  exact (Module.finrank_eq_nat_card_basis (Module.Basis.mk independent spans)).symm

/-- For this very copy motion, the current copy and its image determine the
new factor. Inside a fixed rank-one parent its operator space is the entire
lifted parent. Every disjoint exhaustive resolution there into elementary
rank-one corners has four members. No sector or outcome count is an input. -/
theorem internal_child_count {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ξ : K) (hξ : ξ ≠ 0) (W : K ≃ₗᵢ[ℂ] K) (grows : W ξ ∉ ℂ ∙ ξ) :
    let plane := (ℂ ∙ ξ) ⊔ (ℂ ∙ W ξ)
    ∀ p : ι → Module.End ℂ (Module.End ℂ plane),
      (∀ i, Module.finrank ℂ (p i).range = 1) →
      (∀ i, (p i).comp (p i) = p i) →
      (∀ i j, i ≠ j → (p i).comp (p j) = 0) →
      (⨆ i, (p i).range) = ⊤ → Nat.card ι = 4 := by
  dsimp only
  intro p one idempotent disjoint complete
  have moved : W ξ ≠ 0 := fun hz => hξ (W.injective (hz.trans W.map_zero.symm))
  have dim := (ℂ ∙ ξ).finrank_sup_add_finrank_inf_eq (ℂ ∙ W ξ)
  rw [(Submodule.disjoint_span_singleton_of_notMem grows).eq_bot,finrank_span_singleton hξ,
    finrank_span_singleton moved] at dim
  have two : Module.finrank ℂ ↥((ℂ ∙ ξ) ⊔ (ℂ ∙ W ξ)) = 2 := by simpa using dim
  rw [card_of_rank_one_resolution p one idempotent disjoint complete, Module.finrank_linearMap, two]



end
end BoundaryV2
