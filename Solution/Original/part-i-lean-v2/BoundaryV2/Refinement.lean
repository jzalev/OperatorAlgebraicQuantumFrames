module
public import BoundaryV2.Coordinates
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# §1(i–iii) · Compatible completions and generated support

On a discrete Hilbert basis, a Hilbert–Schmidt operator has square-summable
coordinates indexed by pairs. A bounded unitary completion acts on that
Hilbert space. The forward-support calculation works on arbitrary Hilbert
spaces with a finite old support, including an infinite-dimensional space.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix InnerProductSpace BigOperators Kronecker ComplexOrder

/-- A complete orthonormal system. Use index ι on the original Hilbert space
and ι × ι for the Hilbert–Schmidt matrix coordinates. No finite dimension or
total order of the indices enters the support-growth theorems. -/
abbrev positionHilbert (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Square-summable operator entries, including all the finite matrix units. -/
abbrev operatorHilbert (ι : Type*) := positionHilbert (ι × ι)

section Completions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def completionEnsemble (P U : H →L[ℂ] H) : Set ((H →L[ℂ] H) × (H →L[ℂ] H)) :=
  {pair | ∃ V : H ≃ₗᵢ[ℂ] H, let U' := V.toContinuousLinearEquiv.toContinuousLinearMap
                            compatible P U U' ∧ pair = (P * U' * P, U' - P * U' * P)}

theorem ensemble_record (P U : H →L[ℂ] H) {pair} (h : pair ∈ completionEnsemble P U) :
    pair.1 = P * U * P ∧ ∃ V : H ≃ₗᵢ[ℂ] H,
      pair.1 + pair.2 = V.toContinuousLinearEquiv.toContinuousLinearMap := by
  obtain ⟨V,hc,rfl⟩ := h
  exact ⟨(compatible_iff ..).mp hc, V, by dsimp only; abel⟩

def completesRelation (V : H ≃ₗᵢ[ℂ] H) (a b : H) : Prop :=
  V.toContinuousLinearEquiv.toContinuousLinearMap * InnerProductSpace.rankOne ℂ b b =
    InnerProductSpace.rankOne ℂ a b

theorem completion_of_frame (V : H ≃ₗᵢ[ℂ] H) (a b : H) (h : V b = a) :
    completesRelation V a b := by
  subst a
  apply ContinuousLinearMap.ext
  intro x
  simp [InnerProductSpace.rankOne_apply]

theorem inserted_identity {R : Type*} [Monoid R] (U V Vadj : R) (h : Vadj * V = 1) :
    Vadj * (V * U) = U := by rw [← mul_assoc, h, one_mul]

theorem disjoint_ensemble_identity {s : Type*} {R : s → Type*} [∀ i, Monoid (R i)]
    (V Vadj : (i : s) → R i) (h : ∀ i, Vadj i * V i = 1) : Vadj * V = 1 := funext h

end Completions

section GeneratedForwardSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The least support containing S and its image in the arbitrary direction V. -/
abbrev forwardSupport (S : Submodule ℂ H) (V : H ≃ₗᵢ[ℂ] H) : Submodule ℂ H :=
  S ⊔ S.map (V : H →ₗ[ℂ] H)

/-- Restricted to S, the map (I - P) V P whose range is the innovation. -/
noncomputable def innovationMap (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (V : H ≃ₗᵢ[ℂ] H) : S →ₗ[ℂ] H :=
  (LinearMap.id - S.starProjection.toLinearMap).comp ((V : H →ₗ[ℂ] H).comp S.subtype)

theorem forwardSupport_eq_sup_innovation (S : Submodule ℂ H)
    [S.HasOrthogonalProjection] (V : H ≃ₗᵢ[ℂ] H) :
    forwardSupport S V = S ⊔ (innovationMap S V).range := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, hx, rfl⟩
    have hInnovation : V x - S.starProjection (V x) ∈ (innovationMap S V).range :=
      ⟨⟨x, hx⟩, rfl⟩
    have hSum : S.starProjection (V x) + (V x - S.starProjection (V x)) ∈
        S ⊔ (innovationMap S V).range :=
      add_mem (Submodule.mem_sup_left (S.starProjection_apply_mem (V x)))
        (Submodule.mem_sup_right hInnovation)
    have hEq : S.starProjection (V x) + (V x - S.starProjection (V x)) = V x := by abel
    rwa [hEq] at hSum
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, rfl⟩
    change V (x : H) - S.starProjection (V (x : H)) ∈ forwardSupport S V
    exact sub_mem (Submodule.mem_sup_right ⟨x, x.property, rfl⟩)
      (Submodule.mem_sup_left (S.starProjection_apply_mem (V x)))

theorem innovation_orthogonal (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (V : H ≃ₗᵢ[ℂ] H) : (innovationMap S V).range ≤ Sᗮ := by
  rintro _ ⟨x, rfl⟩
  exact S.sub_starProjection_mem_orthogonal (V x)

theorem forwardSupport_rank (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) :
    Module.finrank ℂ (forwardSupport S V) =
      Module.finrank ℂ S + Module.finrank ℂ (innovationMap S V).range := by
  have hDisjoint := S.orthogonal_disjoint.mono_right (innovation_orthogonal S V)
  have hRank := S.finrank_sup_add_finrank_inf_eq (innovationMap S V).range
  rw [hDisjoint.eq_bot] at hRank
  rw [forwardSupport_eq_sup_innovation]
  simpa using hRank

theorem forwardSupport_rank_le_double (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) :
    Module.finrank ℂ (forwardSupport S V) ≤ 2 * Module.finrank ℂ S := by
  have hRankNullity := (innovationMap S V).finrank_range_add_finrank_ker
  rw [forwardSupport_rank]
  omega

/-- Doubling is equivalent to the innovation being injective on the old support. -/
theorem forwardSupport_doubles_iff (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S ↔
      Function.Injective (innovationMap S V) := by
  have hRankNullity := (innovationMap S V).finrank_range_add_finrank_ker
  rw [forwardSupport_rank, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

theorem forwardSupport_identity (S : Submodule ℂ H) :
    forwardSupport S (LinearIsometryEquiv.refl ℂ H) = S := by
  change S ⊔ S.map LinearMap.id = S
  simp

private theorem reflection_swaps_basis_vector (v : ℕ → H) (hv : Orthonormal ℂ v)
    {i j : ℕ} (hij : i ≠ j) :
    (ℂ ∙ (v i - v j))ᗮ.reflection (v i) = v j := by
  let V : H ≃ₗᵢ[ℂ] H := (ℂ ∙ (v i - v j))ᗮ.reflection
  have hInner := orthonormal_iff_ite.mp hv
  have hVsum : V (v i + v j) = v i + v j := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_left, inner_add_right, hInner, hij, Ne.symm hij, hv.norm_eq_one]
  have hVdiff : V (v i - v j) = -(v i - v j) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg (v i - v j)
  rw [map_add] at hVsum
  rw [map_sub] at hVdiff
  have hTwice : V (v i) + V (v i) = v j + v j := by
    calc
      _ = (V (v i) + V (v j)) + (V (v i) - V (v j)) := by abel
      _ = (v i + v j) + -(v i - v j) := by rw [hVsum, hVdiff]
      _ = _ := by abel
  change V (v i) = v j
  apply smul_right_injective H (by norm_num : (2 : ℂ) ≠ 0)
  simpa [two_smul] using hTwice

/-- Two successive generated steps from a scalar support give ranks 1, 2, 3.
The first direction takes v₀ to v₁. The second fixes v₀ and takes v₁ to v₂. -/
theorem generated_support_one_two_three (v : ℕ → H) (hv : Orthonormal ℂ v) :
    ∃ V₀ V₁ : H ≃ₗᵢ[ℂ] H,
      let S₀ := ℂ ∙ v 0
      let S₁ := forwardSupport S₀ V₀
      let S₂ := forwardSupport S₁ V₁
      Module.finrank ℂ S₀ = 1 ∧ Module.finrank ℂ S₁ = 2 ∧ Module.finrank ℂ S₂ = 3 ∧
        Module.finrank ℂ S₂ ≠ 2 * Module.finrank ℂ S₁ := by
  let S := Submodule.span ℂ (Set.range fun i : Fin 2 => v i.val)
  let T := Submodule.span ℂ (Set.range fun i : Fin 3 => v i.val)
  let V₀ : H ≃ₗᵢ[ℂ] H := (ℂ ∙ (v 0 - v 1))ᗮ.reflection
  let V₁ : H ≃ₗᵢ[ℂ] H := (ℂ ∙ (v 1 - v 2))ᗮ.reflection
  have hFirst : V₀ (v 0) = v 1 :=
    reflection_swaps_basis_vector v hv (by decide : (0 : ℕ) ≠ 1)
  have hV0 : V₁ (v 0) = v 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_left, orthonormal_iff_ite.mp hv]
  have hV1 : V₁ (v 1) = v 2 :=
    reflection_swaps_basis_vector v hv (by decide : (1 : ℕ) ≠ 2)
  have hStart : forwardSupport (ℂ ∙ v 0) V₀ = S := by
    change (ℂ ∙ v 0) ⊔ (ℂ ∙ v 0).map (V₀ : H →ₗ[ℂ] H) = S
    rw [Submodule.map_span, Set.image_singleton]
    change (ℂ ∙ v 0) ⊔ (ℂ ∙ V₀ (v 0)) = S
    rw [hFirst]
    apply le_antisymm
    · apply sup_le <;> rw [Submodule.span_singleton_le_iff_mem]
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hSpan : forwardSupport S V₁ = T := by
    apply le_antisymm
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, rfl⟩
      · change (Submodule.span ℂ (Set.range fun i : Fin 2 => v i.val)).map
          (V₁ : H →ₗ[ℂ] H) ≤ T
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        fin_cases i
        · exact hV0.symm ▸ Submodule.subset_span ⟨0, rfl⟩
        · exact hV1.symm ▸ Submodule.subset_span ⟨2, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.mem_sup_right ⟨v 1, Submodule.subset_span ⟨1, rfl⟩, hV1⟩
  have hRankS : Module.finrank ℂ S = 2 := by
    have hOrtho : Orthonormal ℂ (fun i : Fin 2 => v i.val) :=
      hv.comp Fin.val Fin.val_injective
    simpa [S] using finrank_span_eq_card hOrtho.linearIndependent
  have hRankT : Module.finrank ℂ T = 3 := by
    have hOrtho : Orthonormal ℂ (fun i : Fin 3 => v i.val) :=
      hv.comp Fin.val Fin.val_injective
    simpa [T] using finrank_span_eq_card hOrtho.linearIndependent
  have hRankStart : Module.finrank ℂ (ℂ ∙ v 0 : Submodule ℂ H) = 1 := by
    apply finrank_span_singleton
    intro h
    simpa [h] using hv.norm_eq_one 0
  refine ⟨V₀, V₁, ?_⟩
  dsimp only
  rw [hStart, hSpan, hRankStart, hRankS, hRankT]
  decide

end GeneratedForwardSupport

theorem gram_commutes_of_intertwining {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℂ) (A : Matrix n n ℂ)
    (B : Matrix m m ℂ) (h : D * A = B * D)
    (hstar : D * Aᴴ = Bᴴ * D) : Dᴴ * D * A = A * (Dᴴ * D) := by
  have hdual := congrArg (fun T : Matrix m n ℂ => Tᴴ) hstar
  have hadj : A * Dᴴ = Dᴴ * B := by simpa using hdual
  calc
    Dᴴ * D * A = Dᴴ * (D * A) := Matrix.mul_assoc _ _ _
    _ = Dᴴ * (B * D) := by rw [h]
    _ = (Dᴴ * B) * D := (Matrix.mul_assoc _ _ _).symm
    _ = (A * Dᴴ) * D := by rw [← hadj]
    _ = A * (Dᴴ * D) := Matrix.mul_assoc _ _ _


theorem central_on_old_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (base : ι)
    (A : Matrix (ι) (ι) ℂ)
    (comm : ∀ i j : ι, A * Matrix.single i j 1 = Matrix.single i j 1 * A) :
    A = A base base • (1 : Matrix (ι) (ι) ℂ) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun B : Matrix (ι) (ι) ℂ => B i base) (comm j base)
  change ((A * Matrix.single j base 1 : Matrix (ι) (ι) ℂ) i base) = ((Matrix.single j base 1 * A : Matrix (ι) (ι) ℂ) i base) at h
  rw [Matrix.mul_single_apply_same, mul_one] at h
  by_cases hij : i = j
  · subst j
    rw [Matrix.single_mul_apply_same, one_mul] at h
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hij] at h
    simpa only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using h

/-- The scalar conclusion requires an explicit intertwining identity. -/
theorem scalar_gram_of_intertwining {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (base : n) (D : Matrix m n ℂ) (inherit : Operator n → Operator m)
    (hstar : ∀ A, inherit Aᴴ = (inherit A)ᴴ) (hint : ∀ A, D * A = inherit A * D) :
    Dᴴ * D = (Dᴴ * D) base base • (1 : Operator n) := by
  apply central_on_old_frame
  intro a b
  apply gram_commutes_of_intertwining D _ (inherit _)
  · exact hint _
  · rw [← hstar]; exact hint _

theorem displacement_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P V : Operator ι) (hs : Pᴴ = P) (hp : P * P = P) (hv : Vᴴ * V = 1) :
    ((1 - P) * V * P)ᴴ * ((1 - P) * V * P) = P - (P * V * P)ᴴ * (P * V * P) := by
  have hc : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hs]
  calc
    _ = P * Vᴴ * ((1 - P) * (1 - P)) * V * P := by simp only [mul_assoc]
    _ = P * (Vᴴ * V) * P - P * Vᴴ * (P * P) * V * P := by
      rw [hc, hp]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = _ := by
      rw [hv, mul_one]
      conv_lhs => lhs; rw [hp]
      simp only [mul_assoc]

theorem full_displacement_iff_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P V : Operator ι) (hs : Pᴴ = P) (hp : P * P = P) (hv : Vᴴ * V = 1) :
    ((1 - P) * V * P)ᴴ * ((1 - P) * V * P) = P ↔ P * V * P = 0 := by
  rw [displacement_gram P V hs hp hv, sub_eq_self, Matrix.conjTranspose_mul_self_eq_zero]

section UniformSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rightSupport (Q : H →L[ℂ] H) := Q.kerᗮ

theorem supported_involution (Q : H →L[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (h : Q.adjoint.comp Q = S.starProjection) : rightSupport Q = S := by
  rw [rightSupport, ← Q.ker_adjoint_comp_self, h, S.ker_starProjection, S.orthogonal_orthogonal]

def continuousInnovation (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) : S →L[ℂ] H :=
  ((1 - S.starProjection).comp V.toContinuousLinearEquiv.toContinuousLinearMap).comp S.subtypeL

theorem uniform_growing_doubles (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) (c : ℂ) (hc : c ≠ 0)
    (h : (continuousInnovation S V).adjoint.comp (continuousInnovation S V) =
      c • ContinuousLinearMap.id ℂ S) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S := by
  rw [forwardSupport_doubles_iff]
  intro x y hxy
  change continuousInnovation S V x = continuousInnovation S V y at hxy
  have heq := congrArg (continuousInnovation S V).adjoint hxy
  change ((continuousInnovation S V).adjoint.comp (continuousInnovation S V)) x =
    ((continuousInnovation S V).adjoint.comp (continuousInnovation S V)) y at heq
  rw [h] at heq
  exact (smul_right_injective S hc) heq

omit [CompleteSpace H] in
theorem innovation_norm_le_one (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) : ‖continuousInnovation S V‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖V (x : H) - S.starProjection (V (x : H))‖ ≤ 1 * ‖x‖
  have h := Sᗮ.norm_starProjection_apply_le (V (x : H))
  rw [S.starProjection_orthogonal_val] at h
  simpa using h

/-- A full inherited action is an explicit hypothesis on the whole old support.
Commutation with its rank-one maps determines the scalar, including its sign. -/
theorem uniform_gram_from_inherited_action (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (D : S →L[ℂ] H) (e : S) (he : ‖e‖ = 1)
    (inherit : (S →L[ℂ] S) → (H →L[ℂ] H))
    (starLaw : ∀ A, inherit A.adjoint = (inherit A).adjoint)
    (intertwines : ∀ A, D.comp A = (inherit A).comp D) :
    D.adjoint.comp D = ((‖D e‖^2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ S := by
  have comm (A : S →L[ℂ] S) (x : S) : D.adjoint (D (A x)) = A (D.adjoint (D x)) := by
    have h := congrArg ContinuousLinearMap.adjoint (intertwines A.adjoint)
    rw [starLaw,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at h
    have h' : A.comp D.adjoint = D.adjoint.comp (inherit A) := by simpa using h
    have forward : D (A x) = (inherit A) (D x) :=
      congrArg (fun M : S →L[ℂ] H => M x) (intertwines A)
    rw [forward]
    exact (congrArg (fun M : H →L[ℂ] S => M (D x)) h').symm
  apply ContinuousLinearMap.ext
  intro x
  have h := comm (InnerProductSpace.rankOne ℂ x e) e
  simpa [InnerProductSpace.rankOne_apply, D.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K,he] using h

theorem uniform_displacement_scale (S : Submodule ℂ H) [FiniteDimensional ℂ S] [Nontrivial S]
    (V : H ≃ₗᵢ[ℂ] H) (c : ℝ) (hc : 0 ≤ c)
    (h : (continuousInnovation S V).adjoint.comp (continuousInnovation S V) =
      (c : ℂ) • ContinuousLinearMap.id ℂ S) :
    c = ‖continuousInnovation S V‖^2 ∧ c ≤ 1 := by
  have hn := (continuousInnovation S V).norm_adjoint_comp_self
  rw [h,norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc] at hn
  have bound := innovation_norm_le_one S V
  have nonneg := norm_nonneg (continuousInnovation S V)
  exact ⟨by simpa [pow_two] using hn, by nlinarith⟩

/-- DD† equals the Gram scalar times the projection onto the new, orthogonal copy. -/
theorem image_projection_of_scalar_gram (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (D : S →L[ℂ] H) (c : ℂ) (h : D.adjoint.comp D = c • ContinuousLinearMap.id ℂ S) :
    D.comp D.adjoint = c • D.range.starProjection := by
  ext x
  have zero : D.adjoint (x - D.range.starProjection x) = 0 := by
    have hz := D.range.sub_starProjection_mem_orthogonal x
    rw [D.orthogonal_range] at hz
    exact hz
  rw [map_sub,sub_eq_zero] at zero
  obtain ⟨y,hy⟩ := D.range.starProjection_apply_mem x
  change D (D.adjoint x) = c • D.range.starProjection x
  rw [zero,← hy]
  have rel := congrArg (fun A : S →L[ℂ] S => A y) h
  change D.adjoint (D y) = c • y at rel
  change D (D.adjoint (D y)) = c • D y
  rw [rel,map_smul]

/-- Finite-rank trace in a finite subspace containing the range. Its restriction
to that subspace determines the trace, even on the infinite operator Hilbert space. -/
def supportedTrace (S : Submodule ℂ H) [FiniteDimensional ℂ S] (A : H →L[ℂ] H)
    (inRange : ∀ x, A x ∈ S) : ℂ :=
  LinearMap.trace ℂ S ((A.toLinearMap.codRestrict S inRange).comp S.subtype)

theorem finite_support_cross_trace (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (U : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] H) :
    let P := S.starProjection
    let X := P * U * P
    let move := V.toContinuousLinearEquiv.toContinuousLinearMap
    let undo := V.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ inRange, supportedTrace S (X.adjoint * (undo * move) * (U-X)) inRange = 0 := by
  intro P X move undo
  have unit : undo * move = 1 := by ext x; exact V.symm_apply_apply x
  rw [unit,mul_one]
  have hstar : X.adjoint = P * U.adjoint * P := by
    change ((P.comp U).comp P).adjoint = P * U.adjoint * P
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp]
    have hp : P.adjoint = P := isSelfAdjoint_starProjection S
    rw [hp]; rfl
  rw [hstar]
  refine ⟨fun x => S.starProjection_apply_mem _, ?_⟩
  unfold supportedTrace
  rw [← map_zero (LinearMap.trace ℂ S)]
  congr 1
  ext x
  change P (U.adjoint (P ((U ((x : S) : H)) - P (U (P (x : H)))))) = 0
  have idem (z : H) : S.starProjection (S.starProjection z) = S.starProjection z :=
    S.starProjection_mem_subspace_eq_self ⟨_,S.starProjection_apply_mem z⟩
  simp [P,map_sub,S.starProjection_mem_subspace_eq_self,idem]

/-- Supported coordinates on an infinite discrete operator Hilbert space are
exactly the old row/column pairs, with d² independent entries. -/
def hsBasis (ι : Type*) : HilbertBasis (ι × ι) ℂ (operatorHilbert ι) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

def hsSupport {ι d : Type*} (rows : d ↪ ι) : Submodule ℂ (operatorHilbert ι) :=
  Submodule.span ℂ (Set.range (fun p : d × d => hsBasis ι (rows p.1,rows p.2)))

theorem hs_support_dimension {ι d : Type*} [Fintype d] (rows : d ↪ ι) :
    Module.finrank ℂ (hsSupport rows) = Fintype.card d ^ 2 := by
  have inj : Function.Injective (fun p : d × d => (rows p.1,rows p.2)) := fun _ _ h =>
    Prod.ext (rows.injective (congrArg Prod.fst h)) (rows.injective (congrArg Prod.snd h))
  let entries : d × d → operatorHilbert ι := fun p => hsBasis ι (rows p.1,rows p.2)
  have orth : Orthonormal ℂ entries := (hsBasis ι).orthonormal.comp _ inj
  change Module.finrank ℂ (Submodule.span ℂ (Set.range entries)) = _
  rw [finrank_span_eq_card orth.linearIndependent,Fintype.card_prod,pow_two]

/-- The Hilbert direct sum of disjoint copies. With a common V on each column
this is left multiplication of a Hilbert–Schmidt operator by V. -/
def columnAction {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ι → H ≃ₗᵢ[ℂ] H) :
    lp (fun _ : ι => H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => H) 2 := by
  let onColumns (W : ι → H ≃ₗᵢ[ℂ] H) (X : lp (fun _ : ι => H) 2) :
      lp (fun _ : ι => H) 2 :=
    ⟨fun j => W j (X j), by
      apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
      simpa only [LinearIsometryEquiv.norm_map] using
        (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp X)⟩
  exact {
    toFun := onColumns V
    invFun := onColumns (fun j => (V j).symm)
    left_inv := fun X => by apply Subtype.ext; funext j; exact (V j).symm_apply_apply _
    right_inv := fun X => by apply Subtype.ext; funext j; exact (V j).apply_symm_apply _
    map_add' := fun X Y => by apply Subtype.ext; funext j; exact map_add (V j) _ _
    map_smul' := fun a X => by apply Subtype.ext; funext j; exact map_smul (V j) _ _
    norm_map' := fun X => by
      change ‖onColumns V X‖ = ‖X‖
      rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) X]
      change (∑' j, ‖V j (X j)‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
      simp only [LinearIsometryEquiv.norm_map]
  }

theorem columnAction_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ι → H ≃ₗᵢ[ℂ] H) (X : lp (fun _ : ι => H) 2) (j : ι) :
    columnAction V X j = V j (X j) := rfl

omit [CompleteSpace H] in
/-- Orthogonal projection onto the generated support as an actual sum of projections. -/
theorem forward_projection (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) :
    (forwardSupport S V).starProjection =
      S.starProjection + (innovationMap S V).range.starProjection := by
  let R := (innovationMap S V).range
  have hRS : R ≤ Sᗮ := innovation_orthogonal S V
  have hSR : S ≤ Rᗮ := Submodule.isOrtho_iff_le.mp (Submodule.isOrtho_iff_le.mpr hRS).symm
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [forwardSupport_eq_sup_innovation]
    exact add_mem (Submodule.mem_sup_left (S.starProjection_apply_mem x))
      (Submodule.mem_sup_right (R.starProjection_apply_mem x))
  · rw [forwardSupport_eq_sup_innovation,← Submodule.inf_orthogonal]
    change x - (S.starProjection x + R.starProjection x) ∈ Sᗮ ⊓ Rᗮ
    constructor
    · rw [← sub_sub]
      exact sub_mem (S.sub_starProjection_mem_orthogonal x) (hRS (R.starProjection_apply_mem x))
    · rw [add_comm,← sub_sub]
      exact sub_mem (R.sub_starProjection_mem_orthogonal x) (hSR (S.starProjection_apply_mem x))

/-- The positive operator DD† has precisely the new orthogonal range as its support. -/
theorem innovation_image_support (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) :
    rightSupport ((continuousInnovation S V).comp (continuousInnovation S V).adjoint) =
      (innovationMap S V).range := by
  let D := continuousInnovation S V
  change (D.comp D.adjoint).kerᗮ = D.range
  rw [D.ker_self_comp_adjoint, ← D.orthogonal_range, Submodule.orthogonal_orthogonal]

theorem output_gram_as_support_increment (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) (c : ℂ)
    (h : (continuousInnovation S V).adjoint.comp (continuousInnovation S V) =
        c • ContinuousLinearMap.id ℂ S) :
    (continuousInnovation S V).comp (continuousInnovation S V).adjoint =
      c • ((forwardSupport S V).starProjection - S.starProjection) := by
  rw [image_projection_of_scalar_gram S _ c h,forward_projection,add_sub_cancel_left]
  rfl

/-- Composing the generated-support rule with the realization hypothesis gives
rank 2^k along any sequence of nonzero, intertwining steps from a unit corner. -/
theorem rank_along_refinements (S : ℕ → Submodule ℂ H) [∀ k, FiniteDimensional ℂ (S k)]
    (V : ℕ → H ≃ₗᵢ[ℂ] H) (base : Module.finrank ℂ (S 0) = 1)
    (next : ∀ k, S (k+1) = forwardSupport (S k) (V k))
    (grows : ∀ k, continuousInnovation (S k) (V k) ≠ 0)
    (inherit : ∀ k, (S k →L[ℂ] S k) → (H →L[ℂ] H))
    (starLaw : ∀ k A, inherit k A.adjoint = (inherit k A).adjoint)
    (intertwines : ∀ k A, (continuousInnovation (S k) (V k)).comp A =
      (inherit k A).comp (continuousInnovation (S k) (V k))) (k : ℕ) :
    Module.finrank ℂ (S k) = 2^k := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    let D := continuousInnovation (S k) (V k)
    have : Nontrivial (S k) := Module.nontrivial_of_finrank_pos (by rw [ih]; positivity)
    obtain ⟨x,hx⟩ := exists_norm_ne_zero (S k)
    let e : S k := ((‖x‖ : ℂ)⁻¹) • x
    have hxe : ‖(x : H)‖ ≠ 0 := hx
    have he : ‖e‖ = 1 := by simp [e,norm_smul,hxe]
    have h := uniform_gram_from_inherited_action (S k) D e he (inherit k) (starLaw k) (intertwines k)
    have nonzero : ((‖D e‖^2 : ℝ) : ℂ) ≠ 0 := by
      intro hz
      apply grows k
      apply ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp
      change D.adjoint.comp D = 0
      rw [h,hz]
      ext x
      simp
    rw [next,uniform_growing_doubles (S k) (V k) _ nonzero h,ih,pow_succ,Nat.mul_comm]

end UniformSupport
theorem dyadic_ranks (r : ℕ → ℕ) (base : r 0 = 1)
    (step : ∀ k, r (k + 1) = 2 * r k) (k : ℕ) : r k = 2 ^ k := by
  induction k with
  | zero => simpa using base
  | succ k ih => rw [step, ih, pow_succ, Nat.mul_comm]

theorem operator_dimension (k : ℕ) :
    Module.finrank ℂ (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) = 4 ^ k := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin]
  rw [← mul_pow]
  norm_num [Module.finrank_self]


end
end BoundaryV2
