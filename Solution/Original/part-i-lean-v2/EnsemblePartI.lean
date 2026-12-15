module
public import PartIIV2
public import BoundaryV2.WholeFrame
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.LpEquiv
@[expose] public section
/-!
# Part I · The compatible ensemble and the measured Pauli refinement

The first section uses every completion in the v2 ensemble and arbitrary directions
on the discrete infinite Hilbert space. The second computes what the orthogonal
Kraus rule in the boundary draft supplies. The last works in the two-copy frame
and computes the gauge quotient from the nonzero components of the measurement.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators InnerProductSpace Kronecker

section Ensemble

/-- Hilbert–Schmidt operators represented by square-summable columns. -/
abbrev HSColumns (ι : Type*) := lp (fun _ : ι => positionHilbert ι) 2

/-- The operator xy† in column coordinates. -/
def outerColumns {ι : Type*} (x y : positionHilbert ι) : HSColumns ι :=
  ⟨fun j => star (y j) • x, by
    apply ((lp.memℓp y).norm.const_mul ‖x‖).mono
    intro j
    simp [norm_smul, mul_comm]⟩

/-- The closed operator subspace supported on S on both sides. Its orthogonal
projection is the two-sided compression. -/
def supportedColumns {ι : Type*} (S : Submodule ℂ (positionHilbert ι)) :
    Submodule ℂ (HSColumns ι) :=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure

instance {ι : Type*} (S : Submodule ℂ (positionHilbert ι)) :
    CompleteSpace (supportedColumns S) :=
  Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe

theorem supportedColumns_mono {ι : Type*} {S T : Submodule ℂ (positionHilbert ι)}
    (h : S ≤ T) : supportedColumns S ≤ supportedColumns T := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro X ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,h hx,y,h hy,rfl⟩

/-- Index the actual compatible completions by the common operator compression. -/
abbrev CompatibleCompletion {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) :=
  {U' : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι //
    compatible (supportedColumns S).starProjection U.toContinuousLinearEquiv.toContinuousLinearMap
      U'.toContinuousLinearEquiv.toContinuousLinearMap}

def selfCompletion {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) : CompatibleCompletion S U :=
  ⟨U, (compatible_iff ..).2 rfl⟩

/-- In frame coordinates j is any unused column. Every physical unitary V is
encoded in a different compatible superunitary. The unused column of U†U'
recovers V, while the compression on S is the same for every completion. -/
theorem directions_in_completion_fiber {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    (j : ι) (unused : ∀ y ∈ S, y j = 0) (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) :
    ∃ completions : (positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) ↪ CompatibleCompletion S U,
      ∀ V X, (U.symm ((completions V).val X)) j = V (X j) := by
  classical
  let hidden (V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) :=
    columnAction (Function.update (fun _ : ι => LinearIsometryEquiv.refl ℂ (positionHilbert ι)) j V)
  have fixes (V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) :
      supportedColumns S ≤ ((hidden V).toContinuousLinearEquiv.toContinuousLinearMap - 1).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
    apply Submodule.span_le.mpr
    rintro X ⟨x,_,y,hy,rfl⟩
    change hidden V (outerColumns x y) - outerColumns x y = 0
    apply sub_eq_zero.mpr
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · subst i
      simp [hidden,columnAction_apply,outerColumns,unused y hy]
    · simp [hidden,columnAction_apply,h]
  let encode (V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) : CompatibleCompletion S U :=
    ⟨(hidden V).trans U, by
      apply (compatible_iff ..).2
      apply ContinuousLinearMap.ext
      intro X
      let P := (supportedColumns S).starProjection
      have h := fixes V ((supportedColumns S).starProjection_apply_mem X)
      change hidden V (P X) - P X = 0 at h
      change P (U (hidden V (P X))) = P (U (P X))
      rw [sub_eq_zero.mp h]⟩
  have readColumn (V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) (X : HSColumns ι) :
      (U.symm ((encode V).val X)) j = V (X j) := by
    change (U.symm (U (hidden V X))) j = V (X j)
    rw [U.symm_apply_apply]
    simp [hidden,columnAction_apply]
  refine ⟨⟨encode,?_⟩,readColumn⟩
  intro V W eq
  apply LinearIsometryEquiv.ext
  intro x
  let X : HSColumns ι := lp.single 2 j x
  have h := (readColumn V X).symm.trans ((congrArg
    (fun s : CompatibleCompletion S U => (U.symm (s.val X)) j) eq).trans (readColumn W X))
  simpa [X] using h

/-- Every completion contributes exactly its v2 pair, and the pair recovers
the entire completion by addition. -/
theorem ensemble_as_range {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) :
    let P := (supportedColumns S).starProjection
    completionEnsemble P U.toContinuousLinearEquiv.toContinuousLinearMap =
      Set.range (fun s : CompatibleCompletion S U =>
        let U' := s.val.toContinuousLinearEquiv.toContinuousLinearMap
        (P * U' * P, U' - P * U' * P)) := by
  dsimp only
  ext xy
  constructor
  · rintro ⟨U',hc,hxy⟩
    exact ⟨⟨U',hc⟩,hxy.symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s.val,s.property,rfl⟩

/-- One copy-dependent physical unitary acts by left multiplication on every
operator column in that copy. All compatible copies advance simultaneously. -/
def ensembleAction {ι s : Type*} (V : s → positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) :=
  columnAction (fun copy => columnAction (fun _ : ι => V copy))

theorem ensemble_forward_step {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι)
    (V : CompatibleCompletion S U → positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) :
    (∀ X, (ensembleAction V).symm (ensembleAction V X) = X) ∧
    (∀ X s j, ((ensembleAction V X) s) j = V s ((X s) j)) ∧
    ∀ s : CompatibleCompletion S U,
      let U' := s.val.toContinuousLinearEquiv.toContinuousLinearMap
      let P := (supportedColumns S).starProjection
      let P' := (supportedColumns (forwardSupport S (V s))).starProjection
      P * U' * P = P * U.toContinuousLinearEquiv.toContinuousLinearMap * P ∧
      P' * U' * P' = P * U' * P + P' * (U' - P * U' * P) * P' ∧
      P' * U' * P' + (U' - P' * U' * P') = U' := by
  refine ⟨(ensembleAction V).symm_apply_apply, fun _ _ _ => rfl, ?_⟩
  intro s
  have h := supportedColumns_mono (show S ≤ forwardSupport S (V s) from le_sup_left)
  refine ⟨(compatible_iff ..).1 s.property, record_transfer _ _ _ ?_ ?_, by abel⟩
  · apply ContinuousLinearMap.ext
    intro X
    exact Submodule.starProjection_eq_self_iff.mpr
      (h ((supportedColumns S).starProjection_apply_mem X))
  · exact Submodule.starProjection_comp_starProjection_of_le h

/-- Control for unrestricted unitary insertion alone: a chosen completion
can give ranks 1, 2, 3 while every other copy takes its prescribed direction. -/
theorem partial_innovation_in_closed_ensemble :
    ∃ (S : Submodule ℂ (positionHilbert ℕ)) (V₀ : positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
      Module.finrank ℂ S = 1 ∧ Module.finrank ℂ (forwardSupport S V₀) = 2 ∧
      ∀ (U : HSColumns ℕ ≃ₗᵢ[ℂ] HSColumns ℕ)
        (others : CompatibleCompletion (forwardSupport S V₀) U →
          positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
        ∃ V : CompatibleCompletion (forwardSupport S V₀) U →
            positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ,
          (∀ s, s ≠ selfCompletion (forwardSupport S V₀) U → V s = others s) ∧
          (∀ X, (ensembleAction V).symm (ensembleAction V X) = X) ∧
          Module.finrank ℂ (forwardSupport (forwardSupport S V₀)
            (V (selfCompletion (forwardSupport S V₀) U))) = 3 := by
  classical
  obtain ⟨S,V₀,V₁,h₀,h₁,h₂⟩ := Checks.partial_innovation_on_infinite_frame
  refine ⟨S,V₀,h₀,h₁,?_⟩
  intro U others
  let s := selfCompletion (forwardSupport S V₀) U
  let V := Function.update others s V₁
  exact ⟨V,fun t ht => Function.update_of_ne ht ..,
    (ensemble_forward_step _ U V).1,by
      change Module.finrank ℂ (forwardSupport _ (Function.update others s V₁ s)) = 3
      rw [Function.update_self]
      exact h₂⟩

end Ensemble

section PhysicalDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Test uniform innovation from the visible part of the actual direction,
on every vector of the old physical support in the infinite Hilbert space. -/
theorem uniform_iff_visible_compression (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) (lambda : ℝ) :
    let D := continuousInnovation S V
    D.adjoint.comp D = (lambda : ℂ) • ContinuousLinearMap.id ℂ S ↔
      ∀ x : S, ‖S.starProjection (V (x : H))‖^2 = (1-lambda) * ‖x‖^2 := by
  intro D
  have balance (x : S) : ‖x‖^2 = ‖S.starProjection (V (x : H))‖^2 + ‖D x‖^2 := by
    have e := Submodule.norm_sq_eq_add_norm_sq_starProjection (V (x : H)) S
    rw [V.norm_map,S.starProjection_orthogonal_val] at e
    exact e
  have left (x : S) : ⟪(D.adjoint.comp D) x,x⟫_ℂ = ((‖D x‖^2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply,D.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have right (x : S) : ⟪((lambda : ℂ) • ContinuousLinearMap.id ℂ S) x,x⟫_ℂ =
      ((lambda * ‖x‖^2 : ℝ) : ℂ) := by
    change ⟪(lambda : ℂ) • x,x⟫_ℂ = _
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp
  constructor
  · intro eq x
    have h := (left x).symm.trans ((congrArg (fun A : S →L[ℂ] S => ⟪A x,x⟫_ℂ) eq).trans (right x))
    have hx : ‖D x‖^2 = lambda * ‖x‖^2 := Complex.ofReal_injective h
    linarith [balance x]
  · intro visible
    have h := (ext_inner_map (D.adjoint.comp D).toLinearMap
      ((lambda : ℂ) • ContinuousLinearMap.id ℂ S).toLinearMap).mp (fun x => by
        change ⟪(D.adjoint.comp D) x,x⟫_ℂ = ⟪((lambda : ℂ) • ContinuousLinearMap.id ℂ S) x,x⟫_ℂ
        rw [left,right]
        exact congrArg Complex.ofReal (by linarith [balance x,visible x]))
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x

/-- Explicit realization of the inherited operator on the old copy and on
the innovation copy. The scale is forced by the physical compressed norm. -/
theorem inherited_action_of_visible_compression (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (V : H ≃ₗᵢ[ℂ] H) (lambda : ℝ) (hne : lambda ≠ 0)
    (visible : ∀ x : S, ‖S.starProjection (V (x : H))‖^2 = (1-lambda) * ‖x‖^2)
    (A : S →L[ℂ] S) :
    let D := continuousInnovation S V
    let inherited := S.subtypeL.comp (A.comp S.orthogonalProjectionOnto) +
      (lambda : ℂ)⁻¹ • D.comp (A.comp D.adjoint)
    (∀ x : S, inherited (x : H) = (A x : H)) ∧ D.comp A = inherited.comp D := by
  intro D inherited
  have gram := (uniform_iff_visible_compression S V lambda).2 visible
  have hr : D.range ≤ Sᗮ := innovation_orthogonal S V
  have hr' : S ≤ D.rangeᗮ := Submodule.isOrtho_iff_le.mp (Submodule.isOrtho_iff_le.mpr hr).symm
  constructor
  · intro x
    have hx := hr' x.property
    rw [D.orthogonal_range] at hx
    have hz : D.adjoint (x : H) = 0 := hx
    simp [inherited,hz]
  · apply ContinuousLinearMap.ext
    intro x
    have hz : S.orthogonalProjectionOnto (D x) = 0 :=
      S.orthogonalProjectionOnto_eq_zero_iff.mpr (hr ⟨x,rfl⟩)
    have hx := congrArg (fun M : S →L[ℂ] S => M x) gram
    change D.adjoint (D x) = (lambda : ℂ) • x at hx
    have hn : (lambda : ℂ) ≠ 0 := by exact_mod_cast hne
    change D (A x) = (A (S.orthogonalProjectionOnto (D x)) : H) +
      (lambda : ℂ)⁻¹ • D (A (D.adjoint (D x)))
    rw [hz,map_zero,Submodule.coe_zero,zero_add,hx,map_smul,map_smul,smul_smul,
      inv_mul_cancel₀ hn,one_smul]

end PhysicalDirection

section Kraus

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A direct test on the compression PVP of the actual physical direction. -/
theorem scalar_innovation_iff_compression (P V : Operator n)
    (hs : Pᴴ = P) (hp : P * P = P) (hv : Vᴴ * V = 1) (c : ℂ) :
    ((1-P)*V*P)ᴴ * ((1-P)*V*P) = c • P ↔
      (P*V*P)ᴴ * (P*V*P) = (1-c) • P := by
  rw [displacement_gram P V hs hp hv,sub_smul,one_smul]
  constructor
  · intro h
    rw [← h]
    abel
  · intro h
    rw [h]
    abel

/-- Definition of the refinement in the boundary draft, with π acting on the
old operator history. The inherited action on the four images is computed
by the given Kraus sum. The old operator A is supported on the right by π. -/
theorem kraus_inherited_action (π A : Operator n) (K : Fin 4 → Matrix m n ℂ)
    (gram : ∀ μ ν, (K μ)ᴴ * K ν = if μ = ν then π else 0)
    (hA : A * π = A) (ν : Fin 4) :
    (∑ μ, K μ * A * (K μ)ᴴ) * K ν = K ν * A := by
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_assoc,gram]
  rw [Finset.sum_eq_single ν]
  · simp [hA]
  · intro μ _ h
    simp [h]
  · simp

/-- A coherent combination of the boundary Kraus branches inherits the same
action, for arbitrary coefficients. -/
theorem kraus_superposition_intertwines (π A : Operator n) (K : Fin 4 → Matrix m n ℂ)
    (gram : ∀ μ ν, (K μ)ᴴ * K ν = if μ = ν then π else 0)
    (hA : A * π = A) (c : Fin 4 → ℂ) :
    (∑ μ, K μ * A * (K μ)ᴴ) * (∑ ν, c ν • K ν) = (∑ ν, c ν • K ν) * A := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro ν _
  rw [Matrix.mul_smul,Matrix.smul_mul,kraus_inherited_action π A K gram hA]

omit [Fintype n] [DecidableEq n] in
/-- The Gram operator of the coherent Kraus sum follows from the branch
orthogonality, including the scalar fixed by the coefficients. -/
theorem kraus_superposition_gram (π : Operator n) (K : Fin 4 → Matrix m n ℂ)
    (gram : ∀ μ ν, (K μ)ᴴ * K ν = if μ = ν then π else 0) (c : Fin 4 → ℂ) :
    (∑ μ, c μ • K μ)ᴴ * (∑ ν, c ν • K ν) = (∑ μ, star (c μ) * c μ) • π := by
  rw [Matrix.conjTranspose_sum,Matrix.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.conjTranspose_smul,Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,gram,smul_smul]
  rw [Finset.sum_eq_single μ]
  · simp [mul_comm]
  · intro ν _ h
    simp [Ne.symm h]
  · simp
omit [DecidableEq n] in
/-- Compression to one Kraus range extracts its coherent component on the
parent history, including the coefficient supplied by the direction. -/
theorem kraus_selected_on_history (π A : Operator n) (K : Fin 4 → Matrix m n ℂ)
    (gram : ∀ μ ν, (K μ)ᴴ * K ν = if μ = ν then π else 0)
    (supported : π * A = A) (c : Fin 4 → ℂ) (ν : Fin 4) :
    (K ν * (K ν)ᴴ) * ((∑ μ, c μ • K μ) * A) = c ν • (K ν * A) := by
  have extract : (K ν)ᴴ * (∑ μ, c μ • K μ) = c ν • π := by
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul,gram]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ h
      simp [Ne.symm h]
    · simp
  calc
    _ = K ν * (((K ν)ᴴ * (∑ μ, c μ • K μ)) * A) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [extract,Matrix.smul_mul,supported,Matrix.mul_smul]
omit [DecidableEq n] in
/-- The unweighted map in the draft carries the trace of all four copies of
the parent input. No normalization of the involution is used. -/
theorem kraus_copied_trace (π X : Operator n) (K : Fin 4 → Matrix m n ℂ)
    (gram : ∀ μ ν, (K μ)ᴴ * K ν = if μ = ν then π else 0) (supported : X * π = X) :
    Matrix.trace (∑ μ, K μ * X * (K μ)ᴴ) =
      Matrix.trace (X ⊗ₖ (1 : Operator (Fin 4))) := by
  have each (μ : Fin 4) : Matrix.trace (K μ * X * (K μ)ᴴ) = Matrix.trace X := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm (K μ) (X * (K μ)ᴴ),Matrix.mul_assoc,
      gram,ite_eq_left rfl,supported]
  rw [Matrix.trace_sum,Matrix.trace_kronecker]
  simp [each,mul_comm]

end Kraus

section Measurement

/-- A closed unitary dilation on the new operator factor and a four-position
measurement register. Its (μ,ν) block is the sector μ−ν modulo four. -/
def measurementDilation : Matrix (Fin 4) (Fin 4) (Superoperator (Fin 2)) :=
  Matrix.of fun μ ν => pauliLine (μ-ν)

@[simp] theorem measurementDilation_at_zero (μ : Fin 4) :
    measurementDilation μ 0 = pauliLine μ := by simp [measurementDilation]

theorem measurementDilation_unitary :
    measurementDilationᴴ * measurementDilation = 1 ∧
    measurementDilation * measurementDilationᴴ = 1 := by
  constructor
  · ext i j : 1
    change (∑ l : Fin 4, (pauliLine (l-i))ᴴ * pauliLine (l-j)) = _
    simp only [pauliLine_selfadjoint,pauliLine_product,sub_right_inj]
    by_cases h : i = j
    · subst j
      simpa using ((Equiv.subRight i).sum_comp pauliLine).trans pauliLine_sum
    · simp [h]
  · ext i j : 1
    change (∑ l : Fin 4, pauliLine (i-l) * (pauliLine (j-l))ᴴ) = _
    simp only [pauliLine_selfadjoint,pauliLine_product,sub_left_inj]
    by_cases h : i = j
    · subst j
      simpa using ((Equiv.subLeft i).sum_comp pauliLine).trans pauliLine_sum
    · simp [h]

/-- With a blank register, conjugation gives every block. Its diagonal blocks
are the observed outcomes; the closed dilation also retains the cross terms. -/
theorem measurementDilation_block (X : Superoperator (Fin 2)) (μ ν : Fin 4) :
    (measurementDilation * Matrix.single (0 : Fin 4) (0 : Fin 4) X * measurementDilationᴴ :
      Matrix (Fin 4) (Fin 4) (Superoperator (Fin 2))) μ ν =
      pauliLine μ * X * pauliLine ν := by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same,measurementDilation_at_zero]
    change _ * (measurementDilation ν 0)ᴴ = _
    rw [measurementDilation_at_zero,pauliLine_selfadjoint]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,zero_mul]
  · simp

/-- For the local corner, the diagonal block is precisely the outer product
of its observed component. The off-diagonal formula uses both components. -/
theorem measurementDilation_corner (W : Operator (Fin 2)) (μ ν : Fin 4) :
    (measurementDilation * Matrix.single (0 : Fin 4) (0 : Fin 4) (rawOuter W W) *
      measurementDilationᴴ : Matrix (Fin 4) (Fin 4) (Superoperator (Fin 2))) μ ν =
      rawOuter (act (pauliLine μ) W) (act (pauliLine ν) W) := by
  rw [measurementDilation_block]
  simpa only [pauliLine_selfadjoint] using relative_outer (pauliLine μ) (pauliLine ν) W W

/-- The sum of traces over the local outcomes equals the incoming trace. -/
theorem local_measurement_trace (X : Superoperator (Fin 2)) :
    ∑ μ, Matrix.trace (pauliLine μ * X * pauliLine μ) = Matrix.trace X := by
  calc
    _ = ∑ μ, Matrix.trace (X * pauliLine μ) := by
      apply Finset.sum_congr rfl
      intro μ _
      calc
        _ = Matrix.trace ((X * pauliLine μ) * pauliLine μ) := by
          rw [Matrix.mul_assoc,Matrix.trace_mul_comm (pauliLine μ) (X * pauliLine μ)]
        _ = _ := by rw [Matrix.mul_assoc,pauliLine_product,ite_eq_left rfl]
    _ = _ := by rw [← Matrix.trace_sum,← Matrix.mul_sum,pauliLine_sum,mul_one]

private theorem pauli_ne_zero (μ : Fin 4) : pauli μ ≠ 0 := by
  intro h
  simpa [h] using pauli_square μ

theorem pauli_outcome_nonzero_iff (W : Operator (Fin 2)) (μ : Fin 4) :
    act (pauliLine μ) W ≠ 0 ↔ Matrix.trace ((pauli μ)ᴴ * W) ≠ 0 := by
  rw [pauli_measurement]
  simp [smul_eq_zero,pauli_ne_zero]

/-- An outcome records an arbitrary unitary on the new copy coordinate and
the actual nonzero operator component seen by the local measurement. There
is no Pauli label in the data of the outcome. -/
structure MeasuredOutcome where
  direction : Operator (Fin 2)
  unitary : directionᴴ * direction = 1 ∧ direction * directionᴴ = 1
  component : Operator (Fin 2)
  nonzero : component ≠ 0
  measured : ∃ μ : Fin 4, act (measurementDilation μ 0) direction = component

theorem component_has_unique_sector (o : MeasuredOutcome) :
    ∃! μ : Fin 4, act (pauliLine μ) o.direction = o.component := by
  obtain ⟨μ,hμ⟩ : ∃ μ, act (pauliLine μ) o.direction = o.component := by simpa using o.measured
  refine ⟨μ,hμ,?_⟩
  intro ν hν
  by_contra diff
  have hc := (pauli_outcome_nonzero_iff o.direction μ).mp (hμ.symm ▸ o.nonzero)
  have e := congrArg (fun X : Operator (Fin 2) => Matrix.trace ((pauli μ)ᴴ * X))
    (hμ.trans hν.symm)
  simp only [pauli_measurement,Matrix.mul_smul,Matrix.trace_smul,pauli_trace_inner,
    ite_eq_right (Ne.symm diff),smul_eq_mul,mul_zero] at e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)) e

def MeasuredOutcome.sector (o : MeasuredOutcome) : Fin 4 :=
  Classical.choose (component_has_unique_sector o)

theorem MeasuredOutcome.sector_spec (o : MeasuredOutcome) :
    act (pauliLine o.sector) o.direction = o.component :=
  (Classical.choose_spec (component_has_unique_sector o)).1

theorem MeasuredOutcome.component_eq (o : MeasuredOutcome) :
    ∃ c : ℂ, c ≠ 0 ∧ o.component = c • pauli o.sector := by
  let c := (2:ℂ)⁻¹ * Matrix.trace ((pauli o.sector)ᴴ * o.direction)
  have h : o.component = c • pauli o.sector := by
    rw [← o.sector_spec, pauli_measurement]
  refine ⟨c,?_,h⟩
  intro hz
  exact o.nonzero (by rw [h,hz,zero_smul])

/-- Every nonzero component of an arbitrary unitary direction is an actual
resolved outcome of the same closed dilation. -/
def measuredOutcomeOfComponent (W : Operator (Fin 2))
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (μ : Fin 4)
    (hμ : act (pauliLine μ) W ≠ 0) : MeasuredOutcome where
  direction := W
  unitary := hW
  component := act (pauliLine μ) W
  nonzero := hμ
  measured := ⟨μ, by simp⟩

theorem measuredOutcomeOfComponent_sector (W : Operator (Fin 2))
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (μ : Fin 4)
    (hμ : act (pauliLine μ) W ≠ 0) :
    (measuredOutcomeOfComponent W hW μ hμ).sector = μ := by
  apply ((Classical.choose_spec
    (component_has_unique_sector (measuredOutcomeOfComponent W hW μ hμ))).2 μ ?_).symm
  rfl

/-- No unitary copy direction lies outside the Pauli measurement.  Each of
its nonzero resolved components has exactly the sector selected by its Pauli
line; zero components simply do not produce elementary outcomes. -/
theorem arbitrary_unitary_direction_resolves_in_pauli_lines
    (W : Operator (Fin 2)) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    ∀ μ : Fin 4, act (pauliLine μ) W ≠ 0 →
      ∃ o : MeasuredOutcome,
        o.direction = W ∧
        o.component = act (pauliLine μ) W ∧
        o.sector = μ := by
  intro μ hμ
  exact ⟨measuredOutcomeOfComponent W hW μ hμ, rfl, rfl,
    measuredOutcomeOfComponent_sector W hW μ hμ⟩

/-- Every compatible unitary on a generated two-copy support is first forced
to be `I ⊗ W` by the inherited-algebra commutant.  Its complete collection of
nonzero local effects is then classified by the same four Pauli lines. -/
theorem compatible_two_copy_unitary_pauli_classification
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (base : ι) (M : Operator (ι × Fin 2))
    (hcommutes : ∀ A : Operator ι,
      M * (A ⊗ₖ (1 : Operator (Fin 2))) = (A ⊗ₖ 1) * M)
    (hunitary : Mᴴ * M = 1 ∧ M * Mᴴ = 1) :
    ∃ W : Operator (Fin 2),
      (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      M = (1 : Operator ι) ⊗ₖ W ∧
      ∀ μ : Fin 4, act (pauliLine μ) W ≠ 0 →
        ∃ o : MeasuredOutcome,
          o.direction = W ∧
          o.component = act (pauliLine μ) W ∧
          o.sector = μ := by
  obtain ⟨W,hW,hM⟩ :=
    (two_copy_unitary_commutant base M).mp ⟨hcommutes,hunitary⟩
  exact ⟨W,hW,hM,arbitrary_unitary_direction_resolves_in_pauli_lines W hW⟩

/-- Each sector is realized by an actual unitary direction. -/
theorem measured_sector_surjective : Function.Surjective MeasuredOutcome.sector := by
  intro μ
  have h : act (pauliLine μ) (pauli μ) = pauli μ := by
    rw [pauli_measurement, pauli_trace_inner, ite_eq_left rfl]
    norm_num
  let o : MeasuredOutcome := ⟨pauli μ, by rw [pauli_selfadjoint,pauli_square]; exact ⟨rfl,rfl⟩,
    pauli μ, pauli_ne_zero μ, μ, by simpa using h⟩
  exact ⟨o, ((Classical.choose_spec (component_has_unique_sector o)).2 μ h).symm⟩

/-- The phase gate has exactly two possible outcomes in this measurement. -/
theorem phase_gate_measurements (μ : Fin 4) :
    act (pauliLine μ) Checks.phaseGate ≠ 0 ↔ μ = 0 ∨ μ = 3 := by
  rw [pauli_outcome_nonzero_iff]
  fin_cases μ <;>
    norm_num [pauli,Checks.phaseGate,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.ext_iff]

/-- Successive actual outcomes, including their original direction and amplitude. -/
def MeasuredPath : ℕ → Type
  | 0 => Unit
  | k+1 => MeasuredPath k × MeasuredOutcome

def measuredWord : (k : ℕ) → MeasuredPath k → Word k
  | 0, _ => ()
  | k+1, (p,o) => (measuredWord k p,o.sector)

theorem measuredWord_surjective (k : ℕ) : Function.Surjective (measuredWord k) := by
  induction k with
  | zero => intro w; exact ⟨(),Subsingleton.elim (α := Unit) _ w⟩
  | succ k ih =>
    rintro ⟨w,μ⟩
    obtain ⟨p,hp⟩ := ih w
    obtain ⟨o,ho⟩ := measured_sector_surjective μ
    exact ⟨(p,o),Prod.ext hp ho⟩

/-- Keep the actual unscaled matrices produced by the measurement. -/
def measuredOperator : (k : ℕ) → MeasuredPath k → Operator (FrameIndex k)
  | 0, _ => 1
  | k+1, (p,o) => measuredOperator k p ⊗ₖ o.component

theorem measuredOperator_eq (k : ℕ) (p : MeasuredPath k) :
    ∃ c : ℂ, c ≠ 0 ∧ measuredOperator k p = c • Q k (measuredWord k p) := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,(one_smul ℂ (1 : Operator Unit)).symm⟩
  | succ k ih =>
    obtain ⟨p,o⟩ := p
    obtain ⟨a,ha,hp⟩ := ih p
    obtain ⟨b,hb,ho⟩ := o.component_eq
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    change measuredOperator k p ⊗ₖ o.component = (a * b) • (Q k (measuredWord k p) ⊗ₖ pauli o.sector)
    rw [hp,ho,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]

theorem measured_line_eq (k : ℕ) (p : MeasuredPath k) :
    ℂ ∙ measuredOperator k p = ℂ ∙ Q k (measuredWord k p) := by
  obtain ⟨c,hc,e⟩ := measuredOperator_eq k p
  rw [e,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

/-- Apply the v2 zero extension to each actual prefix. -/
def measuredHistory : (k : ℕ) → MeasuredPath k → Submodule ℂ (Operator (FrameIndex k))
  | 0, p => ℂ ∙ measuredOperator 0 p
  | k+1, (p,o) => (measuredHistory k p).map (zeroExtend (FrameIndex k)) ⊔
      (ℂ ∙ measuredOperator (k+1) (p,o))

theorem measuredHistory_eq (k : ℕ) (p : MeasuredPath k) :
    measuredHistory k p = prefixHistory k (measuredWord k p) := by
  induction k with
  | zero => exact measured_line_eq 0 p
  | succ k ih =>
    obtain ⟨p,o⟩ := p
    change (measuredHistory k p).map _ ⊔ _ = (prefixHistory k (measuredWord k p)).map _ ⊔ _
    rw [ih p,measured_line_eq (k+1) (p,o)]
    rfl

/-- Express an operator subspace as its orthogonal projector in the ordered frame. -/
def frameProjection (k : ℕ) (T : Submodule ℂ (Operator (FrameIndex k))) :=
  (T.map (liouvilleCoordinates (FrameIndex k)).toLinearMap).starProjection

private theorem frameProjection_injective (k : ℕ) : Function.Injective (frameProjection k) := by
  intro S T h
  have he := congrArg (fun A : EuclideanSpace ℂ (FrameIndex k × FrameIndex k) →L[ℂ]
      EuclideanSpace ℂ (FrameIndex k × FrameIndex k) => A.toLinearMap.range) h
  simp only [frameProjection,Submodule.range_starProjection] at he
  exact Submodule.map_injective_of_injective (liouvilleCoordinates (FrameIndex k)).injective he

/-- The endpoint and prefix history, both as projectors in the parent's
matched coordinates. Equality of this pair is the gauge relation in v2. -/
def measuredRecord (k : ℕ) (p : MeasuredPath k) :=
  (frameProjection k (ℂ ∙ measuredOperator k p), frameProjection k (measuredHistory k p))

private theorem Q_line_injective (k : ℕ) :
    Function.Injective (fun w : Word k => ℂ ∙ Q k w) := by
  intro w v same
  by_contra diff
  change (ℂ ∙ Q k w) = ℂ ∙ Q k v at same
  have hmem : Q k w ∈ ℂ ∙ Q k v := by
    rw [← same]
    exact Submodule.mem_span_singleton_self (Q k w)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  have e := congrArg (fun X : Operator (FrameIndex k) => Matrix.trace ((Q k w)ᴴ * X)) hc
  simp only [Matrix.mul_smul,Matrix.trace_smul,Q_pairing,ite_eq_right diff,smul_zero] at e
  have hpow : ((2^k : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))
  exact hpow e.symm

theorem measuredRecord_eq_iff (k : ℕ) (x y : MeasuredPath k) :
    measuredRecord k x = measuredRecord k y ↔ measuredWord k x = measuredWord k y := by
  unfold measuredRecord
  simp only [measured_line_eq,measuredHistory_eq]
  constructor
  · intro h
    exact Q_line_injective k (frameProjection_injective k (congrArg Prod.fst h))
  · intro h
    rw [h]

def measuredFramesEquiv (k : ℕ) :
    Quotient (Setoid.ker (measuredRecord k)) ≃ Word k :=
  (Quotient.congrRight (measuredRecord_eq_iff k)).trans
    (Setoid.quotientKerEquivOfSurjective (measuredWord k) (measuredWord_surjective k))

/-- For the specified measurement on the two-copy refinement, classify its
observed paths and compute the three ranks in the same coordinates. -/
theorem measured_refinement_counts (k : ℕ) :
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k ∧
    ∀ p : MeasuredPath k,
      let w := measuredWord k p
      (rawOuter (Q k w) (Q k w)).rank = 1 ∧
      Module.finrank ℂ (measuredRecord k p).2.range = k+1 ∧
      Fintype.card (FrameIndex k) = 2^k := by
  refine ⟨(Nat.card_congr (measuredFramesEquiv k)).trans ?_,?_⟩
  · rw [Nat.card_eq_fintype_card,word_card]
  · intro p
    change _ ∧ Module.finrank ℂ (frameProjection k (measuredHistory k p)).range = k+1 ∧ _
    rw [measuredHistory_eq]
    exact three_ranks k (measuredWord k p)

/-- The complete Pauli-channel and gauge classification used by Part I(v).
The closed block dilation is unitary; every nonzero elementary outcome lies on
one and only one Pauli line; every one of the four lines occurs; and equality
of the selected corner support together with its zero-extended prefix history
is exactly equality of the Pauli word. -/
theorem pauli_channel_gauge_classification (k : ℕ) :
    (measurementDilationᴴ * measurementDilation = 1 ∧
      measurementDilation * measurementDilationᴴ = 1) ∧
    (∀ W : Operator (Fin 2), (Wᴴ * W = 1 ∧ W * Wᴴ = 1) →
      ∀ μ : Fin 4, act (pauliLine μ) W ≠ 0 →
        ∃ o : MeasuredOutcome,
          o.direction = W ∧
          o.component = act (pauliLine μ) W ∧
          o.sector = μ) ∧
    (∀ o : MeasuredOutcome,
      ∃ c : ℂ, c ≠ 0 ∧ o.component = c • pauli o.sector) ∧
    Function.Surjective MeasuredOutcome.sector ∧
    (∀ x y : MeasuredPath k,
      measuredRecord k x = measuredRecord k y ↔
        measuredWord k x = measuredWord k y) ∧
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k := by
  exact ⟨measurementDilation_unitary,
    arbitrary_unitary_direction_resolves_in_pauli_lines,
    fun o => o.component_eq,
    measured_sector_surjective,
    measuredRecord_eq_iff k,
    (measured_refinement_counts k).1⟩

end Measurement

section GeneratedMeasurement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Generate the physical support along each actual measurement path. The
direction may depend on the entire realization, including its amplitudes. -/
def measuredPhysicalSupport (root : Submodule ℂ H)
    (V : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H) :
    (n : ℕ) → MeasuredPath n → Submodule ℂ H
  | 0, _ => root
  | n+1, (p,o) => forwardSupport (measuredPhysicalSupport root V n p) (V n p o)

instance {root : Submodule ℂ H} [FiniteDimensional ℂ root]
    {V : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H}
    (n : ℕ) (p : MeasuredPath n) : FiniteDimensional ℂ (measuredPhysicalSupport root V n p) := by
  induction n with
  | zero => exact ‹FiniteDimensional ℂ root›
  | succ n ih =>
    obtain ⟨p,o⟩ := p
    have := ih p
    change FiniteDimensional ℂ (forwardSupport (measuredPhysicalSupport root V n p) (V n p o))
    infer_instance

/-- The count and all three ranks for the implemented measurement. On the
physical side only the visible compression is tested at each prior step.
Neither a dimension nor an intertwiner is supplied for the generated supports. -/
theorem measured_generated_refinement (k : ℕ) (root : Submodule ℂ H)
    [FiniteDimensional ℂ root] (one : Module.finrank ℂ root = 1)
    (V : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H)
    (visible : ∀ n < k, ∀ (p : MeasuredPath n) (o : MeasuredOutcome),
      let S := measuredPhysicalSupport root V n p
      ∃ lambda : ℝ, 0 < lambda ∧
        ∀ x : S, ‖S.starProjection (V n p o (x : H))‖^2 = (1-lambda)*‖x‖^2) :
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k ∧
    ∀ p : MeasuredPath k, let w := measuredWord k p
      (rawOuter (Q k w) (Q k w)).rank = 1 ∧
      Module.finrank ℂ (measuredRecord k p).2.range = k+1 ∧
      Module.finrank ℂ (measuredPhysicalSupport root V k p) = 2^k := by
  have dims (n : ℕ) (hn : n ≤ k) (p : MeasuredPath n) :
      Module.finrank ℂ (measuredPhysicalSupport root V n p) = 2^n := by
    induction n with
    | zero =>
      change Module.finrank ℂ root = 1
      exact one
    | succ n ih =>
      obtain ⟨p,o⟩ := p
      obtain ⟨c,hc,test⟩ := visible n (by omega) p o
      have gram := (uniform_iff_visible_compression _ (V n p o) c).2 test
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      change Module.finrank ℂ (forwardSupport (measuredPhysicalSupport root V n p) (V n p o)) = _
      rw [uniform_growing_doubles _ _ _ hc' gram, ih (by omega) p, pow_succ, Nat.mul_comm]
  refine ⟨(measured_refinement_counts k).1,?_⟩
  intro p
  have ranks := (measured_refinement_counts k).2 p
  exact ⟨ranks.1,ranks.2.1,dims k le_rfl p⟩

end GeneratedMeasurement

/-- All unitary directions can occur in *one* simultaneous closed update.
On the constructed subfamily the direction is recoverable from the completion
itself in the unused frame column. -/
theorem all_directions_in_one_closed_ensemble {ι : Type*}
    (S : Submodule ℂ (positionHilbert ι)) (j : ι) (unused : ∀ y ∈ S, y j = 0)
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) :
    ∃ direction : CompatibleCompletion S U → positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι,
      (∀ X, (ensembleAction direction).symm (ensembleAction direction X) = X) ∧
      ∀ V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι,
        ∃ s : CompatibleCompletion S U, direction s = V ∧
          ∀ X, (U.symm (s.val X)) j = V (X j) := by
  classical
  obtain ⟨encode,readColumn⟩ := directions_in_completion_fiber S j unused U
  let direction := Function.invFun encode
  refine ⟨direction,(ensemble_forward_step S U direction).1,?_⟩
  intro V
  exact ⟨encode V,Function.leftInverse_invFun encode.injective V,readColumn V⟩

/-! ### The compatible-completion directions supply the `U(4)` windows

The completion theorem above is stated for Hilbert-space unitaries, whereas
Part II writes a boundary direction as a four-by-four matrix on
`B(ℂ²)`.  The following conversion and realization theorem identify those
two presentations rather than assuming that the Part II matrix family is
available independently of the compatible ensemble. -/

/-- A unitary matrix acts isometrically on the finite Euclidean coordinate
space. -/
noncomputable def euclideanMatrixUnitaryDirection {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hV : IsMatrixUnitary V) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) V, by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hV.1, map_one]
      · rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hV.2, map_one]⟩

/-- The canonical identification of finite square-summable columns with their
Euclidean coordinate space. -/
noncomputable def finitePositionCoordinates (ι : Type*) [Fintype ι] :
    positionHilbert ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  lpPiLpₗᵢ (fun _ : ι => ℂ) ℂ

/-- A unitary matrix, transported back to the `positionHilbert` presentation
used by compatible completions. -/
noncomputable def matrixUnitaryDirection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hV : IsMatrixUnitary V) :
    positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι :=
  (finitePositionCoordinates ι).trans
    ((euclideanMatrixUnitaryDirection V hV).trans
      (finitePositionCoordinates ι).symm)

theorem finitePositionCoordinates_matrixUnitaryDirection_apply {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hV : IsMatrixUnitary V) (x : positionHilbert ι) :
    finitePositionCoordinates ι (matrixUnitaryDirection V hV x) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) V
        (finitePositionCoordinates ι x) :=
  rfl

/-- Every parent-level `U(4)` direction used by the stationary boundary
recursion occurs as the recoverable direction of one compatible completion.
The same `direction` function performs the simultaneous closed update for the
whole completion ensemble.  The already-proved closed measurement dilation
then records that one parent direction in the four derived Pauli windows; no
separate completion is selected for a child label. -/
theorem windowDirections_in_one_closed_ensemble
    (S : Submodule ℂ (positionHilbert WindowIndex)) (j : WindowIndex)
    (unused : ∀ y ∈ S, y j = 0)
    (U : HSColumns WindowIndex ≃ₗᵢ[ℂ] HSColumns WindowIndex)
    (W : WindowUnitaryFamily) :
    ∃ direction : CompatibleCompletion S U →
        positionHilbert WindowIndex ≃ₗᵢ[ℂ] positionHilbert WindowIndex,
      (∀ X, (ensembleAction direction).symm (ensembleAction direction X) = X) ∧
      (measurementDilationᴴ * measurementDilation = 1 ∧
        measurementDilation * measurementDilationᴴ = 1) ∧
      ∀ k w,
        ∃ s : CompatibleCompletion S U,
          direction s = matrixUnitaryDirection
            (W.value k w) (W.unitary k w) ∧
          (∀ X, (U.symm (s.val X)) j =
            matrixUnitaryDirection
              (W.value k w) (W.unitary k w) (X j)) ∧
          ∀ μ,
            derivedChildWindow W k w μ =
              windowBranch μ * W.value k w * (windowBranch μ)ᴴ := by
  obtain ⟨direction, hclosed, hall⟩ :=
    all_directions_in_one_closed_ensemble S j unused U
  refine ⟨direction, hclosed, measurementDilation_unitary, ?_⟩
  intro k w
  obtain ⟨s, hs, hread⟩ :=
    hall (matrixUnitaryDirection
      (W.value k w) (W.unitary k w))
  refine ⟨s, hs, ?_, ?_⟩
  · intro X
    exact hread X
  · intro μ
    rfl






















section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Part I count for the agreed forward rule. Each growing move carries
the old matrix algebra across the copies. The scalar test is derived. -/
theorem measured_whole_frame_refinement (k : ℕ) (root : Submodule ℂ H)
    [FiniteDimensional ℂ root] (one : Module.finrank ℂ root = 1)
    (V : (n : ℕ) → MeasuredPath n → MeasuredOutcome → H ≃ₗᵢ[ℂ] H)
    (steps : ∀ n < k, ∀ (p : MeasuredPath n) (o : MeasuredOutcome),
      WholeFrameStep (measuredPhysicalSupport root V n p) (V n p o))
    (advances : ∀ n < k, ∀ (p : MeasuredPath n) (o : MeasuredOutcome),
      continuousInnovation (measuredPhysicalSupport root V n p) (V n p o) ≠ 0) :
    Nat.card (Quotient (Setoid.ker (measuredRecord k))) = 4^k ∧
    ∀ p : MeasuredPath k, let w := measuredWord k p
      (rawOuter (Q k w) (Q k w)).rank = 1 ∧
      Module.finrank ℂ (measuredRecord k p).2.range = k+1 ∧
      Module.finrank ℂ (measuredPhysicalSupport root V k p) = 2^k := by
  apply measured_generated_refinement k root one V
  intro n hn p o
  obtain ⟨c,hc,gram⟩ := (steps n hn p o).positive_gram (advances n hn p o)
  exact ⟨c,hc,(uniform_iff_visible_compression _ _ c).mp gram⟩




end

/-- Recover every unitary direction from compatible completions of the same
parent, then apply it to the copy coordinate of the entire old frame. This
simultaneous update allows arbitrary directions, with the old rank determined
by the supplied frame S. -/
theorem compatible_whole_frame_moves {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    [FiniteDimensional ℂ S] (j : ι) (unused : ∀ y ∈ S, y j = 0)
    (U : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) (ξ : positionHilbert ι) (hξ : ξ ≠ 0) :
    ∃ direction : CompatibleCompletion S U → positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι,
      (∀ W, ∃ s, direction s = W ∧ ∀ X, (U.symm (s.val X)) j = W (X j)) ∧
      let move := fun s => copyMotion (Fin (Module.finrank ℂ S)) (direction s)
      let old := frameCopies (Fin (Module.finrank ℂ S)) (ℂ ∙ ξ)
      (∀ X, (columnAction move).symm (columnAction move X) = X) ∧
      ∀ s, (direction s ξ ∈ ℂ ∙ ξ → forwardSupport old (move s) = old) ∧
        (direction s ξ ∉ ℂ ∙ ξ → Module.finrank ℂ (forwardSupport old (move s)) =
          2 * Module.finrank ℂ S) := by
  obtain ⟨direction,_,readColumn⟩ := all_directions_in_one_closed_ensemble S j unused U
  refine ⟨direction,readColumn,(columnAction _).symm_apply_apply,?_⟩
  intro s
  have cases := rank_of_copy_motion (Fin (Module.finrank ℂ S)) ξ hξ (direction s)
  refine ⟨cases.1,fun h => ?_⟩
  simpa only [frameCopies_dimension,finrank_span_singleton hξ,Fintype.card_fin,mul_one] using cases.2 h



private theorem outerColumns_supported {ι : Type*} {S : Submodule ℂ (positionHilbert ι)}
    {a b : positionHilbert ι} (ha : a ∈ S) (hb : b ∈ S) :
    outerColumns a b ∈ supportedColumns S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)

private theorem outerColumns_supported_iff {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    [FiniteDimensional ℂ S] (a b : positionHilbert ι) (hb : b ∈ S) (nonzero : b ≠ 0) :
    outerColumns a b ∈ supportedColumns S ↔ a ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra! hz
      exact nonzero (lp.ext (funext hz))
    let column := lp.evalCLM ℂ (fun _ : ι => positionHilbert ι) 2 j
    have columns : supportedColumns S ≤ S.comap column.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,_,rfl⟩
        exact S.smul_mem _ hx
      · exact S.isClosed_of_finiteDimensional.preimage column.continuous
    exact (S.smul_mem_iff (show star (b j) ≠ 0 by simpa using hj)).mp (columns h)
  · exact fun ha => outerColumns_supported ha hb

/-- The same elementary relation is compared in the old and generated frames.
Left composition by V carries ab† to (Va)b†. On a growing row the transported
relation has rank one, is only partly visible (possibly zero) in the old frame,
and is fully visible in the new frame. B is its supported source operator. -/
theorem internal_elementary_measurement {ι : Type*} (S : Submodule ℂ (positionHilbert ι))
    [FiniteDimensional ℂ S] (V : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι)
    (a b : positionHilbert ι) (ha : a ∈ S) (hb : b ∈ S) (hb0 : b ≠ 0) (grows : V a ∉ S)
    (B : HSColumns ι) (hB : B ∈ supportedColumns S) (hB0 : B ≠ 0) :
    let move := (columnAction (fun _ : ι => V)).toContinuousLinearEquiv.toContinuousLinearMap
    let acted := move * InnerProductSpace.rankOne ℂ (outerColumns a b) B
    let old := (supportedColumns S).starProjection
    let next := (supportedColumns (forwardSupport S V)).starProjection
    Module.finrank ℂ acted.toLinearMap.range = 1 ∧
      next * acted * next = acted ∧ old * acted * old ≠ acted := by
  let Y := outerColumns (V a) b
  let old := supportedColumns S
  let next := supportedColumns (forwardSupport S V)
  have transported : columnAction (fun _ : ι => V) (outerColumns a b) = Y := by
    apply lp.ext
    funext j
    change V (star (b j) • a) = star (b j) • V a
    exact V.map_smul _ _
  dsimp only
  rw [show (columnAction (fun _ : ι => V)).toContinuousLinearEquiv.toContinuousLinearMap *
      InnerProductSpace.rankOne ℂ (outerColumns a b) B = InnerProductSpace.rankOne ℂ Y B from
    (InnerProductSpace.comp_rankOne _ _ _).trans (congrArg (fun x => InnerProductSpace.rankOne ℂ x B) transported)]
  have outside : Y ∉ old := fun hy => grows ((outerColumns_supported_iff S _ _ hb hb0).mp hy)
  have inside : Y ∈ next := outerColumns_supported
    (Submodule.mem_sup_right ⟨a,ha,rfl⟩) (Submodule.mem_sup_left hb)
  have source : B ∈ next := supportedColumns_mono (show S ≤ forwardSupport S V from le_sup_left) hB
  have nz : inner ℂ B B ≠ 0 := inner_self_ne_zero.mpr hB0
  let acted := InnerProductSpace.rankOne ℂ Y B
  have image : acted.toLinearMap.range = ℂ ∙ Y := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.smul_mem _ _ (show Y ∈ ℂ ∙ Y from Submodule.subset_span (Set.mem_singleton Y))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (acted.toLinearMap.range.smul_mem_iff nz).mp ⟨B,rfl⟩
  refine ⟨?_,?_,?_⟩
  · change Module.finrank ℂ acted.toLinearMap.range = 1
    rw [image, finrank_span_singleton (show Y ≠ 0 from fun hz => outside (hz ▸ old.zero_mem))]
  · change (next.starProjection.comp acted).comp next.starProjection = acted
    rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
      show next.starProjection.adjoint = next.starProjection from isSelfAdjoint_starProjection next,
      Submodule.starProjection_eq_self_iff.mpr inside, Submodule.starProjection_eq_self_iff.mpr source]
  · change old.starProjection * acted * old.starProjection ≠ acted
    intro eq
    have visible : acted B ∈ old := by
      rw [← eq]
      exact old.starProjection_apply_mem _
    exact outside ((old.smul_mem_iff nz).mp visible)



/-- P is the source corner of T. The corresponding row of the complete
unitary acts on T by the same composition and carries P to its endpoint. -/
theorem elementary_row_action {A : Type*} [Monoid A] [StarMul A]
    (V P T : A) (closed : star V * V = 1) (self : star P = P)
    (projector : P * P = P) (source : P * T = T) :
    let row := V * P
    star row * row = P ∧ row * T = V * T ∧ row * star row = V * P * star V := by
  dsimp only
  rw [star_mul,self]
  refine ⟨?_,by rw [mul_assoc,source],?_⟩
  · calc
      P * star V * (V * P) = P * (star V * V) * P := by simp only [mul_assoc]
      _ = P := by rw [closed,mul_one,projector]
  · calc
      V * P * (P * star V) = V * (P * P) * star V := by simp only [mul_assoc]
      _ = V * P * star V := by rw [projector]



end
end BoundaryV2
