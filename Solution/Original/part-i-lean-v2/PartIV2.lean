module
public import BoundaryV2.Refinement
public import BoundaryV2.Sectors
public import BoundaryV2.TwoCopies
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
@[expose] public section

/-!
# Part I · Closed refinement and enumeration, v2

See S.I in docs/Solution/PartI.md.
The files under BoundaryV2 prove the coordinate, support, two-copy and sector
identities. This entry file checks the pointed frames and their discrete rays,
the prefix-history induction, and explicit tests of missing realization steps.

§1(ii) is checked under the displayed intertwining of the already represented
operators. §1(v) is checked for an outcome rule that selects a child projector,
covers the four projectors, and matches the history in the parent coordinates.
The fixed-grade ray endpoint identities use the stated power relation. The last
example tests identifying such a ray's history with zero-extended prefix history.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

section PointedFrames
variable {ι : Type*} [Fintype ι]

/-- Independently chosen endpoint frames act on the two legs of a transition. -/
theorem relative_outer (F G : Superoperator ι) (A B : Operator ι) :
    F * rawOuter A B * Gᴴ = rawOuter (act F A) (act G B) := by
  rw [outer_left, outer_right]

omit [Fintype ι] in
theorem scaled_outer (a b : ℂ) (A B : Operator ι) :
    rawOuter (a • A) (b • B) = (a * star b) • rawOuter A B := by
  ext p q
  simp only [rawOuter, vec, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul]
  ring

/-- d is the squared norm of the unscaled supported identity. The phase
condition on both aligned columns is what also gives the off-diagonal T. -/
theorem pointed_transition [DecidableEq ι] (F G : Superoperator ι) (P : Operator ι)
    (a b i j : ι) (s : ℂ) (hs : s ≠ 0)
    (hf : act F P = s • E a b) (hg : act G P = s • E i j) :
    F * ((s * star s)⁻¹ • rawOuter P P) * Gᴴ = T (a,b) (i,j) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, relative_outer, hf, hg, scaled_outer,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero hs (by simpa using hs)), one_smul, rawOuter_E]

omit [Fintype ι] in
theorem relative_frame_change [Fintype ι] (F G S₁ S₂ : Superoperator ι) :
    (F * S₁)ᴴ * (G * S₂) = S₁ᴴ * (Fᴴ * G) * S₂ := by
  simp only [Matrix.conjTranspose_mul, mul_assoc]

theorem reference_in_first_frame [DecidableEq ι] (F C : Superoperator ι) (hu : Fᴴ * F = 1) :
    Fᴴ * (F * C * Fᴴ) * F = C := by simp only [← mul_assoc, hu, one_mul]; simp [mul_assoc,hu]

theorem other_in_first_frame (F G C : Superoperator ι) :
    Fᴴ * (G * C * Gᴴ) * F = (Fᴴ * G) * C * (Fᴴ * G)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

def pointStabilizer [DecidableEq ι] (C : Superoperator ι) : Set (Superoperator ι) :=
  {S | (Sᴴ * S = 1 ∧ S * Sᴴ = 1) ∧ S * C * Sᴴ = C}

theorem stabilizer_leaves_endpoint [DecidableEq ι] (C F S : Superoperator ι)
    (hs : S ∈ pointStabilizer C) : (F * S) * C * (F * S)ᴴ = F * C * Fᴴ := by
  have h := hs.2
  calc
    _ = F * (S * C * Sᴴ) * Fᴴ := by simp only [Matrix.conjTranspose_mul,mul_assoc]
    _ = _ := by rw [h]

theorem discrete_ray [DecidableEq ι] (F G V C : Superoperator ι) (N : ℕ)
    (hu : F * Fᴴ = 1) (ray : Fᴴ * G = V^N) :
    G = F * V^N ∧
      ((F * V^0) * C * (F * V^0)ᴴ = F * C * Fᴴ) ∧
      ((F * V^N) * C * (F * V^N)ᴴ = G * C * Gᴴ) := by
  have endpoint : F * V^N = G := by rw [← ray, ← mul_assoc, hu, one_mul]
  exact ⟨endpoint.symm, by simp, by rw [endpoint]⟩
end PointedFrames

/-- The unit corner can be aligned to a prescribed unit vector with its phase
fixed: extend the isometry on its one-dimensional span to the entire supported space. -/
theorem exists_aligned_frame {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (a b : K) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ F : K ≃ₗᵢ[ℂ] K, F a = b := by
  let S := ℂ ∙ a
  let L : S →ₗ[ℂ] K := (InnerProductSpace.rankOne ℂ b a).toLinearMap.comp S.subtype
  have isometric (z : S) : ‖L z‖ = ‖z‖ := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp z.property
    change ‖InnerProductSpace.rankOne ℂ b a (z : K)‖ = ‖(z : K)‖
    rw [← hc]
    simp [InnerProductSpace.rankOne_apply,inner_self_eq_norm_sq_to_K,
      ha,hb,norm_smul]
  let J : S →ₗᵢ[ℂ] K := ⟨L,isometric⟩
  let z : S := ⟨a,Submodule.mem_span_singleton_self _⟩
  refine ⟨J.extend.toLinearIsometryEquiv rfl,?_⟩
  change J.extend z = b
  rw [J.extend_apply]
  change InnerProductSpace.rankOne ℂ b a a = b
  simp [InnerProductSpace.rankOne_apply,inner_self_eq_norm_sq_to_K,ha]

section PrefixHistory
/-- All old matrices are extended by zero in the common comparison coordinates.
If the square of the new involution reaches the larger support, it is independent
of the entire old history. The new history adjoins exactly this one line. -/
theorem prefix_history_step {ι : Type*} [Fintype ι] (P P' A : Operator ι)
    (history : Submodule ℂ (Operator ι)) (old : ∀ X ∈ history, P * X = X)
    (square : A * A = P') (strict : P * P' ≠ P') :
    A ∉ history ∧
      Module.finrank ℂ (history ⊔ Submodule.span ℂ {A} : Submodule ℂ (Operator ι)) =
      Module.finrank ℂ history + 1 := by
  have outside : A ∉ history := by
    intro mem
    apply strict
    rw [← square, ← mul_assoc, old A mem]
  exact ⟨outside,Submodule.finrank_sup_span_singleton outside⟩

theorem history_rank (r : ℕ → ℕ) (root : r 0 = 1) (step : ∀ k, r (k+1) = r k + 1)
    (k : ℕ) : r k = k + 1 := by
  induction k with
  | zero => exact root
  | succ k ih => rw [step,ih]
/-- Zero extension of an old matrix into the first copy at the next grade. -/
def zeroExtend (ι : Type*) : Operator ι →ₗ[ℂ] Operator (ι × Fin 2) where
  toFun A := A ⊗ₖ E (0:Fin 2) 0
  map_add' A B := by ext i j; simp [Matrix.add_apply,add_mul]
  map_smul' c A := by ext i j; simp [Matrix.smul_apply,mul_assoc]

theorem zeroExtend_injective (ι : Type*) : Function.Injective (zeroExtend ι) := by
  intro A B eq
  apply Matrix.ext
  intro i j
  have at00 := congrArg (fun M : Operator (ι × Fin 2) => M (i,0) (j,0)) eq
  simpa [zeroExtend,E] using at00

def prefixHistory : (k : ℕ) → Word k → Submodule ℂ (Operator (FrameIndex k))
  | 0, w => Submodule.span ℂ {Q 0 w}
  | k+1, (w,μ) => (prefixHistory k w).map (zeroExtend (FrameIndex k)) ⊔
      Submodule.span ℂ {Q (k+1) (w,μ)}

/-- The ordered generators of the prefix-history flag in their current grade.
Earlier generators are extended by zero; the current involution is last. -/
def historyGenerator : (k : ℕ) → Word k → Fin (k+1) → Operator (FrameIndex k)
  | 0, w, _ => Q 0 w
  | k+1, (w,μ), n => Fin.lastCases (Q (k+1) (w,μ))
      (fun r => zeroExtend (FrameIndex k) (historyGenerator k w r)) n

private theorem span_range_lastCases {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {n : ℕ} (last : E) (earlier : Fin n → E) :
    Submodule.span K (Set.range (Fin.lastCases last earlier)) =
      Submodule.span K (Set.range earlier) ⊔ Submodule.span K {last} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simpa using Submodule.mem_sup_right (Submodule.mem_span_singleton_self last)
    · simpa using Submodule.mem_sup_left
        (Submodule.subset_span (show earlier r ∈ Set.range earlier from Set.mem_range_self r))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r.castSucc,by simp⟩
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = last)
      exact Submodule.subset_span ⟨Fin.last n,by simp⟩

theorem historyGenerator_span (k : ℕ) (w : Word k) :
    Submodule.span ℂ (Set.range (historyGenerator k w)) = prefixHistory k w := by
  induction k with
  | zero =>
      change Submodule.span ℂ (Set.range (fun _ : Fin 1 => Q 0 w)) =
        Submodule.span ℂ {Q 0 w}
      congr 1
      ext X
      simp
  | succ k ih =>
      cases w with
      | mk w μ =>
          let last : Operator (FrameIndex k × Fin 2) :=
            Q (k+1) (show Word (k+1) from (w,μ))
          let earlier := fun r => zeroExtend (FrameIndex k) (historyGenerator k w r)
          change Submodule.span ℂ (Set.range (Fin.lastCases last earlier)) =
            (prefixHistory k w).map (zeroExtend (FrameIndex k)) ⊔
              Submodule.span ℂ {last}
          rw [span_range_lastCases]
          change Submodule.span ℂ
              (Set.range ((zeroExtend (FrameIndex k)) ∘ historyGenerator k w)) ⊔ _ = _
          rw [Set.range_comp,← Submodule.map_span,ih w]

def origin : (k : ℕ) → FrameIndex k
  | 0 => ()
  | k+1 => (origin k,0)

theorem prefixHistory_dimension (k : ℕ) (w : Word k) :
    Module.finrank ℂ (prefixHistory k w) = k+1 := by
  induction k with
  | zero =>
    apply finrank_span_singleton
    exact one_ne_zero (α := Operator Unit)
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    let P := (1 : Operator (FrameIndex k)) ⊗ₖ E (0:Fin 2) 0
    let old := (prefixHistory k w).map (zeroExtend (FrameIndex k))
    have kept : ∀ X ∈ old, P * X = X := by
      rintro _ ⟨A,_,rfl⟩
      change ((1 : Operator (FrameIndex k)) ⊗ₖ E (0:Fin 2) 0) * (A ⊗ₖ E 0 0) = _
      rw [← Matrix.mul_kronecker_mul,one_mul]
      simp [E,zeroExtend]
    have strict : P * 1 ≠ (1 : Operator (FrameIndex k × Fin 2)) := by
      intro h
      rw [mul_one] at h
      have entry := congrArg (fun M : Operator (FrameIndex k × Fin 2) =>
        M (origin k,1) (origin k,1)) h
      change (1 : Operator (FrameIndex k)) (origin k) (origin k) * (E (0 : Fin 2) 0) 1 1 =
        (1 : Operator (FrameIndex k × Fin 2)) (origin k,1) (origin k,1) at entry
      simp [E] at entry
    have step := (prefix_history_step (ι := FrameIndex k × Fin 2)
      P 1 _ old kept (Q_involution (k+1) (w,μ)).2 strict).2
    have same : Module.finrank ℂ old = Module.finrank ℂ (prefixHistory k w) :=
      (Submodule.equivMapOfInjective (zeroExtend (FrameIndex k))
        (zeroExtend_injective _) (prefixHistory k w)).finrank_eq.symm
    exact step.trans (congrArg (fun n : ℕ => n+1) (same.trans (ih w)))

theorem historyGenerator_linearIndependent (k : ℕ) (w : Word k) :
    LinearIndependent ℂ (historyGenerator k w) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin (k+1)) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range (historyGenerator k w)))
  rw [historyGenerator_span,prefixHistory_dimension]
  simp

/-- Square-summable matrix coordinates give the finite Hilbert–Schmidt inner product. -/
def liouvilleCoordinates (ι : Type*) [Fintype ι] :
    Operator ι ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun A := WithLp.toLp 2 (vec A)
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The prefix generators in their Hilbert--Schmidt coordinate space. -/
def coordinateHistoryGenerator (k : ℕ) (w : Word k) :
    Fin (k+1) → EuclideanSpace ℂ (FrameIndex k × FrameIndex k) :=
  fun n => liouvilleCoordinates (FrameIndex k) (historyGenerator k w n)

theorem coordinateHistoryGenerator_linearIndependent (k : ℕ) (w : Word k) :
    LinearIndependent ℂ (coordinateHistoryGenerator k w) :=
  (historyGenerator_linearIndependent k w).map'
    (liouvilleCoordinates (FrameIndex k)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (liouvilleCoordinates (FrameIndex k)).injective)

/-- Gram--Schmidt extracts the normalized innovation at each prefix step.
It changes the ordered generators but preserves every initial span. -/
def historyInnovation (k : ℕ) (w : Word k) :
    Fin (k+1) → EuclideanSpace ℂ (FrameIndex k × FrameIndex k) :=
  InnerProductSpace.gramSchmidtNormed ℂ (coordinateHistoryGenerator k w)

theorem historyInnovation_orthonormal (k : ℕ) (w : Word k) :
    Orthonormal ℂ (historyInnovation k w) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal
    (coordinateHistoryGenerator_linearIndependent k w)

theorem historyInnovation_span (k : ℕ) (w : Word k) :
    Submodule.span ℂ (Set.range (historyInnovation k w)) =
      (prefixHistory k w).map (liouvilleCoordinates (FrameIndex k)).toLinearMap := by
  rw [historyInnovation,InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt]
  change Submodule.span ℂ
      (Set.range ((liouvilleCoordinates (FrameIndex k)).toLinearMap ∘ historyGenerator k w)) = _
  rw [Set.range_comp,← Submodule.map_span,historyGenerator_span]

theorem historyInnovation_dot (k : ℕ) (w : Word k) (m n : Fin (k+1)) :
    star (historyInnovation k w m) ⬝ᵥ historyInnovation k w n =
      if m = n then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (historyInnovation_orthonormal k w)) m n
  rw [← h]
  simp only [PiLp.inner_apply,RCLike.inner_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm,starRingEnd_apply]
  rfl

/-- The rank-one corner of the normalized innovation at one prefix position. -/
def historyCorner (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    Superoperator (FrameIndex k) :=
  Matrix.vecMulVec (historyInnovation k w n) (star (historyInnovation k w n))

theorem historyCorner_product (k : ℕ) (w : Word k) (m n : Fin (k+1)) :
    historyCorner k w m * historyCorner k w n =
      if m = n then historyCorner k w n else 0 := by
  rw [historyCorner,historyCorner,Matrix.vecMulVec_mul_vecMulVec,
    historyInnovation_dot]
  by_cases h : m = n
  · subst n
    simp
  · simp [h]

theorem historyCorner_projection (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    historyCorner k w n * historyCorner k w n = historyCorner k w n := by
  simpa using historyCorner_product k w n n

theorem historyCorner_selfadjoint (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    (historyCorner k w n)ᴴ = historyCorner k w n := by
  simp [historyCorner]

theorem historyCorner_trace (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    Matrix.trace (historyCorner k w n) = 1 := by
  have h := historyInnovation_dot k w n n
  simpa [historyCorner,Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,
    dotProduct,mul_comm] using h

theorem historyCorner_rank (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    (historyCorner k w n).rank = 1 := by
  have hle := Matrix.rank_vecMulVec_le (historyInnovation k w n)
    (star (historyInnovation k w n))
  change (historyCorner k w n).rank ≤ 1 at hle
  have hpos : (historyCorner k w n).rank ≠ 0 := by
    intro hz
    have h0 := Module.finrank_zero_iff.mp hz
    have hmap : (historyCorner k w n).mulVecLin = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact Submodule.subsingleton_iff_eq_bot.mp h0
    have hm : historyCorner k w n = 0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero,Matrix.toLin'_apply'] using hmap
    have htr := congrArg Matrix.trace hm
    rw [historyCorner_trace] at htr
    simp at htr
  omega

theorem historyCorners_orthogonal (k : ℕ) (w : Word k) {m n : Fin (k+1)}
    (hne : m ≠ n) : historyCorner k w m * historyCorner k w n = 0 := by
  simpa [hne] using historyCorner_product k w m n

def historyCoordinateSubspace (k : ℕ) (w : Word k) :
    Submodule ℂ (EuclideanSpace ℂ (FrameIndex k × FrameIndex k)) :=
  (prefixHistory k w).map (liouvilleCoordinates (FrameIndex k)).toLinearMap

def historyInnovationInSubspace (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    historyCoordinateSubspace k w := by
  refine ⟨historyInnovation k w n,?_⟩
  change historyInnovation k w n ∈
    (prefixHistory k w).map (liouvilleCoordinates (FrameIndex k)).toLinearMap
  rw [← historyInnovation_span]
  exact Submodule.subset_span (Set.mem_range_self n)

theorem historyInnovationInSubspace_orthonormal (k : ℕ) (w : Word k) :
    Orthonormal ℂ (historyInnovationInSubspace k w) := by
  rw [orthonormal_iff_ite]
  intro m n
  change inner ℂ (historyInnovation k w m) (historyInnovation k w n) = _
  exact (orthonormal_iff_ite.mp (historyInnovation_orthonormal k w)) m n

theorem historyCoordinateSubspace_finrank (k : ℕ) (w : Word k) :
    Module.finrank ℂ (historyCoordinateSubspace k w) = k+1 := by
  have same := (Submodule.equivMapOfInjective
    (liouvilleCoordinates (FrameIndex k)).toLinearMap
    (liouvilleCoordinates (FrameIndex k)).injective (prefixHistory k w)).finrank_eq
  exact same.symm.trans (prefixHistory_dimension k w)

theorem historyInnovationInSubspace_span_eq_top (k : ℕ) (w : Word k) :
    Submodule.span ℂ (Set.range (historyInnovationInSubspace k w)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (historyInnovationInSubspace_orthonormal k w).linearIndependent,
    historyCoordinateSubspace_finrank]
  simp

noncomputable def historyInnovationBasis (k : ℕ) (w : Word k) :
    OrthonormalBasis (Fin (k+1)) ℂ (historyCoordinateSubspace k w) :=
  OrthonormalBasis.mk (historyInnovationInSubspace_orthonormal k w)
    (historyInnovationInSubspace_span_eq_top k w).ge

@[simp] theorem historyInnovationBasis_apply (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    ((historyInnovationBasis k w n : historyCoordinateSubspace k w) :
      EuclideanSpace ℂ (FrameIndex k × FrameIndex k)) = historyInnovation k w n := by
  simp [historyInnovationBasis,historyInnovationInSubspace]

/-- The sum of the orthogonal innovation corners is the matrix of the
orthogonal projector onto the complete prefix history. -/
theorem historyCorner_sum_eq_projectionMatrix (k : ℕ) (w : Word k) :
    (∑ n, historyCorner k w n) =
      Matrix.toEuclideanLin.symm (historyCoordinateSubspace k w).starProjection.toLinearMap := by
  let b := historyInnovationBasis k w
  have hp := b.starProjection_eq_sum_rankOne
  have hpLin : (historyCoordinateSubspace k w).starProjection.toLinearMap =
      ∑ i, (InnerProductSpace.rankOne ℂ (b i :
        EuclideanSpace ℂ (FrameIndex k × FrameIndex k))
        (b i : EuclideanSpace ℂ (FrameIndex k × FrameIndex k))).toLinearMap := by
    simpa only [ContinuousLinearMap.toLinearMap_sum] using
      congrArg ContinuousLinearMap.toLinearMap hp
  have hpMat := congrArg
    (Matrix.toEuclideanLin.symm :
      (EuclideanSpace ℂ (FrameIndex k × FrameIndex k) →ₗ[ℂ]
        EuclideanSpace ℂ (FrameIndex k × FrameIndex k)) →
      Superoperator (FrameIndex k)) hpLin
  rw [map_sum] at hpMat
  simpa [historyCorner,b,InnerProductSpace.symm_toEuclideanLin_rankOne] using hpMat.symm

def historyProjection (k : ℕ) (w : Word k) :=
  ((prefixHistory k w).map (liouvilleCoordinates (FrameIndex k)).toLinearMap).starProjection

theorem three_ranks (k : ℕ) (w : Word k) :
    (rawOuter (Q k w) (Q k w)).rank = 1 ∧
    Module.finrank ℂ (historyProjection k w).range = k+1 ∧
    Fintype.card (FrameIndex k) = 2^k := by
  refine ⟨Q_corner_rank k w,?_,frame_card k⟩
  rw [historyProjection,Submodule.range_starProjection]
  have same := (Submodule.equivMapOfInjective (liouvilleCoordinates (FrameIndex k)).toLinearMap
    (liouvilleCoordinates (FrameIndex k)).injective (prefixHistory k w)).finrank_eq
  exact same.symm.trans (prefixHistory_dimension k w)

/-- Order-zero Rényi entropy uses only the history support rank. -/
theorem order_zero_history_entropy (k : ℕ) (w : Word k) :
    Real.log (Module.finrank ℂ (historyProjection k w).range : ℝ) = Real.log ((k : ℝ)+1) := by
  rw [(three_ranks k w).2.1,Nat.cast_add,Nat.cast_one]

end PrefixHistory

namespace Checks
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def P : M := !![1, 0; 0, 0]
def swap : M := !![0, 1; 1, 0]
def D : M := (1 - P) * swap * P
def E01 : M := !![0, 1; 0, 0]

theorem swap_unitary : swapᴴ * swap = 1 ∧ swap * swapᴴ = 1 := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [swap, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem full_innovation : Dᴴ * D = P ∧ P + D * Dᴴ = 1 := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [D, P, swap, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two]

theorem old_compression (A : M) : P * A * P = A 0 0 • P := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem new_compression (A : M) : (P + D * Dᴴ) * A * (P + D * Dᴴ) = A := by
  rw [full_innovation.2, one_mul, mul_one]

theorem identity_record_dimension :
    Module.finrank ℂ (LinearMap.range (LinearMap.id : M →ₗ[ℂ] M)) = 4 := by
  rw [LinearMap.range_id, finrank_top]
  change Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4
  simp [Module.finrank_matrix]

theorem left_action_cannot_change_column (A : M) : A * P ≠ E01 := by
  intro h
  have entry := congrArg (fun B : M => B 0 1) h
  simp [P, E01, Matrix.mul_apply, Fin.sum_univ_two] at entry

theorem right_action_supplies_column : P * swap = E01 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [P, E01, swap, Matrix.mul_apply, Fin.sum_univ_two]

theorem distinct_history_lines : (1 : M) ∉ Submodule.span ℂ ({P} : Set M) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have entry := congrArg (fun B : M => B 1 1) hc
  simp [P, Matrix.smul_apply] at entry

theorem fixed_identity_line_dimension :
    Module.finrank ℂ (Submodule.span ℂ ({(1 : M)} : Set M)) = 1 := by
  apply finrank_span_singleton
  exact one_ne_zero

theorem prefix_history_rank_two :
    Module.finrank ℂ ((Submodule.span ℂ ({P} : Set M)) ⊔
        Submodule.span ℂ ({(1 : M)} : Set M) : Submodule ℂ M) = 2 := by
  have hp : P ≠ 0 := by
    intro h
    have entry := congrArg (fun B : M => B 0 0) h
    simp [P] at entry
  rw [Submodule.finrank_sup_span_singleton distinct_history_lines, finrank_span_singleton hp]

def phaseGate : M := !![1, 0; 0, Complex.I]
def Z : M := !![1, 0; 0, -1]

theorem phaseGate_unitary : phaseGateᴴ * phaseGate = 1 ∧ phaseGate * phaseGateᴴ = 1 := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [phaseGate, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem two_pauli_coefficients :
    Matrix.trace phaseGate ≠ 0 ∧ Matrix.trace (Z * phaseGate) ≠ 0 := by
  constructor <;> intro h <;>
    have hr := congrArg Complex.re h <;>
    norm_num [phaseGate, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] at hr



/-- The nondoubling witness lives in the infinite discrete physical Hilbert space. -/
theorem partial_innovation_on_infinite_frame :
    ∃ (S : Submodule ℂ (positionHilbert ℕ)) (V₀ V₁ : positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
      Module.finrank ℂ S = 1 ∧ Module.finrank ℂ (forwardSupport S V₀) = 2 ∧
      Module.finrank ℂ (forwardSupport (forwardSupport S V₀) V₁) = 3 := by
  let b : HilbertBasis ℕ ℂ (positionHilbert ℕ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  obtain ⟨V₀,V₁,h⟩ := generated_support_one_two_three b b.orthonormal
  exact ⟨ℂ ∙ b 0,V₀,V₁,h.1,h.2.1,h.2.2.1⟩

/-- A unitary can have two nonzero Pauli components and hence need not
belong to any one of the four lines of the actual MASA. -/
theorem phase_gate_on_no_single_line : ∀ μ : Fin 4, ∀ c : ℂ, phaseGate ≠ c • pauli μ := by
  intro μ c h
  have hI : Matrix.trace ((pauli 0)ᴴ * phaseGate) ≠ 0 := by
    simpa [pauli] using two_pauli_coefficients.1
  have hZ : Matrix.trace ((pauli 3)ᴴ * phaseGate) ≠ 0 := by
    change Matrix.trace (Zᴴ * phaseGate) ≠ 0
    have hz : Zᴴ = Z := pauli_selfadjoint 3
    rw [hz]; exact two_pauli_coefficients.2
  rw [h,Matrix.mul_smul,Matrix.trace_smul,pauli_trace_inner] at hI hZ
  by_cases hi : (0 : Fin 4) = μ
  · have hz : (3 : Fin 4) ≠ μ := by rw [← hi]; decide
    simp [hz] at hZ
  · simp [hi] at hI

/-- The first full compression of the identity superoperator is the identity on
four operator coordinates. An individual resolved Pauli child's corner has rank one. -/
theorem full_compression_vs_child_rank (μ : Fin 4) :
    (barP (P + D * Dᴴ) * (1 : Superoperator (Fin 2)) * barP (P + D * Dᴴ)).rank = 4 ∧
    (rawOuter (Q 1 ((),μ)) (Q 1 ((),μ))).rank = 1 := by
  constructor
  · rw [full_innovation.2]
    simp [barP,twoSided,Matrix.rank_one]
  · exact Q_corner_rank 1 ((),μ)

/-- For the identity label the fixed-grade line and the zero-extended prefix
history have different ranks already after one step. -/
theorem grade_one_history_comparison :
    Module.finrank ℂ (Submodule.span ℂ ({(1 : M)} : Set M)) <
      Module.finrank ℂ ((Submodule.span ℂ ({P} : Set M)) ⊔
        Submodule.span ℂ ({(1 : M)} : Set M) : Submodule ℂ M) := by
  rw [fixed_identity_line_dimension,prefix_history_rank_two]; decide

/-- §2(v), in the actual coordinates of the identity-labelled child. The old
involution extends to E₀₀. The grade-one reference and the child lie on ℂI₂. -/
theorem identity_child_histories :
    let child : Word 1 := ((), 0)
    let first : Operator (FrameIndex 1) := E (origin 1) (origin 1)
    zeroExtend (FrameIndex 0) (Q 0 ()) = first ∧ Q 1 child = 1 ∧
    prefixHistory 1 child = Submodule.span ℂ {first, 1} ∧
    Module.finrank ℂ (historyProjection 1 child).range = 2 ∧
    Module.finrank ℂ (Submodule.span ℂ ({1, Q 1 child} : Set (Operator (FrameIndex 1)))) = 1 := by
  intro child first
  have old : zeroExtend (FrameIndex 0) (Q 0 ()) = first := by
    change ((1 : Operator Unit) ⊗ₖ E (0 : Fin 2) 0) = E ((), (0 : Fin 2)) ((), 0)
    have unit : (1 : Operator Unit) = E () () := by
      ext i j
      cases i
      cases j
      simp [E]
    rw [unit]
    simp [E, Matrix.single_kronecker_single]
  have identityChild : Q 1 child = 1 := by
    change ((1 : Operator Unit) ⊗ₖ (1 : Operator (Fin 2))) = 1
    exact Matrix.one_kronecker_one
  refine ⟨old, identityChild, ?_, (three_ranks 1 child).2.1, ?_⟩
  · change (Submodule.span ℂ {Q 0 ()}).map (zeroExtend (FrameIndex 0)) ⊔
      Submodule.span ℂ {Q 1 child} = _
    rw [Submodule.map_span, Set.image_singleton, old, identityChild]
    exact (Submodule.span_insert first {1}).symm
  · rw [identityChild, Set.pair_eq_singleton]
    exact finrank_span_singleton (one_ne_zero (α := Operator (Unit × Fin 2)))

end Checks
end
end BoundaryV2











