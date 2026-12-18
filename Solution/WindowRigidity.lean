module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# OAQF. Positive curvature, Pauli windows and recorded occurrences

The oriented defect source is defined in Solution.JointBase.
This module can be checked independently of palomar_challenge.

Start with the final three sections in PalomarChallenge.Part9Draft.Necessity.

* positive_parent gives the forced form of an individual window. It
  works at one history, with no upper bound or tt entry assumed.
* classify_positive_windows allows the positive scalar to vary with the
  history. It distinguishes active types, a transition on the temporal
  input, total record weight and the retained occurrence observable.
* record_before_and_after displays the unit-weight entry before the
  retained inclusion and proves that the resulting operator is zero.
* starting_rules_consequences specializes to the submitted rules.
* joint_positive_range proves the exact positive range, retaining all
  the pointwise joint conclusions with one set of witnesses.

A parent history is a finite Pauli word. Concatenation records its
successive symbols, without multiplying the Pauli matrices together.
The temporal word of length L is a word of L copies of σ_t. Its unit
weight is a statement about the D033 record, not about a fixed event
coordinate or an unchanged informational situation.

Scope. The proofs use the specified field identity and the implemented
source. They do not determine all histories or phases from curvature,
identify activity with occupation, or classify other source rules.
The common-root results compare one observable under their stated
density restriction. They require no identification of two events
by numerical equality of their coordinates alone.
-/

/-! ## 01 · BasisRecovery -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Returning to intrinsic coordinates

The hypothesis supplies curvature symmetries in a represented event basis.
Use the inverse change of basis to recover all four identities before
classifying transports. No orthonormality of the event basis is assumed.

The following private finite-sum lemmas through lowered_change_of_basis
are reproduced from Solution/JointBase.lean, revision fb366933, lines
7287–7407. Their private visibility precludes a direct import by name.
-/
private abbrev FourArray := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
private def sumComponents (F : FourArray) := ∑ i, ∑ j, ∑ k, ∑ l, F i j k l
private theorem sumComponents_pair (F : FourArray) :
    sumComponents (fun a b c d => F c d a b) = sumComponents F := by
  unfold sumComponents
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem sumComponents_cycle (F : FourArray) :
    sumComponents (fun i j k l => F i k l j) = sumComponents F := by
  unfold sumComponents
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]

private def pullComponents (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :=
  sumComponents fun i j k l => (B i a * B j b * B k c * B l d) * R i j k l

private theorem pull_cycle (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :
    pullComponents B R a c d b =
      pullComponents B (fun i j k l => R i k l j) a b c d := by
  unfold pullComponents
  rw [← sumComponents_cycle (fun i j k l => (B i a * B j c * B k d * B l b) * R i j k l)]
  congr 1
  funext i j k l
  ring

private theorem pull_symmetries (B : EventMatrix) (R : FourArray) (h : RiemannSymmetries R) :
    RiemannSymmetries (pullComponents B R) := by
  obtain ⟨h12,h34,hpair,hcyc⟩ := h
  constructor
  · intro a b c d
    unfold pullComponents sumComponents
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [h12 i j k l]; ring
  constructor
  · intro a b c d
    unfold pullComponents sumComponents
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    rw [h34 i j k l]; ring
  constructor
  · intro a b c d
    unfold pullComponents
    rw [← sumComponents_pair (fun i j k l => (B i a * B j b * B k c * B l d) * R i j k l)]
    congr 1
    funext i j k l
    rw [hpair]; ring
  · intro a b c d
    rw [pull_cycle B R a b c d, pull_cycle B R a c d b,
      pull_cycle B (fun i j k l => R i k l j) a b c d]
    unfold pullComponents sumComponents
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro l _
    simp only [← mul_add, hcyc, mul_zero]

private theorem lowered_change_of_basis (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (hne : (eventBasis g k j L η).det ≠ 0) (α β γ δ : Fin 4) :
    loweredRiemann g k j L η α β γ δ = pullComponents (eventBasis g k j L η)⁻¹
      (intrinsicLoweredRiemann g (k+L) (appendWord j L η)) α β γ δ := by
  let E := eventBasis g k j L η
  let B := E⁻¹
  let D := leafMetric g k j L η
  let R := tangentCurvature g (k+L) (appendWord j L η)
  have cancel : D * E = Bᵀ * minkowskiForm := by
    change (Bᵀ * minkowskiForm * B) * E = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hne), Matrix.mul_one]
  have entry (a : Fin 4) : (∑ u, D α u * E u a) = B a α * minkowskiForm a a := by
    have hc := congrArg (fun X : EventMatrix => X α a) cancel
    calc
      _ = (D * E) α a := rfl
      _ = (Bᵀ * minkowskiForm) α a := hc
      _ = _ := by simp [minkowskiForm, Matrix.mul_diagonal]
  change (∑ u, D α u * (∑ μ, ∑ ν, ∑ a, ∑ b,
    E u a * R μ ν a b * B b β * B μ γ * B ν δ)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, μ]
    rw [Finset.sum_comm]
    enter [2, ν]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  unfold pullComponents
  rw [← sumComponents_pair (fun a b μ ν =>
    (B a α * B b β * B μ γ * B ν δ) *
    intrinsicLoweredRiemann g (k+L) (appendWord j L η) a b μ ν)]
  unfold sumComponents
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hf : ∀ u, D α u * (E u a * R μ ν a b * B b β * B μ γ * B ν δ) =
    (D α u * E u a) * (R μ ν a b * B b β * B μ γ * B ν δ) := by intro u; ring
  simp only [hf, ← Finset.sum_mul, entry, intrinsicLoweredRiemann, R]
  ring

private theorem contract_slot (E B : EventMatrix) (hi : B * E = 1)
    (i : Fin 4) (v : Fin 4 → ℝ) :
    (∑ a, E a i * ∑ j, B j a * v j) = v i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : Fin 4) : (∑ a, B j a * E a i) = (1 : EventMatrix) j i :=
    congrArg (fun A : EventMatrix => A j i) hi
  simp_rw [← mul_assoc, mul_comm (E _ i) (B _ _), ← Finset.sum_mul, he]
  simp [Matrix.one_apply]

private theorem pull_nested (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :
    pullComponents B R a b c d =
      ∑ i, B i a * ∑ j, B j b * ∑ k, B k c * ∑ l, B l d * R i j k l := by
  simp only [pullComponents, sumComponents, Finset.mul_sum, mul_assoc]

private theorem pull_reversed (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :
    pullComponents B R a b c d =
      ∑ l, B l d * ∑ k, B k c * ∑ j, B j b * ∑ i, B i a * R i j k l := by
  unfold pullComponents
  rw [← sumComponents_pair]
  unfold sumComponents
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem unpull (E B : EventMatrix) (hi : B * E = 1) (R : FourArray) :
    pullComponents E (pullComponents B R) = R := by
  funext i j k l
  rw [pull_reversed]
  simp_rw [pull_nested, contract_slot E B hi]

/-- Recover the curvature identities at the parent by the empty continuation. -/
theorem intrinsic_symmetry (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) :
    RiemannSymmetries (intrinsicLoweredRiemann g k j) := by
  let E := eventBasis g k j 0 ()
  have h := hg.nondegenerate k j 0 ()
  have hs := hg.riemann_symmetries k j 0 ()
  have he : loweredRiemann g k j 0 () =
      pullComponents E⁻¹ (intrinsicLoweredRiemann g k j) := by
    funext a b c d
    exact lowered_change_of_basis g k j 0 () h a b c d
  rw [he] at hs
  have hu := pull_symmetries E _ hs
  rw [unpull E E⁻¹ (Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr h))] at hu
  exact hu
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 02 · SourceInputs -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open SpatialDefectSource
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## The particular oriented source used by the pinned proof

These calculations use the solution's three signed face contributions.
Each spatial diagonal entry is nonnegative. The temporal entry is minus
the sum of the three. The statement in the challenge allows the solution
to supply this rule, so this step is specific to the implementation.
-/

theorem source_structure (V : ParentDirections) (k : ℕ) (j : Word k) :
    let D := intrinsicSource V k j
    (∀ a b, a ≠ b → D a b = 0) ∧
    (∀ i, i ≠ 0 → 0 ≤ D i i) ∧ D 1 1 + D 2 2 + D 3 3 = -D 0 0 := by
  intro D
  constructor
  · intro a b h
    exact Matrix.diagonal_apply_ne _ h
  constructor
  · intro i hi
    fin_cases i <;> first | contradiction | norm_num [D, intrinsicSource, sourceCoefficients,
      orientedDefectSource, planes, Fin.sum_univ_three]
  · norm_num [D, intrinsicSource, sourceCoefficients, orientedDefectSource, planes,
      Fin.sum_univ_three]
    ring

theorem intrinsic_sign (a : Fin 4) :
    minkowskiForm a a = if a = 0 then (1:ℝ) else -1 := by
  fin_cases a <;> norm_num [minkowskiForm]

/-- The contraction after undoing the coordinate change has three spatial
entries g_i − R/2, and temporal entry zero. -/
theorem intrinsic_contraction (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (hf : FieldIdentity V g) (k : ℕ) (j : Word k) (R : ℝ)
    (hr : leafScalar g k j 0 () = R)
    (ht : intrinsicSource V k j 0 0 = -R / 2) (b d : Fin 4) :
    (∑ a, (if a = 0 then (1:ℝ) else -1) * intrinsicLoweredRiemann g k j a b a d)
      = if b = d ∧ b ≠ 0 then intrinsicSource V k j b b - R / 2 else 0 := by
  have he := (leaf_source_iff_branch_source g hg.nondegenerate (intrinsicSource V)
    sourceNormalization).mp hf.2 k j
  have hh := leafScalar_intrinsic g k j 0 () (hg.nondegenerate k j 0 ())
  rw [hr] at hh
  change R = (minkowskiForm⁻¹ * (intrinsicRicci g k j)ᵀ).trace at hh
  dsimp only at he
  rw [← hh, ArcFamily.sourceNormalization_eq_one, one_smul] at he
  have hv := congrArg (fun D : EventMatrix => D b d) he
  change intrinsicRicci g k j b d - R / 2 * minkowskiForm b d = intrinsicSource V k j b d at hv
  have hs (a : Fin 4) : (if a = 0 then (1:ℝ) else -1) *
      intrinsicLoweredRiemann g k j a b a d = tangentCurvature g k j a d a b := by
    rw [intrinsicLoweredRiemann, intrinsic_sign]
    split <;> ring
  simp_rw [hs]
  change intrinsicRicci g k j b d = _
  by_cases h : b = d
  · subst d
    rw [intrinsic_sign] at hv
    by_cases h0 : b = 0
    · subst b
      rw [ht] at hv
      simp at hv ⊢
      linarith
    · simp [h0] at hv ⊢
      linarith
  · rw [(source_structure V k j).1 b d h, show minkowskiForm b d = 0 by
          simp [minkowskiForm, h]] at hv
    simpa [h] using hv

/-- In the implemented rule, if a face conjugation fixes the ordered
matrix unit, its contribution to the corresponding spatial source is zero. -/
theorem face_forcing (V : ParentDirections) (k : ℕ) (j : Word k)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hf : ∀ a b, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      act (windowDefect V k j a b)
        (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 z)) = 0) :
    intrinsicSource V k j z z = 0 := by
  have hn (a b : Fin 4) (hh : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
      defectAmplitude (windowDefect V k j) a b z = 0 := by
    rw [defectAmplitude, hf a b hh, map_zero]; rfl
  have casesxyz : (z = 1 ∧ ((2:Fin 4) = x ∧ (3:Fin 4) = y ∨ (2:Fin 4) = y ∧ (3:Fin 4) = x)) ∨
      (z = 2 ∧ ((1:Fin 4) = x ∧ (3:Fin 4) = y ∨ (1:Fin 4) = y ∧ (3:Fin 4) = x)) ∨
      (z = 3 ∧ ((1:Fin 4) = x ∧ (2:Fin 4) = y ∨ (1:Fin 4) = y ∧ (2:Fin 4) = x)) := by omega
  rcases casesxyz with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
    norm_num [intrinsicSource, sourceCoefficients, orientedDefectSource, planes,
      Fin.sum_univ_three, hn _ _ h]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 03 · TimeVector -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
## A common timelike line

The step action preserves the positive quadratic form pulled back from
the window by the injective tangent map. Metric compatibility supplies a
second invariant quadratic form of index one. Maximizing their quotient
gives a line preserved by all four transports, without any choices of
orientation or prior assumptions on the Pauli coordinates of the parent.

The norm sphere in the proof only picks representatives of nonzero rays.
The value maximized below has degree zero and is independent of their norm.
-/

private def hsSquare (F : EventPoint →ₗ[ℝ] WindowOperator) (x : EventPoint) : ℝ :=
  (pairing (F x) (F x)).re

private theorem hsSquare_pos {F : EventPoint →ₗ[ℝ] WindowOperator}
    (hF : Function.Injective F) {x : EventPoint} (hx : x ≠ 0) : 0 < hsSquare F x := by
  have hn : F x ≠ 0 := fun h => hx (hF (h.trans (map_zero F).symm))
  rw [hsSquare, pairing_self_eq_hsLength_sq, Complex.ofReal_re]
  exact pow_pos (hsLength_pos _ hn) 2

private theorem hsSquare_smul (F : EventPoint →ₗ[ℝ] WindowOperator)
    (a : ℝ) (x : EventPoint) : hsSquare F (a • x) = a^2 * hsSquare F x := by
  simp only [hsSquare, pairing, map_smul, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

private theorem interval_smul (a : ℝ) (x : EventPoint) :
    minkowskiInterval (a • x) = a^2 * minkowskiInterval x := by
  simp only [minkowskiInterval, Pi.smul_apply, smul_eq_mul]
  ring

private theorem interval_dot (x : EventPoint) :
    minkowskiInterval x = dotProduct x (minkowskiForm *ᵥ x) := by
  norm_num [minkowskiInterval, minkowskiForm, Matrix.mulVec, Matrix.diagonal_apply,
    dotProduct, Fin.sum_univ_four]
  ring

private theorem interval_preserved {A : EventMatrix}
    (hA : Aᵀ * minkowskiForm * A = minkowskiForm) (x : EventPoint) :
    minkowskiInterval (A *ᵥ x) = minkowskiInterval x := by
  rw [interval_dot, interval_dot]
  symm
  calc
    _ = x ⬝ᵥ (Aᵀ * minkowskiForm * A) *ᵥ x := by rw [hA]
    _ = _ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

private theorem hsSquare_parallelogram (F : EventPoint →ₗ[ℝ] WindowOperator)
    (x y : EventPoint) :
    hsSquare F (x+y) + hsSquare F (x-y) = 2 * (hsSquare F x + hsSquare F y) := by
  simp only [hsSquare, pairing, map_add, map_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  ring

private theorem interval_parallelogram (x y : EventPoint) :
    minkowskiInterval (x+y) + minkowskiInterval (x-y) =
    2 * (minkowskiInterval x + minkowskiInterval y) := by
  simp only [minkowskiInterval, Pi.add_apply, Pi.sub_apply]
  ring

/-- A positive optimal constant for the inequality between the two quadratic
forms, with a witness attaining it. Homogeneity extends the extremal
inequality on a compact sphere to the entire real tangent space. -/
private theorem best_ratio (F : EventPoint →ₗ[ℝ] WindowOperator)
    (hF : Function.Injective F) :
    ∃ (r : ℝ) (x : EventPoint), 0 < r ∧ 0 < minkowskiInterval x ∧
      minkowskiInterval x = r * hsSquare F x ∧
      ∀ y : EventPoint, minkowskiInterval y ≤ r * hsSquare F y := by
  let d : EventPoint → ℝ := fun v => minkowskiInterval v / hsSquare F v
  let S := Metric.sphere (0 : EventPoint) 1
  have hn {v : EventPoint} (hv : v ∈ S) : v ≠ 0 := by
    rintro rfl
    simp [S] at hv
  have hd : ContinuousOn d S := by
    have hc : Continuous (hsSquare F) := by
      have hf := F.continuous_of_finiteDimensional
      unfold hsSquare pairing
      fun_prop
    have hm : Continuous minkowskiInterval := by
      unfold minkowskiInterval
      fun_prop
    exact hm.continuousOn.div hc.continuousOn (fun _ hv => (hsSquare_pos hF (hn hv)).ne')
  have pointOnSphere {v : EventPoint} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let t : EventPoint := ![1,0,0,0]
  have mt : 0 < minkowskiInterval t := by norm_num [t, minkowskiInterval]
  have nt : t ≠ 0 := by
    intro he
    rw [he] at mt
    simp [minkowskiInterval] at mt
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : EventPoint) 1).exists_isMaxOn
    ⟨_,pointOnSphere nt⟩ hd
  have le (v : EventPoint) : minkowskiInterval v ≤ d x * hsSquare F v := by
    by_cases hv : v = 0
    · simp [hv, minkowskiInterval, hsSquare, pairing]
    have h := hm (pointOnSphere hv)
    change minkowskiInterval (‖v‖⁻¹ • v) / hsSquare F (‖v‖⁻¹ • v) ≤ d x at h
    rw [div_le_iff₀ (hsSquare_pos hF (hn (pointOnSphere hv))), interval_smul,
      hsSquare_smul, mul_left_comm (d x)] at h
    exact le_of_mul_le_mul_left h (by have := norm_pos_iff.mpr hv; positivity)
  have hx' := hsSquare_pos hF (hn hx)
  have hr : 0 < d x := pos_of_mul_pos_left (mt.trans_le (le t)) (hsSquare_pos hF nt).le
  have he : minkowskiInterval x = d x * hsSquare F x :=
    (div_mul_cancel₀ _ hx'.ne').symm
  exact ⟨d x,x,hr,he.symm ▸ mul_pos hr hx',he,le⟩

/-- Extremal vectors have one free coordinate. After matching their zeroth
coordinates, their difference is again extremal by the parallelogram law.
The zero-time hyperplane contains no nonzero such vector. -/
private theorem ratio_line {F : EventPoint →ₗ[ℝ] WindowOperator}
    (hF : Function.Injective F) (r : ℝ) (hr : 0 < r)
    (hmax : ∀ v : EventPoint, minkowskiInterval v ≤ r * hsSquare F v)
    (x y : EventPoint) (hx : minkowskiInterval x = r * hsSquare F x)
    (hy : minkowskiInterval y = r * hsSquare F y) (ht : x 0 = y 0) :
    x = y := by
  have extremal : minkowskiInterval (x-y) = r * hsSquare F (x-y) := by
    have h := congrArg (fun a : ℝ => r * a) (hsSquare_parallelogram F x y)
    linarith only [hmax (x+y), hmax (x-y), hx, hy, interval_parallelogram x y, h]
  by_contra he
  have hp : 0 < minkowskiInterval (x-y) := by
    rw [extremal]
    exact mul_pos hr (hsSquare_pos hF (sub_ne_zero.mpr he))
  have ht' : (x-y) 0 = 0 := sub_eq_zero.mpr ht
  rw [minkowskiInterval,ht'] at hp
  nlinarith only [hp, sq_nonneg ((x-y) 1), sq_nonneg ((x-y) 2), sq_nonneg ((x-y) 3)]

/-- The original unitary action on the image of the real tangent embedding
preserves the same positive form for every branch. -/
private theorem preserve_hs (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (μ : Fin 4) (v : EventPoint) :
    hsSquare (g.tangent k j) (g.transport k j μ *ᵥ v) = hsSquare (g.tangent k j) v := by
  rw [hsSquare, ← hg.step_action, pairing_act_unitary _
    (barred_unitary (childWindow_unitary V hV k j μ)), hsSquare]

/-- Common timelike direction at one parent. Normalization at the zeroth
component is possible by strict positivity of its Pauli determinant.
No time orientation of the four individual transports is assumed. -/
theorem common_time_vector (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) :
    ∃ u : EventPoint, u 0 = 1 ∧ 0 < minkowskiInterval u ∧
      (∀ μ ν, tangentCurvature g k j μ ν *ᵥ u = 0) ∧
      ∀ μ, g.transport k j μ *ᵥ u = u ∨ g.transport k j μ *ᵥ u = -u := by
  let F := g.tangent k j
  have hF : Function.Injective F := hg.tangent_injective k j
  obtain ⟨r,x,hr,hx,he,hmax⟩ := best_ratio F hF
  have h0 : x 0 ≠ 0 := by
    intro hz
    rw [minkowskiInterval, hz] at hx
    nlinarith only [hx, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  let u := (x 0)⁻¹ • x
  have ht : u 0 = 1 := inv_mul_cancel₀ h0
  have hu : 0 < minkowskiInterval u := by
    rw [show u = (x 0)⁻¹ • x from rfl, interval_smul]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero h0)) hx
  have hscale (a : ℝ) : minkowskiInterval (a • x) = r * hsSquare F (a • x) := by
    rw [interval_smul, hsSquare_smul, he, mul_left_comm]
  have fixed (μ : Fin 4) : g.transport k j μ *ᵥ u = u ∨ g.transport k j μ *ᵥ u = -u := by
    let y := g.transport k j μ *ᵥ u
    have hy : minkowskiInterval y = minkowskiInterval u :=
      interval_preserved (hg.metric_compatible k j μ) u
    have hY : minkowskiInterval y = r * hsSquare F y := by
      rw [hy]
      change minkowskiInterval u = r * hsSquare (g.tangent k j) (g.transport k j μ *ᵥ u)
      rw [preserve_hs V hV g hg]
      exact hscale _
    have hline : y = y 0 • u := by
      apply ratio_line hF r hr hmax _ _ hY
      · unfold u
        rw [smul_smul]
        exact hscale _
      · simp only [Pi.smul_apply, ht, smul_eq_mul, mul_one]
    have hsq : (y 0)^2 = 1^2 := by
      have hqm := congrArg minkowskiInterval hline
      rw [hy,interval_smul (y 0) u] at hqm
      exact mul_right_cancel₀ hu.ne' (by simpa only [one_pow, one_mul] using hqm.symm)
    change y = u ∨ y = -u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
    · exact Or.inl (by simpa only [hp,one_smul] using hline)
    · exact Or.inr (by simpa only [hn,neg_smul,one_smul] using hline)
  refine ⟨u,ht,hu,?_,fixed⟩
  intro μ ν
  rw [tangentCurvature, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases fixed μ with hp|hp <;> rcases fixed ν with hq|hq <;>
    simp only [hp,hq,Matrix.mulVec_neg,neg_neg,sub_self]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 04 · RicciPlane -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# A curvature tensor with a common timelike nullity direction

All indices in this file are intrinsic Pauli-frame indices. The input
curvature has its first index lowered by diag(1,−1,−1,−1). In particular
the Ricci contraction puts a minus sign on each spatial contribution.

The proof avoids a change of basis to a frame where the nullity direction
is the temporal basis vector. It eliminates the temporal components using
the nullity equation and cancels the nonzero scalar 1 − (u z)².
-/

/-- The oriented area form in the two spatial axes x and y. -/
def spatialArea (x y a b : Fin 4) : ℝ :=
  (if a = x ∧ b = y then 1 else 0) - (if a = y ∧ b = x then 1 else 0)

/-- Contraction in the first and third slots preserves nullity in the second. -/
theorem ricci_kernel (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (u : EventPoint)
    (hk : ∀ a c d, (∑ b, C a b c d * u b) = 0) (d : Fin 4) :
    (∑ b, (∑ a : Fin 4, (if a = 0 then (1:ℝ) else -1) * C a b a d) * u b) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.mul_sum, hk, mul_zero]

private theorem axes_complete (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a : Fin 4) :
    a = 0 ∨ a = x ∨ a = y ∨ a = z := by
  omega

private theorem axes_sum (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + f x + f y + f z := by
  let p : Fin 4 → Fin 4 := ![0,x,y,z]
  have hi : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [p,hx,hy,hz,hxy,hxz,hyz,hx.symm,hy.symm,hz.symm,hxy.symm,hxz.symm,hyz.symm] at *
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_four]
  rfl

/-- An alternating form whose temporal and z columns vanish is a multiple of
the oriented xy area. The temporal column is inferred from nullity. -/
private theorem spatial_form (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (w : ℝ) (F : Fin 4 → Fin 4 → ℝ) (hs : ∀ a b, F a b = -F b a)
    (ht : ∀ a, F a 0 = -F a z * w) (hfx : F x z = 0) (hfy : F y z = 0)
    (a b : Fin 4) : F a b = F x y * spatialArea x y a b := by
  have hd (i) : F i i = 0 := by linarith only [hs i i]
  have hZ (i) : F i z = 0 := by
    rcases axes_complete x y z hx hy hz hxy hxz hyz i with rfl|rfl|rfl|rfl
    · rw [hs, ht, hd]; ring
    · exact hfx
    · exact hfy
    · exact hd _
  have hT (i) : F i 0 = 0 := by rw [ht, hZ]; ring
  have hz' (i) : F z i = 0 := by rw [hs, hZ, neg_zero]
  have ht' (i) : F 0 i = 0 := by rw [hs, hT, neg_zero]
  have ha := axes_complete x y z hx hy hz hxy hxz hyz a
  have hb := axes_complete x y z hx hy hz hxy hxz hyz b
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    rw [ha,hb] <;>
    simp [spatialArea, hT, ht', hZ, hz', hs y x, hd, hx.symm, hy.symm, hxz.symm,
      hyz.symm, hxy, hxy.symm]

/-- The spatial Ricci diagonal and timelike nullity determine the entire
curvature tensor. In particular all commutators outside the xy plane vanish. -/
theorem ricci_plane (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ℝ)
    (u : EventPoint) (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : RiemannSymmetries C)
    (hr : ∀ b d, (∑ a : Fin 4, (if a = 0 then (1:ℝ) else -1) * C a b a d) =
      if b = d ∧ (b = x ∨ b = y) then -s else 0)
    (hu : u 0 = 1) (ux : u x = 0) (uy : u y = 0) (ht : 1 - (u z)^2 ≠ 0)
    (hk : ∀ a c d, (∑ b, C a b c d * u b) = 0) (a b c d : Fin 4) :
    C a b c d = s * spatialArea x y a b * spatialArea x y c d := by
  obtain ⟨sk,sk',symm,_⟩ := hs
  have d₁ (i j k) : C i i j k = 0 := by linarith only [sk i i j k]
  have d₂ (i j k) : C i j k k = 0 := by linarith only [sk' i j k k]
  have flip (i j k l) : C i j k l = C j i l k := by rw [sk, sk' j i k l, neg_neg]
  -- Only the z component of u besides u₀ can be nonzero.
  have h₀ (i k l) : C i 0 k l = -C i z k l * u z := by
    have h := hk i k l
    rw [axes_sum x y z hx hy hz hxy hxz hyz, hu, ux, uy] at h
    linarith only [h]
  have t₀ (i j) : C 0 i 0 j = (u z)^2 * C z i z j := by
    rw [flip, h₀, symm i z j 0, h₀, symm j z i z, flip i z j z]
    ring
  -- Eliminate the temporal summand in each of the six Ricci equations.
  have red (i j) :
      -(1 - (u z)^2) * C z i z j - C x i x j - C y i y j =
      if i = j ∧ (i = x ∨ i = y) then -s else 0 := by
    have h := hr i j
    rw [axes_sum x y z hx hy hz hxy hxz hyz, t₀] at h
    simp only [hx, hy, hz, ite_true, ite_false] at h
    linarith only [h]
  have xx := red x x
  have yy := red y y
  have zz := red z z
  have xy := red x y
  have xz := red x z
  have yz := red y z
  simp only [d₁,d₂,flip y x y x, flip x z x z, flip y z y z, hxz.symm,hyz.symm,
    hxy,hxz,hyz, and_true, true_and, or_true, true_or, or_self,
    ite_true, ite_false, mul_zero, sub_zero] at xx yy zz xy xz yz
  have zxzx : C z x z x = 0 := by
    apply (mul_eq_zero.mp (show (1 - (u z)^2) * C z x z x = 0 by
      linear_combination (-1/2)*xx + (1/2)*yy - ((1 - (u z)^2)/2)*zz)).resolve_left ht
  have zyzy : C z y z y = 0 := by linarith only [zz, zxzx]
  have xyxy : C x y x y = s := by rw [zxzx, mul_zero] at xx; linarith only [xx]
  have zxzy : C z x z y = 0 := by
    apply (mul_eq_zero.mp (show (1 - (u z)^2) * C z x z y = 0 by
      linarith only [xy])).resolve_left ht
  have xzxy : C x z x y = 0 := by rw [symm]; linarith only [yz]
  have yzxy : C y z x y = 0 := by rw [symm, sk]; linarith only [xz]
  -- The three independent spatial entries determine each antisymmetric pair.
  have form (i j) (fx : C i j x z = 0) (fy : C i j y z = 0) (p q) :
      C i j p q = C i j x y * spatialArea x y p q := by
    apply spatial_form x y z hx hy hz hxy hxz hyz (u z) (C i j) (sk' i j) _ fx fy
    intro r
    rw [symm, h₀, symm r z i j]
  have cx (p q) : C x z p q = 0 := by
    rw [form x z (by rw [flip, zxzx]) (by rw [flip, zxzy]), xzxy, zero_mul]
  have cy (p q) : C y z p q = 0 := by
    rw [form y z (by rw [symm, cx]) (by rw [flip, zyzy]), yzxy, zero_mul]
  rw [symm, form c d (by rw [symm, cx]) (by rw [symm, cy]), symm c d x y,
    form x y (by rw [symm, cx]) (by rw [symm, cy]), xyxy, mul_right_comm]


/-- A normalized common timelike vector has strictly subunit spatial
components, so each of the possible temporal eliminations is valid. -/
theorem timelike_component (u : EventPoint) (hu : u 0 = 1) (ht : 0 < minkowskiInterval u)
    (z : Fin 4) (hz : z ≠ 0) : 1 - (u z)^2 ≠ 0 := by
  rw [minkowskiInterval, hu] at ht
  fin_cases z
  · exact (hz rfl).elim
  · change 1 - (u 1)^2 ≠ 0; apply ne_of_gt; linarith only [ht, sq_nonneg (u 2), sq_nonneg (u 3)]
  · change 1 - (u 2)^2 ≠ 0; apply ne_of_gt; linarith only [ht, sq_nonneg (u 1), sq_nonneg (u 3)]
  · change 1 - (u 3)^2 ≠ 0; apply ne_of_gt; linarith only [ht, sq_nonneg (u 1), sq_nonneg (u 2)]

/-- The timelike direction is either exactly temporal or has a spatial
component on the single distinguished source axis z. The first possibility
has to be excluded by the window equations, not by the Ricci identities. -/
theorem ricci_axes (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ℝ)
    (u : EventPoint) (g : Fin 4 → ℝ) (hs : RiemannSymmetries C)
    (hr : ∀ b d, (∑ a : Fin 4, (if a = 0 then (1:ℝ) else -1) * C a b a d) =
      if b = d ∧ b ≠ 0 then g b - s else 0)
    (hu : u 0 = 1) (ht : 0 < minkowskiInterval u)
    (hk : ∀ a c d, (∑ b, C a b c d * u b) = 0)
    (hg : ∀ i, i ≠ 0 → 0 ≤ g i) (hgs : g 1 + g 2 + g 3 = s) (hp : 0 < s) :
    (u = Pi.single 0 1) ∨ ∃ x y z : Fin 4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ g x = 0 ∧ g y = 0 ∧ g z = s ∧
      ∀ a b c d, C a b c d = s * spatialArea x y a b * spatialArea x y c d := by
  have hcomponent (i : Fin 4) (hi : i ≠ 0) : (g i - s) * u i = 0 := by
    have h := ricci_kernel C u hk i
    rw [Finset.sum_eq_single i] at h
    · simpa only [hr i i, hi, ne_eq, not_false_eq_true, and_self, ite_true] using h
    · intro j _ hj
      rw [hr, ite_eq_right (fun e => hj e.1), zero_mul]
    · simp
  by_cases hzero : ∀ i, i ≠ 0 → u i = 0
  · left
    funext i
    by_cases hi : i = 0
    · subst i
      simpa using hu
    · simpa [Pi.single_apply, hi] using hzero i hi
  right
  push Not at hzero
  obtain ⟨z,hz,uz⟩ := hzero
  have gz : g z = s := sub_eq_zero.mp ((mul_eq_zero.mp (hcomponent z hz)).resolve_right uz)
  have pick : ∀ i : Fin 4, i ≠ 0 → ∃ x y : Fin 4,
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ≠ i ∧ y ≠ i := by decide
  obtain ⟨x,y,hx,hy,hxy,hxz,hyz⟩ := pick z hz
  have hsum := axes_sum x y z hx hy hz hxy hxz hyz g
  rw [Fin.sum_univ_four] at hsum
  have gx : g x = 0 := by linarith only [hsum,hgs,gz,hg x hx,hg y hy]
  have gy : g y = 0 := by linarith only [hsum,hgs,gz,hg x hx,hg y hy]
  have ux : u x = 0 :=
    (mul_eq_zero.mp (hcomponent x hx)).resolve_left (by linarith only [gx,hp])
  have uy : u y = 0 :=
    (mul_eq_zero.mp (hcomponent y hy)).resolve_left (by linarith only [gy,hp])
  refine ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,gx,gy,gz,
    ricci_plane C s u x y z hx hy hz hxy hxz hyz hs ?_ hu ux uy
      (timelike_component u hu ht z hz) hk⟩
  intro b d
  rw [hr]
  rcases axes_complete x y z hx hy hz hxy hxz hyz b with hb|hb|hb|hb <;> rw [hb] <;>
    simp [gx,gy,gz,hx,hy,hx.symm,hy.symm,hxz.symm,hyz.symm]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 05 · NoMotion -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The stationary temporal axis and the source

If the common timelike line is exactly the temporal axis, conjugation
preserves the temporal projector. The possible negative sign on the
transport is excluded by trace preservation. Pauli translation then
forces every child to preserve all four Pauli lines, so all plaquettes
are identities. This rules out a positive source amplitude in this case.
-/

namespace NoMotion

private theorem trace_temporal : Matrix.trace (pauliLine 0) = 1 := by
  norm_num [pauliLine, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, vec, rawOuter, pauli,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Unitary conjugation cannot carry a projection of trace one to its negative. -/
theorem fixed (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (hT : ∀ μ, g.transport k j μ *ᵥ (Pi.single 0 (1:ℝ)) = Pi.single 0 1 ∨
      g.transport k j μ *ᵥ (Pi.single 0 (1:ℝ)) = -Pi.single 0 1) :
    ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 := by
  have ht : g.tangent k j (Pi.single 0 1) = pauliLine 0 := by
    rw [show (Pi.single 0 1 : EventPoint) = ![1,0,0,0] by
      funext a; fin_cases a <;> norm_num [Pi.single_apply]]
    exact hg.temporal_line k j
  intro μ
  have h := hg.step_action k j μ (Pi.single 0 1)
  rw [ht, barred_apply] at h
  rcases hT μ with hp | hn
  · rw [hp, ht] at h
    exact h
  · rw [hn, map_neg, ht] at h
    have htr := congrArg Matrix.trace h
    rw [adjointAction, Matrix.trace_mul_cycle,
      (childWindow_unitary V hV k j μ).1, Matrix.one_mul,
      Matrix.trace_neg, trace_temporal] at htr
    norm_num at htr

private theorem transported_commutation (A U P : WindowOperator) (ha : IsMatrixUnitary A)
    (h : U * P = P * U) :
    adjointAction A U * adjointAction A P = adjointAction A P * adjointAction A U := by
  let B : ChallengeIV.U4 := ⟨A, ha⟩
  change ChallengeIV.coordinates B U * ChallengeIV.coordinates B P =
    ChallengeIV.coordinates B P * ChallengeIV.coordinates B U
  rw [← ChallengeIV.coordinate_mul, ← ChallengeIV.coordinate_mul, h]

/-- Pauli translation acts on the child and its distinguished projector
together. Varying the translating label gives every projector for each child. -/
theorem all_lines (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
    (hfixed : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0)
    (μ a : Fin 4) :
    childWindow V k j μ * pauliLine a = pauliLine a * childWindow V k j μ := by
  have hc (ν : Fin 4) : childWindow V k j ν * pauliLine 0 = pauliLine 0 * childWindow V k j ν := by
    have h := congrArg (fun X : WindowOperator => X * childWindow V k j ν) (hfixed ν)
    dsimp only [adjointAction] at h
    rwa [Matrix.mul_assoc _ _ (childWindow V k j ν), (childWindow_unitary V hV k j ν).1,
      Matrix.mul_one] at h
  have ht (ν : Fin 4) : adjointAction (windowLeft a) (childWindow V k j ν) =
      childWindow V k j (ChallengeIV.pauliProductLabel a ν) := by
    rw [childWindow_source V hV, childWindow_source V hV]
    exact ChallengeIV.child_receiving _ a ν
  have hl : adjointAction (windowLeft a) (pauliLine 0) = pauliLine a := by
    have hl' : adjointAction (windowLeft a) (pauliLine 0) =
        pauliLine (ChallengeIV.pauliProductLabel a 0) := ChallengeIV.line_receiving a 0
    rwa [show ChallengeIV.pauliProductLabel a 0 = a by fin_cases a <;> rfl] at hl'
  have h := transported_commutation _ _ _ (windowLeft_unitary a)
    (hc (ChallengeIV.pauliProductLabel a μ))
  rwa [ht, hl, ChallengeIV.receiving_label_inverse] at h

/-- Commuting with every Pauli line means diagonal in their common basis. -/
theorem diagonal (U : WindowOperator) (hc : ∀ a, U * pauliLine a = pauliLine a * U) :
    markedPauliCoordinates U = Matrix.diagonal (fun a => markedPauliCoordinates U a a) := by
  ext a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq]
  have ht : markedPauliCoordinates (pauliLine b) = Matrix.single b b 1 :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine b
  have he := congrArg (fun M : WindowOperator => markedPauliCoordinates M a b) (hc b)
  simp only [map_mul,ht,Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne _ _ _ _ _ hab,
    mul_one] at he
  rwa [Matrix.diagonal_apply_ne _ hab]

theorem faces_one (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
    (hfixed : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0)
    (a b : Fin 4) : windowPlaquette V k j a b = 1 := by
  have he : childWindow V k j a * childWindow V k j b =
      childWindow V k j b * childWindow V k j a := by
    apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul,map_mul,diagonal _ (all_lines V hV k j hfixed a),
      diagonal _ (all_lines V hV k j hfixed b),
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  rw [windowPlaquette, plaquette, he, Matrix.mul_assoc _ _ (childWindow V k j a)ᴴ,
    (childWindow_unitary V hV k j a).2, Matrix.mul_one, (childWindow_unitary V hV k j b).2]

/-- For the implemented three-face source no contribution survives when
all four transports preserve the temporal line. -/
theorem source_zero (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
    (hfixed : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0) :
    intrinsicSource V k j 0 0 = 0 := by
  have hd (a b : Fin 4) (X : WindowOperator) : act (windowDefect V k j a b) X = 0 := by
    change act (barred (windowPlaquette V k j a b) - 1) X = 0
    rw [act_sub, act_one, barred_apply, faces_one V hV k j hfixed]
    simp [adjointAction]
  simp [intrinsicSource, sourceCoefficients, SpatialDefectSource.orientedDefectSource,
    SpatialDefectSource.defectAmplitude, hd]

end NoMotion
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 06 · PlaneAssembly -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Identifying the noncommuting pair of directions

At a fixed history, use the common timelike direction, the field identity
and the implemented source. The temporal direction cannot be invariant if
the scalar and the corresponding source amplitude are nonzero. The other
case of the Ricci analysis singles out one plane, without choosing which
spatial labels occur in it.
-/

/-- The intrinsic curvature is supported on a single spatial plane.
Raising the first spatial index reverses its sign, giving the displayed
generator in the tangent representation. -/
theorem active_plane (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hp : 0 < R) (hr : leafScalar g k j 0 () = R)
    (ht : intrinsicSource V k j 0 0 = -R / 2) :
    ∃ x y z : Fin 4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      intrinsicSource V k j x x = 0 ∧ intrinsicSource V k j y y = 0 ∧
      intrinsicSource V k j z z = R/2 ∧
      (∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
        g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ) ∧
      tangentCurvature g k j x y = Matrix.single y x (R/2) - Matrix.single x y (R/2) := by
  obtain ⟨u,hu,hu_pos,hk,hT⟩ := common_time_vector V hV g hg k j
  have hkin (a c d : Fin 4) : (∑ b, intrinsicLoweredRiemann g k j a b c d * u b) = 0 := by
    simp only [intrinsicLoweredRiemann, mul_assoc, ← Finset.mul_sum]
    change minkowskiForm a a * (tangentCurvature g k j c d *ᵥ u) a = 0
    rw [hk]; simp
  have hsum : intrinsicSource V k j 1 1 + intrinsicSource V k j 2 2 +
      intrinsicSource V k j 3 3 = R/2 := by
    rw [(source_structure V k j).2.2, ht]
    ring
  rcases ricci_axes (intrinsicLoweredRiemann g k j) (R/2) u (fun i => intrinsicSource V k j i i)
      (intrinsic_symmetry V g hg k j) (intrinsic_contraction V g hg hf k j R hr ht)
      hu hu_pos hkin (source_structure V k j).2.1 hsum (by linarith only [hp]) with
      h0 | ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hgx,hgy,hgz,hcurv⟩
  · subst u
    have hz := NoMotion.source_zero V hV k j (NoMotion.fixed V hV g hg k j hT)
    exfalso
    linarith only [ht,hz,hp]
  · refine ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hgx,hgy,hgz,?_,?_⟩
    · intro μ hμx hμy ν
      apply sub_eq_zero.mp
      change tangentCurvature g k j μ ν = 0
      ext a b
      have hh := hcurv a b μ ν
      rw [intrinsicLoweredRiemann, intrinsic_sign,
        show spatialArea x y μ ν = 0 by simp [spatialArea,hμx,hμy], mul_zero] at hh
      rw [Matrix.zero_apply]
      exact (mul_eq_zero.mp hh).resolve_left (by split <;> norm_num)
    · ext a b
      have hh := hcurv a b x y
      rw [intrinsicLoweredRiemann, intrinsic_sign,
        show spatialArea x y x y = 1 by simp [spatialArea,hxy],mul_one] at hh
      rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
      by_cases h0 : a = 0
      · subst a
        simp [spatialArea,hx.symm,hy.symm,hx,hy] at hh ⊢
        exact hh
      rw [ite_eq_right h0,neg_one_mul] at hh
      unfold spatialArea at hh
      simp only [eq_comm (a := x), eq_comm (a := y)]
      split_ifs at hh ⊢ <;> linarith only [hh]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 07 · TraceInput -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! ## The temporal source entry follows from the scalar

This calculation uses the three-face source of the solution, whose
spatial entries sum to the negative of the temporal entry. It applies
before restricting the parent windows to the spatial-exchange family.
-/

private theorem contraction_diagonal (A : EventMatrix) :
    (minkowskiForm⁻¹ * Aᵀ).trace = A 0 0 - A 1 1 - A 2 2 - A 3 3 := by
  have hm : minkowskiForm⁻¹ = minkowskiForm := by
    apply Matrix.inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [minkowskiForm, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal_apply, Matrix.one_apply]
  rw [hm]
  norm_num [minkowskiForm, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    Fin.sum_univ_four, Matrix.transpose_apply]
  ring

/-- Contract the field equation in the intrinsic basis. The left side
has trace −R against the inverse metric and the right side has twice
its temporal coefficient. Thus no extra source entry is postulated. -/
theorem source_tt_of_scalar (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hr : leafScalar g k j 0 () = R) :
    intrinsicSource V k j 0 0 = -R / 2 := by
  have he := (leaf_source_iff_branch_source g hg.nondegenerate (intrinsicSource V)
    sourceNormalization).mp hf.2 k j
  have hh := leafScalar_intrinsic g k j 0 () (hg.nondegenerate k j 0 ())
  rw [hr] at hh
  change R = (minkowskiForm⁻¹ * (intrinsicRicci g k j)ᵀ).trace at hh
  dsimp only at he
  rw [← hh, ArcFamily.sourceNormalization_eq_one, one_smul] at he
  rw [contraction_diagonal] at hh
  have hc (i : Fin 4) :
      intrinsicRicci g k j i i - R/2 * (if i = 0 then (1:ℝ) else -1) =
        intrinsicSource V k j i i := by
    rw [← intrinsic_sign]
    exact congrArg (fun D : EventMatrix => D i i) he
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  norm_num at h0 h1 h2 h3
  linarith only [h0, h1, h2, h3, hh, (source_structure V k j).2.2]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 08 · InvariantPlane -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
## The curvature kernel is an invariant plane

This proof works in the original four-dimensional tangent coordinates.
The only nonzero curvature face exchanges two spatial indices with a sign.
Its kernel is spanned by the temporal coordinate and the third spatial
coordinate. We prove that even the two transports which form this
commutator preserve its kernel. In particular no extra assumption about
an invariant plane or a preferred spatial labelling is required.

For the two transports A and B write X = AB, Y = BA. Use the Minkowski
adjoint ♯. Since D = X − Y is skew for this adjoint, X and Y have the
same symmetric part. The square of X − X♯ commutes with both A and B.
We will distinguish its two invariant planes by the signs of its
eigenvalues.
-/

namespace PlaneProof

private def signAt (i : Fin 4) : ℝ := if i = 0 then 1 else -1

private lemma form_diag : minkowskiForm = Matrix.diagonal signAt := by
  unfold minkowskiForm
  congr 1
  funext i
  fin_cases i <;> norm_num [signAt]

private lemma form_sq : minkowskiForm * minkowskiForm = 1 := by
  rw [form_diag, Matrix.diagonal_mul_diagonal]
  have h : (fun i => signAt i * signAt i) = fun _ => (1 : ℝ) := by
    funext i
    unfold signAt
    split <;> norm_num
  rw [h, Matrix.diagonal_one]

/-- The adjoint for the given event form. It is an inverse on a compatible transport. -/
private def sharp (A : EventMatrix) := minkowskiForm * Aᵀ * minkowskiForm

private lemma sharp_entry (A : EventMatrix) (i j : Fin 4) :
    sharp A i j = signAt i * A j i * signAt j := by
  rw [sharp, form_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]

private lemma sharp_mul (A B : EventMatrix) : sharp (A * B) = sharp B * sharp A := by
  unfold sharp
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc minkowskiForm minkowskiForm, form_sq, Matrix.one_mul]

private lemma sharp_sub (A B : EventMatrix) : sharp (A - B) = sharp A - sharp B := by
  rw [sharp, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  rfl

private lemma sharp_twice (A : EventMatrix) : sharp (sharp A) = A := by
  ext i j
  rw [sharp_entry, sharp_entry]
  unfold signAt
  split_ifs <;> ring

private lemma sharp_inv {A : EventMatrix} (ha : Aᵀ * minkowskiForm * A = minkowskiForm) :
    sharp A * A = 1 ∧ A * sharp A = 1 := by
  have h : sharp A * A = 1 := by
    rw [sharp, Matrix.mul_assoc minkowskiForm Aᵀ, Matrix.mul_assoc, ha, form_sq]
  exact ⟨h,mul_eq_one_comm.mp h⟩

private lemma product_iso {A B : EventMatrix}
    (ha : Aᵀ * minkowskiForm * A = minkowskiForm)
    (hb : Bᵀ * minkowskiForm * B = minkowskiForm) :
    (A * B)ᵀ * minkowskiForm * (A * B) = minkowskiForm := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc minkowskiForm,
    ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, ha, ← Matrix.mul_assoc, hb]

/-- Orthogonality identifies the square of the skew part from the symmetric part. -/
private lemma skew_sq {X : EventMatrix} (h : Xᵀ * minkowskiForm * X = minkowskiForm) :
    (X - sharp X) * (X - sharp X) =
      (X + sharp X) * (X + sharp X) - 1 - 1 - 1 - 1 := by
  obtain ⟨hl,hr⟩ := sharp_inv h
  rw [sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add, hl, hr]
  abel

private lemma symmetric_comm {A B : EventMatrix}
    (ha : Aᵀ * minkowskiForm * A = minkowskiForm)
    (hs : A*B + sharp (A*B) = B*A + sharp (B*A)) :
    Commute A (A*B + sharp (A*B)) := by
  obtain ⟨hl,hr⟩ := sharp_inv ha
  change A * (A*B + sharp (A*B)) = (A*B + sharp (A*B)) * A
  calc
    _ = A * (B*A + sharp (B*A)) := by rw [hs]
    _ = _ := by
      rw [mul_add, add_mul, sharp_mul, sharp_mul, ← mul_assoc A (sharp A), hr,
        one_mul, mul_assoc (sharp B), hl, mul_one, mul_assoc]

private lemma skew_comm {A B : EventMatrix}
    (ha : Aᵀ * minkowskiForm * A = minkowskiForm)
    (hb : Bᵀ * minkowskiForm * B = minkowskiForm)
    (hs : A*B + sharp (A*B) = B*A + sharp (B*A)) :
    Commute A ((A*B - sharp (A*B)) * (A*B - sharp (A*B))) ∧
    Commute B ((A*B - sharp (A*B)) * (A*B - sharp (A*B))) := by
  rw [skew_sq (product_iso ha hb)]
  have hA := symmetric_comm ha hs
  have hB := symmetric_comm hb hs.symm
  rw [← hs] at hB
  constructor
  · exact ((((hA.mul_right hA).sub_right (Commute.one_right A)).sub_right
       (Commute.one_right A)).sub_right (Commute.one_right A)).sub_right (Commute.one_right A)
  · exact ((((hB.mul_right hB).sub_right (Commute.one_right B)).sub_right
       (Commute.one_right B)).sub_right (Commute.one_right B)).sub_right (Commute.one_right B)

/-- J is the average of the two skew parts. They are J + D and J − D.
Equality of their squares makes J anticommute with D. -/
private lemma anti {X Y : EventMatrix}
    (hx : Xᵀ * minkowskiForm * X = minkowskiForm)
    (hy : Yᵀ * minkowskiForm * Y = minkowskiForm)
    (hs : X + sharp X = Y + sharp Y) :
    let J := Y - sharp X
    let D := X - Y
    sharp J = -J ∧ J * D + D * J = 0 := by
  intro J D
  have h1 : J + D = X - sharp X := by unfold J D; abel
  have h2 : J - D = Y - sharp Y := by
    have hh : sharp Y = X + sharp X - Y := by rw [hs]; abel
    unfold J D
    rw [hh]
    abel
  constructor
  · unfold J
    rw [sharp_sub, sharp_twice, show sharp Y = X + sharp X - Y by rw [hs]; abel]
    abel
  · have he : (J + D) * (J + D) = (J - D) * (J - D) := by
      rw [h1, h2, skew_sq hx, skew_sq hy, hs]
    rw [add_mul, mul_add, mul_add, sub_mul J D (J - D), mul_sub J J D, mul_sub D J D] at he
    ext i j
    have hi := congrArg (fun M : EventMatrix => M i j) he
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hi ⊢
    linarith

private def rot (x y : Fin 4) (s : ℝ) : EventMatrix :=
  Matrix.single y x s - Matrix.single x y s

private def boost (z : Fin 4) (p : ℝ) : EventMatrix :=
  Matrix.single 0 z p + Matrix.single z 0 p

private lemma rot_sharp (x y : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) :
    sharp (rot x y s) = -rot x y s := by
  have he (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) :
      sharp (Matrix.single a b s) = Matrix.single b a s := by
    ext i j
    rw [sharp_entry, Matrix.single_apply, Matrix.single_apply]
    by_cases h : a = j ∧ b = i
    · rcases h with ⟨rfl, rfl⟩
      simp [signAt, ha, hb]
    · rw [ite_eq_right h, ite_eq_right (mt And.symm h), mul_zero, zero_mul]
  rw [rot, sharp_sub, he y x hy hx, he x y hx hy, neg_sub]

private lemma block_form (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (s : ℝ) (hs : s ≠ 0) (J : EventMatrix)
    (hJ : sharp J = -J) (hd : J * rot x y s + rot x y s * J = 0) :
    J = boost z (J z 0) := by
  have adj (i j : Fin 4) : signAt i * J j i * signAt j = - J i j := by
    rw [← sharp_entry, hJ, Matrix.neg_apply]
  have diag (i : Fin 4) : J i i = 0 := by
    have hi := adj i i
    unfold signAt at hi
    split at hi <;> linarith
  have hxy' : J x y = 0 := by
    have h := congrArg (fun M : EventMatrix => M x x) hd
    simp only [rot, mul_sub, sub_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ hxy, Matrix.single_mul_apply_of_ne _ _ _ _ _ hxy] at h
    have h' := adj x y
    simp [signAt, hx, hy] at h'
    apply (mul_eq_zero.mp (show J x y * s = 0 from by linarith [congrArg (fun a => a*s) h'])).resolve_right hs
  have hrow (i : Fin 4) (hix : i ≠ x) (hiy : i ≠ y) : J i x = 0 ∧ J i y = 0 := by
    have h₁ := congrArg (fun M : EventMatrix => M i y) hd
    have h₂ := congrArg (fun M : EventMatrix => M i x) hd
    simp only [rot, mul_sub, sub_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.mul_single_apply_same,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ hxy, Matrix.mul_single_apply_of_ne _ _ _ _ _ hxy.symm,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ hix,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ hiy] at h₁ h₂
    simp [hs] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have symm0 (i j : Fin 4) (h : J i j = 0) : J j i = 0 := by
    have h' := adj j i
    simpa [h] using h'.symm
  obtain ⟨h0x,h0y⟩ := hrow 0 hx.symm hy.symm
  obtain ⟨hzx,hzy⟩ := hrow z hxz.symm hyz.symm
  have h0z : J 0 z = J z 0 := by
    have h := adj 0 z
    simp [signAt, hz] at h
    linarith
  have cases4 (i : Fin 4) : i = 0 ∨ i = x ∨ i = y ∨ i = z := by omega
  ext i j
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    simp [boost, diag, hz, hx.symm, hy.symm,
      hz.symm, hxz.symm, hyz.symm, h0x,h0y,hzx,hzy,hxy',h0z,
      symm0 _ _ h0x, symm0 _ _ h0y, symm0 _ _ hzx, symm0 _ _ hzy, symm0 _ _ hxy']

/-- The square has sign −s² on the spatial pair and p² on its kernel.
The two signs are distinct because the face is nonzero. -/
private lemma identify_plane (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (s : ℝ) (hs : s ≠ 0) (p : ℝ)
    (v : EventPoint) :
    let R := boost z p + rot x y s
    (R * R) *ᵥ v = (p ^ 2) • v ↔ v x = 0 ∧ v y = 0 := by
  intro R
  have t0 (w : EventPoint) : (R *ᵥ w) 0 = p * w z := by
    simp [R, boost, rot, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec,
      hx.symm, hy.symm, hz.symm]
  have tz (w : EventPoint) : (R *ᵥ w) z = p * w 0 := by
    simp [R, boost, rot, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec,
      hxz.symm, hyz.symm, hz]
  have tx (w : EventPoint) : (R *ᵥ w) x = -(s * w y) := by
    simp [R, boost, rot, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec,
      hx, hxy, hxz]
  have ty (w : EventPoint) : (R *ᵥ w) y = s * w x := by
    simp [R, boost, rot, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec,
      hy, hxy.symm, hyz]
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hpos : p^2 + s^2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg p)
      (sq_pos_of_ne_zero hs)).ne'
    have h1 := congrFun h x
    have h2 := congrFun h y
    rw [tx, ty, Pi.smul_apply, smul_eq_mul] at h1
    rw [ty, tx, Pi.smul_apply, smul_eq_mul] at h2
    exact ⟨(mul_eq_zero.mp (show (p^2+s^2)*v x = 0 by linarith)).resolve_left hpos,
           (mul_eq_zero.mp (show (p^2+s^2)*v y = 0 by linarith)).resolve_left hpos⟩
  · rintro ⟨vx,vy⟩
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    have h : i = 0 ∨ i = x ∨ i = y ∨ i = z := by omega
    rcases h with rfl|rfl|rfl|rfl
    · rw [t0,tz]; ring
    · rw [tx,ty,vx]; ring
    · rw [ty,tx,vy]; ring
    · rw [tz,t0]; ring

/-- A transport commuting with both generators commutes with the skew square. -/
private lemma central_skew {X U : EventMatrix}
    (h : Xᵀ * minkowskiForm * X = minkowskiForm) (hu : Commute U X) :
    Commute U ((X - sharp X) * (X - sharp X)) := by
  have h' : Commute U (sharp X) := by
    obtain ⟨hl,hr⟩ := sharp_inv h
    calc
      U * sharp X = sharp X * X * U * sharp X := by rw [hl,one_mul]
      _ = sharp X * U := by
        rw [mul_assoc (sharp X) X, ← hu.eq, ← mul_assoc, mul_assoc, hr, mul_one]
  exact (hu.sub_right h').mul_right (hu.sub_right h')

end PlaneProof

open PlaneProof in
/-- Suppose the only noncommuting pair is x,y and the tangent curvature
on that face is a rotation generator of magnitude s ≠ 0. Then every
branch transport leaves the t,z plane invariant. The labels x,y,z may be
any ordering of the three spatial Pauli labels. -/
theorem invariantPlane (T : Fin 4 → EventMatrix) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (s : ℝ) (hs : s ≠ 0) (hm : ∀ μ, (T μ)ᵀ * minkowskiForm * T μ = minkowskiForm)
    (hd : T x * T y - T y * T x = Matrix.single y x s - Matrix.single x y s)
    (hc : ∀ μ, μ ≠ x → μ ≠ y → ∀ ν, T μ * T ν = T ν * T μ)
    (μ : Fin 4) (v : EventPoint) (vx : v x = 0) (vy : v y = 0) :
    (T μ *ᵥ v) x = 0 ∧ (T μ *ᵥ v) y = 0 := by
  let X := T x * T y
  let Y := T y * T x
  have hX := product_iso (hm x) (hm y)
  have hY := product_iso (hm y) (hm x)
  have hd' : X - Y = rot x y s := hd
  have he : X + sharp X = Y + sharp Y := by
    have he' : sharp X - sharp Y = -(X-Y) := by
      rw [← sharp_sub, hd', rot_sharp x y hx hy]
    calc
      _ = (X - Y + (sharp X - sharp Y)) + (Y + sharp Y) := by abel
      _ = _ := by rw [he', add_neg_cancel, zero_add]
  have ht : Commute (T μ) ((X - sharp X) * (X - sharp X)) := by
    by_cases hμx : μ = x
    · subst μ; exact (skew_comm (hm x) (hm y) he).1
    by_cases hμy : μ = y
    · subst μ; exact (skew_comm (hm x) (hm y) he).2
    have h (ν : Fin 4) : Commute (T μ) (T ν) := hc μ hμx hμy ν
    exact central_skew hX ((h x).mul_right (h y))
  let J := Y - sharp X
  let p := J z 0
  have hr : X - sharp X = boost z p + rot x y s := by
    have ⟨hj,ha⟩ := anti hX hY he
    change J * (X - Y) + (X - Y) * J = 0 at ha
    rw [hd'] at ha
    have hb : J = boost z p := block_form x y z hx hy hz hxy hxz hyz s hs J hj ha
    rw [← hb, ← hd']
    unfold J
    abel
  rw [hr] at ht
  have key := identify_plane x y z hx hy hz hxy hxz hyz s hs p
  apply (key (T μ *ᵥ v)).mp
  rw [Matrix.mulVec_mulVec, ← ht.eq, ← Matrix.mulVec_mulVec,
    (key v).mpr ⟨vx,vy⟩, Matrix.mulVec_smul]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 09 · Orbit -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# The two possible temporal rays in an invariant plane

The temporal action and the metric give two scalar equations for the
orbit of the temporal direction. The proof works before choosing any
ordering of the spatial matrix units. In particular it does not assume
that the parent is a permutation matrix or that the temporal ray is fixed.
-/

private def inAxisPlane (z : Fin 4) (v : EventPoint) : Prop :=
  ∀ i, i ≠ 0 → i ≠ z → v i = 0

private theorem plane_vector {z : Fin 4} (hz : z ≠ 0)
    (v : EventPoint) (hv : inAxisPlane z v) :
    v = v 0 • (Pi.single 0 1 : EventPoint) + v z • (Pi.single z 1 : EventPoint) := by
  funext i
  by_cases h : i = 0
  · simp [h, Ne.symm hz]
  by_cases h' : i = z
  · simp [h', hz]
  simp [h, h', hv i h h']

private theorem norm_in_plane {z : Fin 4} (hz : z ≠ 0) (v : EventPoint)
    (hv : inAxisPlane z v) : v ⬝ᵥ (minkowskiForm *ᵥ v) = v 0 ^ 2 - v z ^ 2 := by
  have he : v ⬝ᵥ (minkowskiForm *ᵥ v) = minkowskiInterval v := by
    norm_num [minkowskiForm, minkowskiInterval, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four]
    ring
  rw [he]
  fin_cases z
  · exact (hz rfl).elim
  · rw [minkowskiInterval, hv 2 (by decide) (by decide), hv 3 (by decide) (by decide)]
    norm_num
  · rw [minkowskiInterval, hv 1 (by decide) (by decide), hv 3 (by decide) (by decide)]
    norm_num
  · rw [minkowskiInterval, hv 1 (by decide) (by decide), hv 2 (by decide) (by decide)]
    norm_num

private theorem norm_preserved (A : EventMatrix)
    (hA : Aᵀ * minkowskiForm * A = minkowskiForm) (v : EventPoint) :
    (A *ᵥ v) ⬝ᵥ (minkowskiForm *ᵥ A *ᵥ v) = v ⬝ᵥ (minkowskiForm *ᵥ v) := by
  calc
    _ = v ⬝ᵥ (Aᵀ *ᵥ (minkowskiForm *ᵥ A *ᵥ v)) := by
      rw [Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]

private theorem trace_temporal : Matrix.trace (pauliLine 0) = 1 := by
  norm_num [pauliLine, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, vec, rawOuter, pauli,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem only_second_solution {x y x' y' a : ℝ}
    (h : x + y*a = 1) (h' : x' + y'*a = 1)
    (n : x^2-y^2 = 1) (n' : x'^2-y'^2 = 1) (hy : y ≠ 0) (hy' : y' ≠ 0) :
    x = x' ∧ y = y' := by
  have aux (u v : ℝ) (ht : u + v*a = 1) (hq : u^2-v^2 = 1) (hn : v ≠ 0) :
      (a^2-1)*v = 2*a := by
    apply mul_left_cancel₀ hn
    rw [show u = 1 - v*a by linarith] at hq
    linarith only [hq]
  have e := aux x y h n hy
  have e' := aux x' y' h' n' hy'
  have hne : a^2-1 ≠ 0 := by
    intro he
    rw [he,zero_mul] at e
    have ha : a = 0 := by linarith
    norm_num [ha] at he
  have hv := mul_left_cancel₀ hne (e.trans e'.symm)
  subst y'
  exact ⟨by linarith, rfl⟩

/-- The test is stated in tangent coordinates. Conjugation preserves
the trace of the temporal projector and the transport preserves its norm. -/
private def orbitTest (I : EventPoint →ₗ[ℝ] WindowOperator) (z : Fin 4)
    (v : EventPoint) : Prop :=
  inAxisPlane z v ∧ (Matrix.trace (I v)).re = 1 ∧ v ⬝ᵥ (minkowskiForm *ᵥ v) = 1

private theorem two_points (I : EventPoint →ₗ[ℝ] WindowOperator)
    (hI : I (Pi.single 0 1) = pauliLine 0) (z : Fin 4) (hz : z ≠ 0) :
    ∃ w, orbitTest I z w ∧ ∀ v, orbitTest I z v → v = Pi.single 0 1 ∨ v = w := by
  let t : EventPoint := Pi.single 0 1
  have ht : orbitTest I z t := by
    have h : inAxisPlane z t := by intro i hi _; simp [t, hi]
    refine ⟨h, ?_, ?_⟩
    · simp [t, hI, trace_temporal]
    · rw [norm_in_plane hz t h]
      simp [t, hz]
  let a := (Matrix.trace (I (Pi.single z 1))).re
  have identify (v : EventPoint) (hv : orbitTest I z v) :
      v 0 + v z*a = 1 ∧ v 0^2-v z^2 = 1 := by
    refine ⟨?_, (norm_in_plane hz v hv.1).symm.trans hv.2.2⟩
    have h := hv.2.1
    rw [plane_vector hz v hv.1, map_add, map_smul, map_smul, hI, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_temporal] at h
    simpa [a, Complex.real_smul] using h
  have nec (v : EventPoint) (hv : orbitTest I z v) (hne : v ≠ t) : v z ≠ 0 := by
    intro h
    have h0 : v 0 = 1 := by simpa [h] using (identify v hv).1
    apply hne
    rw [plane_vector hz v hv.1, h0, h]
    simp [t]
  by_cases hex : ∃ w, orbitTest I z w ∧ w ≠ t
  · obtain ⟨w, hw, hw'⟩ := hex
    refine ⟨w, hw, ?_⟩
    intro v hv
    by_cases hv' : v = t
    · exact Or.inl hv'
    right
    obtain ⟨e,f⟩ := only_second_solution (identify v hv).1 (identify w hw).1
      (identify v hv).2 (identify w hw).2 (nec v hv hv') (nec w hw hw')
    exact (plane_vector hz v hv.1).trans (by rw [e,f]; exact (plane_vector hz w hw.1).symm)
  · exact ⟨t, ht, fun v hv => Or.inl (by
      by_contra hn
      exact hex ⟨v,hv,hn⟩)⟩

private def actsOnPair (A P F : WindowOperator) : Prop :=
  (adjointAction A P = P ∧ adjointAction A F = F) ∨
  (adjointAction A P = F ∧ adjointAction A F = P)

private theorem pair_action {A P F : WindowOperator} (ha : IsMatrixUnitary A)
    (hp : adjointAction A P = P ∨ adjointAction A P = F)
    (hf : adjointAction A F = P ∨ adjointAction A F = F) : actsOnPair A P F := by
  have hinj : Function.Injective (adjointAction A) := by
    intro U V he
    have h := congrArg (adjointAction Aᴴ) he
    rw [adjointAction_mul, adjointAction_mul, ha.1] at h
    simpa [adjointAction] using h
  rcases hp with p | p <;> rcases hf with f | f
  · obtain rfl := hinj (p.trans f.symm)
    exact Or.inl ⟨p,p⟩
  · exact Or.inl ⟨p,f⟩
  · exact Or.inr ⟨p,f⟩
  · obtain rfl := hinj (p.trans f.symm)
    exact Or.inl ⟨p,p⟩

private theorem inverse_on_pair {A P F : WindowOperator} (ha : IsMatrixUnitary A)
    (hp : actsOnPair A P F) :
    adjointAction Aᴴ P = adjointAction A P ∧ adjointAction Aᴴ F = adjointAction A F := by
  have h (X Y : WindowOperator) (he : adjointAction A X = Y) : adjointAction Aᴴ Y = X := by
    rw [← he, adjointAction_mul, ha.1]
    simp [adjointAction]
  rcases hp with ⟨p,f⟩|⟨p,f⟩
  · rw [h _ _ p,h _ _ f,p,f]
    trivial
  · rw [h _ _ p,h _ _ f,p,f]
    trivial

/-- Both restrictions are permutations of a set of at most two elements.
The inverse acts by the same permutation, so the plaquette fixes both. -/
private theorem commutator_on_pair {A B P F : WindowOperator}
    (ha : IsMatrixUnitary A) (hb : IsMatrixUnitary B)
    (hp : actsOnPair A P F) (hq : actsOnPair B P F) :
    adjointAction (plaquette A B) P = P ∧ adjointAction (plaquette A B) F = F := by
  have ⟨ap,af⟩ := inverse_on_pair ha hp
  have ⟨bp,bf⟩ := inverse_on_pair hb hq
  simp only [plaquette, ← adjointAction_mul]
  rcases hp with ⟨p,f⟩|⟨p,f⟩ <;> rcases hq with ⟨q,g⟩|⟨q,g⟩ <;>
    simp only [ap,af,bp,bf,p,f,q,g,and_self]

/-- A transport-invariant temporal and spatial coordinate plane permits at
most two images of the temporal projector under the four child windows.
The plaquettes fix each image. The conclusion allows the one-ray case. -/
theorem two_ray_orbit (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g)
    (k : ℕ) (j : Word k) (z : Fin 4) (hz : z ≠ 0)
    (hK : ∀ (μ : Fin 4) (v : EventPoint), (∀ i, i ≠ 0 → i ≠ z → v i = 0) →
      ∀ i, i ≠ 0 → i ≠ z → (g.transport k j μ *ᵥ v) i = 0) :
    ∃ F : WindowOperator,
      (∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
        adjointAction (childWindow V k j μ) (pauliLine 0) = F) ∧
      (∀ μ ν, adjointAction (windowPlaquette V k j μ ν) (pauliLine 0) = pauliLine 0 ∧
        adjointAction (windowPlaquette V k j μ ν) F = F) := by
  let I := g.tangent k j
  let t : EventPoint := Pi.single 0 1
  have ht : I t = pauliLine 0 := by
    have e : t = ![1,0,0,0] := by
      funext i
      fin_cases i <;> norm_num [t,Pi.single_apply]
    rw [e]
    exact hg.temporal_line k j
  have htested : orbitTest I z t := by
    have h : inAxisPlane z t := by intro i hi _; simp [t,hi]
    refine ⟨h, ?_, ?_⟩
    · simp [ht, trace_temporal]
    · rw [norm_in_plane hz t h]
      simp [t, hz]
  obtain ⟨w, hw, htwo⟩ := two_points I ht z hz
  have hm (μ : Fin 4) (v : EventPoint) (hv : orbitTest I z v) :
      adjointAction (childWindow V k j μ) (I v) = pauliLine 0 ∨
        adjointAction (childWindow V k j μ) (I v) = I w := by
    have hs : adjointAction (childWindow V k j μ) (I v) = I (g.transport k j μ *ᵥ v) := by
      rw [← barred_apply]
      exact hg.step_action k j μ v
    have h : orbitTest I z (g.transport k j μ *ᵥ v) := by
      refine ⟨hK μ v hv.1, ?_, ?_⟩
      · rw [← hs, adjointAction, Matrix.trace_mul_cycle, (childWindow_unitary V hV k j μ).1,
          Matrix.one_mul]
        exact hv.2.1
      · exact (norm_preserved _ (hg.metric_compatible k j μ) v).trans hv.2.2
    rw [hs]
    rcases htwo _ h with hv'|hv'
    · exact Or.inl ((congrArg I hv').trans ht)
    · exact Or.inr (congrArg I hv')
  have hp (μ : Fin 4) := hm μ t htested
  simp only [ht] at hp
  have ha (μ : Fin 4) := pair_action (childWindow_unitary V hV k j μ) (hp μ) (hm μ w hw)
  exact ⟨I w, hp, fun μ ν => commutator_on_pair (childWindow_unitary V hV k j μ)
    (childWindow_unitary V hV k j ν) (ha μ) (ha ν)⟩

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 10 · PatternRays -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Comparing Pauli rays through two windows

The hypotheses about a ray concern conjugation on its projector. This is
weaker than fixing a vector. Keep the phase in the singled-out column.
The same calculation gives a diagonal quotient whenever two windows have
the same action on all Pauli rays. -/
namespace PatternRays

local notation "φ" => markedPauliCoordinates
local notation "E" => Matrix.single

theorem pauli_mark (i : Fin 4) : φ (pauliLine i) = E i i (1 : ℂ) :=
  BoundaryV2.boundaryInPauliCoordinates_pauliLine i

theorem pauli_injective : Function.Injective pauliLine := by
  intro i j he
  have h := congrArg (fun M : WindowOperator => φ M i i) he
  change φ (pauliLine i) i i = φ (pauliLine j) i i at h
  by_contra hn
  simp [pauli_mark, Ne.symm hn] at h

theorem inv_act {U : WindowOperator} (hu : IsMatrixUnitary U) (M : WindowOperator) :
    adjointAction Uᴴ (adjointAction U M) = M := by
  rw [adjointAction_mul, hu.1]
  simp [adjointAction]

theorem act_inv {U : WindowOperator} (hu : IsMatrixUnitary U) (M : WindowOperator) :
    adjointAction U (adjointAction Uᴴ M) = M := by
  rw [adjointAction_mul, hu.2]
  simp [adjointAction]

theorem line_product {M : WindowOperator} {i o : Fin 4} (hu : IsMatrixUnitary M)
    (h : adjointAction M (pauliLine i) = pauliLine o) :
    M * pauliLine i = pauliLine o * M := by
  rw [← h, adjointAction, Matrix.mul_assoc _ Mᴴ, hu.1, Matrix.mul_one]

/-- A conjugated ray specifies the entire corresponding column up to phase. -/
theorem phase_column {M : WindowOperator} {i o : Fin 4} (hu : IsMatrixUnitary M)
    (h : adjointAction M (pauliLine i) = pauliLine o) :
    φ M * E i i (1 : ℂ) = E o i (φ M o i) := by
  have he : pauliLine o * M * pauliLine i = M * pauliLine i := by
    rw [← line_product hu h, Matrix.mul_assoc, pauliLine_product, ite_eq_left rfl]
  have hp := congrArg φ he
  simp only [map_mul, pauli_mark, Matrix.single_mul_mul_single, one_mul, mul_one] at hp
  exact hp.symm

theorem phase_unit {M : WindowOperator} {i o : Fin 4} (hu : IsMatrixUnitary M)
    (h : adjointAction M (pauliLine i) = pauliLine o) :
    star (φ M o i) * φ M o i = 1 := by
  have he : (φ M * E i i (1 : ℂ))ᴴ * (φ M * E i i (1 : ℂ)) =
      E i i (1 : ℂ) := by
    have hφ : (φ M)ᴴ * φ M = 1 := by
      simpa only [map_mul, map_one, ← Matrix.star_eq_conjTranspose, map_star] using
        congrArg φ hu.1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (φ M), hφ, Matrix.one_mul, Matrix.single_mul_single_same,
      star_one,one_mul]
  rw [phase_column hu h, Matrix.conjTranspose_single, Matrix.single_mul_single_same] at he
  have he' := congrArg (fun A : Operator (Fin 4) => A i i) he
  simpa [Matrix.single_apply] using he'

theorem diagonal_of_fixes {M : WindowOperator} (hu : IsMatrixUnitary M)
    (h : ∀ i, adjointAction M (pauliLine i) = pauliLine i) :
    φ M = Matrix.diagonal (fun i => φ M i i) := by
  ext i j
  by_cases hn : i = j
  · subst i
    exact (Matrix.diagonal_apply_eq _ _).symm
  · have he := congrArg (fun A : Operator (Fin 4) => A i j) (phase_column hu (h j))
    rw [Matrix.diagonal_apply_ne _ hn]
    simpa only [Matrix.mul_single_apply_same,mul_one,Matrix.single_apply,
      Ne.symm hn, false_and, ite_false] using he

theorem quotients_commute {U V X Y : WindowOperator}
    (hu : IsMatrixUnitary U) (hv : IsMatrixUnitary V)
    (hx : IsMatrixUnitary X) (hy : IsMatrixUnitary Y)
    (h1 : ∀ i, adjointAction U (pauliLine i) = adjointAction V (pauliLine i))
    (h2 : ∀ i, adjointAction X (pauliLine i) = adjointAction Y (pauliLine i)) :
    (Vᴴ * U) * (Yᴴ * X) = (Yᴴ * X) * (Vᴴ * U) := by
  have hd : ∀ i, adjointAction (Vᴴ * U) (pauliLine i) = pauliLine i := by
    intro i
    rw [← adjointAction_mul, h1, inv_act hv]
  have hd' : ∀ i, adjointAction (Yᴴ * X) (pauliLine i) = pauliLine i := by
    intro i
    rw [← adjointAction_mul, h2, inv_act hy]
  apply markedPauliCoordinates.injective
  change φ ((Vᴴ * U) * (Yᴴ * X)) = φ ((Yᴴ * X) * (Vᴴ * U))
  rw [map_mul φ (Vᴴ * U), map_mul φ (Yᴴ * X), diagonal_of_fixes (matrixUnitary_mul (matrixUnitary_adjoint hv) hu) hd,
    diagonal_of_fixes (matrixUnitary_mul (matrixUnitary_adjoint hy) hx) hd',
    Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

/-- Two central denominators let us cancel commuting quotients on tangent space. -/
private theorem central_cancel (A B C D : EventMatrix)
    (hC : IsUnit C.det) (hD : IsUnit D.det)
    (hCB : C * B = B * C) (hDA : D * A = A * D) (hDC : D * C = C * D)
    (he : (C⁻¹ * A) * (D⁻¹ * B) = (D⁻¹ * B) * (C⁻¹ * A)) :
    A * B = B * A := by
  have e1 : (D * C) * (C⁻¹ * A * (D⁻¹ * B)) = A * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (D * C) C⁻¹ A, Matrix.mul_assoc D C C⁻¹,
      Matrix.mul_nonsing_inv _ hC, Matrix.mul_one, hDA,
      Matrix.mul_assoc A, ← Matrix.mul_assoc D, Matrix.mul_nonsing_inv _ hD, Matrix.one_mul]
  have e2 : (D * C) * (D⁻¹ * B * (C⁻¹ * A)) = B * A := by
    rw [hDC, ← Matrix.mul_assoc, ← Matrix.mul_assoc (C * D) D⁻¹ B, Matrix.mul_assoc C D D⁻¹,
      Matrix.mul_nonsing_inv _ hD, Matrix.mul_one, hCB,
      Matrix.mul_assoc B, ← Matrix.mul_assoc C, Matrix.mul_nonsing_inv _ hC, Matrix.one_mul]
  rw [← e1, he, e2]

theorem commuting_received (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (x y r s : Fin 4)
    (hr : ∀ ν, g.transport k j r * g.transport k j ν = g.transport k j ν * g.transport k j r)
    (hs : ∀ ν, g.transport k j s * g.transport k j ν = g.transport k j ν * g.transport k j s)
    (hx : ∀ i, adjointAction (childWindow V k j x) (pauliLine i) =
      adjointAction (childWindow V k j r) (pauliLine i))
    (hy : ∀ i, adjointAction (childWindow V k j y) (pauliLine i) =
      adjointAction (childWindow V k j s) (pauliLine i)) :
    g.transport k j x * g.transport k j y = g.transport k j y * g.transport k j x := by
  have h := childWindow_unitary V hV k j
  have eq := quotients_commute (h x) (h r) (h y) (h s) hx hy
  apply central_cancel _ _ (g.transport k j r) (g.transport k j s)
    (isUnit_iff_ne_zero.mpr (hg.step_invertible k j r))
    (isUnit_iff_ne_zero.mpr (hg.step_invertible k j s)) (hr y) (hs x) (hs r)
  apply Matrix.ext_of_mulVec_single
  intro i
  apply hg.tangent_injective k j
  have hc := congrArg (fun M => act (barred M) (g.tangent k j (Pi.single i 1))) eq
  simp only [← barred_mul, ← barred_adjoint, act_mul, hg.step_action,
    tangent_step_adjoint V hV g hg, Matrix.mulVec_mulVec] at hc
  simpa only [Matrix.mul_assoc] using hc

end PatternRays
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 11 · FaceTranslation -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Translation of ordered Pauli labels

Left Pauli multiplication permutes the four rays by the Klein four group.
The accompanying phases cancel in the adjoint action. The operator
coordinates here are Pauli labels, distinct from event coordinates.
-/
namespace FaceTranslation
open PatternRays
local notation "φ" => markedPauliCoordinates
local infixl:65 " ⊹ " => ChallengeIV.pauliProductLabel

private theorem right_zero : ∀ i : Fin 4, i ⊹ 0 = i := by decide
private theorem shift_pair : ∀ a i j : Fin 4, (a ⊹ j) = ((i ⊹ j) ⊹ (a ⊹ i)) := by decide
private theorem self_sum : ∀ i : Fin 4, i ⊹ i = 0 := by decide

private theorem entry_trace (U : WindowOperator) (i : Fin 4) :
    φ U i i = Matrix.trace (pauliLine i * U) := by
  have h := markedPauliCoordinates_pairing (pauliLine i) U
  simp only [pairing, show (pauliLine i)ᴴ = pauliLine i from BoundaryV2.pauliLine_selfadjoint i,
    pauli_mark, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul] at h
  exact h

theorem line_shift (d i : Fin 4) :
    adjointAction (windowLeft d) (pauliLine i) = pauliLine (d ⊹ i) :=
  ChallengeIV.line_receiving d i

theorem entry_shift (U : WindowOperator) (d i : Fin 4) :
    φ (adjointAction (windowLeft d) U) (d ⊹ i) (d ⊹ i) = φ U i i := by
  rw [entry_trace, entry_trace, ← line_shift, adjointAction, adjointAction]
  let A := windowLeft d
  have he : A * pauliLine i * Aᴴ * (A * U * Aᴴ) = A * (pauliLine i * U) * Aᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, (windowLeft_unitary d).1, Matrix.one_mul]
  rw [he, Matrix.trace_mul_cycle, (windowLeft_unitary d).1, Matrix.one_mul]

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
local notation "P" => windowPlaquette V k j

include hV
theorem face_shift (d a b : Fin 4) :
    adjointAction (windowLeft d) (P a b) = P (d ⊹ a) (d ⊹ b) :=
  ChallengeIV.plaquette_receiving (sourceParent V hV k j) d a b

theorem face_unitary (a b : Fin 4) : IsMatrixUnitary (P a b) :=
  ChallengeIV.plaquette_unitary (sourceParent V hV k j) a b

/-- Every Pauli line is a translate of the temporal line. -/
theorem every_line (ht : ∀ a b, adjointAction (P a b) (pauliLine 0) = pauliLine 0)
    (a b d : Fin 4) : adjointAction (P a b) (pauliLine d) = pauliLine d := by
  have hh := face_shift V hV k j d (d ⊹ a) (d ⊹ b)
  rw [ChallengeIV.receiving_label_inverse, ChallengeIV.receiving_label_inverse] at hh
  have hl := line_shift d 0
  rw [right_zero] at hl
  have he : P a b * windowLeft d = windowLeft d * P (d ⊹ a) (d ⊹ b) := by
    rw [← hh, adjointAction, Matrix.mul_assoc _ _ (windowLeft d),
      (windowLeft_unitary d).1, Matrix.mul_one]
  rw [← hl, adjointAction_mul, he, ← adjointAction_mul, ht]

theorem face_diagonal (ht : ∀ a b, adjointAction (P a b) (pauliLine 0) = pauliLine 0)
    (a b : Fin 4) : φ (P a b) = Matrix.diagonal (fun i => φ (P a b) i i) :=
  diagonal_of_fixes (face_unitary V hV k j a b) (every_line V hV k j ht a b)

/-- An off-diagonal entry of a common fixed operator forces equal face
eigenvalues at its two labels. Translating all faces makes that equality
hold on every pair of the same label difference. -/
theorem period (ht : ∀ a b, adjointAction (P a b) (pauliLine 0) = pauliLine 0)
    (F : WindowOperator) (hf : ∀ a b, adjointAction (P a b) F = F)
    (i l : Fin 4) (hne : φ F i l ≠ 0) (a b w : Fin 4) :
    φ (P a b) w w = φ (P a b) ((i ⊹ l) ⊹ w) ((i ⊹ l) ⊹ w) := by
  have base (r s : Fin 4) : φ (P r s) i i = φ (P r s) l l := by
    have hc : P r s * F = F * P r s := by
      calc
        _ = adjointAction (P r s) F * P r s := by
          rw [adjointAction, Matrix.mul_assoc _ _ (P r s),
            (face_unitary V hV k j r s).1, Matrix.mul_one]
        _ = _ := by rw [hf]
    have hm := congrArg φ hc
    rw [map_mul, map_mul, face_diagonal V hV k j ht r s] at hm
    have h := congrArg (fun A => A i l) hm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    apply mul_right_cancel₀ hne
    exact h.trans (mul_comm _ _)
  let d := w ⊹ i
  have hd : d ⊹ i = w := by
    exact (show ∀ u v : Fin 4, (u ⊹ v) ⊹ v = u by decide) w i
  have hd' : d ⊹ l = (i ⊹ l) ⊹ w := (shift_pair d i l).trans (by rw [hd])
  have hi := entry_shift (P (d ⊹ a) (d ⊹ b)) d i
  have hl := entry_shift (P (d ⊹ a) (d ⊹ b)) d l
  rw [face_shift V hV, ChallengeIV.receiving_label_inverse,
    ChallengeIV.receiving_label_inverse, hd] at hi
  rw [face_shift V hV, ChallengeIV.receiving_label_inverse,
    ChallengeIV.receiving_label_inverse, hd'] at hl
  exact hi.trans ((base _ _).trans hl.symm)

end FaceTranslation
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 12 · OrbitLines -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# Coordinate rays and the intrinsic action of a plaquette

The first implication uses the normalization of the column of a unitary.
The second uses the given transport law in both orders. The two orders
are compared on the tangent space of one fixed parent.
-/
namespace OrbitLines

local notation "φ" => markedPauliCoordinates

private theorem pauli_coordinate (i : Fin 4) : φ (pauliLine i) = Matrix.single i i 1 :=
  BoundaryV2.boundaryInPauliCoordinates_pauliLine i

/-- A diagonal unitary conjugate of the temporal projector is one Pauli
line. This does not require the phase of the corresponding vector. -/
theorem is_line (U : WindowOperator) (hu : IsMatrixUnitary U)
    (hd : ∀ i j : Fin 4, i ≠ j → φ (adjointAction U (pauliLine 0)) i j = 0) :
    ∃ a : Fin 4, adjointAction U (pauliLine 0) = pauliLine a := by
  have hi : (φ U)ᴴ * φ U = 1 := by
    simpa only [map_mul, map_one, ← Matrix.star_eq_conjTranspose, map_star] using
      congrArg φ hu.1
  have hn : (∑ i, star (φ U i 0) * φ U i 0) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Operator (Fin 4) => M 0 0) hi
  have he (i j : Fin 4) : φ (adjointAction U (pauliLine 0)) i j = φ U i 0 * star (φ U j 0) := by
    rw [adjointAction, map_mul, map_mul, pauli_coordinate, ← Matrix.star_eq_conjTranspose,
      map_star, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  obtain ⟨a,ha⟩ : ∃ a, φ U a 0 ≠ 0 := by
    by_contra! h
    simp [h] at hn
  have hcol (i : Fin 4) (hne : i ≠ a) : φ U i 0 = 0 :=
    (mul_eq_zero.mp ((he i a).symm.trans (hd i a hne))).resolve_right (star_ne_zero.mpr ha)
  rw [Finset.sum_eq_single a] at hn
  · refine ⟨a, (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective) ?_⟩
    rw [pauli_coordinate]
    ext i j
    rw [he, Matrix.single_apply]
    by_cases hi' : i = a
    · subst i
      by_cases hj' : j = a
      · subst j
        simp only [and_self, ite_true]
        exact (mul_comm _ _).trans hn
      · simp [hcol j hj', Ne.symm hj']
    · simp [hcol i hi', Ne.symm hi']
  · intro i _ h
    rw [hcol i h,mul_zero]
  · simp

/-- The plaquette sends the reverse product to the forward product. -/
private theorem face_product (A B : WindowOperator) (hu : IsMatrixUnitary A)
    (hv : IsMatrixUnitary B) : plaquette A B * (B * A) = A * B := by
  rw [plaquette, Matrix.mul_assoc _ Bᴴ, ← Matrix.mul_assoc Bᴴ, hv.1, Matrix.one_mul,
      Matrix.mul_assoc _ Aᴴ, hu.1, Matrix.mul_one]

/-- A window plaquette fixes every vector of the represented tangent
space precisely when the two intrinsic transports commute.
No assumption about its action off that space is used. -/
theorem on_tangent (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (a b : Fin 4) :
    (∀ v, adjointAction (windowPlaquette V k j a b) (g.tangent k j v) = g.tangent k j v) ↔
    g.transport k j a * g.transport k j b = g.transport k j b * g.transport k j a := by
  let I := g.tangent k j
  let W := childWindow V k j
  let L := g.transport k j
  have hprod (i r : Fin 4) (v : EventPoint) :
      adjointAction (W i * W r) (I v) = I ((L i * L r) *ᵥ v) := by
    have hs (n : Fin 4) (w : EventPoint) : adjointAction (W n) (I w) = I (L n *ᵥ w) := by
      rw [← barred_apply]
      exact hg.step_action k j n w
    rw [← adjointAction_mul, hs, hs, Matrix.mulVec_mulVec]
  have he (v : EventPoint) :
      adjointAction (windowPlaquette V k j a b) (I ((L b * L a) *ᵥ v)) = I ((L a * L b) *ᵥ v) := by
    change adjointAction (plaquette (W a) (W b)) _ = _
    rw [← hprod, adjointAction_mul, face_product _ _ (childWindow_unitary V hV k j a)
      (childWindow_unitary V hV k j b), hprod]
  constructor
  · intro h
    have heq (v : EventPoint) : (L a * L b) *ᵥ v = (L b * L a) *ᵥ v :=
      hg.tangent_injective k j ((he v).symm.trans (h _))
    ext i r
    have hr := heq (Pi.single r 1)
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hr
    exact congrFun hr i
  · intro h v
    change L a * L b = L b * L a at h
    have hd : IsUnit (L b * L a).det := by
      rw [Matrix.det_mul]
      exact (isUnit_iff_ne_zero.mpr (hg.step_invertible k j b)).mul
        (isUnit_iff_ne_zero.mpr (hg.step_invertible k j a))
    have hv := he ((L b * L a)⁻¹ *ᵥ v)
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec] at hv
    exact hv

end OrbitLines
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 13 · PeriodExclusion -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace FaceTranslation
open PatternRays
local notation "φ" => markedPauliCoordinates
local infixl:65 " ⊹ " => ChallengeIV.pauliProductLabel

/-! ## Excluding a superposition as the second ray

Any two nonzero components of the second ray give an off-diagonal
entry of its projector. By the translation lemma their label difference
is a common period of the face diagonals. The source and the tangent
commutator exclude all three possible nonzero periods.
-/

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
local notation "P" => windowPlaquette V k j

include hV
private theorem face_eq_of_period (a b d : Fin 4)
    (ht : ∀ u v, adjointAction (P u v) (pauliLine 0) = pauliLine 0)
    (he : ∀ w, φ (P a b) w w = φ (P a b) (d ⊹ w) (d ⊹ w)) :
    P a b = P (d ⊹ a) (d ⊹ b) := by
  apply markedPauliCoordinates.injective
  change φ (P a b) = φ (P (d ⊹ a) (d ⊹ b))
  rw [face_diagonal V hV k j ht, face_diagonal V hV k j ht (d ⊹ a)]
  apply congrArg Matrix.diagonal
  funext i
  have H := entry_shift (P a b) d (d ⊹ i)
  rw [face_shift V hV, ChallengeIV.receiving_label_inverse] at H
  exact (he i).trans H.symm

/-- Equal temporal and z phases make the ordered source matrix unit fixed.
This uses E_{tz}, as in orientedDefectSource. -/
private theorem equal_ends (a b z : Fin 4)
    (ht : ∀ u v, adjointAction (P u v) (pauliLine 0) = pauliLine 0)
    (he : φ (P a b) 0 0 = φ (P a b) z z) :
    act (windowDefect V k j a b)
      (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 z)) = 0 := by
  let X := markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 z)
  have hc : P a b * X = X * P a b := by
    apply markedPauliCoordinates.injective
    change φ (P a b * X) = φ (X * P a b)
    rw [map_mul, map_mul, face_diagonal V hV k j ht a b]
    simp only [X, StarAlgEquiv.apply_symm_apply, BoundaryV2.boundaryMatrixUnit]
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : 0 = i ∧ z = l
    · obtain ⟨rfl, rfl⟩ := h
      simp [he]
    · simp [h]
  change act (barred (P a b) - 1) X = 0
  rw [act_sub, act_one, barred_apply, adjointAction, hc, Matrix.mul_assoc,
    (face_unitary V hV k j a b).2, Matrix.mul_one, sub_self]

theorem diagonal_fixed (g : EventRepresentation) (hg : RealizesGeometry V g)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : ∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
       g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ)
    (hn : g.transport k j x * g.transport k j y ≠ g.transport k j y * g.transport k j x)
    (hs : intrinsicSource V k j z z ≠ 0)
    (ht : ∀ a b, adjointAction (P a b) (pauliLine 0) = pauliLine 0)
    (F : WindowOperator) (hf : ∀ a b, adjointAction (P a b) F = F)
    (i l : Fin 4) (hil : i ≠ l) : φ F i l = 0 := by
  by_contra hne
  have he := period V hV k j ht F hf i l hne
  have hd : i ⊹ l ≠ 0 := fun h => hil ((ChallengeIV.receiving_label_temporal i l).mp h).symm
  by_cases hdZ : i ⊹ l = z
  · apply hs
    apply face_forcing V k j x y z hx hy hz hxy hxz hyz
    intro a b _
    apply equal_ends V hV k j a b z ht
    simpa only [hdZ, (show ∀ u : Fin 4, u ⊹ 0 = u by decide) z] using he a b 0
  · have hdXY : i ⊹ l = x ∨ i ⊹ l = y := by omega
    have H := face_eq_of_period V hV k j x y (i ⊹ l) ht (he x y)
    apply hn
    apply (OrbitLines.on_tangent V hV g hg k j x y).mp
    rw [H]
    apply (OrbitLines.on_tangent V hV g hg k j _ _).mpr
    have hx' : (i ⊹ l) ⊹ x ≠ x := by
      exact (show ∀ u v : Fin 4, u ≠ 0 → u ⊹ v ≠ v by decide) _ _ hd
    have hy' : (i ⊹ l) ⊹ x ≠ y := by
      rcases hdXY with h|h
      · rw [h, ChallengeIV.receiving_label_self]; exact hy.symm
      · rw [h]; exact (show ∀ u v : Fin 4, v ≠ 0 → u ⊹ v ≠ u by decide) _ _ hx
    exact hc _ hx' hy' _

/-- The only additional image of the temporal corner is a spatial Pauli
line. This is a conclusion about the whole family of children at one parent. -/
theorem second_ray (g : EventRepresentation) (hg : RealizesGeometry V g)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : ∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
       g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ)
    (hn : g.transport k j x * g.transport k j y ≠ g.transport k j y * g.transport k j x)
    (hs : intrinsicSource V k j z z ≠ 0) (h0 : intrinsicSource V k j 0 0 ≠ 0)
    (F : WindowOperator)
    (hr : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
      adjointAction (childWindow V k j μ) (pauliLine 0) = F)
    (hf : ∀ a b, adjointAction (P a b) (pauliLine 0) = pauliLine 0 ∧
      adjointAction (P a b) F = F) :
    ∃ a : Fin 4, a ≠ 0 ∧ ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
      adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine a := by
  have hnot : ¬∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 :=
    fun h => h0 (NoMotion.source_zero V hV k j h)
  obtain ⟨μ,hμ⟩ := not_forall.mp hnot
  have ht := (hr μ).resolve_left hμ
  have H := diagonal_fixed V hV k j g hg x y z hx hy hz hxy hxz hyz hc hn hs
    (fun a b => (hf a b).1) F (fun a b => (hf a b).2)
  rw [← ht] at H
  obtain ⟨a,ha⟩ := OrbitLines.is_line _ (childWindow_unitary V hV k j μ) H
  refine ⟨a,fun e => hμ (ha.trans (congrArg pauliLine e)), ?_⟩
  rw [ht] at ha
  rw [← ha]
  exact hr
end FaceTranslation
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 14 · LocalRigidity -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! ## Local reduction to a permutation problem

Here the only scalar assumption is positivity at the chosen parent.
Neither a stationary choice of parent nor a value for any occurrence
count is an input. Spatial labels can depend on the parent.
-/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The nonzero spatial face gives a noncommuting pair. The other two
labels commute with every transport. We also recover a second Pauli ray
and all six diagonal plaquettes, before examining any column phase. -/
theorem local_reduction (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hp : 0 < R) (hr : leafScalar g k j 0 () = R) :
    (∀ μ ν a, adjointAction (windowPlaquette V k j μ ν) (pauliLine a) = pauliLine a) ∧
    ∃ x y z : Fin 4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      intrinsicSource V k j x x = 0 ∧ intrinsicSource V k j y y = 0 ∧
      intrinsicSource V k j z z = R / 2 ∧
      (∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
        g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ) ∧
      g.transport k j x * g.transport k j y ≠ g.transport k j y * g.transport k j x ∧
      ∃ a : Fin 4, a ≠ 0 ∧ ∀ μ,
        adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
        adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine a := by
  have ht := source_tt_of_scalar V g hg hf k j R hr
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hgx,hgy,hgz,hc,hd⟩ :=
    active_plane V hV g hg hf k j R hp hr ht
  have hs : R/2 ≠ 0 := by linarith
  have hn : g.transport k j x * g.transport k j y ≠
      g.transport k j y * g.transport k j x := by
    intro h
    have he := congrArg (fun M : EventMatrix => M y x) hd
    simp [tangentCurvature,h,hxy,hxy.symm] at he
    linarith
  -- Invariance concerns directions in the tangent space. The next lemma
  -- converts that fact into a restriction on actual conjugated corners.
  have hk (μ : Fin 4) (v : EventPoint)
      (hv : ∀ i, i ≠ 0 → i ≠ z → v i = 0) :
      ∀ i, i ≠ 0 → i ≠ z → (g.transport k j μ *ᵥ v) i = 0 := by
    obtain ⟨h1,h2⟩ := invariantPlane (g.transport k j) x y z hx hy hz hxy hxz hyz
      (R/2) hs (hg.metric_compatible k j) hd hc μ v (hv x hx hxz) (hv y hy hyz)
    intro i hi hi'
    rcases (show i = x ∨ i = y by omega) with rfl|rfl
    · exact h1
    · exact h2
  obtain ⟨F,hF,hface⟩ := two_ray_orbit V hV g hg k j z hz hk
  refine ⟨FaceTranslation.every_line V hV k j (fun a b => (hface a b).1),
    x,y,z,hx,hy,hz,hxy,hxz,hyz,hgx,hgy,hgz,hc,hn,?_⟩
  exact FaceTranslation.second_ray V hV k j g hg x y z hx hy hz hxy hxz hyz
    hc hn (hgz.symm ▸ hs) (by linarith only [ht,hp]) F hF hface

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 15 · PatternLabels -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Two possible rays imply a permutation on each of two label pairs

The label product forgets the Pauli phase. We use it only for conjugation
on projectors. A Boolean flag records whether the child takes the temporal
projector to the other allowed ray.
-/
namespace PatternRays
local infixl:65 " ⊞ " => ChallengeIV.pauliProductLabel

private theorem axis_zero : ∀ i : Fin 4, i ⊞ 0 = i := by decide
private theorem axis_associative :
    ∀ i j a : Fin 4, i ⊞ (j ⊞ a) = (i ⊞ j) ⊞ a := by decide
private theorem axis_cancel : ∀ i a : Fin 4, (i ⊞ a) ⊞ a = i := by decide

/-- Pauli translation of a window and its input ray gives the translated output. -/
private theorem translate (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (i d u : Fin 4)
    (h : adjointAction (childWindow V k j u) (pauliLine 0) = pauliLine d) :
    adjointAction (childWindow V k j (i ⊞ u)) (pauliLine i) = pauliLine (i ⊞ d) := by
  have hw : adjointAction (windowLeft i) (childWindow V k j u) =
      childWindow V k j (i ⊞ u) := ChallengeIV.child_receiving (sourceParent V hV k j) i u
  have hl (a : Fin 4) : adjointAction (windowLeft i) (pauliLine a) =
      pauliLine (i ⊞ a) := ChallengeIV.line_receiving i a
  have h0 := hl 0
  rw [axis_zero] at h0
  have e : adjointAction (windowLeft i) (childWindow V k j u) * windowLeft i =
      windowLeft i * childWindow V k j u := by
    rw [adjointAction, Matrix.mul_assoc _ (windowLeft i)ᴴ, (windowLeft_unitary i).1,
      Matrix.mul_one]
  rw [← hw, ← h0, adjointAction_mul, e, ← adjointAction_mul, h, hl]

theorem parent_is_child (V : ParentDirections) (k : ℕ) (j : Word k) :
    childWindow V k j 0 = V k j := by
  have h : windowLeft 0 = 1 := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (windowLeft 0) = markedPauliCoordinates (1 : WindowOperator)
    rw [map_one]
    exact BoundaryV2.boundaryWindowBranch_inPauliBasis 0
  rw [childWindow, h, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Flags are constant on the two-element pairs of difference a. A
disagreement on one pair would send two orthogonal inputs to the same ray. -/
theorem ray_flags (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (a : Fin 4) (ha : a ≠ 0)
    (hr : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
               adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine a) :
    ∃ B : Fin 4 → Bool, (∀ i, B (i ⊞ a) = B i) ∧
      ∀ μ i, adjointAction (childWindow V k j μ) (pauliLine i) =
        pauliLine (if B (i ⊞ μ) then i ⊞ a else i) := by
  have hchoose (μ : Fin 4) : ∃ b : Bool, adjointAction (childWindow V k j μ)
      (pauliLine 0) = pauliLine (if b then a else 0) := by
    rcases hr μ with hz|ho
    · exact ⟨false,hz⟩
    · exact ⟨true,ho⟩
  choose B hB using hchoose
  have hW (μ i : Fin 4) : adjointAction (childWindow V k j μ) (pauliLine i) =
      pauliLine (if B (i ⊞ μ) then i ⊞ a else i) := by
    have he := translate V hV k j i _ _ (hB (i ⊞ μ))
    rw [ChallengeIV.receiving_label_inverse] at he
    cases hf : B (i ⊞ μ) <;> simpa only [hf, axis_zero, Bool.false_eq_true, ite_true, ite_false] using he
  refine ⟨B, ?_, hW⟩
  intro i
  have he : i ≠ i ⊞ a := by
    intro h
    have he := congrArg (ChallengeIV.pauliProductLabel i) h
    rw [ChallengeIV.receiving_label_self, ChallengeIV.receiving_label_inverse] at he
    exact ha he.symm
  have hn : adjointAction (childWindow V k j 0) (pauliLine i) ≠
      adjointAction (childWindow V k j 0) (pauliLine (i ⊞ a)) := by
    intro eq
    have eq' := congrArg (adjointAction (childWindow V k j 0)ᴴ) eq
    rw [inv_act (childWindow_unitary V hV k j 0),
      inv_act (childWindow_unitary V hV k j 0)] at eq'
    exact he (pauli_injective eq')
  rw [hW,hW,axis_zero,axis_zero,axis_cancel] at hn
  cases h : B (i ⊞ a) <;> cases h' : B i <;> simp [h,h'] at hn ⊢

theorem paired (V : ParentDirections) (k : ℕ) (j : Word k)
    (a : Fin 4) (B : Fin 4 → Bool) (hp : ∀ i, B (i ⊞ a) = B i)
    (hr : ∀ μ i, adjointAction (childWindow V k j μ) (pauliLine i) =
        pauliLine (if B (i ⊞ μ) then i ⊞ a else i)) (μ i : Fin 4) :
    adjointAction (childWindow V k j μ) (pauliLine i) =
      adjointAction (childWindow V k j (μ ⊞ a)) (pauliLine i) := by
  rw [hr,hr,axis_associative,hp]

/-- Four distinct labels exhaust the Pauli basis. -/
theorem axes (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (i : Fin 4) :
    i = 0 ∨ i = x ∨ i = y ∨ i = z := by omega

/-- Multiplication by the third axis exchanges the other two. -/
theorem transverse (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : x ⊞ z = y := by
  have he : ∀ u v : Fin 4, u ⊞ v = u ↔ v = 0 := by decide
  have he' : ∀ u v : Fin 4, u ⊞ v = v ↔ u = 0 := by decide
  rcases axes x y z hx hy hz hxy hxz hyz (x ⊞ z) with h|h|h|h
  · exact False.elim (hxz.symm ((ChallengeIV.receiving_label_temporal x z).mp h))
  · exact False.elim (hz ((he x z).mp h))
  · exact h
  · exact False.elim (hx ((he' x z).mp h))

end PatternRays
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 16 · PatternSource -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## A vanishing spatial source coefficient from two fixed Pauli rays

A phase on a ray may survive one window. When the two windows fix the
same ray, their multiplicative commutator fixes the vector, phase included.
Applying this to the two ends of the matrix unit used by the source
eliminates the corresponding face contribution. -/
namespace PatternRays

local notation "φ" => markedPauliCoordinates
open SpatialDefectSource

theorem scalar_column {M : WindowOperator} {i : Fin 4} (hu : IsMatrixUnitary M)
    (h : adjointAction M (pauliLine i) = pauliLine i) :
    M * pauliLine i = φ M i i • pauliLine i := by
  apply markedPauliCoordinates.injective
  change φ (M * pauliLine i) = φ (φ M i i • pauliLine i)
  rw [map_mul, map_smul, pauli_mark, phase_column hu h]
  ext a b
  simp [Matrix.single_apply, mul_ite]

theorem plaquette_column {U V : WindowOperator} {i : Fin 4}
    (hu : IsMatrixUnitary U) (hv : IsMatrixUnitary V)
    (hi : adjointAction U (pauliLine i) = pauliLine i)
    (hj : adjointAction V (pauliLine i) = pauliLine i) :
    plaquette U V * pauliLine i = pauliLine i := by
  have hVU : adjointAction (V*U) (pauliLine i) = pauliLine i := by
    rw [← adjointAction_mul,hi,hj]
  have hc : U * V * pauliLine i = V * U * pauliLine i := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc V, scalar_column hv hj, scalar_column hu hi,
      Matrix.mul_smul, Matrix.mul_smul, scalar_column hu hi, scalar_column hv hj,
      smul_smul, smul_smul, mul_comm]
  have hd : (V*U)ᴴ * pauliLine i = pauliLine i * (V*U)ᴴ := by
    apply line_product (matrixUnitary_adjoint (matrixUnitary_mul hv hu))
    exact (congrArg (adjointAction (V*U)ᴴ) hVU.symm).trans
      (inv_act (matrixUnitary_mul hv hu) _)
  change U * V * Uᴴ * Vᴴ * pauliLine i = _
  rw [Matrix.mul_assoc (U*V), ← Matrix.conjTranspose_mul, Matrix.mul_assoc, hd,
    ← Matrix.mul_assoc, hc]
  exact hVU

theorem amplitude_zero (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : adjointAction (childWindow V k j x) (pauliLine 0) = pauliLine 0)
    (hy : adjointAction (childWindow V k j y) (pauliLine 0) = pauliLine 0)
    (hxz : adjointAction (childWindow V k j x) (pauliLine z) = pauliLine z)
    (hyz : adjointAction (childWindow V k j y) (pauliLine z) = pauliLine z) :
    defectAmplitude (windowDefect V k j) x y z = 0 := by
  let P := windowPlaquette V k j x y
  have hu := childWindow_unitary V hV k j x
  have hv := childWindow_unitary V hV k j y
  have h0 : P * pauliLine 0 = pauliLine 0 := plaquette_column hu hv hx hy
  have hz : P * pauliLine z = pauliLine z := plaquette_column hu hv hxz hyz
  have hz' : pauliLine z * Pᴴ = pauliLine z := by
    have hs : (pauliLine z)ᴴ = pauliLine z := BoundaryV2.pauliLine_selfadjoint z
    simpa only [Matrix.conjTranspose_mul,hs] using congrArg Matrix.conjTranspose hz
  let E := markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 z)
  have hE : pauliLine 0 * E * pauliLine z = E := by
    apply markedPauliCoordinates.injective
    change φ (pauliLine 0 * E * pauliLine z) = φ E
    rw [map_mul, map_mul, pauli_mark, pauli_mark]
    simp only [E, StarAlgEquiv.apply_symm_apply, BoundaryV2.boundaryMatrixUnit,
      Matrix.single_mul_single_same, one_mul]
  have he : P * E * Pᴴ = E := by
    conv_lhs => rw [← hE]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, h0, Matrix.mul_assoc,
      hz', hE]
  have hh : act (windowDefect V k j x y) E = 0 := by
    change act (barred P - 1) E = 0
    rw [act_subtract, barred_apply, act_one, adjointAction, he, sub_self]
  change φ (act (windowDefect V k j x y) E) 0 z = 0
  rw [hh, map_zero]
  rfl

/-- This uses the implemented source, with its ordered plane convention. -/
theorem source_zero (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : adjointAction (childWindow V k j x) (pauliLine 0) = pauliLine 0)
    (hb : adjointAction (childWindow V k j y) (pauliLine 0) = pauliLine 0)
    (hc : adjointAction (childWindow V k j x) (pauliLine z) = pauliLine z)
    (hd : adjointAction (childWindow V k j y) (pauliLine z) = pauliLine z) :
    intrinsicSource V k j z z = 0 := by
  have hp := amplitude_zero V hV k j x y z ha hb hc hd
  have hq := amplitude_zero V hV k j y x z hb ha hd hc
  have he : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      (a=1 ∧ b=2 ∧ c=3) ∨ (a=2 ∧ b=1 ∧ c=3) ∨
      (a=1 ∧ b=3 ∧ c=2) ∨ (a=3 ∧ b=1 ∧ c=2) ∨
      (a=2 ∧ b=3 ∧ c=1) ∨ (a=3 ∧ b=2 ∧ c=1) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  rcases he x y z hx hy hz hxy hxz hyz with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [intrinsicSource,sourceCoefficients,orientedDefectSource,planes,Fin.sum_univ_three,
      Matrix.diagonal_apply,hp,hq]

end PatternRays
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 17 · Patterns -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Classifying the parent permutation

The only noncommuting transports correspond to labels x and y. The source
on that face is nonzero. We use these two facts separately. The first
locates the two disjoint pairs and excludes a common permutation for all
children. The second determines which of the two pairs is exchanged.
The four phases are retained in the conclusion.
-/

open PatternRays
local infixl:65 " ⊞ " => ChallengeIV.pauliProductLabel

private theorem pair_axis (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a : Fin 4) (ha : a ≠ 0)
    (hp : ∀ μ i, adjointAction (childWindow V k j μ) (pauliLine i) =
        adjointAction (childWindow V k j (μ ⊞ a)) (pauliLine i))
    (hc : ∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
      g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ)
    (hn : g.transport k j x * g.transport k j y ≠ g.transport k j y * g.transport k j x) :
    a = z := by
  have ht := hc 0 hx.symm hy.symm
  have hs := hc z hxz.symm hyz.symm
  have h1 := hp x
  have h2 := hp y
  rcases axes x y z hx hy hz hxy hxz hyz a with he|he|he|he
  · exact False.elim (ha he)
  · rw [he, ChallengeIV.receiving_label_self] at h1
    rw [he, transverse y z x hy hz hx hyz hxy.symm hxz.symm] at h2
    exact False.elim (hn (commuting_received V hV g hg k j x y 0 z ht hs h1 h2))
  · rw [he, transverse x z y hx hz hy hxz hxy hyz.symm] at h1
    rw [he, ChallengeIV.receiving_label_self] at h2
    exact False.elim (hn (commuting_received V hV g hg k j x y z 0 hs ht h1 h2))
  · exact he

/-- Resolve the four columns by their images. The unit phases are numerical
matrix entries of the original parent in the given Pauli basis. -/
private theorem four_columns (M : WindowOperator) (hM : IsMatrixUnitary M)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : adjointAction M (pauliLine 0) = pauliLine 0)
    (hn : adjointAction M (pauliLine z) = pauliLine z)
    (hb : adjointAction M (pauliLine x) = pauliLine y)
    (hc : adjointAction M (pauliLine y) = pauliLine x) :
    ∃ p q b c : ℂ, star p * p = 1 ∧ star q * q = 1 ∧ star b * b = 1 ∧ star c * c = 1 ∧
      markedPauliCoordinates M = Matrix.single 0 0 p + Matrix.single z z q +
        Matrix.single y x b + Matrix.single x y c := by
  refine ⟨_,_,_,_, phase_unit hM ht, phase_unit hM hn, phase_unit hM hb, phase_unit hM hc, ?_⟩
  have hu : Matrix.single 0 0 (1 : ℂ) + Matrix.single z z 1 +
      Matrix.single x x 1 + Matrix.single y y 1 = (1 : Operator (Fin 4)) := by
    ext i j
    rcases axes x y z hx hy hz hxy hxz hyz i with rfl|rfl|rfl|rfl <;>
      simp [Matrix.single_apply, Matrix.one_apply, hx,hy,hz,hxy,hxz,hyz,
        Ne.symm hx,Ne.symm hy,Ne.symm hz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
  rw [← phase_column hM ht, ← phase_column hM hn, ← phase_column hM hb,
      ← phase_column hM hc, ← Matrix.mul_add, ← Matrix.mul_add, ← Matrix.mul_add,
      hu, Matrix.mul_one]

/-- From two possible images of the temporal ray, the unique noncommuting
face and the surviving source entry force a phased spatial exchange. -/
theorem forced_pattern (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (x y z : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a : Fin 4) (ha : a ≠ 0)
    (hr : ∀ μ, adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine 0 ∨
      adjointAction (childWindow V k j μ) (pauliLine 0) = pauliLine a)
    (hc : ∀ μ, μ ≠ x → μ ≠ y → ∀ ν,
      g.transport k j μ * g.transport k j ν = g.transport k j ν * g.transport k j μ)
    (hn : g.transport k j x * g.transport k j y ≠ g.transport k j y * g.transport k j x)
    (hs : intrinsicSource V k j z z ≠ 0) :
    ∃ p q b c : ℂ, star p * p = 1 ∧ star q * q = 1 ∧ star b * b = 1 ∧ star c * c = 1 ∧
      markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
        Matrix.single y x b + Matrix.single x y c := by
  obtain ⟨B,hp,hW⟩ := ray_flags V hV k j a ha hr
  -- If a were transverse, both transverse windows could be divided by
  -- central partners. Their diagonal quotients would force commutation.
  have haz := pair_axis V hV g hg k j x y z hx hy hz hxy hxz hyz a ha
    (paired V k j a B hp hW) hc hn
  subst a
  have ht : B z = B 0 := by simpa only [ChallengeIV.receiving_label_self] using (hp z).symm
  have hq : B y = B x := by
    simpa only [transverse x y z hx hy hz hxy hxz hyz] using hp x
  have h0 : ∀ i : Fin 4, 0 ⊞ i = i := by decide
  have hi : ∀ i : Fin 4, i ⊞ 0 = i := by decide
  -- If x and y were fixed in V, W_x and W_y would each preserve both
  -- endpoints of E_tz. Their face would have zero source on that unit.
  have hb : B x = true := by
    cases h : B x with
    | true => rfl
    | false =>
      have hx' := transverse z y x hz hy hx hyz.symm hxz.symm hxy.symm
      have hy' := transverse z x y hz hx hy hxz.symm hyz.symm hxy
      exfalso
      apply hs
      apply PatternRays.source_zero V hV k j x y z hx hy hz hxy hxz hyz <;>
        simp only [hW,h0,hx',hy',hq,h,Bool.false_eq_true,ite_false]
  -- A simultaneous exchange of both pairs gives equal permutations on all
  -- children. Dividing by W_t would again make the two transports commute.
  have hf : B 0 = false := by
    cases he : B 0 with
    | false => rfl
    | true =>
      have hb' : ∀ i, B i = true := by
        intro i
        rcases axes x y z hx hy hz hxy hxz hyz i with rfl|rfl|rfl|rfl
        · exact he
        · exact hb
        · exact hq.trans hb
        · exact ht.trans he
      have hfix := hc 0 hx.symm hy.symm
      exfalso
      apply hn
      apply commuting_received V hV g hg k j x y 0 0 hfix hfix <;>
        intro i <;> rw [hW,hW,hb',hb']
  apply four_columns _ (hV k j) x y z hx hy hz hxy hxz hyz <;>
    rw [← parent_is_child V k j, hW, hi] <;>
    simp only [ht,hq,hf,hb,Bool.false_eq_true,ite_false,ite_true,
      transverse x y z hx hy hz hxy hxz hyz,transverse y x z hy hx hz hxy.symm hyz hxz]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 18 · Phases -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
The geometry arguments select one spatial face. Here we calculate the
consequences of an exchange of its Pauli lines, with all column phases
left free. The face orientation in the submitted definition is kept
throughout. Reversing that orientation conjugates the tested entry and
therefore has no effect on its modulus.
-/
namespace PhaseCalculation
open SpatialDefectSource
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The relative child in the normalized Pauli basis. -/
def child (M : Mat) (a : Fin 4) : Mat :=
  let L := BoundaryV2.leftPauliInPauliBasis a
  L * M * Lᴴ

/-- Compute the diagonal entries of the commutator using the two orders of
a two-step product. This avoids treating any entry as real. -/
def entry (M : Mat) (a b i : Fin 4) : ℂ :=
  let A := child M a
  let B := child M b
  (A*B*(B*A)ᴴ) i i

theorem child_matrix (M : WindowOperator) (a : Fin 4) :
    markedPauliCoordinates (windowLeft a * M * (windowLeft a)ᴴ) =
    child (markedPauliCoordinates M) a := by
  have ht : markedPauliCoordinates (windowLeft a) = BoundaryV2.leftPauliInPauliBasis a :=
    BoundaryV2.boundaryWindowBranch_inPauliBasis a
  rw [map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star, ht]
  rfl

theorem face_entry (V : ParentDirections) (k : ℕ) (j : Word k) (a b i : Fin 4) :
    markedPauliCoordinates (windowPlaquette V k j a b) i i =
    entry (markedPauliCoordinates (V k j)) a b i := by
  have ht (u : Fin 4) : markedPauliCoordinates (childWindow V k j u) =
      child (markedPauliCoordinates (V k j)) u := child_matrix _ u
  simp only [windowPlaquette, plaquette, map_mul, ← Matrix.star_eq_conjTranspose, map_star, ht]
  simp only [Matrix.star_eq_conjTranspose, entry, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem sandwich (P : Mat) (a : Fin 4) :
    (P * BoundaryV2.boundaryMatrixUnit 0 a * Pᴴ -
       BoundaryV2.boundaryMatrixUnit 0 a) 0 a = P 0 0 * star (P a a) - 1 := by
  rw [BoundaryV2.boundaryMatrixUnit, Matrix.sub_apply, Matrix.single_apply_same, Matrix.mul_apply,
    Finset.sum_eq_single a]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · simp

theorem amplitude (V : ParentDirections) (k : ℕ) (j : Word k) (a b i : Fin 4) :
    defectAmplitude (windowDefect V k j) a b i =
    entry (markedPauliCoordinates (V k j)) a b 0 *
      star (entry (markedPauliCoordinates (V k j)) a b i) - 1 := by
  rw [← face_entry, ← face_entry, ← sandwich]
  unfold defectAmplitude windowDefect plaquetteDefect windowPlaquette
  rw [act_sub, act_one, barred_apply]
  simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose,
    map_star, StarAlgEquiv.apply_symm_apply]

/-- The parent in column order. -/
def exchange (x y z : Fin 4) (p q b c : ℂ) : Mat :=
  Matrix.single 0 0 p + Matrix.single z z q + Matrix.single y x b + Matrix.single x y c


theorem entry_rev (M : Mat) (a b i : Fin 4) :
    entry M b a i = star (entry M a b i) := by
  let A := child M a
  let B := child M b
  change (B * A * (A * B)ᴴ) i i = star ((A * B * (B * A)ᴴ) i i)
  rw [← Matrix.conjTranspose_apply]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

def signal (M : Mat) (a b i : Fin 4) : ℝ :=
  ‖entry M a b 0 * star (entry M a b i) - 1‖

theorem reverse (M : Mat) (a b i : Fin 4) :
    signal M b a i = signal M a b i := by
  unfold signal
  rw [entry_rev M a b, entry_rev M a b, ← norm_star (entry M a b 0 * _ - 1), star_sub, star_one,
    star_mul, mul_comm]

/-- A source component is the modulus of the indicated face response,
independently of the order chosen for the two transverse labels. -/
theorem source_entry (V : ParentDirections) (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    intrinsicSource V k j z z = signal (markedPauliCoordinates (V k j)) x y z := by
  have e : intrinsicSource V k j z z =
      (if z = 3 then signal (markedPauliCoordinates (V k j)) 1 2 3 else 0) +
      (if z = 2 then signal (markedPauliCoordinates (V k j)) 1 3 2 else 0) +
      (if z = 1 then signal (markedPauliCoordinates (V k j)) 2 3 1 else 0) := by
    fin_cases z <;> simp_all [intrinsicSource, sourceCoefficients, orientedDefectSource,
      planes, Fin.sum_univ_three, amplitude, signal]
  rw [e]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all <;> apply reverse

theorem ne_phase {a : ℂ} (ha : star a * a = 1) : a ≠ 0 := by
  intro h; simp [h] at ha

theorem norm_phase {a : ℂ} (ha : star a * a = 1) : ‖a‖ = 1 := by
  have h := congrArg norm ha
  rw [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg a]

set_option maxHeartbeats 4000000 in
theorem exchange_entry (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q b c : ℂ) (hp : star p * p = 1) (hq : star q * q = 1)
    (hb : star b * b = 1) (hc : star c * c = 1) :
    let M := exchange x y z p q b c
    entry M y z 0 * star (entry M y z x) = (p/q)^2 ∧
      entry M x y 0 * star (entry M x y z) = (c/b)^4 := by
  dsimp only
  have np := ne_phase hp
  have nq := ne_phase hq
  have nb := ne_phase hb
  have nc := ne_phase hc
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp at hx hy hz hxy hxz hyz
  all_goals
    constructor <;>
      simp only [entry,child,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four] <;>
      norm_num [exchange, BoundaryV2.leftPauliInPauliBasis, Matrix.single_apply, Matrix.one_apply]
  all_goals
    simp only [starRingEnd_apply, eq_inv_of_mul_eq_one_left hq,
      eq_inv_of_mul_eq_one_left hb]
    field_simp
    ring_nf
    norm_num [show Complex.I^8 = 1 by norm_num [show 8=2*4 by rfl,pow_mul],
      show Complex.I^12 = 1 by norm_num [show 12=2*6 by rfl,pow_mul],
      show Complex.I^16 = 1 by norm_num [show 16=2*8 by rfl,pow_mul]]

end PhaseCalculation
open PhaseCalculation

/-- Source amplitudes determined by a general exchange window. The equations
allow arbitrary unit complex coefficients on the four nonzero entries. -/
theorem phase_formula (V : ParentDirections) (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q b c : ℂ) (hp : star p * p = 1) (hq : star q * q = 1)
    (hb : star b * b = 1) (hc : star c * c = 1)
    (hM : markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
      Matrix.single y x b + Matrix.single x y c) :
    intrinsicSource V k j x x = ‖(p/q)^2 - 1‖ ∧ intrinsicSource V k j z z = ‖(c/b)^4 - 1‖ := by
  change markedPauliCoordinates (V k j) = exchange x y z p q b c at hM
  obtain ⟨e,g⟩ := exchange_entry x y z hx hy hz hxy hxz hyz p q b c hp hq hb hc
  rw [source_entry V k j y z x hy hz hx hyz hxy.symm hxz.symm,
    source_entry V k j x y z hx hy hz hxy hxz hyz, hM]
  simp only [signal, e, g, and_self]

/-- A vanishing transverse source fixes the relative sign on the two
unswapped lines. The sole remaining amplitude has upper bound two. -/
theorem phase_restriction (V : ParentDirections) (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q b c : ℂ) (hp : star p * p = 1) (hq : star q * q = 1)
    (hb : star b * b = 1) (hc : star c * c = 1)
    (hM : markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
      Matrix.single y x b + Matrix.single x y c)
    (h0 : intrinsicSource V k j x x = 0) :
    (q = p ∨ q = -p) ∧ intrinsicSource V k j z z = ‖(c/b)^4 - 1‖ ∧
      intrinsicSource V k j z z ≤ 2 := by
  obtain ⟨e,g⟩ := phase_formula V k j x y z hx hy hz hxy hxz hyz p q b c hp hq hb hc hM
  rw [e, norm_eq_zero, sub_eq_zero, div_pow, div_eq_iff (pow_ne_zero _ (ne_phase hq)),
    one_mul] at h0
  refine ⟨sq_eq_sq_iff_eq_or_eq_neg.mp h0.symm, g, ?_⟩
  rw [g]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, norm_phase hc, norm_phase hb]; norm_num)

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 19 · OccurrenceAndSharedRoot -/
section
/-!
# Occurrence counts and the shared root

Supplement to OAQF revision fb366933cb9be7413c7e5112cbed41fd502d6d88.
This section uses the submitted definitions of the recorded state and the occurrence test.

The first calculation concerns a fixed represented occurrence. The next
calculation compares the same count in a common frame. Its positive blocks
must sum to the earlier density on that observable algebra. This condition
is explicit because a new event selection need not preserve that sum.

The arc result in this section applies the actual D033 and D054–D058 definitions to
ArcFamily.parent. It is unconditional on the arc. The more general result
uses RecordingConditions at every history. The theorem Necessity.forced_recording
derives those conditions from the geometric and source identities when
the parent scalar is positive at each history.
-/
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open PalomarChallenge.Part9Draft.ArcFamily
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
namespace PalomarChallenge.Part9Draft.OccurrenceAndSharedRoot

namespace Investigation
variable {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]

/-- Compressing the state and embedding the observable give the same trace.
This does not require the inclusion to recover the full ambient state. -/
theorem occurrence_count_identity (F : Matrix ι κ ℂ) (ρ : Matrix ι ι ℂ)
    (N : Matrix κ κ ℂ) :
    Matrix.trace (ρ * (F * N * Fᴴ)) = Matrix.trace (Fᴴ * ρ * F * N) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The mean squared error at n is zero precisely when it is zero in each
positive-weight descendant. N is the count after transport to one frame. -/
theorem exact_count_in_descendants [DecidableEq ι] (N : Matrix ι ι ℂ) (n : ℕ)
    (ρ : Matrix ι ι ℂ) (σ : γ → Matrix ι ι ℂ)
    (hp : ∀ u, (σ u).PosSemidef) (hs : ρ = ∑ u, σ u) :
    let D := N - (n:ℂ) • (1 : Matrix ι ι ℂ)
    Matrix.trace (D * ρ * Dᴴ) = 0 ↔
      ∀ u, Matrix.trace (σ u) ≠ 0 → Matrix.trace (D * σ u * Dᴴ) = 0 := by
  intro D
  rw [hs, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => ((hp i).mul_mul_conjTranspose_same D).trace_nonneg)]
  constructor
  · exact fun h i _ => h i (Finset.mem_univ _)
  · intro h i _
    by_cases hi : Matrix.trace (σ i) = 0
    · rw [(hp i).trace_eq_zero_iff.mp hi, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
    · exact h i hi

theorem shared_mean (N ρ : Matrix ι ι ℂ) (σ : γ → Matrix ι ι ℂ)
    (hs : ρ = ∑ u, σ u) (a : ℂ) (hm : ∀ u, Matrix.trace (σ u * N) = a * Matrix.trace (σ u)) :
    Matrix.trace (ρ * N) = a * Matrix.trace ρ := by
  rw [hs, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hm i)
end Investigation
namespace ConditionalObstruction

/-- A record word consisting entirely of the temporal Pauli symbol. -/
def temporalWord : (L : ℕ) → Word L
  | 0 => ()
  | L+1 => (temporalWord L,0)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections)
/-- The temporal row, the other three blocks on the actual input, and the
projection of that line onto the retained sector support. -/
structure RecordingConditions : Prop where
  unitary : UnitaryDirections V
  row : ∀ k j, ∃ c : ℂ, recordedBlock (V k j) 0 = c • pauliLine 0
  others : ∀ k j μ, μ ≠ 0 → recordedBlock (V k j) μ * pauliLine 0 = 0
  inactive : ∀ k j, act (typeSupport V k j) (pauliLine 0) = 0

variable (hv : RecordingConditions V)
include hv
theorem temporal_column (k : ℕ) (j : Word k) (c : ℂ) (hc : recordedBlock (V k j) 0 = c • pauliLine 0)
    (a : WindowIndex) : pauliColumn (V k j) (0,0) a = c * pauliCoordinates 0 a := by
  have he (b : WindowIndex) : closedColumn (V k j) (0,b) a = c * pauliLine 0 b a := by
    exact congrArg (fun M : WindowOperator => M b a) (((closed_dilation _ (hv.unitary k j)).2 0).trans hc)
  rw [pauliColumn, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, he]
  rcases a with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliCoordinates, pauliLine, rawOuter, Matrix.vecMulVec_apply, vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauli, Matrix.one_apply] <;> ring

theorem temporal_row (k : ℕ) (j : Word k) (c : ℂ) (hc : recordedBlock (V k j) 0 = c • pauliLine 0)
    (a : SourceIndex) : sourceInclusion (V k j) ((0,0),(0,0)) a =
    (c * star c) * star (vec (pauliLine 0) a) := by
  rw [sourceInclusion, Matrix.kroneckerMap_apply, Matrix.map_apply,
      temporal_column V hv k j c hc, temporal_column V hv k j c hc]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [pauliCoordinates, vec, pauliLine, rawOuter, Matrix.vecMulVec_apply]
  ring_nf
  rw [inv_pow, hsq]
  ring

omit hv in
private theorem kill_lemma {ι : Type} [Fintype ι] (v : ι → ℂ) (s : ℂ)
    (P : Matrix ι ι ℂ) (hp : Pᴴ = P) (a : ι) (hz : (P *ᵥ v) a = 0) :
    (∑ b, s * star (v b) * P b a) = 0 := by
  trans s * star ((P *ᵥ v) a)
  · rw [Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [star_mul, mul_assoc]
    exact congrArg (fun M : Matrix ι ι ℂ => s * (star (v b) * M b a)) hp.symm
  · simp [hz]

theorem zero_row (h : ℕ) (ell : Word h) (a : SourceIndex) :
    retainedInclusion V h ell ((0,0),(0,0)) a = 0 := by
  obtain ⟨c,hc⟩ := hv.row h ell
  have hp := (derived_type_resolution V hv.unitary h ell).2.2.1.1
  have hz := congrArg (fun M : WindowOperator => M a.1 a.2) (hv.inactive h ell)
  change (typeSupport V h ell *ᵥ vec (pauliLine 0)) a = 0 at hz
  rw [retainedInclusion, Matrix.mul_apply]
  simp only [temporal_row V hv h ell c hc]
  exact kill_lemma (vec (pauliLine 0)) (c * star c) (typeSupport V h ell) hp a hz

theorem only_t (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    ∃ c : ℂ, continuation V k j L η * pauliLine 0 = c • pauliLine 0 ∧
      (η ≠ temporalWord L → c = 0) := by
  induction L with
  | zero =>
    cases η
    exact ⟨1,by simp [continuation],fun hn => False.elim (hn rfl)⟩
  | succ n ih =>
    rcases η with ⟨ξ,μ⟩
    obtain ⟨c, hc, hξ⟩ := ih ξ
    rw [continuation, Matrix.mul_assoc, hc, Matrix.mul_smul]
    by_cases hm : μ = 0
    · subst μ
      obtain ⟨d,hd⟩ := hv.row (k+n) (appendWord j n ξ)
      refine ⟨c*d, ?_, ?_⟩
      · rw [hd, Matrix.smul_mul, show pauliLine 0 * pauliLine 0 = pauliLine 0 by simp [pauliLine_product], smul_smul]
      · intro hn
        rw [hξ (fun he => hn (by rw [he];rfl)),zero_mul]
    · exact ⟨0, by rw [hv.others _ _ _ hm,smul_zero,zero_smul],fun _ => rfl⟩

theorem temporal_vanish (k : ℕ) (j : Word k) (n : ℕ) (η : Word n)
    (hn : η ≠ temporalWord n) : continuation V k j n η * pauliLine 0 = 0 := by
  obtain ⟨c,he,hz⟩ := only_t V hv k j n η
  rw [he, hz hn, zero_smul]
omit hv
private theorem temporal_append {k : ℕ} (j : Word k) (n : ℕ) (η : Word n) :
    appendWord j n η = temporalWord (k+n) → j = temporalWord k ∧ η = temporalWord n := by
  induction n with
  | zero =>
    cases η
    intro h
    exact ⟨h,rfl⟩
  | succ n ih =>
    rcases η with ⟨ξ,μ⟩
    intro he
    have h : appendWord j n ξ = temporalWord (k+n) ∧ μ = 0 :=
      (Prod.mk.inj he)
    obtain ⟨hj,hξ⟩ := ih ξ h.1
    exact ⟨hj,Prod.ext hξ h.2⟩

private theorem temporal_cast {n m : ℕ} (h : n = m) (η : Word n) :
    cast (congrArg Word h) η = temporalWord m → η = temporalWord n := by
  subst m
  exact id

private theorem temporal_first_record (m : ℕ) (r : RecordIndex) (rs : Copies RecordIndex m)
    (he : copyWord (m+1) (r,rs) = temporalWord (4*(m+1))) : r = ((0,0),(0,0)) := by
  rw [copyWord] at he
  have hr : recordWord r = temporalWord 4 :=
    (temporal_append (recordWord r) (4*m) (copyWord m rs) (temporal_cast (by omega) _ he)).1
  rcases r with ⟨⟨a,b⟩,c,d⟩
  simp only [recordWord,temporalWord] at hr
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := hr
  rfl

private theorem temporal_tensor_zero
    (A : Matrix RecordIndex SourceIndex ℂ) (hA : ∀ a, A ((0,0),(0,0)) a = 0)
    (m : ℕ) (u : Copies RecordIndex (m+1)) (v : Copies SourceIndex (m+1))
    (hu : copyWord (m+1) u = temporalWord (4*(m+1))) : copyMap A (m+1) u v = 0 := by
  rcases u with ⟨r,rs⟩
  rcases v with ⟨a,as'⟩
  rw [temporal_first_record m r rs hu, copyMap, Matrix.kroneckerMap_apply]
  change A ((0,0),(0,0)) a * copyMap A m rs as' = 0
  rw [hA, zero_mul]

include hv
theorem compression_zero (k : ℕ) (j : Word k) (L m : ℕ)
    (A : Matrix RecordIndex SourceIndex ℂ) (hA : ∀ a, A ((0,0),(0,0)) a = 0) :
    ((1 : Operator (Word L)) ⊗ₖ copyMap A (m+1))ᴴ *
      jointRecord V k j L (m+1) = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  rintro ⟨η,u⟩ -
  by_cases hu : copyWord (m+1) u = temporalWord (4*(m+1))
  · rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp [temporal_tensor_zero A hA m u x.2 hu]
  · have hn :
        appendWord j (L+4*(m+1)) (appendWord η (4*(m+1)) (copyWord (m+1) u)) ≠
          temporalWord (k+(L+4*(m+1))) := by
      intro he
      exact hu (temporal_append η _ _ (temporal_append j _ _ he).2).2
    rcases y with ⟨ξ,v⟩
    simp only [jointRecord, prefixMatrix, historyMatrix, omegaBlock, temporal_vanish V hv _ _ _ _ hn,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero]

theorem raw_zero (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m) :
    rawCarrierState V h ell k j L m = 0 := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m => rw [rawCarrierState, compression_zero V hv k j L m _ (zero_row V hv h ell), Matrix.zero_mul]

theorem joint_zero (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m) :
    jointState V h ell k j L m = 0 := by
  rw [jointState, raw_zero V hv h ell k j L m hm]
  simp [adjointAction]

theorem regional_zero (h : ℕ) (ell : Word h)
    (c : TypeAt V h ell) (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m)
    (x : EventQuery L) (M : Set EventPoint) :
    regionalValue V h ell c k j L m x M = 0 := by
  rw [regionalValue, joint_zero V hv h ell k j L m hm, Matrix.zero_mul, Matrix.trace_zero]

omit hv

/-! The following coordinate calculations specialize the recording conditions
to the stationary family, using the submitted normalized Pauli basis. -/
/-- The spatial swap in the ordered Pauli basis t,x,y,z. -/
def swap (p : Arc) : Operator (Fin 4) :=
  !![1,0,0,0; 0,0,1,0; 0,((phase p) : ℂ),0,0; 0,0,0,1]

theorem parent_pauli (p : Arc) : markedPauliCoordinates (parent p 0 ()) = swap p := by
  change BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
    (windowBoundaryCoordinates (parent p 0 ())) = _
  unfold parent
  rw [StarAlgEquiv.apply_symm_apply, BoundaryV2.spatialSwapParent,
    BoundaryV2.adjointAction_comp, BoundaryV2.windowPauliFrame_unitary.1]
  simp only [BoundaryV2.adjointAction, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]
  rfl

theorem line_pauli (μ : Fin 4) :
    markedPauliCoordinates (pauliLine μ) = Matrix.single μ μ (1 : ℂ) :=
  BoundaryV2.boundaryInPauliCoordinates_pauliLine μ

theorem orientation (μ : Fin 4) :
    markedPauliCoordinates ((windowLeft μ)ᴴ * pauliLine μ) = Matrix.single 0 μ 1 := by
  have hl : markedPauliCoordinates (windowLeft μ) = BoundaryV2.leftPauliInPauliBasis μ :=
    BoundaryV2.boundaryWindowBranch_inPauliBasis μ
  rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
    hl, line_pauli]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [BoundaryV2.leftPauliInPauliBasis, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem block_pauli (p : Arc) (μ : Fin 4) :
    markedPauliCoordinates (recordedBlock (parent p 0 ()) μ) =
      Matrix.single 0 μ 1 * swap p := by
  rw [recordedBlock, map_mul, orientation, parent_pauli]

/-- The temporal input has one nonvanishing recording block. -/
theorem root_block (p : Arc) (μ : Fin 4) :
    recordedBlock (parent p 0 ()) μ * pauliLine 0 = if μ = 0 then pauliLine 0 else 0 := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (recordedBlock (parent p 0 ()) μ * pauliLine 0) =
    markedPauliCoordinates (if μ = 0 then pauliLine 0 else 0)
  rw [map_mul, block_pauli, line_pauli, Matrix.single_mul_mul_single]
  fin_cases μ <;> norm_num [swap, line_pauli]

theorem arc_conditions (p : Arc) : RecordingConditions (parent p) := by
  refine ⟨parent_unitary p, ?_, ?_, fun k j => swap_kills_diagonal p k j 0⟩
  · intro k j
    refine ⟨1, ?_⟩
    rw [one_smul]
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (recordedBlock (parent p 0 ()) 0) =
      markedPauliCoordinates (pauliLine 0)
    rw [block_pauli, line_pauli]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [swap, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four]
  · intro k j μ hn
    exact (root_block p μ).trans (ite_eq_right hn)

/-- Every D058 regional count for the prescribed input is zero on the arc.
For m = 0 the count is an empty sum. For m > 0 the compression is zero. -/
theorem arc_regional_zero (p : Arc) (h : ℕ) (ell : Word h)
    (c : TypeAt (parent p) h ell) (k : ℕ) (j : Word k) (L m : ℕ)
    (x : EventQuery L) (M : Set EventPoint) :
    regionalValue (parent p) h ell c k j L m x M = 0 := by
  cases m with
  | zero =>
    simp [regionalValue, regionalCount, countInFrame, Part8Draft.count, adjointAction]
  | succ m => exact regional_zero _ (arc_conditions p) h ell c k j L (m+1) (Nat.succ_pos m) x M

end ConditionalObstruction


end PalomarChallenge.Part9Draft.OccurrenceAndSharedRoot
end
end

/-! ## 20 · CountBridge -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
## From the window to the D058 count

A phased exchange of two spatial lines leaves the temporal row and column
supported on the temporal line. Each plaquette fixing all four Pauli lines
then makes the temporal operator inactive in the particle test of D053(a).
Together these two statements imply the recording conditions for the
D033 initial corner at every history, including nonstationary assignments.
-/

open ParentDerivedGeneral ParentDerivedFullCarrier
open OccurrenceAndSharedRoot.ConditionalObstruction

/-- Read off the temporal row and column of the classified window.
No phase value is fixed and the three spatial labels can be permuted. -/
theorem row_of_spatial_exchange (A : WindowOperator) (x y z : Fin 4) (p q b c : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hA : markedPauliCoordinates A =
      Matrix.single 0 0 p + Matrix.single z z q + Matrix.single y x b + Matrix.single x y c) :
    A * pauliLine 0 = p • pauliLine 0 ∧ pauliLine 0 * A = p • pauliLine 0 := by
  constructor
  · apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul, map_smul, line_pauli, hA, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne q z z _ hz,
      Matrix.single_mul_single_of_ne b y x _ hx, Matrix.single_mul_single_of_ne c x y _ hy,
      Matrix.smul_single]
    simp
  · apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul, map_smul, line_pauli, hA, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne 1 0 0 _ hz.symm,
      Matrix.single_mul_single_of_ne 1 0 0 _ hy.symm, Matrix.single_mul_single_of_ne 1 0 0 _ hx.symm,
      Matrix.smul_single]
    simp

/-- Fixing each Pauli projector by conjugation implies that the matrix
in the normalized Pauli basis is diagonal. This is valid even when
different diagonal entries coincide. -/
theorem pauli_diagonal_of_fixed_lines (U : WindowOperator) (hU : IsMatrixUnitary U)
    (hf : ∀ a, adjointAction U (pauliLine a) = pauliLine a) :
    ∃ d : Fin 4 → ℂ, markedPauliCoordinates U = Matrix.diagonal d := by
  have comm (a : Fin 4) : U * pauliLine a = pauliLine a * U := by
    have eq := congrArg (fun X : WindowOperator => X * U) (hf a)
    change U * pauliLine a * Uᴴ * U = pauliLine a * U at eq
    rwa [Matrix.mul_assoc _ Uᴴ U, hU.1, Matrix.mul_one] at eq
  refine ⟨fun a => markedPauliCoordinates U a a, ?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hab]
    have h := congrArg markedPauliCoordinates (comm b)
    rw [map_mul, map_mul, line_pauli] at h
    have h' := congrArg (fun M : BoundaryV2.BoundaryMatrix => M a b) h
    simp only [Matrix.mul_single_apply_same, mul_one,
      Matrix.single_mul_apply_of_ne _ _ _ a b hab] at h'
    exact h'

/-- The six diagonal plaquettes commute. The generic central-defect
lemma in JointBase now makes each common fixed Pauli projector inactive.
This argument concerns the retained support, independently of the size
of the ternary hull. -/
theorem diagonal_line_inactive (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k)
    (hface : ∀ μ ν a, adjointAction (windowPlaquette V k j μ ν) (pauliLine a) =
      pauliLine a) (s : Fin 4) :
    act (typeSupport V k j) (pauliLine s) = 0 := by
  let B := sourceParent V hV k j
  have hf (f : ChallengeIV.Face) (a : Fin 4) :
      adjointAction (W B f) (pauliLine a) = pauliLine a :=
    hface f.val.1 f.val.2 a
  have hc (f g : ChallengeIV.Face) : Commute (W B f) (W B g) := by
    obtain ⟨d,hd⟩ := pauli_diagonal_of_fixed_lines (W B f) (w_unitary B f) (hf f)
    obtain ⟨e,he⟩ := pauli_diagonal_of_fixed_lines (W B g) (w_unitary B g) (hf g)
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (W B f * W B g) = markedPauliCoordinates (W B g * W B f)
    rw [map_mul, map_mul, hd, he, Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  apply typeSupport_kills_common_fixed V hV k j _
    (CommutingWindowFaces.faceD_central B hc)
  intro f
  change act (barred (W B f) - 1) (pauliLine s) = 0
  rw [act_subtract, act_one, barred_apply, hf, sub_self]

/-- For the actual temporal input, a temporal row and column of phase p
force zero in each of the other three output blocks. Inactivity, obtained
separately from the plaquettes, kills the retained temporal row. -/
theorem recording_of_fixed_lines (V : ParentDirections) (hV : UnitaryDirections V)
    (hrow : ∀ k j, ∃ p : ℂ, V k j * pauliLine 0 = p • pauliLine 0 ∧
      pauliLine 0 * V k j = p • pauliLine 0)
    (hface : ∀ k j μ ν a, adjointAction (windowPlaquette V k j μ ν) (pauliLine a) =
      pauliLine a) : RecordingConditions V := by
  refine ⟨hV, ?_, ?_, fun k j => diagonal_line_inactive V hV k j (hface k j) 0⟩
  · intro k j
    obtain ⟨p,_,hr⟩ := hrow k j
    have he : (windowLeft 0)ᴴ * pauliLine 0 = pauliLine 0 :=
      markedPauliCoordinates.injective ((orientation 0).trans (line_pauli 0).symm)
    exact ⟨p, by rw [recordedBlock, he, hr]⟩
  · intro k j μ hμ
    obtain ⟨p,hc,_⟩ := hrow k j
    rw [recordedBlock, Matrix.mul_assoc _ (V k j), hc, Matrix.mul_smul,
      Matrix.mul_assoc, pauliLine_product, ite_eq_right hμ, Matrix.mul_zero, smul_zero]

/-- No positivity condition on m is required for the count itself.
At grade zero there are no occurrence slots, whereas for positive grade
the retained joint density vanishes before any event projection. -/
theorem recording_regional_zero (V : ParentDirections) (hv : RecordingConditions V)
    (h : ℕ) (ell : Word h) (c : TypeAt V h ell)
    (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) :
    regionalValue V h ell c k j L m x M = 0 := by
  cases m with
  | zero =>
    simp [regionalValue, regionalCount, countInFrame, Part8Draft.count, adjointAction]
  | succ m => exact regional_zero V hv h ell c k j L (m+1) (Nat.succ_pos m) x M

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 21 · WindowNecessity -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! # Necessity of a spatial exchange and the sharp curvature range

The input is the solution's actual FieldIdentity, with the oriented
defect source of JointBase. Only the scalar at the chosen parent is
assumed positive. No bound on it is assumed. The source coefficient
at tt, the permutation and phases, the diagonal faces and the upper
bound all occur on the conclusion side.

Read spatial indices x,y,z as a permutation of the nonzero labels in
the normalized Pauli basis. A matrix unit uses output row, input column.
-/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OccurrenceAndSharedRoot.ConditionalObstruction

/-- The permitted form of one parent. The permutation is local to this
parent. A relabelling of all histories by one permutation is not assumed.
The fourth power is the relative phase detected by the oriented face. -/
def SpatialExchange (A : WindowOperator) (R : ℝ) : Prop :=
  ∃ x y z : Fin 4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ p q b c : ℂ, star p * p = 1 ∧ star q * q = 1 ∧ star b * b = 1 ∧ star c * c = 1 ∧
      markedPauliCoordinates A = Matrix.single 0 0 p + Matrix.single z z q +
        Matrix.single y x b + Matrix.single x y c ∧
      (q = p ∨ q = -p) ∧ R = 2 * ‖(c/b)^4 - 1‖

/-- Local necessity. This proof allows a history-dependent parent and
an arbitrary invertible event basis satisfying the submitted equations. -/
theorem positive_parent (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hp : 0 < R) (hr : leafScalar g k j 0 () = R) :
    R ≤ 4 ∧ intrinsicSource V k j 0 0 = -R / 2 ∧
    SpatialExchange (V k j) R ∧
    (∀ μ ν a, adjointAction (windowPlaquette V k j μ ν) (pauliLine a) = pauliLine a) := by
  obtain ⟨hface,x,y,z,hx,hy,hz,hxy,hxz,hyz,hgx,_,hgz,hcomm,hne,a,ha,hline⟩ :=
    local_reduction V hV g hg hf k j R hp hr
  obtain ⟨p,q,b,c,hp',hq,hb,hc,hM⟩ := forced_pattern V hV g hg k j x y z hx hy hz
    hxy hxz hyz a ha hline hcomm hne (by linarith only [hp,hgz])
  obtain ⟨hsign,hphase,hbound⟩ := phase_restriction V k j x y z hx hy hz hxy hxz hyz
    p q b c hp' hq hb hc hM hgx
  exact ⟨by linarith only [hbound,hgz], source_tt_of_scalar V g hg hf k j R hr,
    ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,p,q,b,c,hp',hq,hb,hc,hM,hsign,
      by linarith only [hphase,hgz]⟩,hface⟩

/-- Sufficiency here concerns existence at a scalar level. The converse
does not claim that every assignment of the allowed column phases works. -/
theorem positive_curvature_range (R : ℝ) :
    (0 < R ∧ ∃ (V : ParentDirections) (g : EventRepresentation),
      UnitaryDirections V ∧ RealizesGeometry V g ∧ FieldIdentity V g ∧
      (∀ k j L η, leafScalar g k j L η = R)) ↔ R ∈ Set.Ioc (0:ℝ) 4 := by
  constructor
  · rintro ⟨hp,V,g,hV,hg,hf,hr⟩
    exact ⟨hp,(positive_parent V hV g hg hf 0 () R hp (hr 0 () 0 ())).1⟩
  · intro h
    let c : ArcFamily.Level := ⟨R,h⟩
    obtain ⟨hV,hg,hf,hr,_⟩ := ArcFamily.family c
    exact ⟨h.1,_,_,hV,hg,hf,hr⟩

/-- Passage from positive curvature at each history to the actual
recording conditions. No constancy of the positive scalar is needed. -/
theorem forced_recording (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ()) :
    RecordingConditions V := by
  have h (k : ℕ) (j : Word k) := positive_parent V hV g hg hf k j _ (hp k j) rfl
  apply recording_of_fixed_lines V hV _ (fun k j => (h k j).2.2.2)
  intro k j
  obtain ⟨x,y,z,hx,hy,hz,_,_,_,p,q,b,c,_,_,_,_,hM,_⟩ := (h k j).2.2.1
  exact ⟨p,row_of_spatial_exchange (V k j) x y z p q b c hx hy hz hM⟩

/-- The obstruction precedes selection by event, region, or type.
The quantifiers allow the source history and the observer to differ. -/
theorem zero_retained_joint (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ())
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m) :
    jointState V h ell k j L m = 0 :=
  joint_zero V (forced_recording V hV g hg hf hp) h ell k j L m hm

/-- The D058 count is zero for every grade. At m = 0 the count is empty.
For m > 0 the retained image of the generated record has weight zero.
This does not set the trace of the full D033 state to zero. -/
theorem zero_all_regions (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ())
    (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k)
    (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) :
    regionalValue V h ell c k j L m x M = 0 :=
  recording_regional_zero V (forced_recording V hV g hg hf hp) h ell c k j L m x M

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 22 · ExchangeTable -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# Comparing all six faces with the phase table

The normal spatial axis has three possible positions. Put the other two
spatial labels in increasing order to preserve the orientation of their
common face. The four transverse plaquettes can acquire a common minus
sign, which disappears from their conjugation actions and Gram sums.
-/
namespace PhaseCalculation
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Canonical axis order mapped to the actual axes. -/
def labels (d : Fin 3) : Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![0,1,3,2], ![0,2,3,1]] d

def axes (d : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (labels d) (by fin_cases d <;> decide)

/-- Translate the ordered list of six faces and resort the labels within
each face as required by the original plaquette index. -/
def indices (d : Fin 3) : Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5], ![0,2,1,4,3,5], ![1,2,0,5,3,4]] d

def faces (d : Fin 3) : Fin 6 ≃ ChallengeIV.Face :=
  (Equiv.ofBijective (indices d) (by fin_cases d <;> decide)).trans
    BoundaryV2.orientedPlaquetteEquiv

/-- An odd permutation changes the sign of i in Pauli multiplication. -/
def orient (d : Fin 3) : ℂ :=
  if d = 1 then -Complex.I else Complex.I

def children (d : Fin 3) (p q b c : ℂ) : Fin 4 → Mat :=
  let u := orient d
  ![!![p,0,0,0; 0,0,c,0; 0,b,0,0; 0,0,0,q],
    !![0,0,0,-u*c; 0,p,0,0; 0,0,q,0; u*b,0,0,0],
    !![0,0,0,u*b; 0,q,0,0; 0,0,p,0; -u*c,0,0,0],
    !![q,0,0,0; 0,0,-b,0; 0,-c,0,0; 0,0,0,p]]

theorem children_formula (d : Fin 3) (p q b c : ℂ) (i : Fin 4) :
    let l := labels d
    let M := exchange (l 1) (l 2) (l 3) p q b c
    (child M (l i)).submatrix l l = children d p q b c i := by
  dsimp only
  ext a h
  fin_cases d <;> fin_cases i <;> fin_cases a <;> fin_cases h <;>
    simp only [Matrix.submatrix_apply,child,Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four] <;>
    norm_num [labels, exchange, children, orient, BoundaryV2.leftPauliInPauliBasis,
      Matrix.single_apply, Matrix.one_apply] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The model phase is the ratio of the two exchanged columns. -/
def modelPhase (b c : ℂ) (hb : star b * b = 1) (hc : star c * c = 1) : unitary ℂ :=
  ⟨b/c, by
    have ht : star (b/c) * (b/c) = 1 := by
      rw [star_div₀, div_mul_div_comm, hb, hc, div_one]
    exact ⟨ht,(mul_comm _ _).trans ht⟩⟩

def sign (p q : ℂ) (n : Fin 6) : ℂ := if n = 2 ∨ n = 3 then 1 else p/q

/-- The model plaquette, with the possible common sign on the four other faces. -/
def signedFace (p q : ℂ) (w : unitary ℂ) (n : Fin 6) : Mat :=
  sign p q n • BoundaryV2.spatialSwapPlaquetteInPauli w n

theorem child_product (d : Fin 3) (p q b c : ℂ) (hp : star p * p = 1)
    (hb : star b * b = 1) (hc : star c * c = 1) (hq : q = p ∨ q = -p) (n : Fin 6) :
    let i := (BoundaryV2.orientedPlaquetteOfFin n).val.1
    let j := (BoundaryV2.orientedPlaquetteOfFin n).val.2
    let A := children d p q b c
    A i * A j = signedFace p q (modelPhase b c hb hc) n * (A j * A i) := by
  have np := ne_phase hp
  have nb := ne_phase hb
  have nc := ne_phase hc
  have nq : q ≠ 0 := by rcases hq with rfl|rfl <;> simp [np]
  have hs : q^2 = p^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hq
  have hw : star (b/c) = c/b := by
    rw [star_div₀, eq_inv_of_mul_eq_one_left hb, eq_inv_of_mul_eq_one_left hc, inv_div_inv]
  dsimp only
  ext r s
  fin_cases n <;> fin_cases r <;> fin_cases s <;>
    simp only [signedFace, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num [sign, modelPhase, BoundaryV2.spatialSwapPlaquetteInPauli, Matrix.diagonal_apply,
      Matrix.one_apply, children, BoundaryV2.orientedPlaquetteOfFin, hw]
  all_goals field_simp
  all_goals rw [hs]
  all_goals ring

end PhaseCalculation
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 23 · FaceMatch -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace PhaseCalculation

private theorem sign_sq (p q : ℂ) (hp : star p * p = 1) (hq : q = p ∨ q = -p)
    (n : Fin 6) : sign p q n = 1 ∨ sign p q n = -1 := by
  have np := ne_phase hp
  unfold sign
  split
  · exact Or.inl rfl
  · rcases hq with rfl|rfl <;> simp [np]

private theorem sorted_labels (d : Fin 3) (n : Fin 6) :
    let i := (BoundaryV2.orientedPlaquetteOfFin n).val.1
    let j := (BoundaryV2.orientedPlaquetteOfFin n).val.2
    (faces d n).val = (labels d i, labels d j) ∨
      ((faces d n).val = (labels d j, labels d i) ∧ n ≠ 2 ∧ n ≠ 3) := by
  fin_cases d <;> fin_cases n <;> decide

/-- Sorting a face can reverse its orientation only on a transverse
face. Its phase is real and equal to its own inverse. -/
private theorem relation_sorted (d : Fin 3) (p q b c : ℂ)
    (hp : star p * p = 1) (hb : star b * b = 1) (hc : star c * c = 1)
    (hq : q = p ∨ q = -p) (n : Fin 6) (A : Fin 4 → Mat)
    (ha : ∀ i, A (labels d i) = children d p q b c i) :
    let u := (faces d n).val.1
    let v := (faces d n).val.2
    A u * A v = signedFace p q (modelPhase b c hb hc) n * (A v * A u) := by
  dsimp only
  have hm := child_product d p q b c hp hb hc hq n
  dsimp only at hm
  rcases sorted_labels d n with h | ⟨h,h₂,h₃⟩
  · simp only [h, ha, hm]
  · simp only [h, ha, hm, signedFace, BoundaryV2.spatialSwapPlaquetteInPauli,
      ite_eq_right h₂, ite_eq_right h₃]
    rcases sign_sq p q hp hq n with he|he <;> simp [he]

def coords (d : Fin 3) : WindowOperator ≃⋆ₐ[ℂ] Mat :=
  markedPauliCoordinates.trans (Matrix.reindexStarAlgEquiv ℂ ℂ (axes d).symm)

private theorem coords_child (d : Fin 3) (V : ParentDirections) (k : ℕ) (j : Word k)
    (p q b c : ℂ) (hM : markedPauliCoordinates (V k j) =
      exchange (labels d 1) (labels d 2) (labels d 3) p q b c) (i : Fin 4) :
    coords d (childWindow V k j (labels d i)) = children d p q b c i := by
  change (markedPauliCoordinates (childWindow V k j (labels d i))).submatrix (labels d) (labels d) = _
  rw [childWindow, child_matrix, hM]
  exact children_formula d p q b c i

/-- The actual oriented faces, expressed in the canonical spatial order,
agree with the two-face phase model up to scalar sign. -/
theorem face_table (d : Fin 3) (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (p q b c : ℂ)
    (hp : star p * p = 1) (hb : star b * b = 1) (hc : star c * c = 1)
    (hq : q = p ∨ q = -p)
    (hM : markedPauliCoordinates (V k j) =
      exchange (labels d 1) (labels d 2) (labels d 3) p q b c) (i : Fin 6) :
    let P := (markedPauliCoordinates (windowPlaquette V k j
      (faces d i).val.1 (faces d i).val.2)).submatrix (axes d) (axes d)
    let B := BoundaryV2.stationaryPauliParentPlaquette
      (BoundaryV2.spatialSwapParent (modelPhase b c hb hc)) i
    P = B ∨ P = -B := by
  let A := fun a => coords d (childWindow V k j a)
  let u := (faces d i).val.1
  let v := (faces d i).val.2
  have un (a : Fin 4) : A a * (A a)ᴴ = 1 := by
    have h := congrArg (coords d) (childWindow_unitary V hV k j a).2
    simpa only [map_one, map_mul, ← Matrix.star_eq_conjTranspose, map_star] using h
  have eq : A u * A v = signedFace p q (modelPhase b c hb hc) i * (A v * A u) :=
    relation_sorted d p q b c hp hb hc hq i A (coords_child d V k j p q b c hM)
  have ht : coords d (windowPlaquette V k j u v) = signedFace p q (modelPhase b c hb hc) i := by
    have hs (X : WindowOperator) : coords d Xᴴ = (coords d X)ᴴ := map_star _ _
    rw [windowPlaquette, plaquette, map_mul, map_mul, map_mul, hs, hs]
    change A u * A v * (A u)ᴴ * (A v)ᴴ = _
    rw [eq, Matrix.mul_assoc _ (A v * A u), Matrix.mul_assoc (A v), un, Matrix.mul_one,
      Matrix.mul_assoc, un, Matrix.mul_one]
  intro P B
  have he : P = sign p q i • B := by
    dsimp only [B]
    rw [BoundaryV2.spatialSwapParent_plaquette]
    exact ht
  rw [he]
  rcases sign_sq p q hp hq i with h|h <;> simp [h]

end PhaseCalculation
end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 24 · FaceTransfer -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
## Transferring the active-type enumeration through a permutation of the Pauli lines

The six faces may be reordered. An overall sign on each plaquette is invisible
to its conjugation action and its two Gram sums. We prove an isomorphism of
the generated algebras and identify precisely the retained central sectors.
-/
namespace FaceComparison
open ParentDerivedFullCarrier ParentDerivedGeneral
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The window coordinate change lifted to operators on matrices. -/
def baseCoordinates : SourceOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryDefect :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ
    (Equiv.prodCongr BoundaryV2.windowIndexEquiv BoundaryV2.windowIndexEquiv)).trans
      (BoundaryV2.signatureFrameConjugation BoundaryV2.windowPauliFrameᴴ
        (BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary))

theorem baseCoordinates_twoSided (A B : WindowOperator) :
    baseCoordinates (twoSided A B) =
      BoundaryV2.twoSided (markedPauliCoordinates A) (markedPauliCoordinates B) := by
  let F := BoundaryV2.windowPauliFrameᴴ
  have hF := BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary
  change BoundaryV2.signatureFrameConjugation F hF
    (BoundaryV2.twoSided (windowBoundaryCoordinates A) (windowBoundaryCoordinates B)) =
    BoundaryV2.twoSided (BoundaryV2.adjointAction F (windowBoundaryCoordinates A))
      (BoundaryV2.adjointAction F (windowBoundaryCoordinates B))
  rw [BoundaryV2.signatureFrameConjugation_apply, BoundaryV2.barredUnitary_adjoint]
  simp only [BoundaryV2.barredUnitary, BoundaryV2.twoSided_mul,
    Matrix.conjTranspose_conjTranspose, BoundaryV2.adjointAction, mul_assoc]

theorem baseCoordinates_barred (U : WindowOperator) :
    baseCoordinates (barred U) =
      BoundaryV2.barredUnitary (markedPauliCoordinates U) := by
  rw [barred, baseCoordinates_twoSided, ← Matrix.star_eq_conjTranspose, map_star]
  rfl

private theorem trace_coordinates (X : WindowOperator) :
    Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
  simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
    markedPauliCoordinates_pairing (1 : WindowOperator) X

private theorem central_coordinates (sectorCoordinates : SourceOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryDefect) (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    IsCentralProjection A P ∧ P ≠ 0 ↔ BoundaryV2.IsCentralSectorProjection
      (A.map sectorCoordinates.toStarAlgHom) (sectorCoordinates P) := by
  let C := sectorCoordinates
  have hstar : C Pᴴ = (C P)ᴴ := map_star C P
  constructor
  · rintro ⟨⟨hm,⟨hs,hi⟩,hc⟩,hn⟩
    refine ⟨⟨P, hm, rfl⟩, hstar.symm.trans (congrArg C hs), ?_, ?_, ?_⟩
    · exact (map_mul C P P).symm.trans (congrArg C hi)
    · intro h
      exact hn (C.injective (h.trans (map_zero C).symm))
    · rintro Y ⟨X,hX,rfl⟩
      change C P * C X = C X * C P
      rw [← map_mul, ← map_mul, hc X hX]
  · intro h
    refine ⟨⟨?_,⟨C.injective (hstar.trans h.selfadjoint),
      C.injective ((map_mul C P P).trans h.idempotent)⟩,?_⟩,?_⟩
    · obtain ⟨X,hX,e⟩ := h.mem
      exact (C.injective e) ▸ hX
    · intro X hX
      apply C.injective
      rw [map_mul, map_mul]
      exact (h.central (C X) ⟨X,hX,rfl⟩).eq
    · intro e
      exact h.nonzero ((congrArg C e).trans (map_zero C))

private theorem minimal_coordinates (sectorCoordinates : SourceOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryDefect) (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    IsMinimalCentral A P ↔ BoundaryV2.IsMinimalCentralSectorProjection
      (A.map sectorCoordinates.toStarAlgHom) (sectorCoordinates P) := by
  let C := sectorCoordinates
  constructor
  · rintro ⟨hc,hn,hm⟩
    refine ⟨(central_coordinates sectorCoordinates A P).mp ⟨hc,hn⟩,?_⟩
    intro Y hY hmul
    obtain ⟨X,rfl⟩ := sectorCoordinates.surjective Y
    obtain ⟨hx,hne⟩ := (central_coordinates sectorCoordinates A X).mpr hY
    exact congrArg C ((hm X hx (C.injective ((map_mul C X P).trans hmul))).resolve_left hne)
  · rintro ⟨hc,hm⟩
    obtain ⟨hp,hn⟩ := (central_coordinates sectorCoordinates A P).mpr hc
    refine ⟨hp,hn,?_⟩
    intro X hX he
    by_cases hz : X = 0
    · exact Or.inl hz
    exact Or.inr (C.injective (hm (C X) ((central_coordinates sectorCoordinates A X).mp ⟨hX,hz⟩)
      ((map_mul C X P).symm.trans (congrArg C he))))


variable (e : Equiv.Perm (Fin 4))

/-- Use e to specify the labels in the original frame that correspond to
the four standard labels of the known table. -/
private def pc : WindowOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryMatrix :=
  markedPauliCoordinates.trans (Matrix.reindexStarAlgEquiv ℂ ℂ e.symm)

private def sc : SourceOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryDefect :=
  baseCoordinates.trans
    (Matrix.reindexStarAlgEquiv ℂ ℂ (Equiv.prodCongr e.symm e.symm))

private theorem pc_trace (A : WindowOperator) : Matrix.trace (pc e A) = Matrix.trace A := by
  refine Eq.trans ?_ (trace_coordinates A)
  change (∑ i, markedPauliCoordinates A (e i) (e i)) =
      ∑ i, markedPauliCoordinates A i i
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem sc_twoSided (A B : WindowOperator) :
    sc e (twoSided A B) = BoundaryV2.twoSided (pc e A) (pc e B) := by
  change Matrix.reindexStarAlgEquiv ℂ ℂ (Equiv.prodCongr e.symm e.symm)
    (baseCoordinates (twoSided A B)) = _
  rw [baseCoordinates_twoSided]
  rfl

private theorem sc_barred (U : WindowOperator) :
    sc e (barred U) = BoundaryV2.barredUnitary (pc e U) := by
  rw [barred, sc_twoSided, ← Matrix.star_eq_conjTranspose, map_star]
  rfl

private lemma barred_neg (B : BoundaryV2.BoundaryMatrix) :
    BoundaryV2.barredUnitary (-B) = BoundaryV2.barredUnitary B := by
  ext i j
  simp [BoundaryV2.barredUnitary, BoundaryV2.twoSided, Matrix.kroneckerMap_apply]

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
  (f : Fin 6 ≃ ChallengeIV.Face) (w : unitary ℂ)
  (matchP : ∀ i, let P := (markedPauliCoordinates
      (windowPlaquette V k j (f i).val.1 (f i).val.2)).submatrix e e
    let B := BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent w) i
    P = B ∨ P = -B)

include matchP in
private theorem signed_match (a : ChallengeIV.Face) :
    let U := windowPlaquette V k j a.val.1 a.val.2
    let B := BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent w) (f.symm a)
    pc e U = B ∨ pc e U = -B := by
  have h := matchP (f.symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h

include hV matchP in
private theorem face_coordinates (a : ChallengeIV.Face) :
    pc e (ChallengeIV.faceLeftGram (sourceParent V hV k j) a) =
    BoundaryV2.stationaryFaceGram (BoundaryV2.spatialSwapParent w) (f.symm a) := by
  let C := sourceParent V hV k j
  let U : WindowOperator := windowPlaquette V k j a.val.1 a.val.2
  have h : ChallengeIV.faceLeftGram C a =
      (8 : ℂ) • (1 : WindowOperator) - Uᴴ.trace • U - U.trace • Uᴴ :=
    ActualJointSpectrum.gram_formula C a.val.1 a.val.2
  have hs : pc e (Uᴴ) = (pc e U)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star]
  let B := BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent w) (f.symm a)
  rw [BoundaryV2.stationaryFaceGram_formula _ (BoundaryV2.spatialSwapParent_unitary w)]
  change pc e (ChallengeIV.faceLeftGram C a) =
    (8 : ℂ) • (1 : BoundaryV2.BoundaryMatrix) - Bᴴ.trace • B - B.trace • Bᴴ
  simp only [h, map_sub, map_smul, map_one]
  rw [← pc_trace e (Uᴴ), ← pc_trace e U, hs]
  have hm : pc e U = B ∨ pc e U = -B := signed_match e V k j f w matchP a
  rcases hm with hp | hp
  · rw [hp]
  · simp [hp]

include hV matchP in
private theorem left_coordinates (a : ChallengeIV.Face) :
    sc e (leftAction (leftGram V k j a.val.1 a.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent w) (.inl (f.symm a)) := by
  rw [leftGram_source _ hV k j a, leftAction,
    sc_twoSided, face_coordinates e V hV k j f w matchP, map_one]
  rfl

include hV matchP in
private theorem right_coordinates (a : ChallengeIV.Face) :
    sc e (twoSided (1 : WindowOperator) (rightGram V k j a.val.1 a.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent w) (.inr (.inl (f.symm a))) := by
  rw [rightGram_source _ hV k j a, sc_twoSided, face_coordinates e V hV k j f w matchP, map_one]
  rfl

include matchP in
private theorem plaquette_coordinates (a : ChallengeIV.Face) :
    sc e (barred (windowPlaquette V k j a.val.1 a.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent w) (.inr (.inr (f.symm a))) := by
  rw [sc_barred]
  rcases signed_match e V k j f w matchP a with h | h
  · rw [h]; rfl
  · rw [h,barred_neg]; rfl

/- The six left Gram actions, six right Gram actions and six plaquette
actions generate the same algebra after the simultaneous reindexing. -/
include hV matchP in
private theorem typeAlgebra_coordinates :
    (typeAlgebra V k j).map (sc e).toStarAlgHom =
      BoundaryV2.stationaryGramSectorAlgebra (BoundaryV2.spatialSwapParent w) := by
  rw [typeAlgebra, StarAlgHom.map_adjoin, BoundaryV2.stationaryGramSectorAlgebra]
  congr 1
  ext X
  constructor
  · rintro ⟨Y,⟨a,b,hab,rfl|rfl|rfl⟩,rfl⟩
    · exact ⟨_,(left_coordinates e V hV k j f w matchP ⟨(a,b),hab⟩).symm⟩
    · exact ⟨_,(right_coordinates e V hV k j f w matchP ⟨(a,b),hab⟩).symm⟩
    · exact ⟨_,(plaquette_coordinates e V k j f w matchP ⟨(a,b),hab⟩).symm⟩
  · rintro ⟨n|n|n,rfl⟩
    · let a := f n
      refine ⟨_,⟨a.val.1,a.val.2,a.property,Or.inl rfl⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, left_coordinates e V hV k j f w matchP a,
        show a = f n from rfl, Equiv.symm_apply_apply]
    · let a := f n
      refine ⟨_,⟨a.val.1,a.val.2,a.property,Or.inr (Or.inl rfl)⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, right_coordinates e V hV k j f w matchP a,
        show a = f n from rfl, Equiv.symm_apply_apply]
    · let a := f n
      refine ⟨_,⟨a.val.1,a.val.2,a.property,Or.inr (Or.inr rfl)⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, plaquette_coordinates e V k j f w matchP a,
        show a = f n from rfl, Equiv.symm_apply_apply]

include hV matchP in
private theorem defect_coordinates (a : ChallengeIV.Face) :
    sc e (faceD (sourceParent V hV k j) a) =
      BoundaryV2.stationaryOrientedDefect (BoundaryV2.spatialSwapParent w) (f.symm a) := by
  change sc e (barred (windowPlaquette V k j a.val.1 a.val.2) - 1) = _
  rw [map_sub, map_one, plaquette_coordinates e V k j f w matchP]
  rfl

include hV matchP in
private theorem activity_coordinates (P : SourceOperator) :
    active V k j P ↔ ∃ n, sc e P *
      BoundaryV2.stationaryOrientedDefect (BoundaryV2.spatialSwapParent w) n ≠ 0 := by
  rw [active_faces_source _ hV]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨f.symm a,?_⟩
    rw [← defect_coordinates e V hV k j f w matchP, ← map_mul]
    intro h0
    exact h ((sc e).injective (h0.trans (map_zero (sc e)).symm))
  · rintro ⟨n,h⟩
    refine ⟨f n,?_⟩
    intro h0
    have h1 := (congrArg (sc e) h0).trans (map_zero (sc e))
    rw [map_mul, defect_coordinates e V hV k j f w matchP, Equiv.symm_apply_apply] at h1
    exact h h1

include hV matchP in
private theorem retained_iff_activeRow (P : SourceOperator) :
    P ∈ retainedTypes V k j ↔ sc e P ∈
      BoundaryV2.stationaryGramDiagonalDefectSectors (BoundaryV2.spatialSwapParent w) := by
  rw [retainedTypes_spec, BoundaryV2.stationaryGramDiagonalDefectSectors_exhaustive _
    (BoundaryV2.spatialSwapParent_unitary w) (BoundaryV2.spatialSwapPlaquette_isDiagonal w),
    minimal_coordinates (sc e), typeAlgebra_coordinates e V hV k j f w matchP,
    activity_coordinates e V hV k j f w matchP]

include hV matchP in
private theorem count_transfer :
    Fintype.card (TypeAt V k j) =
      (BoundaryV2.stationaryGramDiagonalDefectSectors (BoundaryV2.spatialSwapParent w)).card := by
  let corr := retained_iff_activeRow e V hV k j f w matchP
  let E : TypeAt V k j ≃ ↥(BoundaryV2.stationaryGramDiagonalDefectSectors
      (BoundaryV2.spatialSwapParent w)) :=
    { toFun := fun c => ⟨sc e c.val, (corr c.val).mp c.property⟩
      invFun := fun d => ⟨(sc e).symm d.val, (corr _).mpr
        (((sc e).apply_symm_apply d.val).symm ▸ d.property)⟩
      left_inv := fun c => Subtype.ext ((sc e).symm_apply_apply c.val)
      right_inv := fun d => Subtype.ext ((sc e).apply_symm_apply d.val) }
  rw [Fintype.card_congr E, Fintype.card_coe]

end FaceComparison

/-- Signed agreement with all six plaquettes of a spatial exchange suffices
to transport the active type count. This uses the actual D053 activity test,
so inactive central sectors never enter the count. -/
theorem faceTransfer (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k)
    (e : Equiv.Perm (Fin 4)) (f : Fin 6 ≃ ChallengeIV.Face) (w : unitary ℂ)
    (matchP : ∀ i, let P := (markedPauliCoordinates
        (windowPlaquette V k j (f i).val.1 (f i).val.2)).submatrix e e
      let B := BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent w) i
      P = B ∨ P = -B)
    (hn : (w^2)^2 ≠ 1) (b : Bool) (hb : (w^2)^4 = 1 ↔ b=true) :
    Fintype.card (TypeAt V k j) = if b then 10 else 12 := by
  rw [FaceComparison.count_transfer e V hV k j f w matchP, BoundaryV2.swapPhaseRetainedRows_exact w hn b hb,
    Finset.card_image_of_injective _ ArcFamily.projectors_injective]
  cases b
  · exact BoundaryV2.swapPhaseRetainedRows_count.1
  · exact BoundaryV2.swapPhaseRetainedRows_count.2

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 25 · PhaseEndpoint -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! ## Endpoint of the phase separation

For a point on the unit circle the distance to 1 reaches two exactly at
−1. In the window formula the point is the inverse fourth power of the
phase ratio. The positive-source assumption excludes the other root 1.
-/
private theorem antipode (u : ℂ) (hu : ‖u‖ = 1) (hd : ‖u-1‖ = 2) :
    u = -1 := by
  have hn := Complex.normSq_eq_norm_sq u
  have hm := Complex.normSq_eq_norm_sq (u-1)
  rw [hu, Complex.normSq_apply] at hn
  rw [hd, Complex.normSq_apply] at hm
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hm
  have hr : u.re = -1 := by linarith only [hn,hm]
  rw [hr] at hn
  have hi : u.im = 0 := by nlinarith only [hn]
  exact Complex.ext (by simp [hr]) (by simp [hi])

/-- This equivalence determines when the opposite orientations merge.
It uses the actual scalar expression and allows arbitrary unitary phases. -/
theorem phase_endpoint (w : unitary ℂ) (s : ℝ) (h : s = ‖((w : ℂ)⁻¹)^4 - 1‖) (hs : 0 < s) :
    (w^2)^2 ≠ 1 ∧ ((w^2)^4 = 1 ↔ 2*s = 4) := by
  let u := ((w : ℂ)⁻¹)^4
  have hu : ‖u‖ = 1 := by
    have hww : ‖(w : ℂ)‖ * ‖(w : ℂ)‖ = 1 := by
      simpa only [norm_mul, norm_star, norm_one] using congrArg norm w.property.1
    have hw : ‖(w : ℂ)‖ = 1 := by nlinarith [norm_nonneg (w : ℂ)]
    simp [u, norm_pow, hw]
  have ht : u ≠ 1 := by
    intro e
    change s = ‖u-1‖ at h
    rw [e, sub_self, norm_zero] at h
    exact (ne_of_gt hs) h
  have hsquare : u ^ 2 = 1 ↔ (w ^ 2) ^ 4 = 1 := by
    rw [show u ^ 2 = (((w : ℂ) ^ 2) ^ 4)⁻¹ by
      simp only [u,inv_pow,← pow_mul], inv_eq_one]
    constructor
    · intro he
      apply Subtype.ext
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    · intro he
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using
        congrArg (fun a : unitary ℂ => (a : ℂ)) he
  refine ⟨?_, hsquare.symm.trans ?_⟩
  · intro he
    apply ht
    have hw := congrArg (fun a : unitary ℂ => (a : ℂ)) he
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, ← pow_mul] at hw
    change (w : ℂ)^4 = 1 at hw
    simp [u,inv_pow,hw]
  constructor
  · intro h2
    have he : u = -1 :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (show u^2 = (1:ℂ)^2 by simpa using h2)).resolve_left ht
    change s = ‖u-1‖ at h
    rw [he,show (-1:ℂ)-1 = -2 by norm_num] at h
    norm_num at h
    linarith
  · intro he
    have hd : ‖u-1‖ = 2 := by
      change s = ‖u-1‖ at h
      linarith
    rw [antipode u hu hd]
    norm_num

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 26 · PhaseCount -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# Enumeration after the phase restriction

The three positions of the normal direction, and the exchange of the
other two labels, are exhausted explicitly. A change of labels transports
the entire sector algebra and its activity test together.
-/
open PhaseCalculation

private theorem sorted_phase_count (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (d : Fin 3) (p q b c : ℂ)
    (hp : star p * p = 1) (hb : star b * b = 1) (hc : star c * c = 1)
    (hM : markedPauliCoordinates (V k j) =
      exchange (labels d 1) (labels d 2) (labels d 3) p q b c)
    (hsgn : q = p ∨ q = -p) (R : ℝ) (hR : R = 2*‖(c/b)^4-1‖) (hpos : 0 < R) :
    Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12 := by
  let w := modelPhase b c hb hc
  let s := ‖(c/b)^4-1‖
  have he : s = ‖((w : ℂ)⁻¹)^4-1‖ := by
    change s = ‖(b/c)⁻¹ ^ 4 - 1‖
    rw [inv_div]
  have hR' : R = 2*s := hR
  have hs : 0 < s := by linarith
  obtain ⟨hn,heq⟩ := phase_endpoint w s he hs
  let peak := decide (R = 4)
  have hpeak : (w^2)^4 = 1 ↔ peak = true := by
    rw [heq, ← hR']
    simp [peak]
  rw [faceTransfer V hV k j (axes d) (faces d) w
    (face_table d V hV k j p q b c hp hb hc hsgn hM) hn peak hpeak]
  simp [peak]

private theorem orderings : ∀ x y z : Fin 4,
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x < y → x ≠ z → y ≠ z → ∃ d : Fin 3,
      x = labels d 1 ∧ y = labels d 2 ∧ z = labels d 3 := by decide

private theorem ordered_phase_count (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x < y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q b c : ℂ) (hp : star p * p = 1) (hb : star b * b = 1) (hc : star c * c = 1)
    (hM : markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
      Matrix.single y x b + Matrix.single x y c)
    (hsgn : q = p ∨ q = -p) (R : ℝ) (hR : R = 2*‖(c/b)^4-1‖) (hpos : 0 < R) :
    Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12 := by
  obtain ⟨d, rfl, rfl, rfl⟩ := orderings x y z hx hy hz hxy hxz hyz
  exact sorted_phase_count V hV k j d p q b c hp hb hc hM hsgn R hR hpos

/-- The number of actual retained D053 types in the given window is
twelve away from the endpoint and ten at the endpoint. This counts
available types and imposes no condition on the weight of a state. -/
theorem phase_count (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (x y z : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q b c : ℂ) (hp : star p * p = 1) (hq : star q * q = 1)
    (hb : star b * b = 1) (hc : star c * c = 1)
    (hM : markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
      Matrix.single y x b + Matrix.single x y c)
    (hsgn : q = p ∨ q = -p) (R : ℝ) (hR : R = 2*‖(c/b)^4-1‖) (hpos : 0 < R) :
    Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12 := by
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ordered_phase_count V hV k j x y z hx hy hz h hxz hyz p q b c hp hb hc hM hsgn R hR hpos
  · have hrev : markedPauliCoordinates (V k j) = Matrix.single 0 0 p + Matrix.single z z q +
        Matrix.single x y c + Matrix.single y x b := by
      rw [hM, add_right_comm]
    have hf := (phase_formula V k j x y z hx hy hz hxy hxz hyz p q b c hp hq hb hc hM).2
    have hr := (phase_formula V k j y x z hy hx hz hxy.symm hyz hxz p q c b hp hq hc hb hrev).2
    have hR' : R = 2*‖(b/c)^4-1‖ := by rw [hR, ← hf, hr]
    exact ordered_phase_count V hV k j y x z hy hx hz h hyz hxz p q c b hp hc hb hrev hsgn R hR' hpos

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 27 · HistoryWeight -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
## The generated density before restriction to retained occurrences

The D033 history operator has trace one at every finite horizon. Once the
recording conditions hold, the temporal word carries all this weight.
The assertion concerns a fresh continuation from frame j. A prefix within
a record generated at the root carries its own weight, computed by taking
the starting frame to be the root in the same theorem.

The words of different lengths label different refinements. A repeated
temporal Pauli symbol does not establish unchanged information.
-/

open OccurrenceAndSharedRoot.ConditionalObstruction

variable (V : ParentDirections) (hv : RecordingConditions V)
include hv

/-- The sole supported diagonal history block has trace one. Each other
row is zero by the action of the recorded blocks on the temporal corner.
Taking the trace over the whole generated state fixes the surviving weight. -/
theorem recording_block_trace (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    Matrix.trace (omegaBlock V k j L η η) =
      if η = temporalWord L then 1 else 0 := by
  have hz (ξ : Word L) (hn : ξ ≠ temporalWord L) :
      Matrix.trace (omegaBlock V k j L ξ ξ) = 0 := by
    rw [omegaBlock, temporal_vanish V hv k j L ξ hn, Matrix.zero_mul, Matrix.trace_zero]
  split
  · rename_i h
    subst η
    have hs : (∑ ξ : Word L, Matrix.trace (omegaBlock V k j L ξ ξ)) = 1 := by
      have ht := Omega_trace V hv.unitary k j L
      simpa only [Matrix.trace, Matrix.diag, Omega, Fintype.sum_prod_type] using ht
    rw [Finset.sum_eq_single (temporalWord L) (fun ξ _ hn => hz ξ hn) (by simp)] at hs
    exact hs
  · exact hz η (by assumption)

/-- D033 branch weight. The length-zero instance says that the empty
continuation has weight one. No division by a history weight occurs. -/
theorem recording_history_weight (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    historyWeight V k j L η = if η = temporalWord L then 1 else 0 := by
  rw [historyWeight, recording_block_trace V hv]
  split <;> simp

/-- Even the full matrix, including coherent cross terms and the window
factor, is fixed by the same word. A possible phase in each temporal block
has canceled against its adjoint. -/
theorem recording_omega_block (k : ℕ) (j : Word k) (L : ℕ) (η ξ : Word L) :
    omegaBlock V k j L η ξ =
      if η = temporalWord L ∧ ξ = temporalWord L then pauliLine 0 else 0 := by
  have hs : (pauliLine 0)ᴴ = pauliLine 0 := BoundaryV2.pauliLine_selfadjoint 0
  have hi : pauliLine 0 * pauliLine 0 = pauliLine 0 := by simp [pauliLine_product]
  have fact (a b : Word L) : omegaBlock V k j L a b =
      (continuation V k j L a * pauliLine 0) *
        (continuation V k j L b * pauliLine 0)ᴴ := by
    rw [omegaBlock, Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (pauliLine 0) (pauliLine 0), hi]
  by_cases ha : η = temporalWord L
  · by_cases hb : ξ = temporalWord L
    · subst η
      subst ξ
      rw [ite_eq_left ⟨rfl,rfl⟩]
      obtain ⟨c,hc,_⟩ := only_t V hv k j L (temporalWord L)
      have ht : Matrix.trace (pauliLine 0) = 1 := by
        have h := recording_block_trace V hv 0 () 0 ()
        split at h
        · simpa only [omegaBlock, continuation, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
        · exact False.elim (‹(() : Word 0) ≠ temporalWord 0› rfl)
      have h := recording_block_trace V hv k j L (temporalWord L)
      rw [ite_eq_left rfl, fact, hc, Matrix.conjTranspose_smul, hs, Matrix.smul_mul,
        Matrix.mul_smul, hi, smul_smul, Matrix.trace_smul, ht, smul_eq_mul, mul_one] at h
      rw [fact, hc, Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
        hi, smul_smul, h, one_smul]
    · rw [ite_eq_right (fun h => hb h.2), fact, temporal_vanish V hv k j L ξ hb,
        Matrix.conjTranspose_zero, Matrix.mul_zero]
  · rw [ite_eq_right (fun h => ha h.1), fact, temporal_vanish V hv k j L η ha,
      Matrix.zero_mul]

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 28 · PositiveResponse -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open SpatialDefectSource Part10Draft

/-! ## A positive response on the prescribed temporal input

The oriented source in the implementation examines the (t,z) cell. The
transition in D058(d) and C041(j) goes from t to z. Take the adjoint of
the entire defect sample before resolving it into sectors. The sector
labels of the two orientations need not be equal.
-/
local notation "φ" => markedPauliCoordinates
local notation "e" => BoundaryV2.boundaryMatrixUnit

/-- Recover a contributing ordered face from the indicated spatial
diagonal of the source. All three choices use the order μ < ν. -/
private theorem spatial_witness (V : ParentDirections) (k : ℕ) (j : Word k)
    (z : Fin 4) (hz : z ≠ 0) (hsz : intrinsicSource V k j z z ≠ 0) :
    ∃ μ ν : Fin 4, μ < ν ∧ defectAmplitude (windowDefect V k j) μ ν z ≠ 0 := by
  by_contra! h
  apply hsz
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  rcases (show z = 1 ∨ z = 2 ∨ z = 3 by omega) with rfl|rfl|rfl
  · norm_num [intrinsicSource, sourceCoefficients, orientedDefectSource, planes,
      Fin.sum_univ_three, h23]
  · norm_num [intrinsicSource, sourceCoefficients, orientedDefectSource, planes,
      Fin.sum_univ_three, h13]
  · norm_num [intrinsicSource, sourceCoefficients, orientedDefectSource, planes,
      Fin.sum_univ_three, h12]

/-- The two unprojected transition entries are complex conjugates. -/
theorem opposite_transition (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν z : Fin 4) :
    φ (act (windowDefect V k j μ ν) (markedPauliCoordinates.symm (e z 0))) z 0 =
      star (defectAmplitude (windowDefect V k j) μ ν z) := by
  have he : markedPauliCoordinates.symm (e z 0) = (markedPauliCoordinates.symm (e 0 z))ᴴ := by
    rw [← BoundaryV2.boundaryMatrixUnit_conjTranspose, ← Matrix.star_eq_conjTranspose,
      map_star, Matrix.star_eq_conjTranspose]
  rw [he, windowDefect_respects_adjoint, ← Matrix.star_eq_conjTranspose,
    map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  rfl

/-- The retained projections resolve the actual defect sample. A
nonzero entry of their sum requires some retained type to have the same
entry nonzero. This is stronger than a nonzero operator in some type. -/
theorem positive_response (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (z : Fin 4) (hz : z ≠ 0) (hsz : intrinsicSource V k j z z ≠ 0) :
    ∃ μ ν : Fin 4, μ < ν ∧ ∃ c : TypeAt V k j,
    0 < ‖φ (act c.val (act (windowDefect V k j μ ν)
      (markedPauliCoordinates.symm (e z 0)))) z 0‖ ^ 2 := by
  obtain ⟨μ,ν,hmn,hh⟩ := spatial_witness V k j z hz hsz
  refine ⟨μ,ν,hmn,?_⟩
  let X := markedPauliCoordinates.symm (e z 0)
  let Y := act (windowDefect V k j μ ν) X
  have hY : φ Y z 0 ≠ 0 := by
    unfold Y X
    rw [opposite_transition]
    exact star_ne_zero.mpr hh
  by_contra hn
  have hresolve : act (typeSupport V k j) Y = Y :=
    (derived_type_resolution V hV k j).2.2.2.2 μ ν hmn X
  apply hY
  rw [← hresolve, typeSupport, act_sum, map_sum, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro P hP
  by_contra hz'
  exact hn ⟨⟨P,hP⟩, pow_pos (norm_pos_iff.mpr hz') 2⟩

/-- C041(i). The entry is the squared response to the original
temporal input. This identity involves no occupation hypothesis. -/
theorem transition_trace (Y : WindowOperator) (z : Fin 4) :
    Matrix.trace (pauliLine 0 * Yᴴ * pauliLine z * Y) = (‖φ Y z 0‖^2 : ℝ) := by
  have hp (i : Fin 4) : φ (pauliLine i) = Matrix.single i i (1 : ℂ) :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine i
  have h := markedPauliCoordinates_pairing 1 (pauliLine 0 * Yᴴ * pauliLine z * Y)
  simp only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] at h
  rw [← h, map_mul, map_mul, map_mul, hp, hp, ← Matrix.star_eq_conjTranspose,
      map_star, Matrix.star_eq_conjTranspose, Matrix.mul_assoc (Matrix.single 0 0 (1 : ℂ)),
      Matrix.mul_assoc (Matrix.single 0 0 (1 : ℂ)), Matrix.trace_single_mul, one_smul,
      Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, mul_one, mul_comm,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro i _ hi
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi, zero_mul]
  · simp

/-- C041(j) at any frame and nonzero normal component. No extra
preparation replaces the prescribed temporal density. -/
theorem positive_transition_trace (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (z : Fin 4) (hz : z ≠ 0) (hsz : intrinsicSource V k j z z ≠ 0) :
    ∃ μ ν : Fin 4, μ < ν ∧ ∃ c : TypeAt V k j,
      let Y := act c.val (act (windowDefect V k j μ ν)
        (markedPauliCoordinates.symm (e z 0)))
      0 < (Matrix.trace (pauliLine 0 * Yᴴ * pauliLine z * Y)).re := by
  obtain ⟨μ,ν,hmn,c,hc⟩ := positive_response V hV k j z hz hsz
  refine ⟨μ,ν,hmn,c,?_⟩
  dsimp only
  rw [transition_trace, Complex.ofReal_re]
  exact hc

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 29 · Classification -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements Part10Draft
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! # What is positive, and what vanishes?

The type algebra tests which components of an operator can respond.
A transition tests a particular input against such a component.
The occurrence count applies the retained inclusion to the generated
density. These three constructions are evaluated on the SAME windows.

The active direction is existential. Its label z may depend on the
history. The temporal label 0 is fixed throughout. A Pauli label is
an index in the operator basis, independent of event coordinates.
-/
open OccurrenceAndSharedRoot.ConditionalObstruction

/-- A sector of the defect sends some of the temporal input to a
spatial output in the C041 trace test. The matrix unit has row z and
column 0. Reversing its indices would test the opposite transition. -/
def PositiveTransition (V : ParentDirections) (k : ℕ) (j : Word k) : Prop :=
  ∃ z : Fin 4, z ≠ 0 ∧ ∃ μ ν : Fin 4, μ < ν ∧ ∃ c : TypeAt V k j,
    let Y := act c.val (act (windowDefect V k j μ ν)
      (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit z 0)))
    0 < (Matrix.trace (pauliLine 0 * Yᴴ * pauliLine z * Y)).re

/-- The nonzero normal entry and the positive response can be witnessed
in the same direction. Only local positivity is used. -/
theorem response_at_parent (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hp : 0 < R) (hr : leafScalar g k j 0 () = R) :
    PositiveTransition V k j := by
  obtain ⟨_,x,y,z,_,_,hz,_,_,_,_,_,hgz,_⟩ := local_reduction V hV g hg hf k j R hp hr
  exact ⟨z,hz,positive_transition_trace V hV k j z hz (by linarith only [hp,hgz])⟩

/-- Count the actual TypeAt subtype of D053(a), including the endpoint
where two pairs merge. No choice of arc or ordering of the three
spatial indices is a hypothesis. -/
theorem active_type_card (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (k : ℕ) (j : Word k) (R : ℝ) (hp : 0 < R) (hr : leafScalar g k j 0 () = R) :
    Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12 := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,p,q,b,c,hp',hq,hb,hc,hM,hsgn,hR⟩ :=
    (positive_parent V hV g hg hf k j R hp hr).2.2.1
  exact phase_count V hV k j x y z hx hy hz hxy hxz hyz p q b c hp' hq hb hc hM hsgn R hR hp

/-- Main necessity theorem. The scalar can vary by parent. At every
start j the continuation is generated afresh from D033. The projection
in D055–D056 vanishes at positive grade, before any event selection.
It follows that every D058 regional value vanishes, even when the
observer and the source have different histories. A zero occurrence
does not imply an empty type algebra or a zero transition response. -/
theorem classify_positive_windows (V : ParentDirections) (g : EventRepresentation)
    (hV : UnitaryDirections V) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ()) :
    (∀ k j, let R := leafScalar g k j 0 ()
            R ≤ 4 ∧ intrinsicSource V k j 0 0 = -R / 2 ∧ SpatialExchange (V k j) R ∧
            Fintype.card (TypeAt V k j) = (if R = 4 then 10 else 12) ∧
            PositiveTransition V k j) ∧
    (∀ k j L η, historyWeight V k j L η = if η = temporalWord L then 1 else 0) ∧
    (∀ h ell k j L m, 0 < m → jointState V h ell k j L m = 0) ∧
    (∀ h ell c k j L m x M, regionalValue V h ell c k j L m x M = 0) := by
  refine ⟨?_,recording_history_weight V (forced_recording V hV g hg hf hp),
    zero_retained_joint V hV g hg hf hp,zero_all_regions V hV g hg hf hp⟩
  intro k j
  obtain ⟨hbound,htt,hex,_⟩ := positive_parent V hV g hg hf k j _ (hp k j) rfl
  exact ⟨hbound,htt,hex,active_type_card V hV g hg hf k j _ (hp k j) rfl,
    response_at_parent V hV g hg hf k j _ (hp k j) rfl⟩

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 30 · RecordSeparation -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open OccurrenceAndSharedRoot.ConditionalObstruction

/-! ## The same input before and after restriction

The observer prefix in jointRecord is read from the root. It does not
restart the experiment at that prefix. We give the actual nonzero entry
before compression at arbitrary prefix length, horizon and positive grade.
This separates the loss at the retained inclusion from a zero-weight
conditioning event. A second lemma addresses two observers at equal depth.
-/

/-- A temporal record for every factor. Four Pauli letters are used
per copy, in the order of the submitted copyWord map. -/
def temporalCopies : (m : ℕ) → Copies RecordIndex m
  | 0 => ()
  | m+1 => (((0,0),(0,0)), temporalCopies m)

private theorem append_temporal (k n : ℕ) :
    appendWord (temporalWord k) n (temporalWord n) = temporalWord (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih rfl

private theorem cast_temporal {u v : ℕ} (h : u = v) :
    cast (congrArg Word h) (temporalWord u) = temporalWord v := by
  subst v
  rfl

theorem temporal_copies_word (m : ℕ) : copyWord m (temporalCopies m) = temporalWord (4*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [temporalCopies,copyWord,ih]
    change cast _ (appendWord (temporalWord 4) (4*m) (temporalWord (4*m))) = _
    rw [append_temporal]
    exact cast_temporal (by omega)

/-- The very block with weight one gives a zero raw carrier state
for every represented history. The first equality uses the unfiltered
record, the second uses the retained inclusion on both sides. -/
theorem record_before_and_after (V : ParentDirections) (g : EventRepresentation)
    (hV : UnitaryDirections V) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ())
    (h : ℕ) (ell : Word h) (k L m : ℕ) (hm : 0 < m) :
    let w := (temporalWord L, temporalCopies m)
    jointRecord V k (temporalWord k) L m w w = 1 ∧
    rawCarrierState V h ell k (temporalWord k) L m = 0 := by
  have hv := forced_recording V hV g hg hf hp
  refine ⟨?_,raw_zero V hv h ell k (temporalWord k) L m hm⟩
  simp only [jointRecord,prefixMatrix,historyMatrix,temporal_copies_word,append_temporal]
  exact (recording_block_trace V hv 0 () _ _).trans (ite_eq_left rfl)

/-- Two distinct equal-depth words in one record from the root cannot
both have positive weight here. This does not remove either labelled
frame from the family or identify the information at unequal depths. -/
theorem unique_positive_history (V : ParentDirections) (g : EventRepresentation)
    (hV : UnitaryDirections V) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, 0 < leafScalar g k j 0 ())
    (k : ℕ) (jA jB : Word k)
    (ha : 0 < historyWeight V 0 () k jA) (hb : 0 < historyWeight V 0 () k jB) : jA = jB := by
  have hv := forced_recording V hV g hg hf hp
  have ht (j : Word k) (hj : 0 < historyWeight V 0 () k j) : j = temporalWord k := by
    rw [recording_history_weight V hv 0 () k j] at hj
    by_contra hne
    rw [ite_eq_right hne] at hj
    exact lt_irrefl _ hj
  exact (ht jA ha).trans (ht jB hb).symm

end
end PalomarChallenge.Part9Draft.Necessity
end

/-! ## 31 · JointRange -/
section
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft Part10Draft GaugeStatements ArcFamily
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-!
# Consequences for the joint realization

Keep every pointwise clause of palomar_challenge on the same witnesses.
The forward argument uses only the indicated parts of RealizesStartingRules.
It neither assumes the tt equality nor uses the marked action to deduce
the form of a parent. The reverse direction uses the submitted construction
via phase_challenge. This supplement can be checked before Solution.lean.
-/

/-- The source entry follows from the rules. The upper bound and the
occurrence obstruction follow without the extra hypotheses in the
selected joint theorem. No equality of source and observer is required. -/
theorem starting_rules_consequences (I : Type) [Infinite I]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (V : ParentDirections) (g : EventRepresentation) (R : ℝ) (hp : 0 < R)
    (hs : RealizesStartingRules I S r V g)
    (hr : ∀ k j L η, leafScalar g k j L η = R) :
    R ≤ 4 ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
    (∀ k j, SpatialExchange (V k j) R ∧
      Fintype.card (TypeAt V k j) = (if R = 4 then 10 else 12) ∧ PositiveTransition V k j) ∧
    (∀ h ell c k j L m x M, regionalValue V h ell c k j L m x M = 0) := by
  obtain ⟨_,_,_,hV,_,hg,hf,_⟩ := hs
  have hp' (k : ℕ) (j : Word k) : 0 < leafScalar g k j 0 () :=
    lt_of_lt_of_eq hp (hr k j 0 ()).symm
  have h (k : ℕ) (j : Word k) := positive_parent V hV g hg hf k j R hp (hr k j 0 ())
  refine ⟨(h 0 ()).1,fun k j => (h k j).2.1,?_,zero_all_regions V hV g hg hf hp'⟩
  intro k j
  exact ⟨(h k j).2.2.1,active_type_card V hV g hg hf k j R hp (hr k j 0 ()),
    response_at_parent V hV g hg hf k j R hp (hr k j 0 ())⟩

/-- The existential conclusion for one I and one R. The global facts
about infinite ambient spaces are independent of R. This definition
imposes no interval restriction on R. -/
def JointRealizationAt (I : Type) [Infinite I] (R : ℝ) : Prop :=
  ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (V : ParentDirections) (g : EventRepresentation),
    (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
    RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
    (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
    ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s,
      Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M

/-- Sharp positive range for the full pointwise joint conclusion.
The upper endpoint is attained. The statement leaves R ≤ 0 open. -/
theorem joint_positive_range (I : Type) [Infinite I] (R : ℝ) :
    (0 < R ∧ JointRealizationAt I R) ↔ R ∈ Set.Ioc (0:ℝ) 4 := by
  constructor
  · rintro ⟨hp,S,r,V,g,hr,_,hs,_⟩
    exact ⟨hp,(starting_rules_consequences I S r V g R hp hs hr).1⟩
  · intro h
    let c : Level := ⟨R,h⟩
    obtain ⟨_,S,r,V,g,hV,hg,hs,hdec,ha,hd,hfaith,hm⟩ := phase_challenge (atLevel c) I
    subst V
    subst g
    have htt := (starting_rules_consequences I S r _ _ R h.1 hs (invariant c)).2.1
    exact ⟨h.1,S,r,_,_,invariant c,htt,hs,hdec,ha,hd,hfaith,hm⟩

end
end PalomarChallenge.Part9Draft.Necessity
end
