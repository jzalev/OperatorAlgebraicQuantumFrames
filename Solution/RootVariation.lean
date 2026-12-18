module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# Two event assignments for one family of records

This is a test of the hypotheses of G029 in the selected Lean statement.
Both assignments use exactly the same parent directions, ordered tangent map
and transports. The second assignment violates the extra normalization
E_{j|j} = I at the empty frame. It is therefore excluded by S.III.3(ii).
-/

namespace PalomarChallenge.Part9Draft.RootVariation
open Part8Draft GaugeStatements
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (p : ArcFamily.Arc)

/-- Translate each of the four nonempty first-symbol blocks at the root. -/
def offset (k : ℕ) : (L : ℕ) → EventQuery L
  | 0, _ => 0
  | n+1, η => if k = 0 then Pi.single (splitFirst n η).1 1 else 0

def changed : EventRepresentation :=
  { ArcFamily.geometry p with
    events := fun k j L η => (ArcFamily.geometry p).events k j L η + offset k L η }

private theorem offset_first (k n : ℕ) (μ : Fin 4) (η : Word n) :
    offset k (n+1) (firstWord n μ η) = offset k 1 ((),μ) := by
  simp only [offset, splitFirst_firstWord, splitFirst]

private theorem offset_append (k n : ℕ) (η : Word (n+1)) (ν : Fin 4) :
    offset k (n+1+1) (η,ν) = offset k (n+1) η := by
  rw [← firstWord_splitFirst n η, ← firstWord_succ, offset_first, offset_first]

theorem at_later_frame (k : ℕ) (j : Word (k+1)) (L : ℕ) :
    (changed p).events (k+1) j L = (ArcFamily.geometry p).events (k+1) j L := by
  funext η
  cases L <;> simp [changed, offset]

private theorem changed_origin (k : ℕ) (j : Word k) :
    (changed p).events k j 0 () = 0 := by
  change (ArcFamily.geometry p).events k j 0 () + 0 = 0
  rw [(ArcFamily.realizes_geometry p).origin, add_zero]

private theorem one_original (k : ℕ) (j : Word k) (μ : Fin 4) :
    (ArcFamily.geometry p).events k j 1 ((),μ) = Pi.single μ 1 := by
  change Pi.single μ 1 + (ArcFamily.transport p μ)⁻¹ *ᵥ (0 : EventPoint) = _
  rw [Matrix.mulVec_zero, add_zero]

theorem one_changed (μ : Fin 4) :
    (changed p).events 0 () 1 ((),μ) = Pi.single μ 1 + Pi.single μ 1 := by
  change (ArcFamily.geometry p).events 0 () 1 ((),μ) + Pi.single μ 1 = _
  rw [one_original]

theorem two_original (μ ν : Fin 4) :
    (ArcFamily.geometry p).events 0 () 2 (((),μ),ν) =
      Pi.single μ 1 + (ArcFamily.transport p μ)⁻¹ *ᵥ Pi.single ν 1 := by
  change Pi.single μ 1 + (ArcFamily.transport p μ)⁻¹ *ᵥ
    (ArcFamily.geometry p).events 1 ((),μ) 1 ((),ν) = _
  rw [one_original]

theorem two_changed (μ ν : Fin 4) :
    (changed p).events 0 () 2 (((),μ),ν) =
      (Pi.single μ 1 + (ArcFamily.transport p μ)⁻¹ *ᵥ Pi.single ν 1) + Pi.single μ 1 := by
  change (ArcFamily.geometry p).events 0 () 2 (((),μ),ν) + Pi.single μ 1 = _
  rw [two_original]

/-- Subtracting the first-step origin removes exactly the block translation. -/
private theorem changed_update (k : ℕ) (j : Word k) (n : ℕ) (μ α : Fin 4) :
    coordinateObservable n ((changed p).events (k+1) (j,μ) n) α =
      advanceEventObservable (changed p) k j n μ
        (fun β => coordinateObservable (n+1) ((changed p).events k j (n+1)) β) α := by
  rw [at_later_frame, (ArcFamily.realizes_geometry p).update k j n μ α]
  unfold advanceEventObservable
  apply Finset.sum_congr rfl
  intro β _
  refine congrArg (fun X : Operator (Word n) => (ArcFamily.transport p μ α β : ℂ) • X) ?_
  ext η ξ
  by_cases he : η = ξ
  · subst ξ
    simp only [coordinateObservable, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, changed, Pi.add_apply, Complex.ofReal_add, offset_first,
      add_sub_add_right_eq_sub]
  · have hf : firstWord n μ η ≠ firstWord n μ ξ := fun h =>
      he (by simpa only [splitFirst_firstWord, Prod.mk.injEq, true_and] using
        congrArg (splitFirst n) h)
    simp [coordinateObservable, Matrix.diagonal_apply_ne _ hf, he]

theorem basis_at_root :
    eventBasis (changed p) 0 () 0 () = (2 : ℝ) • (1 : EventMatrix) := by
  ext α μ
  change (changed p).events 0 () 1 ((),μ) α - (changed p).events 0 () 0 () α = _
  rw [one_changed, changed_origin]
  by_cases h : α = μ
  · subst μ
    norm_num [Matrix.smul_apply]
  · norm_num [Pi.single_apply, Matrix.one_apply, Matrix.smul_apply, h, Ne.symm h]

theorem basis_later (k : ℕ) (j : Word (k+1)) (L : ℕ) (η : Word L) :
    eventBasis (changed p) (k+1) j L η =
      eventBasis (ArcFamily.geometry p) (k+1) j L η := by
  ext α μ
  simp only [eventBasis, at_later_frame]

theorem basis_positive (k : ℕ) (j : Word k) (n : ℕ) (η : Word (n+1)) :
    eventBasis (changed p) k j (n+1) η =
      eventBasis (ArcFamily.geometry p) k j (n+1) η := by
  ext α μ
  simp only [eventBasis, changed, Pi.add_apply, offset_append, add_sub_add_right_eq_sub]

theorem nondegenerate (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    (eventBasis (changed p) k j L η).det ≠ 0 := by
  cases k with
  | succ k =>
    rw [basis_later]
    exact (ArcFamily.realizes_geometry p).nondegenerate _ _ _ _
  | zero =>
    cases j
    cases L with
    | zero =>
      cases η
      rw [basis_at_root, Matrix.det_smul, Matrix.det_one]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero
    | succ n =>
      rw [basis_positive]
      exact (ArcFamily.realizes_geometry p).nondegenerate _ _ _ _

private theorem metric_positive (k : ℕ) (j : Word k) (n : ℕ) (η : Word (n+1)) :
    leafMetric (changed p) k j (n+1) η = minkowskiForm := by
  unfold leafMetric
  rw [basis_positive]
  exact rooted_metric (fun _ _ => ArcFamily.transport p)
    (ArcFamily.realizes_geometry p).step_invertible
    (ArcFamily.realizes_geometry p).metric_compatible
    (fun _ _ => ArcFamily.tangent p) (n+1) k j η

theorem realizes :
    RealizesGeometry (ArcFamily.parent p) (changed p) := by
  have h := ArcFamily.realizes_geometry p
  refine ⟨changed_origin p, changed_update p, nondegenerate p, h.tangent_injective,
    h.temporal_line, h.step_action, h.step_invertible, h.metric_compatible,
    h.successive_loop, ?_, ?_⟩
  · intro k j L η ξ _
    cases L with
    | zero => cases η; cases ξ; rfl
    | succ n =>
      exact (metric_positive p k j n η).trans (metric_positive p k j n ξ).symm
  · intro k j L η
    apply leaf_riemann_symmetries_of_intrinsic _ _ _ _ _ (nondegenerate p k j L η)
    convert ArcFamily.intrinsic_riemann p using 1
    funext α β μ ν
    simp [intrinsicLoweredRiemann, tangentCurvature, minkowskiForm,
      Matrix.diagonal_apply, ite_mul, changed, ArcFamily.geometry, rootedRepresentation]

theorem scalar_same (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (changed p) k j L η = leafScalar (ArcFamily.geometry p) k j L η :=
  (leafScalar_intrinsic (changed p) k j L η (nondegenerate p k j L η)).trans
    (leafScalar_intrinsic (ArcFamily.geometry p) k j L η
      ((ArcFamily.realizes_geometry p).nondegenerate k j L η)).symm

private theorem changed_field : FieldIdentity (ArcFamily.parent p) (changed p) := by
  unfold FieldIdentity
  rw [ArcFamily.sourceNormalization_eq_one]
  exact ⟨one_ne_zero, ArcFamily.all_leaves p _ (fun _ _ => rfl) (nondegenerate p)⟩

/-- Read the coefficient test at the next frame, whose own basis remains I. -/
private theorem changed_coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci (changed p) k j L η -
      (a * leafScalar (changed p) k j L η) • leafMetric (changed p) k j L η =
      κ • leafSource (ArcFamily.parent p) (changed p) k j L η) ↔ a = 1/2 ∧ κ = 1 := by
  constructor
  · intro h
    have he := nondegenerate p 1 ((),0) 0 ()
    have hb : eventBasis (changed p) 1 ((),0) 0 () = 1 := by
      rw [basis_later]
      exact rooted_basis_origin _ _ _ _
    have eq := h 1 ((),0) 0 ()
    rw [leafRicci_intrinsic _ 1 ((),0) 0 () he, scalar_same p, ArcFamily.scalar p] at eq
    unfold leafMetric leafSource intrinsicSource sourceCoefficients at eq
    have hr (k : ℕ) (j : Word k) := ArcFamily.intrinsicRicci_value p (changed p) k j rfl
    erw [ArcFamily.source_value p, hb, hr] at eq
    simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at eq
    have h11 := congrArg (fun M : EventMatrix => M 1 1) eq
    have h00 := congrArg (fun M : EventMatrix => M 0 0) eq
    norm_num [minkowskiForm, Matrix.diagonal_apply, Matrix.smul_apply] at h11 h00
    have ha : a = 1/2 := by
      apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
      linarith
    refine ⟨ha, ?_⟩
    rw [ha] at h00
    apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
    linarith
  · rintro ⟨rfl, rfl⟩ k j L η
    simpa only [leafEinstein, ArcFamily.sourceNormalization_eq_one, one_div, inv_mul_eq_div]
      using (changed_field p).2 k j L η

theorem starting_rules {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)}
    (h : RealizesStartingRules I S r (ArcFamily.parent p) (ArcFamily.geometry p)) :
    RealizesStartingRules I S r (ArcFamily.parent p) (changed p) := by
  obtain ⟨h0, hs, hd, hu, hw, _, _, _, _, hc, hr⟩ := h
  exact ⟨h0, hs, hd, hu, hw, realizes p, changed_field p,
    path_snapshot_contract _ hu _, changed_coefficients p, hc, hr⟩

/-- The actual D033 record at the one-step temporal word has unit weight. -/
theorem temporal_weight : historyWeight (ArcFamily.parent p) 0 () 1 ((),0) = 1 := by
  have hw : windowLeft 0 = 1 := by
    change (1 : Operator (Fin 2)) ⊗ₖ (1 : Operator (Fin 2))ᵀ = _
    rw [Matrix.transpose_one, Matrix.one_kronecker_one]
  have hp := ArcFamily.step_action p 0 () 0 ![1,0,0,0]
  rw [show ArcFamily.transport p 0 = 1 from rfl, Matrix.one_mulVec,
    ArcFamily.temporal_line, barred_apply, childWindow, hw, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at hp
  unfold adjointAction at hp
  have hi : pauliLine 0 * pauliLine 0 = pauliLine 0 := by simp [pauliLine_product]
  have hs : (pauliLine 0)ᴴ = pauliLine 0 := BoundaryV2.pauliLine_selfadjoint 0
  have hω : omegaBlock (ArcFamily.parent p) 0 () 1 ((),0) ((),0) = pauliLine 0 := by
    change (recordedBlock (ArcFamily.parent p 0 ()) 0 * 1) * pauliLine 0 *
      (recordedBlock (ArcFamily.parent p 0 ()) 0 * 1)ᴴ = _
    rw [Matrix.mul_one, recordedBlock, hw, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.conjTranspose_mul, hs]
    calc
      _ = pauliLine 0 * (ArcFamily.parent p 0 () * pauliLine 0 *
            (ArcFamily.parent p 0 ())ᴴ) * pauliLine 0 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp, hi, hi]
  have ht : Matrix.trace (pauliLine 0) = 1 := by
    norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      pauliLine, pauli, rawOuter, vec, Matrix.vecMulVec, Matrix.smul_apply, Matrix.one_apply]
  rw [historyWeight, hω, ht, Complex.one_re]

private theorem temporal_basis :
    eventBasis (ArcFamily.geometry p) 0 () 1 ((),0) = 1 := by
  change eventBasis (rootedRepresentation (fun _ _ => ArcFamily.transport p)
    (fun _ _ => ArcFamily.tangent p)) 0 () (0+1) (firstWord 0 0 ()) = 1
  rw [rooted_basis_first, rooted_basis_origin]
  change (1 : EventMatrix)⁻¹ * 1 = 1
  rw [inv_one, Matrix.one_mul]

/-- A difference of event fibers, and independently a difference of intervals
on a word of weight one. The two words in the first test need no positive weight. -/
def Distinguishes (V : ParentDirections) (g g' : EventRepresentation) : Prop :=
  g.events 0 () 2 (((),0),3) = g.events 0 () 2 (((),3),0) ∧
  g'.events 0 () 2 (((),0),3) ≠ g'.events 0 () 2 (((),3),0) ∧
  historyWeight V 0 () 1 ((),0) = 1 ∧
  geometricIntervalComponents g 0 () 1 0 ((),0) = 1 ∧
  geometricIntervalComponents g' 0 () 1 0 ((),0) = 4

theorem distinguishes :
    Distinguishes (ArcFamily.parent p) (ArcFamily.geometry p) (changed p) := by
  have ht : ArcFamily.transport p 0 = 1 := rfl
  have hz : ArcFamily.transport p 3 = 1 := rfl
  refine ⟨?_, ?_, temporal_weight p, ?_, ?_⟩
  · rw [two_original, two_original, ht, hz, inv_one, Matrix.one_mulVec,
      Matrix.one_mulVec, add_comm]
  · intro h
    rw [two_changed, two_changed, ht, hz, inv_one, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    have bad := congrFun h 0
    norm_num [Pi.single_apply] at bad
  · rw [geometricIntervalComponents, temporal_basis, one_original, sub_zero,
      inv_one, Matrix.one_mulVec]
    norm_num [minkowskiInterval, Pi.single_apply]
  · rw [geometricIntervalComponents, basis_positive p 0 () 0 ((),0), temporal_basis,
      one_changed, sub_zero, inv_one, Matrix.one_mulVec]
    norm_num [minkowskiInterval, Pi.single_apply]

theorem alternative {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)}
    (h : RealizesStartingRules I S r (ArcFamily.parent p) (ArcFamily.geometry p)) :
    RealizesStartingRules I S r (ArcFamily.parent p) (changed p) ∧
    (∀ k j L η, leafScalar (changed p) k j L η =
      leafScalar (ArcFamily.geometry p) k j L η) ∧
    Distinguishes (ArcFamily.parent p) (ArcFamily.geometry p) (changed p) :=
  ⟨starting_rules p h, scalar_same p, distinguishes p⟩

end
end PalomarChallenge.Part9Draft.RootVariation
