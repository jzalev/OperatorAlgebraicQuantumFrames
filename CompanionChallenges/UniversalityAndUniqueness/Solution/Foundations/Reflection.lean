module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Vocabulary
public import Solution.WindowGeometry
@[expose] public section

/-!
# The sign when the tangent identification is left free

Keep the parent and every child label. Reflect the x axis of the tangent
identification, leaving the one-step record evaluations fixed. The same
child actions then induce the x and y transports in exchanged order.
This is a comparison under RealizesGeometry. It changes the ordered
tangent identification used in the measurement construction.
-/

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Reflecting twice restores the original tangent coordinates. -/
theorem reflectX_involutive : Function.Involutive reflectX := by
  intro v
  funext i
  fin_cases i <;> simp [reflectX]

/-- Exchanging spatial indices reverses the oriented area. -/
private theorem reverse_area (μ ν : Fin 4) :
    ArcFamily.area (swapXY μ) (swapXY ν) = -ArcFamily.area μ ν := by
  fin_cases μ <;> fin_cases ν <;> norm_num [ArcFamily.area, swapXY]

variable (p : ArcFamily.Arc)

/-- The reflection intertwines the permuted and original transports. -/
theorem reflected_conjugacy (μ : Fin 4) (v : EventPoint) :
    reflectX (reflectedTransport p μ *ᵥ v) = ArcFamily.transport p μ *ᵥ reflectX v := by
  funext i
  fin_cases μ <;> fin_cases i <;>
    norm_num [reflectX, reflectedTransport, swapXY, ArcFamily.transport,
      Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_four] <;> ring

/-- The same child window realizes the reflected one-step transport on the new
tangent. -/
private theorem reflected_step (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow (ArcFamily.parent p) 0 () μ)) (reflectedTangent p v) =
      reflectedTangent p (reflectedTransport p μ *ᵥ v) := by
  simp only [reflectedTangent, LinearMap.comp_apply, ArcFamily.step_action, reflected_conjugacy]

/-- The reflection fixes the temporal line. -/
private theorem reflected_temporal : reflectedTangent p ![1,0,0,0] = pauliLine 0 := by
  have ht : reflectX ![1,0,0,0] = ![1,0,0,0] := by
    funext i
    fin_cases i <;> norm_num [reflectX]
  rw [reflectedTangent, LinearMap.comp_apply, ht, ArcFamily.temporal_line]

/-- The changed tangent is distinguishable even though its image plane is
unchanged. -/
theorem reflected_axes_differ :
    (reflectedGeometry p).tangent ≠ (ArcFamily.geometry p).tangent := by
  intro e
  have h := congrArg (fun F => F 0 () ![0,1,0,0]) e
  change ArcFamily.tangent p (reflectX ![0,1,0,0]) = ArcFamily.tangent p ![0,1,0,0] at h
  have hx := congrFun (ArcFamily.tangent_injective p h) 1
  norm_num [reflectX] at hx

/-- The reflected curvature still satisfies the required tensor symmetries. -/
private theorem reflected_symmetries : RiemannSymmetries
    (fun a b μ ν => ∑ z, minkowskiForm a z *
      (reflectedTransport p μ * reflectedTransport p ν -
        reflectedTransport p ν * reflectedTransport p μ) z b) := by
  simp only [reflectedTransport, ArcFamily.lowering, reverse_area]
  simp only [RiemannSymmetries, ArcFamily.area]
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c d <;> ring

/-- The reflected tangent satisfies the geometry conditions for the same arc
parent. -/
theorem reflected_realizes :
    RealizesGeometry (ArcFamily.parent p) (reflectedGeometry p) :=
  geometry_of_single_parent _ (ArcFamily.parent_unitary p 0 ())
    (reflectedTransport p) (reflectedTangent p)
    ((ArcFamily.tangent_injective p).comp reflectX_involutive.injective)
    (reflected_temporal p)
    (fun μ => (ArcFamily.realizes_geometry p).step_invertible 0 () (swapXY μ))
    (fun μ => ArcFamily.transport_lorentz p (swapXY μ))
    (reflected_step p) (reflected_symmetries p)

/-- The reflected assignment preserves the recorded one-step positions. -/
theorem reflected_one_step (k : ℕ) (j : Word k) (μ : Fin 4) :
    (reflectedGeometry p).events k j 1 ((),μ) =
      (ArcFamily.geometry p).events k j 1 ((),μ) := by
  change Pi.single μ 1 + (reflectedTransport p μ)⁻¹ *ᵥ 0 =
    Pi.single μ 1 + (ArcFamily.transport p μ)⁻¹ *ᵥ 0
  simp

/-- Holding branch labels fixed reverses the tangent curvature under reflection. -/
theorem reflected_curvature (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    tangentCurvature (reflectedGeometry p) k j μ ν =
    -tangentCurvature (ArcFamily.geometry p) k j μ ν := by
  apply Matrix.ext
  intro a b
  simp only [tangentCurvature, reflectedGeometry, ArcFamily.geometry, rootedRepresentation,
    reflectedTransport, Matrix.neg_apply, ArcFamily.commutator_components, reverse_area, mul_neg]

/-- The sign reversal survives contraction to the intrinsic Ricci matrix. -/
theorem reflected_ricci (k : ℕ) (j : Word k) :
    intrinsicRicci (reflectedGeometry p) k j =
    -intrinsicRicci (ArcFamily.geometry p) k j := by
  ext b ν
  simp only [intrinsicRicci, reflected_curvature, Matrix.neg_apply, Finset.sum_neg_distrib]

/-- Every reflected record has the opposite scalar, which can be tested after
reduction. -/
theorem reflected_scalar (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (reflectedGeometry p) k j L η = -(2 * ArcFamily.r p) := by
  rw [← ArcFamily.scalar p k j L η,
    leafScalar_intrinsic _ _ _ _ _ ((reflected_realizes p).nondegenerate k j L η),
    leafScalar_intrinsic _ _ _ _ _ ((ArcFamily.realizes_geometry p).nondegenerate k j L η),
    reflected_ricci, Matrix.transpose_neg, mul_neg, Matrix.trace_neg]

/-- The reflected geometry gives the opposite coupling with the original defect
source. -/
theorem reflected_coupling (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafEinstein (reflectedGeometry p) k j L η =
      (-1 : ℝ) • leafSource (ArcFamily.parent p) (reflectedGeometry p) k j L η := by
  have old := (leaf_source_iff_branch_source (ArcFamily.geometry p)
    (ArcFamily.realizes_geometry p).nondegenerate (intrinsicSource (ArcFamily.parent p))
    sourceNormalization).mp (ArcFamily.field p).2
  suffices ∀ n w d ξ, leafEinstein (reflectedGeometry p) n w d ξ =
      (-1 : ℝ) • leafSource (ArcFamily.parent p) (reflectedGeometry p) n w d ξ from
    this k j L η
  apply (leaf_source_iff_branch_source (reflectedGeometry p) (reflected_realizes p).nondegenerate
    (intrinsicSource (ArcFamily.parent p)) (-1)).mpr
  intro n w
  have pos := old n w
  dsimp only at pos ⊢
  rw [ArcFamily.sourceNormalization_eq_one, one_smul] at pos
  rw [reflected_ricci, Matrix.transpose_neg, mul_neg, Matrix.trace_neg, neg_div, neg_smul,
    neg_one_smul, ← pos]
  abel

/-- Test two real coefficients against the reflected geometry at all records. The
identity holds exactly for trace coefficient one half and source coefficient minus
one, with necessity already visible at the empty record. -/
theorem reflected_coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci (reflectedGeometry p) k j L η -
      (a * leafScalar (reflectedGeometry p) k j L η) • leafMetric (reflectedGeometry p) k j L η =
      κ • leafSource (ArcFamily.parent p) (reflectedGeometry p) k j L η) ↔
      a = 1/2 ∧ κ = -1 := by
  constructor
  · intro h
    have he := (reflected_realizes p).nondegenerate 0 () 0 ()
    have hb : eventBasis (reflectedGeometry p) 0 () 0 () = 1 := rooted_basis_origin _ _ _ _
    have eq := h 0 () 0 ()
    rw [leafRicci_intrinsic _ 0 () 0 () he, reflected_scalar p] at eq
    unfold leafMetric leafSource intrinsicSource sourceCoefficients at eq
    have hr (k : ℕ) (j : Word k) :
        intrinsicRicci (reflectedGeometry p) k j =
          -Matrix.diagonal ![0,-ArcFamily.r p,-ArcFamily.r p,0] := by
      rw [reflected_ricci, ArcFamily.intrinsicRicci_value p (ArcFamily.geometry p) k j rfl]
    erw [ArcFamily.source_value p, hb, hr] at eq
    simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at eq
    have h11 := congrArg (fun M : EventMatrix => M 1 1) eq
    have h00 := congrArg (fun M : EventMatrix => M 0 0) eq
    norm_num [minkowskiForm, Matrix.diagonal_apply, Matrix.neg_apply, Matrix.smul_apply] at h11 h00
    have ha : a = 1/2 := by
      apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
      linarith
    refine ⟨ha, ?_⟩
    rw [ha] at h00
    apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
    linarith
  · rintro ⟨rfl, rfl⟩ k j L η
    simpa only [leafEinstein, one_div, inv_mul_eq_div] using reflected_coupling p k j L η

/-- The reflected assignment fails the prescribed positive field identity. -/
theorem reflected_not_field : ¬ FieldIdentity (ArcFamily.parent p) (reflectedGeometry p) := by
  intro hf
  have e : (1 : ℝ) = -1 := ((reflected_coefficients p (1/2) 1).mp (by
    intro k j L η
    simpa only [leafEinstein, ArcFamily.sourceNormalization_eq_one, one_div, inv_mul_eq_div]
      using hf.2 k j L η)).2
  norm_num at e

/-- The reflected component identity survives summation over each event fibre. -/
theorem reflected_pushforward (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (α β : Fin 4) :
    let g := reflectedGeometry p
    let V := ArcFamily.parent p
    (∀ M : Set EventPoint,
      eventNumerator L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) M =
      (-1 : ℂ) * eventNumerator L m ρ (g.events k j L)
        (fun η => (leafSource V g k j L η α β : ℂ)) M) ∧
    ∀ x : EventPoint,
      snapshotValue L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) x =
      (-1 : ℂ) * snapshotValue L m ρ (g.events k j L)
        (fun η => (leafSource V g k j L η α β : ℂ)) x := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    (event_component_pushforward L m ρ ((reflectedGeometry p).events k j L)
      (leafEinstein (reflectedGeometry p) k j L)
      (leafSource (ArcFamily.parent p) (reflectedGeometry p) k j L)
      (-1) (reflected_coupling p k j L) α β).2

/-- A constant record scalar retains its value at every positive-weight event. -/
private theorem constant_reduction (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventPoint)
    (hx : 0 < (eventWeight L m ρ (g.events k j L) {x}).re)
    (c : ℝ) (hc : ∀ η, leafScalar g k j L η = c) :
    reducedScalar g k j L m ρ x = c := by
  have hw := positive_weight_nonzero L m ρ (g.events k j L) x hx
  obtain ⟨η,hη⟩ := event_exists_of_weight_ne_zero L m ρ (g.events k j L) x hw
  rw [← leafScalar_snapshot V g hg k j L m ρ x hw η hη]
  simp only [hc]
  exact realSnapshot_const L m ρ (g.events k j L) c x hw

/-- Compare any two positive-weight events for the original and reflected
assignments at the same arc parameter. Their reduced scalars differ even across
different levels, horizons and input states, ruling out an identification that
preserves this scalar. -/
theorem reflected_reduced_separation (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventPoint)
    (hx : 0 < (eventWeight L m ρ ((ArcFamily.geometry p).events k j L) {x}).re)
    (n : ℕ) (w : Word n) (d b : ℕ)
    (τ : Operator (Word d × Copies SourceIndex b)) (y : EventPoint)
    (hy : 0 < (eventWeight d b τ ((reflectedGeometry p).events n w d) {y}).re) :
    reducedScalar (ArcFamily.geometry p) k j L m ρ x ≠
      reducedScalar (reflectedGeometry p) n w d b τ y := by
  rw [constant_reduction _ _ (ArcFamily.realizes_geometry p) k j L m ρ x hx _
        (ArcFamily.scalar p k j L),
      constant_reduction _ _ (reflected_realizes p) n w d b τ y hy _
        (reflected_scalar p n w d)]
  linarith [ArcFamily.rpos p]

end
end PalomarChallenge.Uniqueness
