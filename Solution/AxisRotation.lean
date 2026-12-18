module
public import Solution.RecordGeometry
public import Solution.TwoStepRecovery
@[expose] public section

/-!
# Ambiguity of the ordered tangent identification

All branch names and local one-step record evaluations stay fixed. We rotate
the identification with the tangent subspace through a quarter-turn in the
xy plane. The parent, labelled commutators and intrinsic field equation stay
unchanged, while the labelled interval to xx changes. This example concerns
the entire record space, including words of zero initial weight.
-/

namespace PalomarChallenge.Part9Draft.AxisRotation
open Part8Draft GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse of the positive quarter-turn on the xy plane. -/
def unturn : EventPoint →ₗ[ℝ] EventPoint where
  toFun v := ![v 0, v 2, -v 1, v 3]
  map_add' u v := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

private theorem unturn_injective : Function.Injective unturn := by
  intro u v h
  have h0 : u 0 = v 0 := congrFun h 0
  have h1 : -u 1 = -v 1 := congrFun h 2
  have h2 : u 2 = v 2 := congrFun h 1
  have h3 : u 3 = v 3 := congrFun h 3
  funext i
  fin_cases i
  · exact h0
  · simpa using congrArg (fun x : ℝ => -x) h1
  · exact h2
  · exact h3

variable (p : ArcFamily.Arc)

def tangent : EventPoint →ₗ[ℝ] WindowOperator := (ArcFamily.tangent p).comp unturn

/-- The matrices are written out so the conjugacy and all signs can be checked. -/
def transport : Fin 4 → EventMatrix := ![1,
  !![1/p.A,0,0,-p.B/p.A; 0,p.A,p.B,0; 0,p.B,-p.A,0; p.B/p.A,0,0,-1/p.A],
  !![1/p.A,0,0,-p.B/p.A; 0,p.A,-p.B,0; 0,-p.B,-p.A,0; p.B/p.A,0,0,-1/p.A], 1]

def geometry : EventRepresentation :=
  rootedRepresentation (fun _ _ => transport p) (fun _ _ => tangent p)

theorem conjugacy (μ : Fin 4) (v : EventPoint) :
    unturn (transport p μ *ᵥ v) = ArcFamily.transport p μ *ᵥ unturn v := by
  funext i
  fin_cases μ <;> fin_cases i <;>
    norm_num [unturn, transport, ArcFamily.transport, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Fin.sum_univ_four] <;> ring

private theorem step (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow (ArcFamily.parent p) 0 () μ)) (tangent p v) =
      tangent p (transport p μ *ᵥ v) := by
  simp only [tangent, LinearMap.comp_apply, ArcFamily.step_action, conjugacy]

private theorem temporal : tangent p ![1,0,0,0] = pauliLine 0 := by
  have ht : unturn ![1,0,0,0] = ![1,0,0,0] := by
    funext i
    fin_cases i <;> norm_num [unturn]
  rw [tangent, LinearMap.comp_apply, ht, ArcFamily.temporal_line]

private theorem lorentz (μ : Fin 4) :
    (transport p μ)ᵀ * minkowskiForm * transport p μ = minkowskiForm := by
  have ha := p.ha.ne'
  have hc := p.circle
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, minkowskiForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply] <;>
    field_simp <;> nlinarith

private theorem invertible (μ : Fin 4) : (transport p μ).det ≠ 0 := by
  intro hz
  have hm := congrArg Matrix.det (lorentz p μ)
  rw [Matrix.det_mul, hz, mul_zero] at hm
  norm_num [minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four] at hm

/-- The ordered pair of labels is unchanged. This stronger equality suffices
for both the curvature symmetries and the intrinsic Ricci comparison. -/
theorem commutator_same (μ ν : Fin 4) :
    transport p μ * transport p ν - transport p ν * transport p μ =
      ArcFamily.transport p μ * ArcFamily.transport p ν -
      ArcFamily.transport p ν * ArcFamily.transport p μ := by
  apply Matrix.ext
  intro a b
  rw [ArcFamily.commutator_components]
  fin_cases μ <;> fin_cases ν <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, ArcFamily.area, ArcFamily.r, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_four] <;> ring

private theorem intrinsic_symmetries : RiemannSymmetries
    (fun a b μ ν => ∑ z, minkowskiForm a z *
      (transport p μ * transport p ν - transport p ν * transport p μ) z b) := by
  simp only [commutator_same]
  exact ArcFamily.intrinsic_riemann p

theorem realizes_geometry : RealizesGeometry (ArcFamily.parent p) (geometry p) :=
  geometry_of_single_parent _ (ArcFamily.parent_unitary p 0 ()) (transport p)
    (tangent p) ((ArcFamily.tangent_injective p).comp unturn_injective)
    (temporal p) (invertible p) (lorentz p) (step p) (intrinsic_symmetries p)

theorem calibrated : RecordGeometry.Calibrated (geometry p) :=
  RecordGeometry.rooted_calibrated (fun _ _ => transport p) (fun _ _ => tangent p)

theorem same_local_steps (k : ℕ) (j : Word k) (μ : Fin 4) :
    (geometry p).events k j 1 ((),μ) = (ArcFamily.geometry p).events k j 1 ((),μ) :=
  ((RecordGeometry.calibrated_iff _).mp (calibrated p) k j μ).trans
    ((RecordGeometry.calibrated_iff _).mp (RecordGeometry.arc_calibrated p) k j μ).symm

theorem curvature_same (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    tangentCurvature (geometry p) k j μ ν =
    tangentCurvature (ArcFamily.geometry p) k j μ ν := commutator_same p μ ν

theorem ricci_same (k : ℕ) (j : Word k) :
    intrinsicRicci (geometry p) k j = intrinsicRicci (ArcFamily.geometry p) k j := by
  ext b ν
  simp only [intrinsicRicci, curvature_same]

theorem scalar_same (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry p) k j L η = leafScalar (ArcFamily.geometry p) k j L η := by
  rw [leafScalar_intrinsic _ _ _ _ _ ((realizes_geometry p).nondegenerate k j L η),
    leafScalar_intrinsic _ _ _ _ _ ((ArcFamily.realizes_geometry p).nondegenerate k j L η),
    ricci_same]

/-- Pass to the intrinsic equation before changing basis. The old theorem
requiring pointwise equality with the original transports would not apply. -/
theorem field : FieldIdentity (ArcFamily.parent p) (geometry p) := by
  have old := ArcFamily.field p
  have hi := (leaf_source_iff_branch_source (ArcFamily.geometry p)
    (ArcFamily.realizes_geometry p).nondegenerate (intrinsicSource (ArcFamily.parent p))
      sourceNormalization).mp old.2
  refine ⟨old.1, ?_⟩
  apply (leaf_source_iff_branch_source (geometry p) (realizes_geometry p).nondegenerate
    (intrinsicSource (ArcFamily.parent p)) sourceNormalization).mpr
  intro k j
  dsimp only
  rw [ricci_same]
  exact hi k j

private theorem coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci (geometry p) k j L η -
      (a * leafScalar (geometry p) k j L η) • leafMetric (geometry p) k j L η =
      κ • leafSource (ArcFamily.parent p) (geometry p) k j L η) ↔ a = 1/2 ∧ κ = 1 := by
  constructor
  · intro h
    have he := (realizes_geometry p).nondegenerate 0 () 0 ()
    have hb : eventBasis (geometry p) 0 () 0 () = 1 := rooted_basis_origin _ _ _ _
    have eq := h 0 () 0 ()
    rw [leafRicci_intrinsic _ 0 () 0 () he, scalar_same p, ArcFamily.scalar p] at eq
    unfold leafMetric leafSource intrinsicSource sourceCoefficients at eq
    have hr (k : ℕ) (j : Word k) :
        intrinsicRicci (geometry p) k j =
          Matrix.diagonal ![0,-ArcFamily.r p,-ArcFamily.r p,0] :=
      (ricci_same p k j).trans (ArcFamily.intrinsicRicci_value p (ArcFamily.geometry p) k j rfl)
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
      using (field p).2 k j L η

theorem starting_rules {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)}
    (h : RealizesStartingRules I S r (ArcFamily.parent p) (ArcFamily.geometry p)) :
    RealizesStartingRules I S r (ArcFamily.parent p) (geometry p) := by
  obtain ⟨h0, hs, hd, hu, hw, _, _, _, _, hc, hr⟩ := h
  refine ⟨h0, hs, hd, hu, hw, realizes_geometry p, field p,
    path_snapshot_contract _ hu _, coefficients p, ?_, hr⟩
  simpa only [curvature_same] using hc

private theorem x_inverse :
    (transport p 1)⁻¹ *ᵥ Pi.single 1 (1 : ℝ) = ![0,p.A,p.B,0] := by
  have he : transport p 1 *ᵥ ![0,p.A,p.B,0] = Pi.single 1 1 := by
    funext i
    fin_cases i <;>
      norm_num [transport, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] <;>
      nlinarith [p.circle]
  rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (invertible p 1)), Matrix.one_mulVec]

theorem xx_interval :
    geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) =
      ((-2 - 2 * p.A : ℝ) : ℂ) := by
  rw [TwoStepRecovery.calibrated_interval (realizes_geometry p) (calibrated p),
    TwoStepRecovery.two_step (realizes_geometry p) (calibrated p), sub_zero]
  change (minkowskiInterval (Pi.single 1 1 + (transport p 1)⁻¹ *ᵥ Pi.single 1 1) : ℂ) = _
  rw [x_inverse]
  apply congrArg Complex.ofReal
  norm_num [minkowskiInterval, Pi.single_apply] ; nlinarith [p.circle]

theorem xx_ne :
    geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) ≠
    geometricIntervalComponents (ArcFamily.geometry p) 0 () 2 0 (((),1),1) := by
  change _ ≠ TwoStepRecovery.xx p
  rw [xx_interval, TwoStepRecovery.xx_value]
  intro h
  have he := Complex.ofReal_injective h
  linarith [p.ha]

theorem tangent_ne : (geometry p).tangent ≠ (ArcFamily.geometry p).tangent := by
  intro hi
  have he := RecordGeometry.representation_unique (realizes_geometry p)
    (ArcFamily.realizes_geometry p) hi (calibrated p) (RecordGeometry.arc_calibrated p)
  exact xx_ne p (congrArg (fun g => geometricIntervalComponents g 0 () 2 0 (((),1),1)) he)

/-- The same support advances and parent directions have two calibrated
realizations of the earlier starting rules with different labelled intervals. -/
theorem ambiguity {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)}
    (h : RealizesStartingRules I S r (ArcFamily.parent p) (ArcFamily.geometry p)) :
    ∃ g : EventRepresentation,
      RealizesStartingRules I S r (ArcFamily.parent p) g ∧ RecordGeometry.Calibrated g ∧
      (∀ k j μ, g.events k j 1 ((),μ) = (ArcFamily.geometry p).events k j 1 ((),μ)) ∧
      (∀ k j L η, leafScalar g k j L η = leafScalar (ArcFamily.geometry p) k j L η) ∧
      g.tangent ≠ (ArcFamily.geometry p).tangent ∧
      geometricIntervalComponents g 0 () 2 0 (((),1),1) ≠
      geometricIntervalComponents (ArcFamily.geometry p) 0 () 2 0 (((),1),1) :=
  ⟨geometry p, starting_rules p h, calibrated p, same_local_steps p, scalar_same p,
    tangent_ne p, xx_ne p⟩

end
end PalomarChallenge.Part9Draft.AxisRotation
