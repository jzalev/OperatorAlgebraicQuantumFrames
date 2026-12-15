module
public import PartVEventStep
@[expose] public section

/-! Apply the event-space identities to the actual generated carrier/source
restriction, the existing selected child comparison, and actual retained
sector counts. Position coefficients are the upstream event observables;
their kinematic relation is not assumed or proved by these identities.
Events label spectral regions. A particle, not its event coordinate, has
the Bures-defined inertial direction discussed in the source review. -/
namespace PartVParticleEventUpdate
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVRegionalResponse PartVRegionalFourier PartVEventStep
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m
local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m

/-- No freely fitted density operator or event-to-event transition matrix
appears in this application: R and U are the existing generated objects. -/
theorem generated_particle_density (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (y z : EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    projection xPlus y*adjointAction U R*projection xPlus z=
      ∑ x∈BoundaryV2.eventSupport xMinus,
        ∑ x'∈BoundaryV2.eventSupport xMinus,
          eventBlock xMinus xPlus U y x*R*(eventBlock xMinus xPlus U z x')ᴴ :=
  density_event_block _ _ _ _ _ _

theorem generated_step_reconstruction (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L) :
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    (∑ y∈BoundaryV2.eventSupport xPlus,
      ∑ x∈BoundaryV2.eventSupport xMinus,eventBlock xMinus xPlus U y x)=U :=
  reconstruct_step _ _ _

theorem generated_particle_density_positive (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4) (aChild : PauliFourierAmplitude L)
    (y : EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xPlus := pauliFourierEventPosition L aChild
    (projection xPlus y*adjointAction U R*projection xPlus y).PosSemidef := by
  dsimp only
  let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
  have hR := incomingSource_positive W k j L m μ
  have hm : (adjointAction U (incomingSource W k j L m μ)).PosSemidef := by
    simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
      hR.conjTranspose_mul_mul_same Uᴴ
  simpa only [projection_star] using
    hm.conjTranspose_mul_mul_same (projection (pauliFourierEventPosition L aChild) y)

/-- The count is the existing sum of the represented type-c projectors on
the m occurrence factors, not an independently assigned particle weight. -/
theorem generated_particle_count (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (A : StarSubalgebra ℂ EndM)
    (c : PartVTypeCounts.Sector A (PartVPropagation.parent W (k+1) (j,μ)))
    (y : EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    value (adjointAction U R) xPlus (fun _ => PartVTypeCounts.count c m) {y}=
      ∑ x∈BoundaryV2.eventSupport xMinus,
        ∑ x'∈BoundaryV2.eventSupport xMinus,
          (eventBlock xMinus xPlus U y x*R*(eventBlock xMinus xPlus U y x')ᴴ*
            recordOperator (fun _ => PartVTypeCounts.count c m)).trace :=
  event_count_reconstruction _ _ _ _ _ _

theorem generated_coordinate_change (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (y x : EventPoint) (α : Fin 4) :
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    projection xPlus y*(coordinate xPlus α*U-U*coordinate xMinus α)*projection xMinus x=
      ((y α:ℂ)-(x α:ℂ)) • eventBlock xMinus xPlus U y x :=
  coordinate_change_block _ _ _ _ _ _

/-- Literal V.2 childDescription, with the retained source and the complete
incoming/receiving frame representatives already used by V.2 and V.3. -/
theorem actual_v2_particle_density (A₀ : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (μ : Fin 4) (aParent : PauliFourierAmplitude (1+L))
    (aChild : PauliFourierAmplitude L) (y z : EventPoint) :
    let S := PartVActualSourceState.retainedContribution A₀ W h ell k j L m F G
    let R := PartVCarrierHistory.recordBlock S μ μ
    let U : Operator (Word L × Copies FullRecord m) :=
      PartVCarrierHistory.liftCarrier (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    projection xPlus y*PartVCarrierHistory.childDescription S 1 (H μ*star G) μ*
      projection xPlus z=
      ∑ x∈BoundaryV2.eventSupport xMinus,
        ∑ x'∈BoundaryV2.eventSupport xMinus,
          eventBlock xMinus xPlus U y x*R*(eventBlock xMinus xPlus U z x')ᴴ := by
  dsimp only
  rw [PartVCarrierHistory.childDescription_eq_ordered]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  exact density_event_block _ _ _ _ _ _









end
end PartVParticleEventUpdate
