module
public import ParentDerivedScalarPrimary
public import ParentDerivedRepresentationGeneric
@[expose] public section
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 14000


theorem twice_received (c : Fin 4) (P : M) : receive c (receive c P) = P := by
  rw [receive_apply,receive_apply,adjointAction_comp]
  have hu := (windowBranch_unitary c).1
  rw [ParentDerivedCovariance.branch_star] at hu
  rw [hu]
  simp [adjointAction]

theorem fixed_received {V : U4} {P : M} (c : Fin 4) (hp : P ∈ commonCommutant V) :
    receive c P ∈ commonCommutant V := by
  rw [commutant_membership] at hp ⊢
  intro p
  apply (receive c).injective
  change receive c (_*_) = receive c (_*_)
  rw [map_mul,map_mul,twice_received,receive_apply c (plaquette _ _ _),plaquette_receiving]
  exact (hp (_, _)).eq

theorem central_received {V : U4} (c : Fin 4) {P : M}
    (hp : IsCentralSectorProjection (commonCommutant V) P) :
    IsCentralSectorProjection (commonCommutant V) (receive c P) := by
  refine ⟨fixed_received c hp.mem,?_,?_,?_,?_⟩
  · exact (map_star (receive c) P).symm.trans (congrArg (receive c) hp.selfadjoint)
  · rw [← map_mul,hp.idempotent]
  · intro he
    exact hp.nonzero ((receive c).injective (he.trans (map_zero _).symm))
  · intro Y hY
    have he := congrArg (receive c) (hp.central (receive c Y) (fixed_received c hY)).eq
    change receive c P * Y = Y * receive c P
    simpa only [map_mul,twice_received] using he

theorem minimal_received {V : U4} (c : Fin 4) {P : M}
    (hp : IsMinimalCentralSectorProjection (commonCommutant V) P) :
    IsMinimalCentralSectorProjection (commonCommutant V) (receive c P) := by
  refine ⟨central_received c hp.1,?_⟩
  intro Q hQ he
  have hh := congrArg (receive c) he
  simp only [map_mul,twice_received] at hh
  have hz := congrArg (receive c) (hp.2 (receive c Q) (central_received c hQ) hh)
  simpa only [twice_received] using hz

theorem fixed_no_three {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (commonCommutant V) P) :
    P.rank ≠ 3 := by
  intro he
  have hn : ¬ Even P.rank := by rw [he]; decide
  obtain ⟨a,ha⟩ : ∃ a, receive a P ≠ P := by
    by_contra! h
    exact hn (fixed_even _ hp.1.idempotent h)
  have hq := minimal_received a hp
  have hr : (receive a P).rank = P.rank := rank_preserved (windowBranch_unitary a) P
  have ho := distinctMinimalCentralSectors_mul_zero hp hq (Ne.symm ha)
  have h' := distinctMinimalCentralSectors_mul_zero hq hp ha
  have hi : (P + receive a P) * (P + receive a P) = P + receive a P := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hp.1.idempotent,hq.1.idempotent,
      ho,h',add_zero,zero_add]
  have ht := (idempotent_trace_rank hi).symm
  rw [Matrix.trace_add,idempotent_trace_rank hp.1.idempotent,
    idempotent_trace_rank hq.1.idempotent,hr,he] at ht
  have hc : (P + receive a P).rank = 3+3 := by exact_mod_cast ht
  have hl := Matrix.rank_le_card_width (P + receive a P)
  rw [hc] at hl
  norm_num [Index,WindowIndex] at hl


end
end ParentDerivedScalar

