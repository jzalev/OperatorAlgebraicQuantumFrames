module
public import ParentDerivedOppositeSectors
public import ParentDerivedOppositeObstruction
@[expose] public section
/-! For the same scalar-Gram parent, all the central type counts
are determined. The single identity character is included here. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem all_types (d m : ℕ) :
    allCount V d m = if d=1 ∧ m=2 then 8 else 0 := by
  rw [← all_exact]
  have h (X : EndM) (hx : IsMinimalCentralSectorProjection A X) :
      TypeOf V X d m ↔ d=1 ∧ m=2 := by
    obtain ⟨a,rfl⟩ := (exact_minimals _).mp hx
    obtain ⟨hd,hm⟩ := (determined (minimal a) _ _).mp (type a)
    rw [determined (minimal a),← hd,← hm]
  by_cases he : d=1 ∧ m=2
  · have hs : {X : EndM | IsMinimalCentralSectorProjection A X ∧ TypeOf V X d m} = Set.range P :=
      Set.ext fun X => ⟨fun hx => (exact_minimals _).mp hx.1,fun hx =>
        ⟨(exact_minimals _).mpr hx,(h X ((exact_minimals _).mpr hx)).mpr he⟩⟩
    change Set.ncard {X : EndM | IsMinimalCentralSectorProjection A X ∧ TypeOf V X d m} = _
    rw [hs,Set.ncard_range_of_injective injective,ite_eq_left he]
    simp [F]
  · have hs : {X : EndM | IsMinimalCentralSectorProjection A X ∧ TypeOf V X d m} = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hx => he ((h X hx.1).mp hx.2)
    change Set.ncard {X : EndM | IsMinimalCentralSectorProjection A X ∧ TypeOf V X d m} = _
    rw [hs,Set.ncard_empty,ite_eq_right he]


end
end ParentDerivedOpposite

