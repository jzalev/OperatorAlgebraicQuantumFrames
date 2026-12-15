module
public import ParentDerivedOppositeTable
public import ParentDerivedOppositeCharacter
public import RotateFaces
@[expose] public section
/-! Identical scalar responses on all six faces, identical full
hulls, and different forced central multiplicities. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

theorem cycle_type (a : F) : TypeOf fullDirection (S a) 1 4 := by
  have h := (ParentDerivedRepresentationGeneric.scalar_iff (S_minimal a)).mpr (by
    intro X hx
    obtain ⟨z,_,he⟩ := scalar_on a X hx
    exact ⟨z,he⟩)
  have he : degree fullDirection (S a) = 1 := by
    rw [degree,show Module.finrank ℂ (block alg (S a)) = 1 from h,Nat.sqrt_one]
  have hm := (represented (V:=fullDirection) (S_minimal a)).1.2.2.1
  rw [he,one_mul,S_rank] at hm
  exact (determined (S_minimal a) _ _).mpr ⟨he.symm,hm⟩

theorem cycle_table (d m : ℕ) :
    activeCount fullDirection d m = if d=1 ∧ m=4 then 3 else 0 := by
  rw [← active_exact]
  have h (X : EndM) (hx : Active fullDirection X) : TypeOf fullDirection X d m ↔ d=1 ∧ m=4 := by
    obtain ⟨a,_,rfl⟩ := (active_sectors _).mp hx
    obtain ⟨hd,hm⟩ := (determined (S_minimal a) _ _).mp (cycle_type a)
    rw [determined (S_minimal a),← hd,← hm]
  by_cases he : d=1 ∧ m=4
  · have hs : {X : EndM | Active fullDirection X ∧ TypeOf fullDirection X d m} =
        {X : EndM | Active fullDirection X} :=
      Set.ext fun X => ⟨fun hx => hx.1,fun hx => ⟨hx,(h X hx).mpr he⟩⟩
    rw [hs,ite_eq_left he]
    exact ParentDerivedCycle.counts.2
  · have hs : {X : EndM | Active fullDirection X ∧ TypeOf fullDirection X d m} = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hx => he ((h X hx.1).mp hx.2)
    rw [hs,Set.ncard_empty,ite_eq_right he]

theorem contrast :
    ∃ U V : U4, hull U = ⊤ ∧ hull V = ⊤ ∧
      (∀ p, faceLeftGram U p = (8:ℂ) • (1:M) ∧ faceLeftGram V p = (8:ℂ) • (1:M)) ∧
      (∀ d m, activeCount U d m = if d=1 ∧ m=4 then 3 else 0) ∧
      (∀ d m, activeCount V d m = if d=1 ∧ m=2 then 7 else 0) :=
  ⟨fullDirection,ParentDerivedOpposite.V,cycle_full,ParentDerivedOpposite.full_hull,
    fun p => ⟨face_gram p,ParentDerivedOpposite.scalar_gram p⟩,
    cycle_table,ParentDerivedOpposite.table⟩

theorem no_quadratic_only :
    ¬ ∃ f : (Face → M) → ℕ → ℕ → ℕ,
      ∀ V : U4, hull V = ⊤ → f (faceLeftGram V) = activeCount V := by
  rintro ⟨f,h⟩
  obtain ⟨U,V,hU,hV,hg,hu,hv⟩ := contrast
  have he : faceLeftGram U = faceLeftGram V := funext fun p => (hg p).1.trans (hg p).2.symm
  have ht := h U hU
  rw [he,h V hV] at ht
  have hh := congrFun (congrFun ht 1) 4
  rw [hu,hv] at hh
  norm_num at hh




end
end ParentDerivedProduct

