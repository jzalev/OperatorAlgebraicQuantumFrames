module
public import ParentDerivedRepresentationTypes
public import ParentDerivedComplete
public import Mathlib.LinearAlgebra.Trace
@[expose] public section

/-! Three traces on the centre are computed before splitting the
centre. On a central atom their values are dm, d² and 1. -/
namespace ParentDerivedTypeCounts
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

def Stable (V : U4) (S : Submodule ℂ EndM) : Prop :=
  ∀ X ∈ S, ∀ Z ∈ centre V, X * Z ∈ S

abbrev algebraSpace (V : U4) := (actualSectorAlgebra V).toSubalgebra.toSubmodule

theorem stableB (V : U4) : Stable V (algebraSpace V) :=
  fun _ hx _ hz => (actualSectorAlgebra V).mul_mem hx ((exact_centre V _).mp hz).1

theorem stableZ (V : U4) : Stable V (centre V) := by
  intro X hX Z hZ
  obtain ⟨hx,hxc⟩ := (exact_centre V X).mp hX
  obtain ⟨hz,hzc⟩ := (exact_centre V Z).mp hZ
  exact (exact_centre V _).mpr ⟨(actualSectorAlgebra V).mul_mem hx hz,
    fun Y hy => (hxc Y hy).mul_left (hzc Y hy)⟩

variable {V : U4} {S : Submodule ℂ EndM}

def regular (hs : Stable V S) : centre V →ₗ[ℂ] Module.End ℂ S where
  toFun Z := {
    toFun X := ⟨X.val * Z.val,hs X.val X.property Z.val Z.property⟩
    map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
    map_smul' := fun _ _ => Subtype.ext (smul_mul_assoc _ _ _) }
  map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (mul_add _ _ _)
  map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (mul_smul_comm _ _ _)

def trRegular (hs : Stable V S) : centre V →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ S).comp (regular hs)

theorem regular_idempotent (hs : Stable V S) (Z : centre V) (hz : Z.val * Z.val = Z.val) :
    IsIdempotentElem (regular hs Z) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change X.val * Z.val * Z.val = X.val * Z.val
  rw [mul_assoc,hz]

theorem regular_rank (hs : Stable V S) (Z : centre V) (hz : Z.val * Z.val = Z.val) :
    trRegular hs Z =
      (Module.finrank ℂ (S.map (LinearMap.mulRight ℂ Z.val)) : ℂ) := by
  have he : (LinearMap.range (regular hs Z)).map S.subtype =
      S.map (LinearMap.mulRight ℂ Z.val) := by
    ext X
    constructor
    · rintro ⟨_,⟨Y,rfl⟩,rfl⟩
      exact ⟨Y.val,Y.property,rfl⟩
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨regular hs Z ⟨Y,hY⟩,⟨⟨Y,hY⟩,rfl⟩,rfl⟩
  rw [← he,Submodule.finrank_map_subtype_eq]
  let : Module.Free ℂ (LinearMap.range (regular hs Z)) := Module.Free.of_divisionRing ℂ ↥(LinearMap.range (regular hs Z))
  let : Module.Free ℂ (LinearMap.ker (regular hs Z)) := Module.Free.of_divisionRing ℂ ↥(LinearMap.ker (regular hs Z))
  exact ((LinearMap.isProj_range_iff_isIdempotentElem (regular hs Z)).mpr (regular_idempotent hs Z hz)).trace

def atom {P : EndM} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    centre V := ⟨P,((projection_iff V P).mpr hp.1).1⟩

theorem traces {P : EndM} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    P.trace = ((degree V P * multiplicity V P : ℕ) : ℂ) ∧
    trRegular (stableB V) (atom hp) = (((degree V P)^2:ℕ):ℂ) ∧
    trRegular (stableZ V) (atom hp) = 1 := by
  have ht := (determined hp _ _).mpr ⟨rfl,rfl⟩
  refine ⟨by rw [idempotent_trace_rank hp.1.idempotent,ht.2.2.1],?_,?_⟩
  · rw [regular_rank (stableB V) (atom hp) hp.1.idempotent]
    exact congrArg (fun n : ℕ => (n:ℂ)) ht.2.2.2.1
  · rw [regular_rank (stableZ V) (atom hp) hp.1.idempotent]
    change (Module.finrank ℂ (centralPart V P):ℂ) = 1
    rw [((minimal_rank V P).mp hp).2,Nat.cast_one]




end
end ParentDerivedTypeCounts

