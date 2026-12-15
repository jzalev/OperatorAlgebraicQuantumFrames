module
public import ParentDerivedTypeTraces
@[expose] public section

/-! The only inputs of the two linear equations are the parent V
and the integer type being tested. Testing against the whole centre
is a finite set of linear equations on any basis of that centre. -/
namespace ParentDerivedTypeCounts
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

def fullTrace (V : U4) : centre V →ₗ[ℂ] ℂ where
  toFun X := X.val.trace
  map_add' _ _ := Matrix.trace_add _ _
  map_smul' _ _ := Matrix.trace_smul _ _

def tests (V : U4) (d m : ℕ) : centre V →ₗ[ℂ] (ℂ × ℂ) :=
  (fullTrace V - ((d*m:ℕ):ℂ) • trRegular (stableZ V)).prod
    (trRegular (stableB V) - ((d^2:ℕ):ℂ) • trRegular (stableZ V))

def equations (V : U4) (d m : ℕ) : centre V →ₗ[ℂ] (centre V → ℂ × ℂ) :=
  LinearMap.pi (fun Y => (tests V d m).comp (regular (stableZ V) Y))

def typed (V : U4) (d m : ℕ) : Submodule ℂ EndM :=
  (LinearMap.ker (equations V d m)).map (centre V).subtype

variable {V : U4} {P : EndM} {d m : ℕ}

theorem tests_iff (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    tests V d m (atom hp) = 0 ↔ TypeOf V P d m := by
  obtain ⟨hr,hb,hz⟩ := traces hp
  change (P.trace - ((d*m:ℕ):ℂ) * trRegular (stableZ V) (atom hp),
    trRegular (stableB V) (atom hp) - ((d^2:ℕ):ℂ) * trRegular (stableZ V) (atom hp)) = (0,0) ↔ _
  rw [hr,hb,hz,mul_one,mul_one,Prod.mk.injEq,sub_eq_zero,sub_eq_zero,determined hp]
  constructor
  · rintro ⟨he,he'⟩
    have hr' : degree V P * multiplicity V P = d * m := by exact_mod_cast he
    have hb' : degree V P ^ 2 = d ^ 2 := by exact_mod_cast he'
    have hd : d = degree V P := by
      have hh := congrArg Nat.sqrt hb'
      rwa [Nat.sqrt_eq',Nat.sqrt_eq',eq_comm] at hh
    rw [hd] at hr'
    have ht := (determined hp _ _).mpr ⟨rfl,rfl⟩
    exact ⟨hd,(Nat.eq_of_mul_eq_mul_left ht.1 hr').symm⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem typed_mem (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (ht : TypeOf V P d m) : P ∈ typed V d m := by
  refine ⟨atom hp,LinearMap.mem_ker.mpr ?_,rfl⟩
  funext Y
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar hp Y.property)
  have he : regular (stableZ V) Y (atom hp) = z • atom hp := by
    apply Subtype.ext
    change P * Y.val = z • P
    rw [(hp.1.central _ ((exact_centre V _).mp Y.property).1).eq,hz]
  change tests V d m (regular (stableZ V) Y (atom hp)) = 0
  rw [he,map_smul,(tests_iff hp).mpr ht,smul_zero]

theorem central {X : EndM} (hx : X ∈ typed V d m) : X ∈ centre V := by
  obtain ⟨Y,_,rfl⟩ := hx
  exact Y.property

theorem detected {X : EndM} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (hx : X ∈ typed V d m) (hn : X * P ≠ 0) : TypeOf V P d m := by
  obtain ⟨Y,hY,rfl⟩ := hx
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar hp Y.property)
  have he : regular (stableZ V) (atom hp) Y = z • atom hp := Subtype.ext hz.symm
  have hz0 : z ≠ 0 := by
    intro h
    exact hn (hz.symm.trans (by rw [h,zero_smul]))
  have hh : tests V d m (regular (stableZ V) (atom hp) Y) = 0 :=
    congrFun (LinearMap.mem_ker.mp hY) (atom hp)
  rw [he,map_smul] at hh
  exact (tests_iff hp).mp ((smul_eq_zero.mp hh).resolve_left hz0)

theorem typed_iff (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    P ∈ typed V d m ↔ TypeOf V P d m :=
  ⟨fun h => detected hp h (hp.1.idempotent.trans_ne hp.1.nonzero),typed_mem hp⟩




end
end ParentDerivedTypeCounts

