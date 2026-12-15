module
public import ParentDerivedScalarKernel
@[expose] public section

/-! The fixed space contains the vectorised physical identity. Its
range is precisely the joint physical commutant of the six faces. -/
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ParentDerivedFullCarrier ParentDerivedFullCommutant
  ParentDerivedFullWords ParentDerivedRepresentation ActualJointSpectrum
  ParentDerivedGeneral ParentDerivedQuadratic CarrierTypes
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

theorem fixed (V : U4) (x : Index × Index → ℂ) :
    T V *ᵥ x = x ↔ ∀ p : Face, faceD V p *ᵥ x = 0 := by
  constructor
  · intro h p
    conv_lhs => rhs; rw [← h]
    rw [Matrix.mulVec_mulVec,vanishes,Matrix.zero_mulVec]
  · intro h
    apply zero_level (herm V)
    simp only [totalSquare,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero,
      Finset.sum_const_zero]

theorem physical_fixed (V : U4) (X : M) :
    act (T V) X = X ↔ ∀ p : Face, Commute (W V p) X := by
  have eq : act (T V) X = X ↔ T V *ᵥ vec X = vec X := by
    constructor
    · intro h
      funext ⟨i,j⟩
      exact congrFun (congrFun h i) j
    · intro h
      ext i j
      exact congrFun h (i,j)
  rw [eq,fixed]
  apply forall_congr'
  intro p
  have eq' : faceD V p *ᵥ vec X = 0 ↔ act (faceD V p) X = 0 := by
    constructor
    · intro h
      ext i j
      exact congrFun h (i,j)
    · intro h
      funext ⟨i,j⟩
      exact congrFun (congrFun h i) j
  rw [eq',faceD,defect_apply,sub_eq_zero]
  change W V p * X * (W V p)ᴴ = X ↔ Commute (W V p) X
  constructor
  · intro h
    have hh := congrArg (fun Y => Y * W V p) h
    rw [mul_assoc,(w_unitary V p).1,mul_one] at hh
    exact hh
  · intro h
    rw [h.eq,mul_assoc,(w_unitary V p).2,mul_one]

theorem nonzero (V : U4) : T V ≠ 0 := by
  intro he
  have h := (physical_fixed V 1).mpr (fun p => Commute.one_right _)
  rw [he,show act (0 : EndM) (1:M) = 0 by ext i j; simp [act]] at h
  exact zero_ne_one h

theorem pos (V : U4) : 0 < (T V).rank :=
  positive_rank (A:=actualSectorAlgebra V) ⟨mem V,adj V,idem V,nonzero V⟩

theorem contains (V : U4) (Y : EndM) (hy : ∀ p, faceD V p * Y = 0) : T V * Y = Y := by
  ext i j
  let x := fun k => Y k j
  have h (p : Face) : faceD V p *ᵥ x = 0 := by
    funext k
    exact congrFun (congrFun (hy p) k) j
  exact congrFun ((fixed V x).mpr h) i





end
end ParentDerivedScalar

