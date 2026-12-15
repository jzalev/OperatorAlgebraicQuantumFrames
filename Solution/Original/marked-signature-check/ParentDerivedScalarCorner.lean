module
public import ParentDerivedScalarPaired
@[expose] public section
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 14000


abbrev fixedBlock (V : U4) (P : M) :=
  ParentDerivedRepresentationGeneric.block (commonCommutant V) P

theorem all_corner {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (commonCommutant V) P)
    (hd : Module.finrank ℂ (fixedBlock V P)=P.rank^2) (X : M) :
    P*X*P ∈ commonCommutant V := by
  let G := LinearMap.range (twoSided P P).mulVecLin
  have h : Submodule.map rowVec.toLinearMap (fixedBlock V P) ≤ G := by
    rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    refine ⟨rowVec Y,?_⟩
    change rowVec (act (twoSided P P) Y) = rowVec (Y*P)
    rw [act_twoSided,(hp.1.central Y hY).eq,mul_assoc,hp.1.idempotent]
  have hdim : Module.finrank ℂ G=P.rank^2 := by
    rw [sq]; exact corner_rank hp.1.idempotent hp.1.idempotent
  have eq := Submodule.eq_of_le_of_finrank_eq h
    (by rw [rowVec.finrank_map_eq,hd,hdim])
  have hx : rowVec (P*X*P) ∈ G := by
    rw [← act_twoSided]
    exact ⟨rowVec X,rfl⟩
  rw [← eq] at hx
  obtain ⟨_,⟨Y,hY,rfl⟩,he⟩ := hx
  have hw : Y*P=P*X*P := rowVec.injective he
  rw [← hw]
  exact (commonCommutant V).mul_mem hY hp.1.mem

theorem scalar_corner {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (commonCommutant V) P)
    (hd : Module.finrank ℂ (fixedBlock V P)=P.rank^2) (p : Face) :
    ∃ z : ℂ, star z * z = 1 ∧ W V p * P = z • P := by
  have he (X : M) : (W V p * P) * X * P = P * X * (P * W V p) := by
    have hc := ((commutant_membership V _).mp (all_corner hp hd X)) p.val
    simpa only [W,Matrix.mul_assoc] using hc.eq
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! hh
    exact hp.1.nonzero (by ext i j;exact hh i j)
  let z := (P * W V p) i j / P i j
  have hz : W V p * P = z • P := by
    ext u v
    have hh := congrArg (fun A : M => A u j) (he (Matrix.single v i 1))
    rw [Matrix.smul_apply,smul_eq_mul]
    unfold z
    rw [div_mul_eq_mul_div,eq_div_iff hij,mul_comm _ (P u v)]
    simpa [Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel] using hh
  refine ⟨z,?_,hz⟩
  have h1 : Pᴴ*P ≠ 0 := by simpa using hp.1.nonzero
  have hw := congrArg (fun A : M => Aᴴ*A) hz
  change (W V p * P)ᴴ * (W V p * P) = (z • P)ᴴ * (z • P) at hw
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W V p)ᴴ,
    (w_unitary V p).1, Matrix.one_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hw
  exact (smul_left_injective ℂ h1) (hw.symm.trans (one_smul ℂ _).symm)

def swapSpace (P Q : M) : Submodule ℂ M where
  carrier := {X | P*X=X*Q}
  add_mem' := by
    intro X Y hx hy
    change P*X=X*Q at hx
    change P*Y=Y*Q at hy
    change P*(X+Y)=(X+Y)*Q
    rw [mul_add,hx,hy,add_mul]
  zero_mem' := by simp
  smul_mem' := by
    intro z X hx
    change P*X=X*Q at hx
    change P*(z • X)=(z • X)*Q
    rw [mul_smul_comm,hx,smul_mul_assoc]

theorem swap_closed {P Q : M} (hp : Pᴴ=P) (hq : Qᴴ=Q) : IsTernaryClosed (swapSpace P Q) := by
  intro X Y Z hx hy hz
  change P*X=X*Q at hx
  change P*Y=Y*Q at hy
  change P*Z=Z*Q at hz
  change P*(X*Yᴴ*Z)=X*Yᴴ*Z*Q
  have hy' := congrArg Matrix.conjTranspose hy
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp,hq] at hy'
  rw [← mul_assoc,← mul_assoc,hx,mul_assoc X,← hy',mul_assoc X,mul_assoc Yᴴ,hz]
  simp only [mul_assoc]

theorem sandwich_zero {W P : M} (hp : Pᴴ=P) (hc : Commute W P) {z : ℂ}
    (hz : star z*z=1) (he : W*P=z • P) (X : M) :
    P*(W*X*Wᴴ-X)*P = 0 := by
  have hf : Wᴴ*P=star z • P := by
    have hh := congrArg Matrix.conjTranspose (hc.eq.symm.trans he)
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hp] at hh
  rw [mul_sub,sub_mul,← mul_assoc P,← mul_assoc P,← hc.eq,he,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_assoc (P*X),hf,
    mul_smul_comm,smul_smul,mul_comm z,hz,one_smul,sub_self]




end
end ParentDerivedScalar

