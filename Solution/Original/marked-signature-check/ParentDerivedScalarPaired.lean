module
public import ParentDerivedScalarTest
@[expose] public section
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000


theorem extremal {Y Q : M} {w : ℂ} (hq : Qᴴ=Q) (hi : Q*Q=Q) (ht : Q.trace=2)
    (hy : Yᴴ * Y = Q) (hz : Q*Y=Y) (hw : star w * w = 1)
    (he : Y.trace = 2*w) : Y = w • Q := by
  have hs : Yᴴ*Q = Yᴴ := by
    simpa only [Matrix.conjTranspose_mul,hq] using congrArg Matrix.conjTranspose hz
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hq,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,hy,Matrix.mul_smul,hs,Matrix.smul_mul,hz,
    Matrix.smul_mul,Matrix.mul_smul,hi,smul_smul,hw,one_smul,Matrix.trace_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_conjTranspose,ht,he]
  simp only [star_mul',star_ofNat,smul_eq_mul]
  linear_combination -4*hw

theorem paired {X P : M} (hu : IsMatrixUnitary X) (hp : Pᴴ=P) (hi : P*P=P)
    (ht : P.trace=2) (hc : Commute X P) (hs : scalarTest X)
    {z : ℂ} (hz : star z*z=1) (he : X*P=z • P) :
    ∃ w : ℂ, star w * w = 1 ∧ X * (1-P) = w • (1-P) := by
  let Q := 1-P
  have hq : Qᴴ=Q := by simp [Q,hp]
  have hh : Q*Q=Q := by simp [Q,mul_sub,sub_mul,hi]
  have htq : Q.trace=2 := by
    rw [show Q=1-P by rfl,Matrix.trace_sub,Matrix.trace_one,ht]
    norm_num [Index,WindowIndex]
  have hcq : Q*X=X*Q := by simp [Q,sub_mul,mul_sub,hc.eq]
  have hy : (X*Q)ᴴ*(X*Q)=Q := by
    rw [Matrix.conjTranspose_mul,hq,mul_assoc,← mul_assoc Xᴴ,hu.1,one_mul,hh]
  have hy' : Q*(X*Q)=X*Q := by rw [← mul_assoc,hcq,mul_assoc,hh]
  have ht' : (X*Q).trace=X.trace - 2*z := by
    rw [show Q=1-P by rfl,mul_sub,mul_one,he,Matrix.trace_sub,Matrix.trace_smul,
      ht,smul_eq_mul,mul_comm z]
  rcases hs with h0|h0
  · have hm : star (-z)*(-z)=1 := by rw [star_neg,neg_mul_neg,hz]
    exact ⟨-z,hm,extremal hq hh htq hy hy' hm (by rw [ht',h0];ring)⟩
  · have hsx : Xᴴ*P=star z • P := by
      have h := congrArg Matrix.conjTranspose (hc.eq.symm.trans he)
      rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hp] at h
    have hn : P ≠ 0 := by intro h;rw [h,Matrix.trace_zero] at ht;norm_num at ht
    have h := congrArg (fun A : M => A*P) h0
    simp only [add_mul,he,hsx,← add_smul,smul_mul_assoc,one_mul] at h
    have hw : star (star z) * star z=1 := by rw [star_star,mul_comm,hz]
    exact ⟨star z,hw,extremal hq hh htq hy hy' hw (by
      rw [ht'];linear_combination -2 * (smul_left_injective ℂ hn h))⟩


end
end ParentDerivedScalar

