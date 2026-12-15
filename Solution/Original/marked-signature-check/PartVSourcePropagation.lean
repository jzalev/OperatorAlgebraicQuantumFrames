module
public import PartVArrivalWeights
@[expose] public section

/-! Source-labelled information in the same closed history algebra.
The source projector is applied at the source. Its propagated image is
compared with the receiving zero-event projector only AFTER the transport.
No simultaneous distant-source/origin intersection is imposed. -/
namespace PartVSourcePropagation
open BoundaryV2 ChallengeIV PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def sourceEvent (x : Index → EventPoint) (q : EventPoint) : M := eventProjector x {q}

def sourceTag (W : WindowUnitaryFamily) (n : ℕ) (Q : M) : Operator (Word n × Index) :=
  column W n * Q * (column W n)ᴴ

theorem sourceTag_product (W : WindowUnitaryFamily) (n : ℕ) (Q R : M) :
    sourceTag W n Q * sourceTag W n R=sourceTag W n (Q*R) := by
  unfold sourceTag
  calc
    _ = column W n * Q * ((column W n)ᴴ*column W n) * R * (column W n)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [column_isometry]; simp only [mul_one,Matrix.mul_assoc]

theorem sourceTag_projector (W : WindowUnitaryFamily) (n : ℕ)
    (x : Index → EventPoint) (q : EventPoint) :
    (sourceTag W n (sourceEvent x q))ᴴ=sourceTag W n (sourceEvent x q) ∧
    sourceTag W n (sourceEvent x q) * sourceTag W n (sourceEvent x q)=
      sourceTag W n (sourceEvent x q) := by
  constructor
  · have hq : (sourceEvent x q)ᴴ=sourceEvent x q := eventProjector_selfadjoint _ _
    simp only [sourceTag,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hq,Matrix.mul_assoc]
  · rw [sourceTag_product]
    have hq : sourceEvent x q * sourceEvent x q=sourceEvent x q :=
      eventProjector_idempotent _ _
    rw [hq]

theorem source_conditional_transport (W : WindowUnitaryFamily) (n : ℕ) (Q ρ : M) :
    coherent W n (Q*ρ*Q) =
      sourceTag W n Q * coherent W n ρ * sourceTag W n Q := by
  simp only [coherent_from_column,sourceTag]
  calc
    _ = column W n * Q * ((column W n)ᴴ*column W n) * ρ *
      ((column W n)ᴴ*column W n) * Q * (column W n)ᴴ := by
        simp only [column_isometry,mul_one,Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.mul_assoc]

theorem source_arrival (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (x : Index → EventPoint) (q : EventPoint) (ρ : M) :
    arrival W n a (sourceEvent x q * ρ * sourceEvent x q) =
      PartVPropagation.eventSupport W n a {0} * sourceTag W n (sourceEvent x q) *
        coherent W n ρ * sourceTag W n (sourceEvent x q) *
          PartVPropagation.eventSupport W n a {0} := by
  rw [arrival,source_conditional_transport]
  simp only [Matrix.mul_assoc]

theorem source_arrival_positive (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (x : Index → EventPoint) (q : EventPoint) (ρ : M)
    (hρ : ρ.PosSemidef) :
    (arrival W n a (sourceEvent x q * ρ * sourceEvent x q)).PosSemidef := by
  have hq : (sourceEvent x q)ᴴ=sourceEvent x q := eventProjector_selfadjoint _ _
  apply arrival_positive
  simpa only [hq] using hρ.conjTranspose_mul_mul_same (sourceEvent x q)

theorem source_arrival_nonzero (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (x : Index → EventPoint) (q : EventPoint) (ρ : M)
    (hρ : ρ.PosSemidef) :
    arrival W n a (sourceEvent x q * ρ * sourceEvent x q)≠0 ↔
      (arrival W n a (sourceEvent x q * ρ * sourceEvent x q)).trace≠0 :=
  not_congr (source_arrival_positive W n a x q ρ hρ).trace_eq_zero_iff.symm





end
end PartVSourcePropagation
