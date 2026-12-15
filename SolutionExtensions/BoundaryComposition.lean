module
public import DilationDefectImage
public import ParentDerivedActiveResolution
public import ChallengeIV.SampleGrams
@[expose] public section

namespace BoundaryComposition
open ChallengeIV BoundaryV2 DilationDefectImage ParentDerivedGeneral ParentDerivedActiveResolution
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem pairing (V : U4) (X Y : M) :
    (∑ a, ∑ b, ((full V X a b)ᴴ * full V Y a b).trace) = (Xᴴ * Y).trace := by
  have diag (A : M) :
      (∑ a : Fin 4, (ClosedBimoduleRecord.record A a a).trace) = A.trace := by
    have aux (a : Fin 4) :
        (ClosedBimoduleRecord.record A a a).trace = (A * pauliLine a).trace := by
      rw [ClosedBimoduleRecord.record, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc, pauliLine_product, ite_eq_left rfl]
    simp_rw [aux]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, pauliLine_sum, mul_one]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : Fin 4, ((ClosedBimoduleRecord.recordStar
          (full V X) * full V Y : Block) b b).trace := by
      simp only [Matrix.mul_apply, Matrix.trace_sum, ClosedBimoduleRecord.recordStar]
    _ = _ := by
      rw [full,full,ClosedBimoduleRecord.adjoint,ClosedBimoduleRecord.product,diag]
      simp only [coordinates,adjointAction,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V:M)ᴴ (V:M), (unitary_eqs V).1,one_mul]
      rw [Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,
        (unitary_eqs V).1,mul_one]

def component (V : U4) (P : EndM) (p : Face) (X : M) : Block :=
  full V (act (P * faceD V p) X)

theorem complete (V : U4) (p : Face) (X : M) (a b : Fin 4) :
    ∑ P ∈ activeSectors V, component V P p X a b = full V (act (faceD V p) X) a b := by
  have h : ∑ P ∈ activeSectors V, act (P * faceD V p) X = act (faceD V p) X := by
    ext i j
    simp only [Matrix.sum_apply,act,Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,← Matrix.sum_apply,reconstruction]
  simp only [component,full,ClosedBimoduleRecord.record,coordinates,adjointAction,
    ← Matrix.mul_sum,← Matrix.sum_mul,h]

theorem perpendicular (V : U4) {P Q : EndM} (hp : P ∈ activeSectors V)
    (hq : Q ∈ activeSectors V) (hne : P ≠ Q) (p q : Face) (X Y : M) :
    (∑ a, ∑ b, ((component V P p X a b)ᴴ * component V Q q Y a b).trace) = 0 := by
  have pp := ((mem_active V P).mp hp).1
  have qq := ((mem_active V Q).mp hq).1
  have he := orthogonal V ((mem_sectors V P).mpr pp) ((mem_sectors V Q).mpr qq) hne
  simp only [component]
  rw [pairing, ← trace_pair, vec_act, vec_act, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,Matrix.conjTranspose_mul,
    pp.1.selfadjoint,Matrix.mul_assoc,← Matrix.mul_assoc P Q,he]
  simp

theorem detected (V : U4) (P : EndM) :
    (∀ (p : Face) (i : Index × Index) (a b : Fin 4),
       component V P p (E i.1 i.2) a b = 0) ↔ ∀ p : Face, P * faceD V p = 0 := by
  constructor
  · intro hz p
    ext ⟨r,s⟩ i
    have hs := full_sum V (act (P * faceD V p) (E i.1 i.2))
    change (∑ a, ∑ b, component V P p (E i.1 i.2) a b) = _ at hs
    simp only [hz,Finset.sum_const_zero] at hs
    have hu := congrArg (coordinates (star V)) hs.symm
    rw [inverse_coordinates] at hu
    have h := congrArg (fun X : M => X r s) hu
    simpa only [act_matrix_unit_entry,coordinates,adjointAction,mul_zero,zero_mul,
      Matrix.zero_apply] using h
  · intro h p i a b
    simp [component,h,full,ClosedBimoduleRecord.record,coordinates,adjointAction,
      show act (0:EndM) (E i.1 i.2) = 0 by ext r s; simp [act]]

end
end BoundaryComposition
