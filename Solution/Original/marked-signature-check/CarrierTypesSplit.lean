module
public import CarrierTypes
@[expose] public section

/-! If a rank-two support is fixed under receiving rotations and all faces,
the generated carrier acts as a scalar on it and on its complement. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

abbrev B := Operator (Fin 2)
def liftD (D : B) := (1:B) ⊗ₖ D

theorem no_three {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (carrier V) P) :
    P.rank ≠ 3 := by
  intro he
  have hn : ¬ Even P.rank := by rw [he]; decide
  obtain ⟨a,ha,hq,hr,ho⟩ := odd_partner hp hn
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

theorem basic (D : B) (hi : liftD D * liftD D = liftD D)
    (hr : (liftD D).rank = 2) : D*D=D ∧ D.trace=1 := by
  constructor
  · unfold liftD at hi
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul] at hi
    ext i j
    simpa using congrArg (fun X : M => X (0,i) (0,j)) hi
  · have h := idempotent_trace_rank hi
    rw [hr,liftD,Matrix.trace_kronecker,Matrix.trace_one] at h
    norm_num at h
    exact h

theorem detzero (D : B) (hi : D*D=D) (ht : D.trace=1) :
    D 0 0 * D 1 1 - D 0 1 * D 1 0 = 0 := by
  have h := congrArg (fun X : B => X 0 0) hi
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply] at h ht
  linear_combination (D 0 0) * ht - h

theorem sandwich (D X : B) (hi : D*D=D) (ht : D.trace=1) :
    D * X * D = (D * X).trace • D := by
  have hz := detzero D hi ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination -(X 1 1) * hz | linear_combination (X 0 1)*hz |
      linear_combination (X 1 0)*hz | linear_combination -(X 0 0)*hz

def slice (X : M) (a b : Fin 2) : B := fun i j => X (a,i) (b,j)
theorem slice_left (D : B) (X : M) (a b : Fin 2) :
    slice (liftD D * X) a b = D * slice X a b := by
  ext i j
  simp [slice,liftD,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
theorem slice_right (D : B) (X : M) (a b : Fin 2) :
    slice (X * liftD D) a b = slice X a b * D := by
  ext i j
  simp [slice,liftD,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem split_compression (D : B) (X : M) (hi : D*D=D) (ht : D.trace=1)
    (hc : Commute (liftD D) X) : ∃ Y : B, liftD D * X = Y ⊗ₖ D := by
  let Y : B := fun a b => (D * slice X a b).trace
  have he : liftD D * X * liftD D = liftD D * X := by
    rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc]
    have hh : liftD D * liftD D = liftD D := by
      rw [liftD,← Matrix.mul_kronecker_mul,Matrix.one_mul,hi]
    rw [hh]
  refine ⟨Y,?_⟩
  rw [← he]
  ext ⟨a,i⟩ ⟨b,j⟩
  change slice (liftD D * X * liftD D) a b i j = _
  rw [slice_right,slice_left,sandwich _ _ hi ht,Matrix.kroneckerMap_apply]
  rfl

theorem cancel_D (D X Y : B) (ht : D.trace=1) (he : X ⊗ₖ D = Y ⊗ₖ D) : X = Y := by
  ext a b
  have h := congrArg (fun Z : M => (slice Z a b).trace) he
  simp only [slice,Matrix.trace,Matrix.diag,Matrix.kroneckerMap_apply,←Finset.mul_sum] at h
  change X a b * D.trace = Y a b * D.trace at h
  simpa [ht] using h

theorem anti (A J : B) (ha : A.trace = 0) (hj : J.trace = 0) :
    A * J + J * A = (A*J).trace • (1:B) := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at ha hj
  have ha' : A 1 1 = - A 0 0 := by linear_combination ha
  have hj' : J 1 1 = - J 0 0 := by linear_combination hj
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace,Fin.sum_univ_two,Matrix.one_apply,Matrix.mul_apply,ha',hj'] <;> ring

theorem tr_nonzero (A J : B) (ha : A*A=1) (ht : A.trace ≠ 0) (hj : J.trace=0) :
    (A*J).trace=0 := by
  have h (i j : Fin 2) := congrArg (fun Z : B => Z i j) ha
  have h01 : A 0 1 = 0 := by
    apply (mul_eq_zero.mp (show A.trace * A 0 1 = 0 from ?_)).resolve_left ht
    have g := h 0 1
    norm_num [Matrix.mul_apply,Fin.sum_univ_two] at g
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    linear_combination g
  have h10 : A 1 0 = 0 := by
    apply (mul_eq_zero.mp (show A.trace * A 1 0 = 0 from ?_)).resolve_left ht
    have g := h 1 0
    norm_num [Matrix.mul_apply,Fin.sum_univ_two] at g
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    linear_combination g
  have hd : A 0 0 = A 1 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show A.trace * (A 0 0 - A 1 1) = 0 from ?_)).resolve_left ht
    have g := h 0 0
    have f := h 1 1
    norm_num [Matrix.mul_apply,Fin.sum_univ_two] at g f
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    linear_combination g-f
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,hd,h10,h01] at hj ⊢
  linear_combination (A 1 1)*hj





end
end CarrierTypes
