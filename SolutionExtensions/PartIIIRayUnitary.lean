module
public import BoetteSequence
@[expose] public section

/-! III.3(vii)(a): a unitary shift on the already derived innovation
subspace, with identity on its orthogonal complement. No independent
orthogonal reference space or new history orthogonality is assumed. -/
namespace PartIIIRayUnitary
open BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def permutation (p : Equiv.Perm α) : Matrix α α ℂ :=
  fun i j => if i=p j then 1 else 0

theorem permutation_gram (p : Equiv.Perm α) :
    (permutation p)ᴴ*permutation p=1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,permutation]
  rw [Finset.sum_eq_single (p i)]
  · by_cases h : i=j
    · subst j; simp
    · have hp : p i≠p j := fun he => h (p.injective he)
      simp [hp,h]
  · intro a _ ha; simp [ha]
  · simp

def basisShift (A : Matrix ι α ℂ) (R : Matrix α α ℂ) : Matrix ι ι ℂ :=
  A*R*Aᴴ+1-A*Aᴴ

theorem basisShift_unitary (A : Matrix ι α ℂ) (hA : Aᴴ*A=1)
    (R : Matrix.unitaryGroup α ℂ) : IsMatrixUnitary (basisShift A R) := by
  let Q := A*Aᴴ
  let X := A*(R:Matrix α α ℂ)*Aᴴ
  have hqs : Qᴴ=Q := by simp only [Q,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hqq : Q*Q=Q := by
    change (A*Aᴴ)*(A*Aᴴ)=A*Aᴴ
    calc
      _ = A*(Aᴴ*A)*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA,Matrix.mul_one]
  have hqx : Q*X=X := by
    change (A*Aᴴ)*(A*(R:Matrix α α ℂ)*Aᴴ)=_
    calc
      _ = A*(Aᴴ*A)*(R:Matrix α α ℂ)*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA,Matrix.mul_one]
  have hxq : X*Q=X := by
    change (A*(R:Matrix α α ℂ)*Aᴴ)*(A*Aᴴ)=_
    calc
      _ = A*(R:Matrix α α ℂ)*(Aᴴ*A)*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA,Matrix.mul_one]
  have hxsq : Xᴴ*Q=Xᴴ := by
    have h := congrArg Matrix.conjTranspose hqx
    simpa only [Matrix.conjTranspose_mul,hqs] using h
  have hxg : Xᴴ*X=Q := by
    simp only [X,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = A*((R:Matrix α α ℂ)ᴴ*(Aᴴ*A)*(R:Matrix α α ℂ))*Aᴴ := by
        simp only [Matrix.mul_assoc]
      _ = Q := by
        have hr : (R:Matrix α α ℂ)ᴴ*(R:Matrix α α ℂ)=1 :=
          Matrix.mem_unitaryGroup_iff'.mp R.property
        rw [hA,Matrix.mul_one,hr,Matrix.mul_one]
  have hg : (basisShift A (R:Matrix α α ℂ))ᴴ*basisShift A R=1 := by
    change (X+1-Q)ᴴ*(X+1-Q)=1
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_one,hqs]
    calc
      _ = Xᴴ*X+Xᴴ-Xᴴ*Q+X+1-Q-Q*X-Q+Q*Q := by noncomm_ring
      _ = 1 := by rw [hxg,hxsq,hqx,hqq]; abel
  have hm : basisShift A (R:Matrix α α ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hg
  exact ⟨hg,Matrix.mem_unitaryGroup_iff.mp hm⟩

theorem basisShift_columns (A : Matrix ι α ℂ) (hA : Aᴴ*A=1) (R : Matrix α α ℂ) :
    basisShift A R*A=A*R := by
  unfold basisShift
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul]
  have h1 : (A*R*Aᴴ)*A=A*R := by
    rw [Matrix.mul_assoc (A*R),hA,Matrix.mul_one]
  have h2 : (A*Aᴴ)*A=A := by rw [Matrix.mul_assoc,hA,Matrix.mul_one]
  rw [h1,h2]
  abel

def columns (k : ℕ) (j : Word k) :
    Matrix (FrameIndex k × FrameIndex k) (Fin (k+1)) ℂ :=
  fun i r => historyInnovation k j r i

theorem columns_gram (k : ℕ) (j : Word k) : (columns k j)ᴴ*columns k j=1 := by
  ext r s
  have h := historyInnovation_dot k j r s
  simpa only [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,
    dotProduct,Pi.star_apply,Matrix.one_apply] using h

def shift (k : ℕ) (j : Word k) : Superoperator (FrameIndex k) :=
  basisShift (columns k j) (permutation (finRotate (k+1)))

theorem shift_unitary (k : ℕ) (j : Word k) : IsMatrixUnitary (shift k j) :=
  basisShift_unitary (columns k j) (columns_gram k j)
    ⟨permutation (finRotate (k+1)),Matrix.mem_unitaryGroup_iff'.mpr (permutation_gram _)⟩

theorem shift_innovation (k : ℕ) (j : Word k) (r : Fin (k+1)) :
    shift k j *ᵥ (historyInnovation k j r).ofLp=
      (historyInnovation k j (finRotate (k+1) r)).ofLp := by
  have h := basisShift_columns (columns k j) (columns_gram k j)
    (permutation (finRotate (k+1)))
  funext a
  have he := congrArg (fun M => M a r) h
  simpa only [shift,Matrix.mulVec,dotProduct,Matrix.mul_apply,columns,permutation,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he

omit [DecidableEq ι] in
private theorem outer_transport (A : Matrix ι ι ℂ) (x y : ι → ℂ)
    (h : A*ᵥx=y) :
    adjointAction A (Matrix.vecMulVec x (star x))=Matrix.vecMulVec y (star y) := by
  rw [adjointAction,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  ext p q
  simp only [Matrix.vecMulVec_apply,h]
  congr 1
  have he := congrFun h q
  change (∑ i, star (x i)*star (A q i))=star (y q)
  rw [← he]
  simp [Matrix.mulVec,dotProduct,star_mul,mul_comm]

theorem shift_corner (k : ℕ) (j : Word k) (r : Fin (k+1)) :
    adjointAction (shift k j) (historyCorner k j r)=
      historyCorner k j (finRotate (k+1) r) :=
  outer_transport _ _ _ (shift_innovation k j r)

theorem shift_corner_succ (k : ℕ) (j : Word k) (r : ℕ) (hr : r<k) :
    adjointAction (shift k j) (historyCorner k j ⟨r,by omega⟩)=
      historyCorner k j ⟨r+1,by omega⟩ := by
  rw [shift_corner]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem shift_ray (k : ℕ) (j : Word k) (r : ℕ) (hr : r≤k) :
    adjointAction (shift k j ^ r) (historyCorner k j 0)=
      historyCorner k j ⟨r,by omega⟩ := by
  induction r with
  | zero => simp [adjointAction]
  | succ r ih =>
    rw [pow_succ',← adjointAction_comp,ih (by omega)]
    exact shift_corner_succ k j r (by omega)

theorem columns_projection (k : ℕ) (j : Word k) :
    columns k j*(columns k j)ᴴ=∑ r : Fin (k+1),historyCorner k j r := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,
    Matrix.sum_apply,historyCorner,Matrix.vecMulVec_apply,Pi.star_apply]

theorem frame_action (k : ℕ) (j : Word k) (r : ℕ) (hr : r≤k) :
    prefixAlignedFrames k j r *ᵥ (historyInnovation k j 0).ofLp=
      (historyInnovation k j ⟨r,by omega⟩).ofLp := by
  simp only [prefixAlignedFrames,dite_eq_left hr]
  exact congrArg WithLp.ofLp (prefixAlignedFrame_mulVec k j ⟨r,by omega⟩)

theorem frame_inverse_action (k : ℕ) (j : Word k) (r : ℕ) (hr : r≤k) :
    (prefixAlignedFrames k j r)ᴴ *ᵥ (historyInnovation k j ⟨r,by omega⟩).ofLp=
      (historyInnovation k j 0).ofLp := by
  rw [← frame_action k j r hr,Matrix.mulVec_mulVec,
    (prefixAlignedFrames_unitary k j r).1,Matrix.one_mulVec]

theorem actual_step_action (k : ℕ) (j : Word k) (r : ℕ) (hr : r<k) :
    frameTransition (prefixAlignedFrames k j) r *ᵥ
      (historyInnovation k j ⟨r,by omega⟩).ofLp=
        (historyInnovation k j ⟨r+1,by omega⟩).ofLp := by
  rw [frameTransition,branchFlow,← Matrix.mulVec_mulVec,frame_inverse_action k j r (by omega),
    frame_action k j (r+1) (by omega)]

theorem cumulative_action (k : ℕ) (j : Word k) :
    cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) k *ᵥ
      (historyInnovation k j 0).ofLp=(historyInnovation k j (Fin.last k)).ofLp := by
  have he := congrArg (fun M => M*ᵥ(historyInnovation k j 0).ofLp)
    (cumulative_frameTransition_mul_initial (prefixAlignedFrames k j)
      (prefixAlignedFrames_unitary k j) k)
  have he' : cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) k *ᵥ
      (historyInnovation k j 0).ofLp=
        (historyInnovation k j ⟨k,Nat.lt_succ_self k⟩).ofLp := by
    simpa only [← Matrix.mulVec_mulVec,frame_action k j 0 (by omega),
      frame_action k j k (by omega),Fin.zero_eta] using he
  exact he'.trans (congrArg
    (fun r : Fin (k+1) => (historyInnovation k j r).ofLp) (Fin.ext rfl))

theorem closing_action (k : ℕ) (j : Word k) :
    (cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) k)ᴴ *ᵥ
      (historyInnovation k j (Fin.last k)).ofLp=(historyInnovation k j 0).ofLp := by
  rw [← cumulative_action k j,Matrix.mulVec_mulVec,
    (cumulativeUnitary_is_unitary _
      (frameTransition_unitary (prefixAlignedFrames k j)
        (prefixAlignedFrames_unitary k j)) k).1,Matrix.one_mulVec]

def actualTerm (k : ℕ) (j : Word k) (r : Fin (k+1)) : Superoperator (FrameIndex k) :=
  if r.val<k then frameTransition (prefixAlignedFrames k j) r.val*historyCorner k j r
  else (cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) k)ᴴ*
    historyCorner k j r

theorem shift_supported_actual (k : ℕ) (j : Word k) (r : Fin (k+1)) :
    shift k j*historyCorner k j r=actualTerm k j r := by
  unfold actualTerm
  rw [historyCorner,Matrix.mul_vecMulVec]
  split_ifs with hr
  · rw [Matrix.mul_vecMulVec,actual_step_action k j r.val hr,shift_innovation]
    congr 1
    congr 1
    apply congrArg (historyInnovation k j)
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · have he : r=Fin.last k := by
      apply Fin.ext
      simp only [Fin.val_last]
      have hlt := r.isLt
      omega
    subst r
    rw [Matrix.mul_vecMulVec,closing_action,shift_innovation,finRotate_last]

theorem shift_actual_formula (k : ℕ) (j : Word k) :
    shift k j=(∑ r : Fin (k+1),actualTerm k j r)+1-
      ∑ r : Fin (k+1),historyCorner k j r := by
  have he := congrArg (fun M => M*(columns k j)ᴴ)
    (basisShift_columns (columns k j) (columns_gram k j)
      (permutation (finRotate (k+1))))
  change shift k j*columns k j*(columns k j)ᴴ=_ at he
  rw [Matrix.mul_assoc,columns_projection,Matrix.mul_sum] at he
  simp_rw [shift_supported_actual] at he
  rw [he]
  exact congrArg (fun M => columns k j*permutation (finRotate (k+1))*(columns k j)ᴴ+1-M)
    (columns_projection k j)

theorem shift_explicit_formula (k : ℕ) (j : Word k) :
    shift k j=
      (∑ r : Fin k,frameTransition (prefixAlignedFrames k j) r.val*
        historyCorner k j r.castSucc)+
      (cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) k)ᴴ*
        historyCorner k j (Fin.last k)+1-
      ∑ r : Fin (k+1),historyCorner k j r := by
  rw [shift_actual_formula,Fin.sum_univ_castSucc]
  simp only [actualTerm,Fin.val_castSucc,Fin.is_lt,ite_true,Fin.val_last,
    lt_self_iff_false,ite_false]

end
end PartIIIRayUnitary
