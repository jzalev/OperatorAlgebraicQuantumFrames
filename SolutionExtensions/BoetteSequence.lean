module
public import PartIIV2
@[expose] public section

/-! II.1(iv)(a,b): arbitrary unitary superoperator steps and their ordered
orthogonal-basis transition. The closing block is derived as the adjoint
of the cumulative endpoint and is not an additional forward step. -/
namespace BoetteSequence
open BoundaryV2
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

abbrev Sequence (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  ℕ → Matrix.unitaryGroup ι ℂ

def ofFinite {m : ℕ} (U : Fin m → Matrix.unitaryGroup ι ℂ) : Sequence ι :=
  fun n => if hn : n<m then U ⟨n,hn⟩ else 1

theorem ofFinite_step {m : ℕ} (U : Fin m → Matrix.unitaryGroup ι ℂ) (r : Fin m) :
    ofFinite U r.val=U r := by
  simp only [ofFinite,dite_eq_left r.isLt]

def cumulative (U : Sequence ι) (r : ℕ) : Matrix ι ι ℂ :=
  cumulativeUnitary (fun n => (U n:Matrix ι ι ℂ)) r

theorem step_unitary (U : Sequence ι) (r : ℕ) : IsMatrixUnitary (U r:Matrix ι ι ℂ) := by
  constructor
  · simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (U r).property).1
  · simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (U r).property).2

theorem cumulative_unitary (U : Sequence ι) (r : ℕ) :
    IsMatrixUnitary (cumulative U r) :=
  cumulativeUnitary_is_unitary (fun n => (U n:Matrix ι ι ℂ)) (step_unitary U) r

def closingFamily (U : Sequence ι) (m : ℕ) (r : Fin (m+1)) :
    Matrix.unitaryGroup ι ℂ :=
  if r.val<m then U r.val
  else ⟨(cumulative U m)ᴴ,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
      using (cumulative_unitary U m).2⟩

def weightedShift (p : Equiv.Perm α) (A : α → Matrix.unitaryGroup ι ℂ) :
    Matrix (α × ι) (α × ι) ℂ :=
  fun x y => if x.1=p y.1 then (A y.1:Matrix ι ι ℂ) x.2 y.2 else 0

theorem weightedShift_gram (p : Equiv.Perm α) (A : α → Matrix.unitaryGroup ι ℂ) :
    (weightedShift p A)ᴴ*weightedShift p A=1 := by
  ext ⟨r,a⟩ ⟨s,b⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    weightedShift]
  rw [Finset.sum_eq_single (p r)]
  · by_cases hrs : r=s
    · subst s
      have hu : (A r:Matrix ι ι ℂ)ᴴ*(A r:Matrix ι ι ℂ)=1 :=
        Matrix.mem_unitaryGroup_iff'.mp (A r).property
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using
        congrArg (fun M : Matrix ι ι ℂ => M a b) hu
    · have hp : p r≠p s := fun h => hrs (p.injective h)
      simp [hp,hrs]
  · intro t _ ht
    simp [ht]
  · simp

theorem weightedShift_tensor_sum (p : Equiv.Perm α) (A : α → Matrix.unitaryGroup ι ℂ) :
    weightedShift p A=∑ r : α,Matrix.single (p r) r (1:ℂ) ⊗ₖ (A r:Matrix ι ι ℂ) := by
  ext ⟨r,a⟩ ⟨s,b⟩
  simp only [weightedShift,Matrix.sum_apply,Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single s]
  · by_cases h : r=p s <;> simp [h,eq_comm]
  · intro t _ ht
    simp [ht]
  · simp

theorem system_first_tensor_sum (p : Equiv.Perm α) (A : α → Matrix.unitaryGroup ι ℂ) :
    (weightedShift p A).submatrix Prod.swap Prod.swap=
      ∑ r : α,(A r:Matrix ι ι ℂ) ⊗ₖ Matrix.single (p r) r (1:ℂ) := by
  rw [weightedShift_tensor_sum]
  ext ⟨a,r⟩ ⟨b,s⟩
  simp only [Matrix.submatrix_apply,Prod.swap_prod_mk,Matrix.sum_apply,
    Matrix.kroneckerMap_apply,mul_comm]

def transition (U : Sequence ι) (m : ℕ) :
    Matrix.unitaryGroup (Fin (m+1) × ι) ℂ :=
  ⟨weightedShift (finRotate (m+1)) (closingFamily U m),
    Matrix.mem_unitaryGroup_iff'.mpr (weightedShift_gram _ _)⟩

theorem transition_unitary (U : Sequence ι) (m : ℕ) :
    IsMatrixUnitary (transition U m:Matrix (Fin (m+1) × ι) (Fin (m+1) × ι) ℂ) := by
  constructor
  · exact Matrix.mem_unitaryGroup_iff'.mp (transition U m).property
  · exact Matrix.mem_unitaryGroup_iff.mp (transition U m).property

def inclusion (r : α) : Matrix (α × ι) ι ℂ :=
  fun p a => if p.1=r then (1:Matrix ι ι ℂ) p.2 a else 0

theorem weightedShift_inclusion (p : Equiv.Perm α)
    (A : α → Matrix.unitaryGroup ι ℂ) (r : α) :
    weightedShift p A*inclusion r=inclusion (p r)*(A r:Matrix ι ι ℂ) := by
  ext ⟨s,a⟩ b
  by_cases h : s=p r <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,weightedShift,inclusion,
      Matrix.one_apply,apply_ite,ite_mul,h]

theorem transition_step (U : Sequence ι) (m r : ℕ) (hr : r<m) :
    (transition U m:Matrix (Fin (m+1) × ι) (Fin (m+1) × ι) ℂ)*
      inclusion (ι:=ι) (⟨r,by omega⟩:Fin (m+1))=
        inclusion (⟨r+1,by omega⟩:Fin (m+1))*(U r:Matrix ι ι ℂ) := by
  change weightedShift (finRotate (m+1)) (closingFamily U m)*
    inclusion (ι:=ι) (⟨r,by omega⟩:Fin (m+1))= _
  rw [weightedShift_inclusion]
  have hf : finRotate (m+1) (⟨r,by omega⟩:Fin (m+1))=
      (⟨r+1,by omega⟩:Fin (m+1)) := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simp only [hf,closingFamily,ite_eq_left hr]

theorem transition_integer_sample (U : Sequence ι) (m r : ℕ) (hr : r≤m) :
    (transition U m:Matrix (Fin (m+1) × ι) (Fin (m+1) × ι) ℂ)^r*
      inclusion (ι:=ι) (0:Fin (m+1))=
        inclusion (⟨r,by omega⟩:Fin (m+1))*cumulative U r := by
  induction r with
  | zero => simp [cumulative,cumulativeUnitary]
  | succ r ih =>
    rw [pow_succ',Matrix.mul_assoc,ih (by omega),← Matrix.mul_assoc,
      transition_step U m r (by omega),Matrix.mul_assoc]
    rfl

theorem closing_block (U : Sequence ι) (m : ℕ) :
    (closingFamily U m (Fin.last m):Matrix ι ι ℂ)*cumulative U m=1 := by
  simp only [closingFamily,Fin.val_last,lt_self_iff_false,ite_false]
  exact (cumulative_unitary U m).1

end
end BoetteSequence
