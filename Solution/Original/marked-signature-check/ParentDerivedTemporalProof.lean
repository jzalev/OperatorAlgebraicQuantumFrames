module
public import ParentDerivedTemporal
public import ChallengeIV.IV3Quadratic
import all Mathlib.Data.List.Sort
@[expose] public section

namespace ParentDerivedTemporal
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 4096
noncomputable section

def val (v : G) : ℂ := (v.1:ℂ) + (v.2:ℂ)*Complex.I
theorem vg (a b : G) : val (ga a b) = val a + val b := by simp [ga,val]; ring
theorem vm (a b : G) : val (gm a b) = val a * val b := by
  simp [gm,val]
  ring_nf
  simp [Complex.I_sq]
  ring
theorem vc (a : G) : val (gc a) = star (val a) := by simp [gc,val]
theorem vs (f : Index → G) : val (gs f) = ∑ i, val (f i) := by
  simp only [gs,vg,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem val_inj : Function.Injective val := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  apply Prod.ext
  · simpa [val] using congrArg Complex.re he
  · simpa [val] using congrArg Complex.im he

def eval (X : Mat) : M := fun i j => val (atIJ X i j)
theorem slot_tab {α : Type} (f : Index → α) (i : Index) : slot (tab f) i = f i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl
theorem eval_table (f : Index → Index → G) (i j : Index) :
    eval (table f) i j = val (f i j) := by simp only [eval,table,atIJ,slot_tab]
theorem em (X Y : Mat) : eval (mul X Y) = eval X * eval Y := by
  ext i j
  rw [mul,eval_table,vs,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => vm _ _
theorem es (X : Mat) : eval (adj X) = (eval X)ᴴ := by
  ext i j
  rw [adj,eval_table,vc]
  rfl
theorem et (X : Mat) : val (tr X) = (eval X).trace := vs _
theorem ei : eval eye4 = (4:ℂ) • (1:M) := by
  ext i j
  rw [eye4,eval_table]
  by_cases h : i = j <;> simp [h,val]
theorem ep (a : Line) (i : Index) : val (slot (pv a) i) = vec (pauli a) i := by
  rcases i with ⟨r,c⟩
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    norm_num [slot,pv,pauli,vec,val,Matrix.one_apply]
theorem eb (a : Line) : eval (branch a) = windowBranch a := by
  ext i j
  rw [branch,eval_table]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,ep]
    simp [windowBranch,leftAction,twoSided,vec,Matrix.one_apply,h]
  · rw [ite_eq_right h]
    simp [windowBranch,leftAction,twoSided,h,val]
theorem el (a : Line) : eval (line a) = rawOuter (pauli a) (pauli a) := by
  ext i j
  rw [line,eval_table,vm,vc,ep,ep]
  rfl

def witness (j : Part) : U4 := ⟨(2:ℂ)⁻¹ • eval (rawParent j),by
  have h := unit_test j
  constructor
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,← es,← em,h.1,ei,
      smul_smul,smul_smul]
    norm_num
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,← es,← em,h.2,ei,
      smul_smul,smul_smul]
    norm_num⟩

theorem actual_child (j : Part) (a : Line) :
    child (witness j) a = (2:ℂ)⁻¹ • eval (kids (rawParent j) a) := by
  simp only [child,witness,kids,em,es,eb,Matrix.mul_smul,Matrix.smul_mul]

theorem actual_face (j : Part) (a b : Line) :
    plaquette (witness j) a b = (16:ℂ)⁻¹ • eval (rawFace (rawParent j) a b) := by
  simp only [plaquette,matrixPlaquette,actual_child,rawFace,em,es,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  norm_num

theorem actual_weight (j : Part) (a b i : Line) :
    lineWeight (plaquette (witness j) a b) i =
    (1024:ℂ)⁻¹ * val (rawWeight (rawFace (rawParent j) a b) i) := by
  simp only [lineWeight,actual_face,adjointAction,pauliLine,rawWeight,et,em,es,el,
    Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  norm_num

def signature (V : U4) (a : Line) (p : Face) : ℂ :=
  lineWeight (plaquette V p.val.1 p.val.2) a

def realizesPartition (V : U4) (j : Part) : Prop :=
  ∀ a b : Line, signature V a = signature V b ↔ row j a = row j b

theorem six_iff (g : Line → Line → Prop) :
    (∀ p : Face, g p.val.1 p.val.2) ↔
    g 0 1 ∧ g 0 2 ∧ g 0 3 ∧ g 1 2 ∧ g 1 3 ∧ g 2 3 := by
  constructor
  · intro h
    exact ⟨h ⟨(0,1),by decide⟩,h ⟨(0,2),by decide⟩,h ⟨(0,3),by decide⟩,
      h ⟨(1,2),by decide⟩,h ⟨(1,3),by decide⟩,h ⟨(2,3),by decide⟩⟩
  · rintro ⟨a,b,c,d,e,f⟩ ⟨⟨u,v⟩,hu⟩
    change u < v at hu
    change g u v
    fin_cases u <;> fin_cases v <;> first | assumption | (exfalso; revert hu; decide)

theorem equality_iff_data (j : Part) (i n : Line) :
    signature (witness j) i = signature (witness j) n ↔
    data (rawParent j) i = data (rawParent j) n := by
  rw [funext_iff]
  have he (a b : Line) :
      lineWeight (plaquette (witness j) a b) i = lineWeight (plaquette (witness j) a b) n ↔
      rawWeight (rawFace (rawParent j) a b) i = rawWeight (rawFace (rawParent j) a b) n := by
    rw [actual_weight,actual_weight,mul_right_inj' (by norm_num : (1024:ℂ)⁻¹ ≠ 0),val_inj.eq_iff]
  simp only [signature,he,data,Prod.mk.injEq]
  exact six_iff (fun a b => rawWeight (rawFace (rawParent j) a b) i =
    rawWeight (rawFace (rawParent j) a b) n)

theorem witnessed (j : Part) : realizesPartition (witness j) j :=
  fun i n => (equality_iff_data j i n).trans ((pairs_iff _ _).mp (responses_test j) i n)

theorem all_parents (V : U4) : ∃! j : Part, realizesPartition V j := encode (signature V)

theorem exact_partitions : {j : Part | ∃ V : U4, realizesPartition V j} = Set.univ := by
  ext j
  exact ⟨fun _ => Set.mem_univ _,fun _ => ⟨witness j,witnessed j⟩⟩

def profiles : Set (ℕ × List ℕ) :=
  {d | ∃ V : U4, ∃ j : Part, realizesPartition V j ∧ signatureProfile (row j) = d}

theorem exact_marked_profiles :
    profiles = {(4,[]),(3,[1]),(2,[2]),(2,[1,1]),(1,[3]),(1,[1,2]),(1,[1,1,1])} := by
  ext x
  constructor
  · rintro ⟨_,j,_,rfl⟩
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,or_false]
      using signatureProfile_mem (row j)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨_,0,witnessed 0,by decide +kernel⟩
    · exact ⟨_,1,witnessed 1,by decide +kernel⟩
    · exact ⟨_,4,witnessed 4,by decide +kernel⟩
    · exact ⟨_,7,witnessed 7,by decide +kernel⟩
    · exact ⟨_,10,witnessed 10,by decide +kernel⟩
    · exact ⟨_,11,witnessed 11,by decide +kernel⟩
    · exact ⟨_,14,witnessed 14,by decide +kernel⟩

def unmark (d : ℕ × List ℕ) := (d.1 :: d.2).insertionSort (· ≤ ·)
theorem exact_unmarked_profiles : unmark '' profiles =
    {([4] : List ℕ),[1,3],[2,2],[1,1,2],[1,1,1,1]} := by
  rw [exact_marked_profiles]
  simp only [Set.image_insert_eq,Set.image_singleton]
  change {([4] : List ℕ),[1,3],[2,2],[1,1,2],[1,3],[1,1,2],[1,1,1,1]} = _
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem all_neutral_iff (V : U4) (a b : Line) :
    (∀ p : Face, ∀ D : M4, BranchNeutralRecord 0 D →
      Matrix.trace (pauliLine a * adjointAction (plaquette V p.val.1 p.val.2)
        (recordInWindow D) * pauliLine a) =
      Matrix.trace (pauliLine b * adjointAction (plaquette V p.val.1 p.val.2)
        (recordInWindow D) * pauliLine b)) ↔ signature V a = signature V b := by
  rw [funext_iff]
  exact forall_congr' fun p => plaquette_neutral_records_iff V p.val.1 p.val.2 a b








end

/-- Columns after the profile are t,x,y,z. Each row lists six complex integer
numerators in face order tx,ty,tz,xy,xz,yz. The common denominator is 1024. -/
def parentOutput (j : Part) :=
  (j.val,signatureProfile (row j), (List.finRange 4).map (fun a => data (rawParent j) a))


end ParentDerivedTemporal
