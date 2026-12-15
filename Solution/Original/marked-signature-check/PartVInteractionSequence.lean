module
public import PartVInteractionApplication
@[expose] public section

/-! Exact finite ordered expansion, with every pair of terms retained in
the density operator. Its binary insertion subsets are not the four-way
history branches; compatibility remains the original conditional history
operator. No Hamiltonian, continuum parameter, or interaction law is added. -/
namespace PartVInteractionSequence
open BoundaryV2 PartVInteractionBalance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem left_sum (A : Operator ι) (ls : List (Operator ι)) :
    (ls.map (fun B => A*B)).sum=A*ls.sum := by
  induction ls with
  | nil => simp
  | cons B ls ih => simp [List.sum_cons,Matrix.mul_add,ih]

theorem right_star_sum (A : Operator ι) (ls : List (Operator ι)) :
    (ls.map (fun B => A*Bᴴ)).sum=A*ls.sumᴴ := by
  induction ls with
  | nil => simp
  | cons B ls ih => simp [List.sum_cons,Matrix.conjTranspose_add,Matrix.mul_add,ih]

theorem cross_sum (ls ms : List (Operator ι)) (R : Operator ι) :
    (ls.map (fun A => (ms.map (fun B => A*R*Bᴴ)).sum)).sum=
      ls.sum*R*ms.sumᴴ := by
  simp_rw [right_star_sum]
  induction ls with
  | nil => simp
  | cons A ls ih => simp [List.sum_cons,Matrix.add_mul,ih]

def ordered : List (Operator ι) → Operator ι
  | [] => 1
  | U::us => U*ordered us

def terms : List (Operator ι) → List (Operator ι)
  | [] => [1]
  | U::us => terms us ++ (terms us).map (fun A => (U-1)*A)

theorem terms_sum (us : List (Operator ι)) : (terms us).sum=ordered us := by
  induction us with
  | nil => simp [terms,ordered]
  | cons U us ih =>
      simp only [terms,List.sum_append,ordered]
      rw [left_sum,ih]
      rw [Matrix.sub_mul,Matrix.one_mul]
      abel

theorem terms_length (us : List (Operator ι)) : (terms us).length=2^us.length := by
  induction us with
  | nil => simp [terms]
  | cons U us ih => simp [terms,ih,pow_succ,Nat.mul_two]

theorem ordered_density (us : List (Operator ι)) (R : Operator ι) :
    adjointAction (ordered us) R=
      ((terms us).map (fun A =>
        ((terms us).map (fun B => A*R*Bᴴ)).sum)).sum := by
  rw [cross_sum,terms_sum]
  rfl

theorem count_list (ls : List (Operator ι)) (N : Operator ι) :
    (ls.sum*N).trace=(ls.map (fun A => (A*N).trace)).sum := by
  induction ls with
  | nil => simp
  | cons A ls ih => simp only [List.sum_cons,List.map_cons,Matrix.add_mul,
      Matrix.trace_add,ih]

theorem ordered_count (us : List (Operator ι)) (R N : Operator ι) :
    (adjointAction (ordered us) R*N).trace=
      ((terms us).map (fun A => ((terms us).map (fun B =>
        (A*R*Bᴴ*N).trace)).sum)).sum := by
  rw [ordered_density]
  rw [count_list]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro A _
  simpa only [List.map_map,Function.comp_def] using
    count_list ((terms us).map (fun B => A*R*Bᴴ)) N

def response (U A B : Operator ι) : Operator ι := adjointAction Uᴴ B-A

theorem response_comp (U V A B C : Operator ι) :
    response (U*V) A C=response V A B+adjointAction Vᴴ (response U B C) := by
  simp only [response,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

def chronological (U : ℕ → Operator ι) : ℕ → Operator ι
  | 0 => 1
  | n+1 => U n*chronological U n

theorem response_telescope (U N : ℕ → Operator ι) (n : ℕ) :
    response (chronological U n) (N 0) (N n)=
      ∑ r∈Finset.range n,adjointAction (chronological U r)ᴴ
        (response (U r) (N r) (N (r+1))) := by
  induction n with
  | zero => simp [chronological,response,adjointAction]
  | succ n ih =>
      rw [chronological,response_comp (U n) (chronological U n) (N 0) (N n),ih]
      exact (Finset.sum_range_succ _ n).symm

theorem remaining_history_card (L : ℕ) : Fintype.card (Word L)=4^L := word_card L






end
end PartVInteractionSequence
