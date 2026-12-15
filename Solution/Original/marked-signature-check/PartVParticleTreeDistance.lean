module
public import PartVParticleEventUpdate
@[expose] public section

/-! Tree distance belongs to each compatible particle history. The event
projector selects the particle contributions being evaluated; it does not
turn an event into a particle or give the event an inertial direction.
The signed increment is an involution on EACH occurrence, including in a
correlated density operator and after event selection. No event-coordinate
displacement, velocity, history assignment or propagation kernel is supplied
as a premise. The target histories are the canonical Part-I Word N basis. -/
namespace PartVParticleTreeDistance
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount PartVEventStep
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def wordList : (n : ℕ) → Word n → BranchWord
  | 0, _ => []
  | n+1, (i,μ) => wordList n i ++ [μ]

def change (j i : BranchWord) (μ : Fin 4) : ℤ :=
  (treeEdgeDistance (j++[μ]) i:ℤ)-(treeEdgeDistance j i:ℤ)

/-- General target, not only a descendant of the observing local frame. -/
theorem change_cases (j i : BranchWord) (μ : Fin 4) :
    change j i μ=1 ∨ change j i μ = -1 := by
  induction j generalizing i with
  | nil =>
      change forwardDistanceChange μ i=1 ∨ forwardDistanceChange μ i = -1
      rw [forwardDistanceChange_eq]
      split <;> simp
  | cons a j ih =>
      cases i with
      | nil => left; simp [change,List.length_append]
      | cons b i =>
          by_cases h : a=b
          · subst b
            simpa only [change,List.cons_append,treeEdgeDistance_cons_same] using ih i
          · left
            simp only [change,List.cons_append,treeEdgeDistance_cons_ne h,
              List.length_append,List.length_singleton]
            omega

def distance (j : BranchWord) (n : ℕ) : Operator (Word n) :=
  Matrix.diagonal fun i => (treeEdgeDistance j (wordList n i):ℂ)

def increment (j : BranchWord) (μ : Fin 4) (n : ℕ) : Operator (Word n) :=
  distance (j++[μ]) n-distance j n

theorem increment_diagonal (j : BranchWord) (μ : Fin 4) (n : ℕ) :
    increment j μ n=Matrix.diagonal (fun i => (change j (wordList n i) μ:ℂ)) := by
  unfold increment distance change
  rw [Matrix.diagonal_sub]
  congr 1
  funext i
  simp

theorem increment_square (j : BranchWord) (μ : Fin 4) (n : ℕ) :
    increment j μ n*increment j μ n=1 := by
  rw [increment_diagonal,Matrix.diagonal_mul_diagonal]
  ext i l
  by_cases h : i=l
  · subst l
    rcases change_cases j (wordList n i) μ with hd | hd <;> simp [hd]
  · simp [h]

theorem increment_star (j : BranchWord) (μ : Fin 4) (n : ℕ) :
    (increment j μ n)ᴴ=increment j μ n := by
  rw [increment_diagonal]
  ext i l
  by_cases h : i=l
  · subst l
    rcases change_cases j (wordList n i) μ with hd | hd <;>
      simp [Matrix.conjTranspose_apply,hd]
  · simp [Matrix.conjTranspose_apply,h,Ne.symm h]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local instance occurrenceEq (m : ℕ) : DecidableEq (Copies κ m) :=
  copiesDecidableEq _ m

def onOccurrence (A : Operator κ) : (m : ℕ) → Fin m → Operator (Copies κ m)
  | 0, a => Fin.elim0 a
  | m+1, a => Fin.cases (A ⊗ₖ (1:Operator (Copies κ m)))
      (fun b => (1:Operator κ) ⊗ₖ onOccurrence A m b) a

theorem onOccurrence_sub (A B : Operator κ) (m : ℕ) (a : Fin m) :
    onOccurrence (A-B) m a=onOccurrence A m a-onOccurrence B m a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ (fun b => ?_) a
      · change (A-B) ⊗ₖ (1:Operator (Copies κ m))=
          A ⊗ₖ (1:Operator (Copies κ m))-B ⊗ₖ (1:Operator (Copies κ m))
        ext p q
        simp [Matrix.kroneckerMap_apply,sub_mul]
      · change (1:Operator κ) ⊗ₖ onOccurrence (A-B) m b=
          (1:Operator κ) ⊗ₖ onOccurrence A m b-(1:Operator κ) ⊗ₖ onOccurrence B m b
        rw [ih b]
        ext p q
        simp [Matrix.kroneckerMap_apply,mul_sub]

theorem onOccurrence_mul (A B : Operator κ) (m : ℕ) (a : Fin m) :
    onOccurrence (A*B) m a=onOccurrence A m a*onOccurrence B m a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ (fun b => ?_) a
      · change (A*B) ⊗ₖ (1:Operator (Copies κ m))=
          (A ⊗ₖ (1:Operator (Copies κ m)))*(B ⊗ₖ (1:Operator (Copies κ m)))
        rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
      · change (1:Operator κ) ⊗ₖ onOccurrence (A*B) m b=
          ((1:Operator κ) ⊗ₖ onOccurrence A m b)*((1:Operator κ) ⊗ₖ onOccurrence B m b)
        rw [ih b,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem onOccurrence_one (m : ℕ) (a : Fin m) :
    onOccurrence (1:Operator κ) m a=1 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ (fun b => ?_) a <;>
        simp [onOccurrence,ih]

theorem onOccurrence_star (A : Operator κ) (m : ℕ) (a : Fin m) :
    (onOccurrence A m a)ᴴ=onOccurrence Aᴴ m a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ (fun b => ?_) a
      · change (A ⊗ₖ (1:Operator (Copies κ m)))ᴴ=Aᴴ ⊗ₖ (1:Operator (Copies κ m))
        rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
      · change ((1:Operator κ) ⊗ₖ onOccurrence A m b)ᴴ=
          (1:Operator κ) ⊗ₖ onOccurrence Aᴴ m b
        rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,ih b]

def representedDistance (j : BranchWord) (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ) :=
  adjointAction (F:Operator (Copies (Word n) m)) (onOccurrence (distance j n) m a)

def representedIncrement (j : BranchWord) (μ : Fin 4) (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ) :=
  adjointAction (F:Operator (Copies (Word n) m)) (onOccurrence (increment j μ n) m a)

/-- The comparison is exactly G F†. No matching equation is a hypothesis. -/
theorem covariant_distance_difference (j : BranchWord) (μ : Fin 4)
    (n m : ℕ) (a : Fin m)
    (F G : Matrix.unitaryGroup (Copies (Word n) m) ℂ) :
    adjointAction ((G:Operator (Copies (Word n) m))*(F:Operator (Copies (Word n) m))ᴴ)ᴴ
      (representedDistance (j++[μ]) n m a G)-representedDistance j n m a F=
        representedIncrement j μ n m a F := by
  have hG : IsMatrixUnitary (G:Operator (Copies (Word n) m)) :=
    Unitary.mem_iff.mp G.property
  unfold representedDistance representedIncrement
  rw [adjointAction_comp,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he :
      ((F:Operator (Copies (Word n) m))*(G:Operator (Copies (Word n) m))ᴴ)*G=F := by
    rw [Matrix.mul_assoc,hG.1,Matrix.mul_one]
  rw [he]
  simp only [increment,onOccurrence_sub,adjointAction,Matrix.mul_sub,Matrix.sub_mul]

theorem represented_increment_square (j : BranchWord) (μ : Fin 4)
    (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ) :
    representedIncrement j μ n m a F*representedIncrement j μ n m a F=1 := by
  have hF : IsMatrixUnitary (F:Operator (Copies (Word n) m)) :=
    Unitary.mem_iff.mp F.property
  have hi : onOccurrence (increment j μ n) m a*onOccurrence (increment j μ n) m a=1 := by
    rw [← onOccurrence_mul,increment_square,onOccurrence_one]
  unfold representedIncrement adjointAction
  calc
    _ = (F:Operator (Copies (Word n) m))*onOccurrence (increment j μ n) m a*
        ((F:Operator (Copies (Word n) m))ᴴ*F)*onOccurrence (increment j μ n) m a*
        (F:Operator (Copies (Word n) m))ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = (F:Operator (Copies (Word n) m))*
        (onOccurrence (increment j μ n) m a*onOccurrence (increment j μ n) m a)*
        (F:Operator (Copies (Word n) m))ᴴ := by
      rw [hF.1,Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hi,Matrix.mul_one,hF.2]

theorem represented_increment_star (j : BranchWord) (μ : Fin 4)
    (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ) :
    (representedIncrement j μ n m a F)ᴴ=representedIncrement j μ n m a F := by
  simp only [representedIncrement,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,onOccurrence_star,increment_star,Matrix.mul_assoc]

/-- Restrict the SECOND moment through the actual occurrence inclusion.
No claim squares the compressed first moment or assumes its range is reducing. -/
theorem inclusion_second_moment {σ : Type*} [Fintype σ] [DecidableEq σ]
    (j : BranchWord) (μ : Fin 4) (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ)
    (J : Matrix (Copies (Word n) m) σ ℂ) (hJ : Jᴴ*J=1) :
    Jᴴ*(representedIncrement j μ n m a F*representedIncrement j μ n m a F)*J=1 := by
  rw [represented_increment_square,Matrix.mul_one,hJ]

/-- Event-selected, type-weighted response for EACH particle occurrence.
R can retain arbitrary correlations between particles and the event register.
A is the already represented count/type observable; it is not required to
commute with the distance increment. No sharp particle path is assumed. -/
theorem event_selected_particle_unit_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : BranchWord) (μ : Fin 4) (n m : ℕ) (a : Fin m)
    (F : Matrix.unitaryGroup (Copies (Word n) m) ℂ)
    (R : Operator (ι × Copies (Word n) m)) (x : ι → EventPoint)
    (A : ι → Operator (Copies (Word n) m)) (M : Set EventPoint) :
    let D : Operator (ι × Copies (Word n) m) :=
      (1:Operator ι) ⊗ₖ representedIncrement j μ n m a F
    (R*regional x A M*(D*D)).trace=value R x A M := by
  dsimp only
  rw [← Matrix.mul_kronecker_mul,represented_increment_square,
    Matrix.one_mul,Matrix.one_kronecker_one,Matrix.mul_one]
  rfl










end
end PartVParticleTreeDistance
