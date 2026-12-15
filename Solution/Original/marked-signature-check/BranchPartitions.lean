module
public import ChallengeIV.Core
@[expose] public section
namespace MarkedSignatures
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

abbrev Line := Fin 4
abbrev Axis := Fin 3
abbrev Part := Fin 15
abbrev Shape := Fin 7

/-- Columns are t,x,y,z. Only equality of the entries matters. -/
def row : Part → Line → Line :=
  ![![0,0,0,0],
    ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
    ![0,0,1,1], ![0,1,0,1], ![0,1,1,0],
    ![0,0,1,2], ![0,1,0,2], ![0,1,2,0],
    ![0,1,1,1],
    ![0,1,2,2], ![0,1,2,1], ![0,1,1,2],
    ![0,1,2,3]]

def shape : Part → Shape := ![0,1,1,1,2,2,2,3,3,3,4,5,5,5,6]
def mark : Part → Option Axis :=
  ![none,some 0,some 1,some 2,some 0,some 1,some 2,some 0,some 1,some 2,
    none,some 0,some 1,some 2,none]
def pairs {α : Type} [DecidableEq α] (f : Line → α) : List Bool :=
  [decide (f 0=f 1),decide (f 0=f 2),decide (f 0=f 3),
   decide (f 1=f 2),decide (f 1=f 3),decide (f 2=f 3)]

theorem pairs_iff {α β : Type} [DecidableEq α] [DecidableEq β] (f : Line → α) (g : Line → β) :
    pairs f = pairs g ↔ ∀ i j, (f i = f j ↔ g i = g j) := by
  simp only [pairs,List.cons.injEq,decide_eq_decide, and_true]
  constructor
  · rintro ⟨h01,h02,h03,h12,h13,h23⟩ i j
    fin_cases i <;> fin_cases j <;> first | exact iff_of_true rfl rfl | assumption |
      (apply (Iff.trans eq_comm); apply Iff.trans _ eq_comm; assumption)
  · intro h
    exact ⟨h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3⟩

theorem unique_codes : ∀ p q : Part, pairs (row p) = pairs (row q) → p = q := by
  decide +kernel

theorem exhaustive : ∀ a b c d : Line, ∃ p : Part, pairs ![a,b,c,d] = pairs (row p) := by
  intro a
  fin_cases a <;> decide +kernel

/-- No restriction to a prior list of numerical eigenvalues or sign pairs. -/
theorem encode {α : Type} (f : Line → α) :
    ∃! p : Part, ∀ i j, f i = f j ↔ row p i = row p j := by
  classical
  let g := Function.invFun f ∘ f
  have he (i j : Line) : f i = f j ↔ g i = g j := by
    constructor
    · exact congrArg (Function.invFun f)
    · intro h
      have hs (a : Line) : f (g a) = f a := Function.invFun_eq ⟨a,rfl⟩
      exact (hs i).symm.trans ((congrArg f h).trans (hs j))
  obtain ⟨p,hp⟩ := exhaustive (g 0) (g 1) (g 2) (g 3)
  have hp' : pairs g = pairs (row p) := hp
  have h (i j : Line) := (he i j).trans ((pairs_iff _ _).mp hp' i j)
  refine ⟨p,h,?_⟩
  intro q hq
  exact unique_codes q p ((pairs_iff _ _).mpr (fun i j => (hq i j).symm.trans (h i j)))

def perm : Fin 6 → Line → Line :=
  ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1]]

theorem all_perms (σ : Line ≃ Line) (h : σ 0 = 0) : ∃ a, σ = (perm a : Line → Line) := by
  have hf : ∀ x y z : Line, x≠0 → y≠0 → z≠0 → x≠y → x≠z → y≠z →
      ∃ a, perm a 1=x ∧ perm a 2=y ∧ perm a 3=z := by decide
  have hn (x : Line) (hx : x≠0) : σ x ≠ 0 := h ▸ σ.injective.ne hx
  obtain ⟨a,h1,h2,h3⟩ := hf (σ 1) (σ 2) (σ 3) (hn 1 (by decide)) (hn 2 (by decide))
    (hn 3 (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))
  have h0 : ∀ a, perm a 0=0 := by decide
  refine ⟨a,?_⟩
  funext i
  fin_cases i
  · exact h.trans (h0 a).symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

theorem valid_perms : ∀ a, perm a 0=0 ∧ ∀ i j, perm a i=perm a j → i=j := by decide

end MarkedSignatures
