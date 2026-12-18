module
public import Solution.WindowGeometry
@[expose] public section

/-!
In the ordered, normalized arc construction both t and z act by the identity
on event components. A suffix using only those letters records how often
each occurs. The assertions are about labelled coordinates and the D062(e)
interval in the same frame, with no hypothesis about positive weight.
-/
namespace OAQF.TemporalSection
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A suffix of length n containing only t and z, with m occurrences of z. -/
inductive TZ : (n : ℕ) → Word n → ℕ → Prop where
  | empty : TZ 0 () 0
  | t {n m : ℕ} {η : Word n} : TZ n η m → TZ (n+1) (firstWord n 0 η) m
  | z {n m : ℕ} {η : Word n} : TZ n η m → TZ (n+1) (firstWord n 3 η) (m+1)

variable (p : ArcFamily.Arc)

theorem prepend (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) (a : Fin 4)
    (ha : ArcFamily.transport p a = 1) :
    (ArcFamily.geometry p).events k j (n+1) (firstWord n a η) =
      Pi.single a 1 + (ArcFamily.geometry p).events (k+1) (j,a) n η ∧
    eventBasis (ArcFamily.geometry p) k j (n+1) (firstWord n a η) =
      eventBasis (ArcFamily.geometry p) (k+1) (j,a) n η := by
  constructor
  · let T : (k : ℕ) → Word k → Fin 4 → EventMatrix := fun _ _ => ArcFamily.transport p
    change rootedEventPosition T (n+1) k j (firstWord n a η) =
      Pi.single a 1 + rootedEventPosition T n (k+1) (j,a) η
    have e : T k j a = 1 := ha
    simp only [rootedEventPosition, splitFirst_firstWord, e, inv_one, Matrix.one_mulVec]
  · unfold ArcFamily.geometry
    rw [rooted_basis_first, ha, inv_one, one_mul]

theorem coordinates (k : ℕ) (j : Word k) {n m : ℕ} {η : Word n} (h : TZ n η m) :
    (ArcFamily.geometry p).events k j n η = ![(n:ℝ)-m,0,0,(m:ℝ)] ∧
    eventBasis (ArcFamily.geometry p) k j n η = 1 := by
  induction h generalizing k with
  | empty =>
    refine ⟨?_, rooted_basis_origin _ _ k j⟩
    change (0 : EventPoint) = ![((0:ℕ):ℝ)-(0:ℕ),0,0,((0:ℕ):ℝ)]
    funext i
    fin_cases i <;> norm_num
  | @t n m η _ ih =>
    obtain ⟨hx,he⟩ := prepend p k j n η 0 rfl
    obtain ⟨x,e⟩ := ih (k+1) (j,0)
    refine ⟨?_, he.trans e⟩
    rw [hx,x]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply]
    ring
  | @z n m η _ ih =>
    obtain ⟨hx,he⟩ := prepend p k j n η 3 rfl
    obtain ⟨x,e⟩ := ih (k+1) (j,3)
    refine ⟨?_, he.trans e⟩
    rw [hx,x]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply]
    ring

theorem same_length_null (k : ℕ) (j : Word k) {n m l : ℕ} {η ξ : Word n}
    (h : TZ n η m) (h' : TZ n ξ l) :
    geometricIntervalComponents (ArcFamily.geometry p) k j n
      ((ArcFamily.geometry p).events k j n ξ) η = 0 := by
  obtain ⟨x,e⟩ := coordinates p k j h
  obtain ⟨y,_⟩ := coordinates p k j h'
  unfold geometricIntervalComponents
  rw [e, inv_one, Matrix.one_mulVec, x, y]
  norm_num [minkowskiInterval]
  ring

theorem two_steps (k : ℕ) (j : Word k) :
    let X := (ArcFamily.geometry p).events k j 2
    X (((),0),0) = ![2,0,0,0] ∧
    X (((),0),3) = ![1,0,0,1] ∧
    X (((),3),0) = ![1,0,0,1] ∧
    X (((),3),3) = ![0,0,0,2] ∧
    geometricIntervalComponents (ArcFamily.geometry p) k j 2 (X (((),3),3)) (((),0),0) = 0 := by
  have htt : TZ 2 (((),0),0) 0 := .t (.t .empty)
  have htz : TZ 2 (((),0),3) 1 := .t (.z .empty)
  have hzt : TZ 2 (((),3),0) 1 := .z (.t .empty)
  have hzz : TZ 2 (((),3),3) 2 := .z (.z .empty)
  refine ⟨?_,?_,?_,?_,same_length_null p k j htt hzz⟩
  · simpa using (coordinates p k j htt).1
  · convert (coordinates p k j htz).1 using 1
    norm_num
  · convert (coordinates p k j hzt).1 using 1
    norm_num
  · simpa using (coordinates p k j hzz).1

#print axioms prepend
#print axioms coordinates
#print axioms same_length_null
#print axioms two_steps
end
end OAQF.TemporalSection
