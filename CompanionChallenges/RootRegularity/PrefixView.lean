module
public import Solution.JointBase
@[expose] public section

/-!
A direction can carry a full comparison label even when no symbol of that
label has been read. Here "same at n" refers only to the recorded prefix.
It is independent of angular coordinates, event positions and weights.
The four-way partition concerns all labels, including zero-weight labels.
-/
namespace OAQF.PrefixView
open PalomarChallenge
noncomputable section
set_option autoImplicit false

/-- The submitted words, read in order from the initial symbol to the last. -/
def digits : (K : ℕ) → Word K ≃ (Fin K → Fin 4)
  | 0 => { toFun := fun _ => Fin.elim0
           invFun := fun _ => ()
           left_inv := by intro x; cases x; rfl
           right_inv := by intro f; funext i; exact Fin.elim0 i }
  | k+1 => ((Equiv.prodComm (Word k) (Fin 4)).trans
           (Equiv.prodCongr (Equiv.refl (Fin 4)) (digits k))).trans
           (Fin.snocEquiv (fun _ : Fin (k+1) => Fin 4))

variable {K n : ℕ}

theorem digit_append (j : Word K) (μ : Fin 4) :
    (∀ i : Fin K, digits (K+1) (j,μ) i.castSucc = digits K j i) ∧
    digits (K+1) (j,μ) (Fin.last K) = μ := by
  constructor
  · exact Fin.snoc_castSucc (α := fun _ : Fin (K+1) => Fin 4) μ (digits K j)
  · exact Fin.snoc_last (α := fun _ : Fin (K+1) => Fin 4) μ (digits K j)

def Same (n : ℕ) (i j : Word K) : Prop :=
  ∀ r : Fin K, r.val < n → digits K i r = digits K j r

theorem outer (i j : Word K) : Same 0 i j := by
  intro r hr
  omega

theorem at_present (i j : Word K) : Same K i j ↔ i = j := by
  constructor
  · intro h
    exact (digits K).injective (funext fun r => h r r.isLt)
  · rintro rfl r _
    rfl

theorem step (hn : n < K) (i j : Word K) :
    Same (n+1) i j ↔ Same n i j ∧ digits K i ⟨n,hn⟩ = digits K j ⟨n,hn⟩ := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (by omega), h ⟨n,hn⟩ (by simp)⟩
  · rintro ⟨h,e⟩ r hr
    by_cases hs : r.val < n
    · exact h r hs
    · have er : r = ⟨n,hn⟩ := Fin.ext (by simp; omega)
      rw [er]
      exact e

/-- The child with next symbol μ of the observed class of j. -/
def child (hn : n < K) (j : Word K) (μ : Fin 4) : Set (Word K) :=
  {i | Same n i j ∧ digits K i ⟨n,hn⟩ = μ}

theorem four_children (hn : n < K) (j : Word K) :
    (∀ μ, (child hn j μ).Nonempty) ∧
    (∀ i, Same n i j ↔ ∃! μ, i ∈ child hn j μ) ∧
    (∀ μ, ∀ i ∈ child hn j μ, ∀ a, a ∈ child hn j μ ↔ Same (n+1) a i) := by
  refine ⟨?_,?_,?_⟩
  · intro μ
    let f := fun r : Fin K => if r.val = n then μ else digits K j r
    refine ⟨(digits K).symm f, ?_, ?_⟩
    · intro r hr
      rw [Equiv.apply_symm_apply]
      exact ite_eq_right (Nat.ne_of_lt hr)
    · rw [Equiv.apply_symm_apply]
      exact ite_eq_left rfl
  · intro i
    constructor
    · intro h
      exact ⟨digits K i ⟨n,hn⟩, ⟨h,rfl⟩, fun _ hμ => hμ.2.symm⟩
    · rintro ⟨μ,h,_⟩
      exact h.1
  · intro μ i hi a
    rw [step hn]
    constructor
    · intro ha
      exact ⟨fun r hr => (ha.1 r hr).trans (hi.1 r hr).symm, ha.2.trans hi.2.symm⟩
    · rintro ⟨h,e⟩
      exact ⟨fun r hr => (h r hr).trans (hi.1 r hr), e.trans hi.2⟩

/-- Longest prefix on which the two terminal records agree. -/
def shared (i j : Word K) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => Same m i j) K

theorem shared_bound (i j : Word K) : shared i j ≤ K := by
  classical
  exact Nat.findGreatest_le (P := fun m => Same m i j) K

theorem unresolved (hn : n ≤ K) (i j : Word K) :
    Same n i j ↔ n ≤ shared i j := by
  classical
  unfold shared
  constructor
  · exact Nat.le_findGreatest (P := fun m => Same m i j) hn
  · intro h
    have ha := Nat.findGreatest_spec (P := fun m => Same m i j) (Nat.zero_le K) (outer i j)
    exact fun r hr => ha r (hr.trans_le h)

theorem split_here (hn : n < K) (i j : Word K) :
    shared i j = n ↔ Same n i j ∧ digits K i ⟨n,hn⟩ ≠ digits K j ⟨n,hn⟩ := by
  have hs := unresolved hn.le i j
  have ht := unresolved (Nat.succ_le_of_lt hn) i j
  rw [step hn] at ht
  constructor
  · intro h
    have hp := hs.mpr h.ge
    exact ⟨hp, fun e => (Nat.not_succ_le_self n) ((ht.mp ⟨hp,e⟩).trans h.le)⟩
  · rintro ⟨hp,hd⟩
    exact le_antisymm (Nat.le_of_not_gt fun hh => hd (ht.mpr hh).2) (hs.mp hp)

/-- Radial distance of the last common prefix to the chosen terminal frame.
It is one leg of the path between these two records of equal length. -/
def radius (i j : Word K) := K - shared i j

theorem unresolved_by_radius (hn : n ≤ K) (i j : Word K) :
    Same n i j ↔ radius i j ≤ K - n := by
  rw [unresolved hn]
  unfold radius
  omega

theorem own_center (i j : Word K) : radius i j = 0 ↔ i = j := by
  rw [← at_present, unresolved_by_radius le_rfl]
  omega

theorem two_legs (i j : Word K) :
    K + K - 2 * shared i j = 2 * radius i j := by
  unfold radius
  omega

theorem same_reverse (i j : Word K) : Same n i j ↔ Same n j i :=
  ⟨fun h r hr => (h r hr).symm, fun h r hr => (h r hr).symm⟩

theorem radius_symm (i j : Word K) : radius i j = radius j i := by
  have h (a b : Word K) : shared a b ≤ shared b a :=
    (unresolved (shared_bound a b) b a).mp ((same_reverse a b).mp
      ((unresolved (shared_bound a b) a b).mpr le_rfl))
  unfold radius
  rw [le_antisymm (h i j) (h j i)]

/-- The nested record classes are metric balls in the prefix ultrametric.
No relation to angular or spacetime distance is postulated. -/
theorem ultrametric (i j l : Word K) :
    radius i l ≤ max (radius i j) (radius j l) := by
  let m := min (shared i j) (shared j l)
  have hm : m ≤ K := (min_le_left _ _).trans (shared_bound i j)
  have hij : Same m i j := (unresolved hm i j).mpr (min_le_left _ _)
  have hjl : Same m j l := (unresolved hm j l).mpr (min_le_right _ _)
  have hil : Same m i l := fun r hr => (hij r hr).trans (hjl r hr)
  have h := (unresolved hm i l).mp hil
  unfold radius
  dsimp [m] at h
  omega

/-- D037 supplies an intrinsic test. The history generator at stage n
coincides for two terminal records exactly when their n-prefixes agree. -/
theorem generator_iff (i j : Word K) (r : Fin (K+1)) :
    historyGenerator K i r = historyGenerator K j r ↔ Same r.val i j := by
  induction K with
  | zero =>
    cases i
    cases j
    exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    cases i with | mk i μ =>
    cases j with | mk j ν =>
    induction r using Fin.lastCases with
    | last =>
      have last (a : Word k) (b : Fin 4) :
          historyGenerator (k+1) (a,b) (Fin.last (k+1)) = Q (k+1) (a,b) := by
        rw [historyGenerator]
        exact Fin.lastCases_last
          (motive := fun _ : Fin (k+1+1) => Operator (FrameIndex (k+1)))
          (last := Q (k+1) (a,b))
          (cast := fun r => zeroExtend (FrameIndex k) (historyGenerator k a r))
      have inj : Function.Injective (Q (k+1)) := by
        intro x y e
        by_contra h
        have eq := Part9Draft.Q_pairing (k+1) x y
        rw [e, Part9Draft.Q_pairing, ite_eq_left rfl, ite_eq_right h] at eq
        exact (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))) eq
      exact (show historyGenerator (k+1) (i,μ) (Fin.last (k+1)) =
          historyGenerator (k+1) (j,ν) (Fin.last (k+1)) ↔
          (show Word (k+1) from (i,μ)) = (j,ν) by
            rw [last i μ,last j ν]
            exact inj.eq_iff).trans (at_present (K := k+1) (i,μ) (j,ν)).symm
    | cast r =>
      have prev (a : Word k) (b : Fin 4) :
          historyGenerator (k+1) (a,b) r.castSucc =
            zeroExtend (FrameIndex k) (historyGenerator k a r) := by
        rw [historyGenerator]
        exact Fin.lastCases_castSucc
          (motive := fun _ : Fin (k+1+1) => Operator (FrameIndex (k+1)))
          (last := Q (k+1) (a,b))
          (cast := fun s => zeroExtend (FrameIndex k) (historyGenerator k a s)) r
      rw [prev i μ, prev j ν]
      refine ((zeroExtend_injective (FrameIndex k)).eq_iff.trans (ih i j r)).trans ?_
      constructor
      · intro h t ht
        have ht' : t.val < r.val := ht
        let u : Fin k := ⟨t.val, by omega⟩
        exact ((digit_append i μ).1 u).trans ((h u ht').trans ((digit_append j ν).1 u).symm)
      · intro h u hu
        exact ((digit_append i μ).1 u).symm.trans
          ((h u.castSucc hu).trans ((digit_append j ν).1 u))

/-- This compares the actual operators of the submitted construction at a
fixed grade. No access to them from outcome weights alone is inferred. -/
theorem generator_ball (i j : Word K) (r : Fin (K+1)) :
    historyGenerator K i r = historyGenerator K j r ↔ radius i j ≤ K - r.val :=
  (generator_iff i j r).trans (unresolved_by_radius (Nat.le_of_lt_succ r.isLt) i j)

end
end OAQF.PrefixView
