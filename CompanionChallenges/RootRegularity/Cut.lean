module
public import Solution.JointBase
@[expose] public section

/-!
A finite cut in the record basis and the exact criterion
for its classes to be recoverable by D057 event projectors. All record
operators use the types of the submitted Challenge.
-/
namespace OAQF.Cut
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix BigOperators
noncomputable section

variable {K : ℕ} {A : Type}

/-- Row membership can describe any set of terminal words, including the
extensions of a shorter prefix. -/
def selector (P : Word K → Prop) : Operator (Word K) := by
  classical
  exact Matrix.diagonal fun w => if P w then 1 else 0

def extendsPrefix {k : ℕ} (j : Word k) (L : ℕ) (w : Word (k+L)) : Prop :=
  ∃ η : Word L, w = appendWord j L η

theorem cut_iff [Fintype A] (P : A → Word K → Prop) :
    (∑ i, selector (P i)) = 1 ↔ ∀ w, ∃! i, P i w := by
  classical
  have coeff (w : Word K) :
      (∑ i, selector (P i)) w w =
        (((Finset.univ.filter (fun i => P i w)).card : ℕ) : ℂ) := by
    simp [Matrix.sum_apply, selector]
  have hits (w : Word K) :
      (Finset.univ.filter (fun i => P i w)).card = 1 ↔ ∃! i, P i w := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨i,hi⟩
      have rule (a : A) : P a w ↔ a = i := by
        simpa using (Finset.ext_iff.mp hi a)
      exact ⟨i, (rule i).mpr rfl, fun a => (rule a).mp⟩
    · rintro ⟨i,hi,huniq⟩
      use i
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq a, fun h => h.symm ▸ hi⟩
  constructor
  · intro h w
    apply (hits w).mp
    have e := (coeff w).symm
    rw [h, Matrix.one_apply_eq] at e
    exact_mod_cast e
  · intro h
    ext u v
    by_cases he : u = v
    · subst v
      rw [coeff, (hits u).mpr (h u)]
      simp
    · simp [Matrix.sum_apply, selector, he]

/-- A complete uniform cut is the family of all grade-K records. -/
theorem whole_grade (K : ℕ) :
    (∑ j : Word K, selector (K:=K) (fun w => w = j)) = 1 := by
  rw [cut_iff]
  exact fun w => ⟨w,rfl,fun _ h => h.symm⟩

/-- A prefix determines the same carried label as every compatible completion. -/
theorem prefix_unique (k L : ℕ) (w : Word (k+L)) :
    ∃! j : Word k, extendsPrefix j L w := by
  induction L with
  | zero =>
    refine ⟨w, ⟨(), rfl⟩, ?_⟩
    rintro j ⟨η, h⟩
    exact h.symm
  | succ L ih =>
    rcases w with ⟨w,μ⟩
    obtain ⟨j, ⟨η, hη⟩, huniq⟩ := ih w
    refine ⟨j, ⟨(η, μ), ?_⟩, ?_⟩
    · rw [appendWord, hη]
    · rintro i ⟨⟨ξ,ν⟩,h⟩
      apply huniq i
      exact ⟨ξ, congrArg (fun x : Word (k+L) × Fin 4 => x.1) h⟩

theorem whole_prefix (k L : ℕ) :
    (∑ j : Word k, selector (extendsPrefix j L)) = 1 :=
  (cut_iff _).mpr (prefix_unique k L)

/-- Can the class assigned to each address be read from its event alone? -/
theorem event_classes_iff (x : EventQuery K) (b : Word K → A) :
    (∀ a, ∃ M : Set EventPoint,
      eventProjection K x M = selector (fun w => b w = a)) ↔
    (∀ u v, x u = x v → b u = b v) := by
  classical
  constructor
  · intro h u v huv
    obtain ⟨M,hM⟩ := h (b v)
    have s : (selector (K:=K) (fun w => b w = b v)) u u =
               (selector (K:=K) (fun w => b w = b v)) v v := by
      rw [← hM]
      simp [eventProjection,huv]
    by_contra hn
    simp [selector,hn] at s
  · intro h a
    refine ⟨{p | ∃ w, x w = p ∧ b w = a}, ?_⟩
    have ha (u : Word K) : (∃ w, x w = x u ∧ b w = a) ↔ b u = a := by
      constructor
      · rintro ⟨w,hw,e⟩; exact (h w u hw).symm.trans e
      · exact fun e => ⟨u,rfl,e⟩
    ext u v
    simp [eventProjection, selector, Matrix.diagonal_apply, ha]

end
end OAQF.Cut
