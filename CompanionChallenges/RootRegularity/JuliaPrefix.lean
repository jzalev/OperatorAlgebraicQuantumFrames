module
public import JuliaShell
public import PrefixView
@[expose] public section

/-!
The shared prefix as a dynamical comparison on a chosen Julia boundary.

For the coding in JuliaShell, F(z) = z² − 1. Two words of length K first
agree after K minus the length of their common prefix in whole clock steps.
This identity concerns labelled histories. Event coordinates can coincide
before two labels agree. A clock step
here means exactly two forward evaluations of F, in the reverse direction
to refinement. Odd numbers of evaluations may resolve half-symbols.
-/

namespace OAQF.JuliaPrefix
open PalomarChallenge OAQF.Julia OAQF.PrefixView
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K n m : ℕ}

/-- Erasing m terminal symbols yields precisely the original prefix point. -/
theorem erase_suffix (j : Word n) (η : Word m) :
    F^[2*m] (leaf (n+m) (appendWord j m η)) = leaf n j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases η with ⟨η,μ⟩
    rw [Nat.mul_succ, Function.iterate_add_apply, appendWord]
    change F^[2*m] (F (F (child (leaf (n+m) (appendWord j m η)) μ))) = leaf n j
    rw [two_steps,ih]

/-- Comparing two iterated points tests exactly the resolved prefix. -/
theorem prefix_iff (hn : n ≤ K) (i j : Word K) :
    F^[2*(K-n)] (leaf K i) = F^[2*(K-n)] (leaf K j) ↔ Same n i j := by
  induction K with
  | zero =>
    have he : n = 0 := by omega
    subst n
    cases i
    cases j
    exact iff_of_true rfl (outer _ _)
  | succ K ih =>
    by_cases he : n = K+1
    · subst n
      rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply,
          Function.iterate_zero_apply, at_present]
      exact (leaf_injective _).eq_iff
    have le : n ≤ K := by omega
    rcases i with ⟨i,μ⟩
    rcases j with ⟨j,ν⟩
    have drop (w : Word K) (a : Fin 4) :
        F^[2*(K+1-n)] (leaf (K+1) (w,a)) = F^[2*(K-n)] (leaf K w) := by
      rw [show K+1-n=K-n+1 by omega, Nat.mul_succ, Function.iterate_add_apply, leaf]
      change F^[2*(K-n)] (F (F (child (leaf K w) a))) = _
      rw [two_steps]
    rw [drop i μ,drop j ν,ih le]
    constructor
    · intro h t ht
      let u : Fin K := ⟨t.val, by omega⟩
      exact ((digit_append i μ).1 u).trans ((h u ht).trans ((digit_append j ν).1 u).symm)
    · intro h u hu
      exact ((digit_append i μ).1 u).symm.trans
        ((h u.castSucc hu).trans ((digit_append j ν).1 u))

/-- D037 and paired iterates have exactly the same equality classes. -/
theorem generator_bridge (i j : Word K) (r : Fin (K+1)) :
    F^[2*(K-r.val)] (leaf K i) = F^[2*(K-r.val)] (leaf K j) ↔
      historyGenerator K i r = historyGenerator K j r :=
  (prefix_iff (Nat.le_of_lt_succ r.isLt) i j).trans (generator_iff i j r).symm

/-- Equal points persist after coalescence, including beyond K pairs. -/
theorem coalescence_iff (i j : Word K) (m : ℕ) :
    F^[2*m] (leaf K i) = F^[2*m] (leaf K j) ↔ K - shared i j ≤ m := by
  by_cases hm : m ≤ K
  · have e := prefix_iff (Nat.sub_le K m) i j
    rw [show K-(K-m)=m by omega, unresolved (Nat.sub_le K m)] at e
    rw [e]
    omega
  · have he : 2*m = 2*(m-K)+2*K := by omega
    rw [he,Function.iterate_add_apply, Function.iterate_add_apply,leaf_iterate,leaf_iterate]
    exact iff_of_true rfl (by omega)

/-- The earliest agreement measured in whole symbol steps is the radius
of the last shared root, hence half the equal-grade tree distance. -/
theorem first_coalescence (i j : Word K) :
    IsLeast {m : ℕ | F^[2*m] (leaf K i) = F^[2*m] (leaf K j)} (K - shared i j) ∧
    K + K - 2 * shared i j = 2 * (K - shared i j) := by
  exact ⟨⟨(coalescence_iff i j _).mpr le_rfl, fun m e =>
    (coalescence_iff i j m).mp e⟩,two_legs i j⟩

#print axioms erase_suffix
#print axioms prefix_iff
#print axioms generator_bridge
#print axioms coalescence_iff
#print axioms first_coalescence
end
end OAQF.JuliaPrefix

namespace OAQF
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 3000000
/-- Membership in the Mandelbrot set means boundedness of the critical orbit. -/
def mandelbrot : Set ℂ := {c | ∃ B : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z^2+c)^[n] 0‖ ≤ B}
/-- The critical orbit alternates between 0 and -1. The word labels lie on the Julia boundary. -/
theorem mandelbrot_example :
    (-1:ℂ) ∈ mandelbrot ∧
    (∀ K, Set.range (Julia.leaf K) = {z : ℂ | Julia.F^[2*K] z = Julia.φ}) ∧
    (∀ K (j : Word K), Julia.leaf K j ∈ frontier JuliaBoundary.filled) ∧
    (∀ K (i j : Word K) (r : Fin (K+1)), Julia.F^[2*(K-r.val)] (Julia.leaf K i) =
      Julia.F^[2*(K-r.val)] (Julia.leaf K j) ↔ historyGenerator K i r = historyGenerator K j r) ∧
    (∀ K (i j : Word K), IsLeast {m : ℕ | Julia.F^[2*m] (Julia.leaf K i) = Julia.F^[2*m] (Julia.leaf K j)}
      (K - PrefixView.shared i j)) := by
  refine ⟨?_,Julia.preimages,JuliaShell.on_boundary,fun _ i j r => JuliaPrefix.generator_bridge i j r,
    fun _ i j => (JuliaPrefix.first_coalescence i j).1⟩
  refine ⟨1, fun n => ?_⟩
  let F := fun z : ℂ => z^2+(-1)
  have h : F^[n] 0 = 0 ∨ F^[n] 0 = -1 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h <;> rw [h] <;> norm_num [F]
  change ‖F^[n] 0‖ ≤ 1
  rcases h with h|h <;> rw [h] <;> norm_num
end
end OAQF
