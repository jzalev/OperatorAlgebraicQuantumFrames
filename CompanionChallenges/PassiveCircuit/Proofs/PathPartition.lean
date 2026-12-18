module
public import BranchPath
@[expose] public section
/-!
# Finite path probabilities on the retained joint state

The entire n-letter selection and its L-letter suffix partition the original
record. Carrier multiplicity, source history and total horizon stay fixed.
Trace conservation also holds at zero mass. Normalization is used only for a
positive parent.
-/
namespace PalomarChallenge.PathPartition
open Part8Draft Part9Draft BranchPath
open StateMass (mass mass_nonneg mass_zero_iff)
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def words (n : ℕ) : (L : ℕ) → Word n × Word L ≃ Word (n+L)
  | 0 =>
    { toFun := Prod.fst
      invFun := fun ζ => (ζ,())
      left_inv := by rintro ⟨ζ,⟨⟩⟩; rfl
      right_inv := fun _ => rfl }
  | L+1 =>
    (Equiv.prodAssoc (Word n) (Word L) (Fin 4)).symm.trans
      (Equiv.prodCongr (words n L) (Equiv.refl (Fin 4)))

theorem words_apply (n L : ℕ) (ζ : Word n) (η : Word L) :
    words n L (ζ,η) = appendWord ζ L η := by
  induction L with
  | zero => cases η; rfl
  | succ L ih =>
    obtain ⟨η,μ⟩ := η
    change (words n L (ζ,η),μ) = (appendWord ζ L η,μ)
    exact congrArg (fun w => (w,μ)) (ih η)

/-- This partition is a reindexing of the trace, with no diagonality
assumption on the full matrix. -/
theorem cut_sum (n L m : ℕ) (R : Operator (Space (n+L) m)) :
    (∑ ζ : Word n, Matrix.trace (cut n ζ L m R)) = Matrix.trace R := by
  let f := fun ξ : Word (n+L) => ∑ a : Copies SourceIndex m, R (ξ,a) (ξ,a)
  have he := Equiv.sum_comp (words n L) f
  rw [Fintype.sum_prod_type] at he
  simp only [words_apply] at he
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact he

variable (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (n L m : ℕ)
include hV

theorem trace_sum :
    (∑ ζ : Word n, Matrix.trace (jointState V h ell (k+n) (appendWord j n ζ) L m)) =
      Matrix.trace (jointState V h ell k j (n+L) m) := by
  simp only [← selected_path V h ell k j n _ L m, path_trace V hV, cut_sum]

theorem mass_sum :
    (∑ ζ : Word n, mass V h ell (k+n) (appendWord j n ζ) L m) =
      mass V h ell k j (n+L) m := by
  simpa only [mass, Complex.re_sum] using
    congrArg Complex.re (trace_sum V hV h ell k j n L m)

theorem mass_le (ζ : Word n) :
    mass V h ell (k+n) (appendWord j n ζ) L m ≤ mass V h ell k j (n+L) m := by
  rw [← mass_sum V hV h ell k j n L m]
  exact Finset.single_le_sum (f := fun ξ : Word n =>
    mass V h ell (k+n) (appendWord j n ξ) L m)
    (fun ξ _ => mass_nonneg V hV h ell _ _ _ _) (Finset.mem_univ ζ)

/-- At a null parent there is no positive path and no child state to normalize. -/
theorem null_parent (hp : mass V h ell k j (n+L) m = 0) (ζ : Word n) :
    jointState V h ell (k+n) (appendWord j n ζ) L m = 0 := by
  apply (mass_zero_iff V hV h ell _ _ _ _).mp
  exact le_antisymm ((mass_le V hV h ell k j n L m ζ).trans hp.le)
    (mass_nonneg V hV h ell _ _ _ _)

theorem conditional_law (hp : 0 < mass V h ell k j (n+L) m) :
    (∀ ζ : Word n, 0 ≤ mass V h ell (k+n) (appendWord j n ζ) L m /
      mass V h ell k j (n+L) m) ∧
    (∑ ζ : Word n, mass V h ell (k+n) (appendWord j n ζ) L m /
      mass V h ell k j (n+L) m) = 1 := by
  refine ⟨fun ζ => div_nonneg (mass_nonneg V hV h ell _ _ _ _) hp.le, ?_⟩
  rw [← Finset.sum_div, mass_sum V hV h ell k j n L m, div_self hp.ne']

theorem ratio_le_one (hp : 0 < mass V h ell k j (n+L) m) (ζ : Word n) :
    mass V h ell (k+n) (appendWord j n ζ) L m / mass V h ell k j (n+L) m ≤ 1 :=
  (div_le_one hp).mpr (mass_le V hV h ell k j n L m ζ)

#print axioms cut_sum
#print axioms trace_sum
#print axioms mass_sum
#print axioms null_parent
#print axioms conditional_law
#print axioms ratio_le_one
end
end PalomarChallenge.PathPartition
