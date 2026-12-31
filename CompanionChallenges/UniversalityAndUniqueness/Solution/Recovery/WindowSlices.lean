module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.StateInput
@[expose] public section

/-!
# Spanning for lifted comparisons

Split each recorded column at every inherited address. All resulting vectors
are tested against the same window. This permits recovery of a window even
when the full comparison cannot be recovered among arbitrary matrices.
-/

namespace PalomarChallenge.Uniqueness
open WindowExhaustion
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- C1. Reindex the original array. Each pair of an inherited address and a
recorded column supplies one four-component vector. -/
def windowTable {J : Type} (k : ℕ) (X : Records k J) :
    Matrix WindowIndex (Address k × J) ℂ :=
  Matrix.of fun i q => X ((operatorStepIndex k).symm (q.1, i)) q.2

/-- For every recorded column and every inherited address, retain its four
new coordinates. The resulting vectors span the common window space. -/
def WindowSpan {J : Type} (k : ℕ) (X : Records k J) : Prop :=
  CompleteData (windowTable k X)

private theorem slice_mul {J : Type} (k : ℕ) (X : Records k J) (U : WindowOperator) :
    (U * Matrix.of (fun i (q : Address k × J) => X ((operatorStepIndex k).symm (q.1, i)) q.2)) =
    (Matrix.of fun i (q : Address k × J) => (PalomarChallenge.liftWindow k U * X)
      ((operatorStepIndex k).symm (q.1,i)) q.2) := by
  ext i ⟨z,r⟩
  let e := operatorStepIndex k
  have entry (q : Address k × WindowIndex) :
      PalomarChallenge.liftWindow k U (e.symm (z,i)) (e.symm q) =
        (if z = q.1 then (1 : ℂ) else 0) * U i q.2 := by
    change ((1 : Operator (Address k)) ⊗ₖ U) (e (e.symm (z,i))) (e (e.symm q)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  change (∑ j : WindowIndex, U i j * X (e.symm (z,j)) r) =
    ∑ x : Address (k+1), PalomarChallenge.liftWindow k U (e.symm (z,i)) x * X x r
  refine Eq.trans ?_ (e.symm.sum_comp (fun x => PalomarChallenge.liftWindow k U (e.symm (z,i)) x * X x r))
  conv_rhs => rw [Fintype.sum_prod_type]
  simp [entry, ite_mul, Finset.sum_ite_irrel]

/-- Two windows agreeing through their lifts on the recorded data coincide
as soon as all inherited slices jointly span the four new coordinates.
Neither unitarity nor spanning of the whole record space is required. -/
theorem window_eq_of_span {J : Type} [Fintype J] (k : ℕ) (X : Records k J)
    (hx : WindowSpan k X) (U V : WindowOperator)
    (he : PalomarChallenge.liftWindow k U * X = PalomarChallenge.liftWindow k V * X) :
    U = V := by
  unfold WindowSpan windowTable at hx
  apply response_unique hx
  rw [slice_mul k X U, slice_mul k X V, he]

/-- Full column span gives window span. One fixed inherited address already
suffices in this case. -/
theorem window_span_of_complete {J : Type} [Fintype J] (k : ℕ) (X : Records k J)
    (hx : CompleteData X) : WindowSpan k X := by
  obtain ⟨Z,hZ⟩ := right_inverse hx
  let z : Address k := (origin k,origin k)
  let e := (operatorStepIndex k).symm
  unfold WindowSpan windowTable CompleteData
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨fun (q : Address k × J) a => if q.1 = z then Z q.2 (e (z,a)) else 0, ?_⟩
  ext i a
  have hz := congrArg (fun M : Operator (Address (k+1)) => M (e (z,i)) (e (z,a))) hZ
  change (∑ q : Address k × J, X (e (q.1,i)) q.2 *
    (if q.1 = z then Z q.2 (e (z,a)) else 0)) = if i = a then 1 else 0
  change (∑ j : J, X (e (z,i)) j * Z j (e (z,a))) =
    (if e (z,i) = e (z,a) then 1 else 0) at hz
  simpa [Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel] using hz

/-- At each positive grade one column suffices for window recovery. Its four
slices at selected inherited addresses are the four basis vectors. A single
column cannot span the enlarged operator space. -/
theorem window_span_single_column (n : ℕ) :
    ∃ X : Records (n+1) Unit, WindowSpan (n+1) X ∧ ¬ CompleteData X := by
  let e := operatorStepIndex (n+1)
  let a (i : WindowIndex) : Address (n+1) :=
    (operatorStepIndex n).symm ((origin n, origin n), i)
  let b (z : Address (n+1)) := (operatorStepIndex n z).2
  let X : Records (n+1) Unit :=
    fun r _ => (1 : WindowOperator) (e r).2 (b (e r).1)
  refine ⟨X,?_,?_⟩
  · have h1 : CompleteData (1 : WindowOperator) := by
      rw [CompleteData, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
      exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨1, Matrix.one_mul _⟩
    unfold WindowSpan windowTable CompleteData
    refine top_unique (le_trans (le_of_eq h1.symm) (Submodule.span_mono ?_))
    rintro _ ⟨i,rfl⟩
    refine ⟨(a i, ()), ?_⟩
    funext j
    change (1 : WindowOperator) (e (e.symm (a i,j))).2 (b (e (e.symm (a i,j))).1) =
      (1 : WindowOperator) j i
    rw [e.apply_symm_apply]
    rfl
  · intro hx
    obtain ⟨Z,hZ⟩ := right_inverse hx
    have hc := (Matrix.rank_mul_le_left X Z).trans (Matrix.rank_le_card_width X)
    rw [hZ, Matrix.rank_one, address_count, Fintype.card_unit] at hc
    have : 1 < 4^(n+1+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact (not_lt_of_ge hc) this

private theorem flat_equation {J : Type} (k : ℕ) (X Y : Records k J) (U : WindowOperator) :
    U * windowTable k X = windowTable k Y ↔ PalomarChallenge.liftWindow k U * X = Y := by
  have e : U * windowTable k X = windowTable k (PalomarChallenge.liftWindow k U * X) :=
    slice_mul k X U
  rw [e]
  constructor
  · intro h
    ext r j
    obtain ⟨⟨z,i⟩,rfl⟩ := (operatorStepIndex k).symm.surjective r
    exact congrArg (fun T : Matrix WindowIndex (Address k × J) ℂ => T i (z,j)) h
  · exact congrArg (windowTable k)

/-- C2. With four-dimensional span, one Gram comparison of the reindexed
tables characterizes existence of a unique unitary window. It includes all
cross-address inner products. It does not posit a global linear update. -/
theorem window_gram_iff {J : Type} [Fintype J] (k : ℕ) (X Y : Records k J)
    (hx : WindowSpan k X) :
    (windowTable k X)ᴴ * windowTable k X = (windowTable k Y)ᴴ * windowTable k Y ↔
    ∃! U : WindowOperator, IsMatrixUnitary U ∧ PalomarChallenge.liftWindow k U * X = Y := by
  rw [unitary_response (windowTable k X) (windowTable k Y) hx]
  exact existsUnique_congr fun U => and_congr_right fun _ => flat_equation k X Y U

/-- C2. Every right inverse of the smaller table recovers the same window.
The identity is on the four-dimensional window space. -/
theorem window_recovered {J : Type} [Fintype J] (k : ℕ) (X Y : Records k J)
    (hx : WindowSpan k X)
    (hg : (windowTable k X)ᴴ * windowTable k X = (windowTable k Y)ᴴ * windowTable k Y) :
    (∃ Z : Matrix (Address k × J) WindowIndex ℂ, windowTable k X * Z = 1) ∧
    ∀ Z : Matrix (Address k × J) WindowIndex ℂ, windowTable k X * Z = 1 →
      IsMatrixUnitary (windowTable k Y * Z) ∧
      PalomarChallenge.liftWindow k (windowTable k Y * Z) * X = Y := by
  refine ⟨right_inverse (X := windowTable k X) hx, ?_⟩
  intro Z hz
  obtain ⟨U,⟨hu,he⟩,_⟩ := (window_gram_iff k X Y hx).mp hg
  have eq : windowTable k Y * Z = U := by
    rw [← (flat_equation k X Y U).mpr he, Matrix.mul_assoc,hz,Matrix.mul_one]
  rw [eq]
  exact ⟨hu,he⟩

end
end PalomarChallenge.Uniqueness
