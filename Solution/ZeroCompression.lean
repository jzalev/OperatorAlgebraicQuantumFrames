module
public import Solution.EmptyRecord
public import Solution.TwoStepRecovery
@[expose] public section

/-!
# Empty retained compression for the prescribed recording corner

D033 generates a record from the temporal corner. D055 groups its last
4m symbols into m matrix-unit records. For the arc family, the unique
possible four-symbol record is in the kernel of the adjoint retained
inclusion. One such factor suffices to annihilate every D055 compression.
No conditioning on a zero-weight state is used here.
-/

namespace PalomarChallenge.Part9Draft.EmptyCompression
open Part8Draft ArcFamily TwoStepRecovery
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable (p : ArcFamily.Arc)

private theorem temporal_append {k : ℕ} (j : Word k) (n : ℕ) (η : Word n) :
    appendWord j n η = temporalWord (k+n) → j = temporalWord k ∧ η = temporalWord n := by
  induction n with
  | zero =>
    cases η
    intro h
    exact ⟨h,rfl⟩
  | succ n ih =>
    rcases η with ⟨ξ,μ⟩
    intro he
    have h : appendWord j n ξ = temporalWord (k+n) ∧ μ = 0 :=
      (Prod.mk.inj he)
    obtain ⟨hj,hξ⟩ := ih ξ h.1
    exact ⟨hj,Prod.ext hξ h.2⟩

private theorem temporal_cast {n m : ℕ} (h : n = m) (η : Word n) :
    cast (congrArg Word h) η = temporalWord m → η = temporalWord n := by
  subst m
  exact id

private theorem temporal_first_record (m : ℕ) (r : RecordIndex) (rs : Copies RecordIndex m)
    (he : copyWord (m+1) (r,rs) = temporalWord (4*(m+1))) : r = ((0,0),(0,0)) := by
  rw [copyWord] at he
  have hr : recordWord r = temporalWord 4 :=
    (temporal_append (recordWord r) (4*m) (copyWord m rs) (temporal_cast (by omega) _ he)).1
  rcases r with ⟨⟨a,b⟩,c,d⟩
  simp only [recordWord,temporalWord] at hr
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := hr
  rfl

private theorem temporal_tensor_zero
    (A : Matrix RecordIndex SourceIndex ℂ) (hA : ∀ a, A ((0,0),(0,0)) a = 0)
    (m : ℕ) (u : Copies RecordIndex (m+1)) (v : Copies SourceIndex (m+1))
    (hu : copyWord (m+1) u = temporalWord (4*(m+1))) : copyMap A (m+1) u v = 0 := by
  rcases u with ⟨r,rs⟩
  rcases v with ⟨a,as'⟩
  rw [temporal_first_record m r rs hu, copyMap, Matrix.kroneckerMap_apply]
  change A ((0,0),(0,0)) a * copyMap A m rs as' = 0
  rw [hA, zero_mul]

theorem compression_zero (k : ℕ) (j : Word k) (L m : ℕ)
    (A : Matrix RecordIndex SourceIndex ℂ) (hA : ∀ a, A ((0,0),(0,0)) a = 0) :
    ((1 : Operator (Word L)) ⊗ₖ copyMap A (m+1))ᴴ *
      jointRecord (parent p) k j L (m+1) = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  rintro ⟨η,u⟩ -
  by_cases hu : copyWord (m+1) u = temporalWord (4*(m+1))
  · rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp [temporal_tensor_zero A hA m u x.2 hu]
  · have hn :
        appendWord j (L+4*(m+1)) (appendWord η (4*(m+1)) (copyWord (m+1) u)) ≠
          temporalWord (k+(L+4*(m+1))) := by
      intro he
      exact hu (temporal_append η _ _ (temporal_append j _ _ he).2).2
    rcases y with ⟨ξ,v⟩
    simp only [jointRecord, prefixMatrix, historyMatrix, omegaBlock, continuation_temporal, ite_eq_right hn,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero]

theorem raw_zero (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m) :
    rawCarrierState (parent p) h ell k j L m = 0 := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m => rw [rawCarrierState, compression_zero p k j L m _ (zero_retained_record p h ell), Matrix.zero_mul]

theorem joint_zero (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m) :
    jointState (parent p) h ell k j L m = 0 := by
  rw [jointState, raw_zero p h ell k j L m hm]
  simp [adjointAction]

theorem regional_zero (h : ℕ) (ell : Word h)
    (c : TypeAt (parent p) h ell) (k : ℕ) (j : Word k) (L m : ℕ) (hm : 0 < m)
    (x : EventQuery L) (M : Set EventPoint) :
    regionalValue (parent p) h ell c k j L m x M = 0 := by
  rw [regionalValue, joint_zero p h ell k j L m hm, Matrix.zero_mul, Matrix.trace_zero]
/-- Every region has zero carrier weight and zero numerator for every record on it. -/
theorem event_zero (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (L m : ℕ) (hm : 0 < m) (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    eventWeight L m (jointState (parent p) h ell k j L m) x M = 0 ∧
    eventNumerator L m (jointState (parent p) h ell k j L m) x o M = 0 := by
  rw [joint_zero p h ell k j L m hm]
  simp [eventWeight, eventNumerator]

/-- The conditioning equation admits every scalar in this case. It cannot
define a unique conditional expectation for an occupied sector. -/
theorem no_unique_conditioning (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (L m : ℕ) (hm : 0 < m) (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    ¬ ∃! z : ℂ, eventWeight L m (jointState (parent p) h ell k j L m) x M * z =
      eventNumerator L m (jointState (parent p) h ell k j L m) x o M := by
  obtain ⟨hw,hn⟩ := event_zero p h ell k j L m hm x o M
  rintro ⟨z,_,hu⟩
  exact zero_ne_one ((hu 0 (by simp [hw,hn])).trans (hu 1 (by simp [hw,hn])).symm)

/-- The very same arc has a nonzero intrinsic temporal source and vanishing
D055/D056 compression and D058 regional counts. This covers the complete
positive arc, every frame and every query, including non-temporal prefixes. -/
theorem source_without_occupation (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (L m : ℕ) (hm : 0 < m) :
    intrinsicSource (parent p) h ell 0 0 = -(r p) ∧
    intrinsicSource (parent p) h ell 0 0 ≠ 0 ∧
    jointState (parent p) h ell k j L m = 0 ∧
    ∀ (c : TypeAt (parent p) h ell) (x : EventQuery L) (M : Set EventPoint),
      regionalValue (parent p) h ell c k j L m x M = 0 := by
  have ht : intrinsicSource (parent p) h ell 0 0 = -(r p) := by
    unfold intrinsicSource sourceCoefficients
    rw [source_value]
    rfl
  refine ⟨ht, ?_, joint_zero p h ell k j L m hm,
    fun c => regional_zero p h ell c k j L m hm⟩
  exact ht.symm ▸ neg_ne_zero.mpr (rpos p).ne'

private theorem temporal_concat (k n : ℕ) :
    appendWord (temporalWord k) n (temporalWord n) = temporalWord (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [temporalWord, appendWord, ih]
    rfl

theorem empty_tensor_record (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L : ℕ) :
    jointState (parent p) h ell k j L 0 = jointRecord (parent p) k j L 0 := by
  simp only [jointState, adjointAction, carrierFrame, rawCarrierState, copyMap,
    Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- With no carrier compression, the temporal prefix and temporal continuation
have unit weight. Thus the preceding vanishing theorem genuinely uses m ≥ 1. -/
theorem empty_tensor_temporal (h : ℕ) (ell : Word h) (k L : ℕ) :
    (jointState (parent p) h ell k (temporalWord k) L 0
      (temporalWord L,()) (temporalWord L,())).re = 1 := by
  rw [empty_tensor_record]
  change historyWeight (parent p) 0 () (k+L)
    (appendWord (temporalWord k) L (temporalWord L)) = 1
  rw [weight_formula, temporal_concat, ite_eq_left rfl]

/-- Exact support criterion for the generated joint state, before any
conditional division. It holds for every represented and receiving frame. -/
theorem joint_ne_zero_iff (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    jointState (parent p) h ell k j L m ≠ 0 ↔ m = 0 ∧ j = temporalWord k := by
  constructor
  · intro hz
    have hm : m = 0 := by
      by_contra hn
      exact hz (joint_zero p h ell k j L m (Nat.pos_of_ne_zero hn))
    subst m
    refine ⟨rfl, ?_⟩
    by_contra hj
    apply hz
    rw [empty_tensor_record]
    ext ⟨η,⟨⟩⟩ ⟨ξ,⟨⟩⟩
    change Matrix.trace (omegaBlock (parent p) 0 () (k+L)
      (appendWord j L η) (appendWord j L ξ)) = 0
    have hn : appendWord j L η ≠ temporalWord (k+L) :=
      fun h => hj (temporal_append j L η h).1
    rw [omegaBlock, continuation_temporal, ite_eq_right hn, Matrix.zero_mul, Matrix.trace_zero]
  · rintro ⟨rfl,rfl⟩ hz
    have he := empty_tensor_temporal p h ell k L
    rw [hz, Matrix.zero_apply, Complex.zero_re] at he
    exact zero_ne_one he

/-- This includes m = 0, where the count operator itself is zero. -/
theorem regional_zero_all (h : ℕ) (ell : Word h) (c : TypeAt (parent p) h ell)
    (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) :
    regionalValue (parent p) h ell c k j L m x M = 0 := by
  cases m with
  | zero =>
    simp [regionalValue, regionalCount, countInFrame, Part8Draft.count, adjointAction]
  | succ m => exact regional_zero p h ell c k j L (m+1) (Nat.succ_pos m) x M

end
end PalomarChallenge.Part9Draft.EmptyCompression
