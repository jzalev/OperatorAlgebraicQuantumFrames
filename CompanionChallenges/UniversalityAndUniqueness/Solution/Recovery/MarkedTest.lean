module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.StateInput
@[expose] public section

/-!
# Recognizing the measured column from four marked entries

At one frame the inherited comparison has already supplied a unitary window.
The following test checks its membership in the chosen arc without supplying
a parameter or comparing all four complex recording blocks. The real-part
equalities refer to fixed Pauli representatives. They keep phase information.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.ParentRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- C3. In marked Pauli coordinates, test three real parts for saturation and
the signs of both quadratures at row 2, column 1. The ordering and phase
convention are part of the test. No arc parameter or field data are supplied. -/
def MarkedTest (U : WindowOperator) : Prop :=
  let M := markedPauliCoordinates U
  (M 0 0).re = 1 ∧ (M 1 2).re = 1 ∧ (M 3 3).re = 1 ∧
  0 < (M 2 1).re ∧ 0 < (M 2 1).im

/-- One saturated real part exhausts the squared norm of a unit vector. -/
private theorem saturated_vector (v : Fin 4 → ℂ) (i : Fin 4)
    (hv : ∑ j, Complex.normSq (v j) = 1) (hi : (v i).re = 1) :
    ∀ j, v j = if j = i then 1 else 0 := by
  let f := fun j => Complex.normSq (v j)
  have hn (j : Fin 4) (_ : j ∈ Finset.univ) : 0 ≤ f j := Complex.normSq_nonneg _
  have hle : Complex.normSq (v i) ≤ 1 :=
    (Finset.single_le_sum hn (Finset.mem_univ i)).trans_eq hv
  have him : (v i).im = 0 := by
    rw [Complex.normSq_apply, hi] at hle
    nlinarith [sq_nonneg (v i).im]
  have he : v i = 1 := Complex.ext (by simpa using hi) (by simpa using him)
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have he' : f i = 1 := by simp [f, he]
  have hz : ∑ j ∈ Finset.univ.erase i, f j = 0 := by
    change ∑ j, f j = 1 at hv
    rw [hv, he'] at hs
    exact add_right_cancel (hs.trans (zero_add (1 : ℝ)).symm)
  intro j
  split
  · subst j
    exact he
  · rename_i hji
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k (Finset.mem_univ _))).mp hz j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩))

/-- Unitarity carries over to the marked coordinate system. -/
private theorem marked_unitary (U : WindowOperator) (hu : IsMatrixUnitary U) :
    IsMatrixUnitary (markedPauliCoordinates U) := by
  constructor
  · simpa only [map_mul, map_one, ← Matrix.star_eq_conjTranspose, map_star] using
      congrArg markedPauliCoordinates hu.1
  · simpa only [map_mul, map_one, ← Matrix.star_eq_conjTranspose, map_star] using
      congrArg markedPauliCoordinates hu.2

/-- Three saturated entries leave a single phase. Its measured signs
place it in the open first quadrant. -/
private theorem marked_swap (M : Operator (Fin 4)) (hm : IsMatrixUnitary M)
    (h0 : (M 0 0).re = 1) (h1 : (M 1 2).re = 1) (h3 : (M 3 3).re = 1)
    (ha : 0 < (M 2 1).re) (hb : 0 < (M 2 1).im) :
    ∃ p : Arc, M = ColumnBridge.swap p := by
  have hn (i : Fin 4) : ∑ j, Complex.normSq (M i j) = 1 := by
    apply Complex.ofReal_injective
    have ht := congrArg (fun X : Operator (Fin 4) => X i i) hm.2
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Matrix.one_apply_eq, Complex.ofReal_sum, Complex.ofReal_one] using ht
  have hc (j : Fin 4) : ∑ i, Complex.normSq (M i j) = 1 := by
    apply Complex.ofReal_injective
    have ht := congrArg (fun X : Operator (Fin 4) => X j j) hm.1
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq, Complex.ofReal_sum,
      Complex.ofReal_one] using ht
  have r0 := saturated_vector (M 0) 0 (hn 0) h0
  have r1 := saturated_vector (M 1) 2 (hn 1) h1
  have r3 := saturated_vector (M 3) 3 (hn 3) h3
  have h20 : M 2 0 = 0 := saturated_vector (fun i => M i 0) 0 (hc 0) h0 2
  have h22 : M 2 2 = 0 := saturated_vector (fun i => M i 2) 1 (hc 2) h1 2
  have h23 : M 2 3 = 0 := saturated_vector (fun i => M i 3) 3 (hc 3) h3 2
  have hu : (M 2 1).re ^ 2 + (M 2 1).im ^ 2 = 1 := by
    simpa [Fin.sum_univ_four, h20, h22, h23, Complex.normSq_apply, sq] using hn 2
  let p : Arc := ⟨_, _, ha, hb, hu⟩
  have hp : (phase p : ℂ) = M 2 1 := Complex.re_add_im _
  refine ⟨p, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ColumnBridge.swap, hp, r0, r1, r3, h20, h22, h23]

/-- C3. For a unitary window the four-entry test is equivalent to matching
one and only one complete arc column. This decides membership at a frame.
Consistency of different frames is the separate loop test. -/
theorem marked_test_iff (U : WindowOperator) (hu : IsMatrixUnitary U) :
    MarkedTest U ↔ ∃! p : Arc, closedColumn U = column p := by
  constructor
  · rintro ⟨h0, h1, h3, ha, hb⟩
    obtain ⟨p, hp⟩ := marked_swap _ (marked_unitary U hu) h0 h1 h3 ha hb
    have eq : U = parent p 0 () :=
      markedPauliCoordinates.injective (hp.trans (ColumnBridge.parent_pauli p).symm)
    have col : closedColumn U = column p := congrArg closedColumn eq
    exact ⟨p, col, fun _ h => parameter_unique (h.symm.trans col)⟩
  · rintro ⟨p, h, _⟩
    have eq : U = parent p 0 () := parent_unique hu (parent_unitary p 0 ()) h
    rw [eq, MarkedTest, ColumnBridge.parent_pauli]
    norm_num [ColumnBridge.swap, phase, p.ha, p.hb]

end
end PalomarChallenge.Uniqueness
