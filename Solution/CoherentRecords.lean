module
public import Solution.ColumnBridge
@[expose] public section

/-!
# Which register tests determine the ordered arc?

Input data are full pullback operators through the closed recording column.
The branch basis is fixed. The last calculation uses a separate input
preparation and one coherent projector on the output register.
-/

namespace PalomarChallenge.Part9Draft.CoherentRecords
open Part8Draft ArcFamily ColumnBridge
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Test := Operator (Fin 4)

/-- The data are compared using the same register tests for both parents. -/
def DataEqual (tests : Set Test) (p q : Arc) : Prop :=
  ∀ F ∈ tests, pullback p F = pullback q F

/-- The outcome y is indexed by 2 in the ordered Pauli coordinates. -/
def Couples (tests : Set Test) : Prop :=
  ∃ F ∈ tests, ∃ i : Fin 4, i ≠ 2 ∧ F i 2 ≠ 0

def yProjector : Test := Matrix.diagonal (Pi.single 2 1)

/-- For a self-adjoint test it suffices to check the one column. -/
private theorem row_zero {F : Test} (hF : Fᴴ = F)
    (hcol : ∀ i : Fin 4, i ≠ 2 → F i 2 = 0) (j : Fin 4) (hj : j ≠ 2) :
    F 2 j = 0 := by
  calc
    F 2 j = Fᴴ 2 j := by rw [hF]
    _ = 0 := by rw [Matrix.conjTranspose_apply, hcol j hj, star_zero]

theorem couples_iff (tests : Set Test) (herm : ∀ F ∈ tests, Fᴴ = F) :
    Couples tests ↔ ∃ F ∈ tests, ¬ Commute F yProjector := by
  constructor
  · rintro ⟨F,hF,i,hi,hne⟩
    refine ⟨F,hF,?_⟩
    intro hc
    have h := congrArg (fun X : Test => X i 2) hc.eq
    change (F * yProjector) i 2 = (yProjector * F) i 2 at h
    rw [yProjector, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    apply hne
    simpa [Pi.single_apply, hi, Ne.symm hi] using h
  · rintro ⟨F,hF,hn⟩
    by_contra h
    have hz (i : Fin 4) (hi : i ≠ 2) : F i 2 = 0 := by
      by_contra hne
      exact h ⟨F,hF,i,hi,hne⟩
    apply hn
    change F * yProjector = yProjector * F
    apply Matrix.ext
    intro i j
    rw [yProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i = 2
    · subst i
      by_cases hj : j = 2
      · subst j
        simp
      · simp [row_zero (herm F hF) hz j hj]
    · by_cases hj : j = 2
      · subst j
        simp [hz i hi]
      · simp [hi, hj]

/-- Input column corresponding to a given register index. -/
def port (i : Fin 4) : Fin 4 := ![(0 : Fin 4),2,1,3] i

private theorem port_port (i : Fin 4) : port (port i) = i := by
  fin_cases i <;> rfl

private def tag (p : Arc) (i : Fin 4) : ℂ :=
  if i = 2 then (phase p : ℂ) else 1

private theorem pullback_entry (p : Arc) (F : Test) (i j : Fin 4) :
    markedPauliCoordinates (pullback p F) (port i) (port j) =
      star (tag p i) * F i j * tag p j := by
  rw [ColumnBridge.pullback_pauli]
  fin_cases i <;> fin_cases j <;>
    norm_num [ColumnBridge.swap, port, tag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four]

theorem coupled_entry (p : Arc) (F : Test) (i : Fin 4) (hi : i ≠ 2) :
    markedPauliCoordinates (pullback p F) (port i) (port 2) = F i 2 * (phase p : ℂ) := by
  rw [pullback_entry]
  simp [tag,hi]

private theorem phase_cancel (p : Arc) (w : ℂ) :
    star (phase p : ℂ) * w * (phase p : ℂ) = w := by
  have hu : star (phase p : ℂ) * (phase p : ℂ) = 1 := (phase p).property.1
  calc
    _ = (star (phase p : ℂ) * (phase p : ℂ)) * w := by ring
    _ = w := by rw [hu, one_mul]

private theorem unchanged_entry (p : Arc) (F : Test)
    (hcol : ∀ i : Fin 4, i ≠ 2 → F i 2 = 0)
    (hrow : ∀ j : Fin 4, j ≠ 2 → F 2 j = 0) (i j : Fin 4) :
    markedPauliCoordinates (pullback p F) (port i) (port j) = F i j := by
  rw [pullback_entry]
  by_cases hi : i = 2
  · subst i
    by_cases hj : j = 2
    · subst j
      exact phase_cancel p (F 2 2)
    · rw [hrow j hj, mul_zero, zero_mul]
  · by_cases hj : j = 2
    · subst j
      rw [hcol i hi, mul_zero, zero_mul]
    · simp [tag,hi,hj]

private theorem unchanged (p q : Arc) (F : Test)
    (hcol : ∀ i : Fin 4, i ≠ 2 → F i 2 = 0)
    (hrow : ∀ j : Fin 4, j ≠ 2 → F 2 j = 0) :
    pullback p F = pullback q F := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (pullback p F) = markedPauliCoordinates (pullback q F)
  apply Matrix.ext
  intro i j
  have h := (unchanged_entry p F hcol hrow (port i) (port j)).trans
    (unchanged_entry q F hcol hrow (port i) (port j)).symm
  simpa only [port_port] using h

/-- A single nonzero entry suffices when the full input operator is available. -/
theorem recovers {tests : Set Test} (hc : Couples tests) {p q : Arc}
    (hd : DataEqual tests p q) : p = q := by
  obtain ⟨F,hF,i,hi,hne⟩ := hc
  have e := congrArg (fun B : WindowOperator => markedPauliCoordinates B (port i) (port 2))
    (hd F hF)
  change markedPauliCoordinates (pullback p F) (port i) (port 2) =
    markedPauliCoordinates (pullback q F) (port i) (port 2) at e
  rw [coupled_entry p F i hi, coupled_entry q F i hi] at e
  apply ParentRecovery.parameter_of_reading
  rw [ParentRecovery.phaseReading_column, ParentRecovery.phaseReading_column]
  exact mul_left_cancel₀ hne e

theorem data_iff (tests : Set Test) (herm : ∀ F ∈ tests, Fᴴ = F) (p q : Arc) :
    DataEqual tests p q ↔ p = q ∨ ¬ Couples tests := by
  constructor
  · intro hd
    by_cases h : Couples tests
    · exact Or.inl (recovers h hd)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact fun _ _ => rfl
    · intro F hF
      have hz (i : Fin 4) (hi : i ≠ 2) : F i 2 = 0 := by
        by_contra hne
        exact h ⟨F,hF,i,hi,hne⟩
      exact unchanged p q F hz (row_zero (herm F hF) hz)

theorem separates_iff (tests : Set Test) (herm : ∀ F ∈ tests, Fᴴ = F) :
    (∀ p q : Arc, DataEqual tests p q → p = q) ↔ Couples tests := by
  constructor
  · intro h
    by_contra hc
    let p : Arc := ⟨4/5,3/5,by norm_num,by norm_num,by norm_num⟩
    let q : Arc := ⟨3/5,4/5,by norm_num,by norm_num,by norm_num⟩
    have eq := h p q ((data_iff tests herm p q).mpr (Or.inr hc))
    have bad := congrArg Arc.A eq
    norm_num [p,q] at bad
  · exact fun hc _ _ hd => recovers hc hd

theorem diagonal_blind (p q : Arc) (d : Fin 4 → ℂ) :
    pullback p (Matrix.diagonal d) = pullback q (Matrix.diagonal d) := by
  apply unchanged
  · intro i hi
    exact Matrix.diagonal_apply_ne _ hi
  · intro j hj
    exact Matrix.diagonal_apply_ne _ (Ne.symm hj)

/-- C028 loses the phase even if all four effect operators are known. -/
theorem effects_equal (p q : Arc) (μ : Fin 4) :
    measurementEffect (parent p 0 ()) μ = measurementEffect (parent q 0 ()) μ := by
  rw [← ColumnBridge.pullback_effect p μ, ← ColumnBridge.pullback_effect q μ,
    ← Matrix.diagonal_single]
  exact diagonal_blind p q _

theorem effects_equal_at (p q : Arc) (k : ℕ) (j : Word k) (μ : Fin 4) :
    measurementEffect (parent p k j) μ = measurementEffect (parent q k j) μ :=
  effects_equal p q μ

/-- Pure input density of (t+x)/√2 in the normalized Pauli basis. -/
def probeInput : Test := !![1/2,1/2,0,0; 1/2,1/2,0,0; 0,0,0,0; 0,0,0,0]

/-- Outcome-register projector on (t+y)/√2. -/
def probeTest : Test := !![1/2,0,1/2,0; 0,0,0,0; 1/2,0,1/2,0; 0,0,0,0]

theorem probe_input_valid : IsProjection probeInput ∧ Matrix.trace probeInput = 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [probeInput, Matrix.conjTranspose_apply, Complex.star_def]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [probeInput, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [probeInput, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

theorem probe_test_valid : IsProjection probeTest ∧ Matrix.trace probeTest = 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [probeTest, Matrix.conjTranspose_apply, Complex.star_def]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [probeTest, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [probeTest, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

theorem probe_couples : Couples {probeTest} := by
  exact ⟨probeTest, rfl, 0, by decide, by norm_num [probeTest]⟩

def probeWeight (p : Arc) : ℝ :=
  (Matrix.trace (probeInput * markedPauliCoordinates (pullback p probeTest))).re

private theorem probe_trace (p : Arc) :
    Matrix.trace (probeInput * markedPauliCoordinates (pullback p probeTest)) =
      ((2 : ℂ) + (phase p : ℂ) + star (phase p : ℂ)) / 4 := by
  have h00 := pullback_entry p probeTest 0 0
  have h01 := pullback_entry p probeTest 0 2
  have h10 := pullback_entry p probeTest 2 0
  have h11 : markedPauliCoordinates (pullback p probeTest) 1 1 = probeTest 2 2 :=
    (pullback_entry p probeTest 2 2).trans (phase_cancel p (probeTest 2 2))
  norm_num [port, tag] at h00 h01 h10
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    h00, h01, h10, h11]
  norm_num [probeInput, probeTest]
  ring

theorem probe_value (p : Arc) : probeWeight p = (1+p.A)/2 := by
  have hz : (phase p : ℂ) + star (phase p : ℂ) = 2 * (p.A : ℂ) := by
    apply Complex.ext <;> norm_num [phase, Complex.star_def]
    ring
  have he : Matrix.trace (probeInput * markedPauliCoordinates (pullback p probeTest)) =
      (((1+p.A)/2 : ℝ) : ℂ) := by
    rw [probe_trace, add_assoc, hz]
    push_cast
    ring
  exact congrArg Complex.re he

theorem probe_bounds (p : Arc) : 1/2 < probeWeight p ∧ probeWeight p < 1 := by
  rw [probe_value]
  constructor
  · linarith [p.ha]
  · nlinarith [p.circle, sq_pos_of_pos p.hb, sq_nonneg (p.A - 1)]

theorem probeWeight_injective : Function.Injective probeWeight := by
  intro p q he
  rw [probe_value, probe_value] at he
  have ha : p.A = q.A := by linarith
  have hb2 : p.B^2 = q.B^2 := by
    have hc := p.circle
    rw [ha] at hc
    linarith [q.circle]
  have hb : p.B = q.B := by
    apply mul_right_cancel₀ (add_pos p.hb q.hb).ne'
    nlinarith [hb2]
  apply ParentRecovery.parameter_of_reading
  rw [ParentRecovery.phaseReading_column, ParentRecovery.phaseReading_column]
  change (p.A : ℂ) + (p.B : ℂ) * Complex.I =
    (q.A : ℂ) + (q.B : ℂ) * Complex.I
  rw [ha,hb]

end
end PalomarChallenge.Part9Draft.CoherentRecords
