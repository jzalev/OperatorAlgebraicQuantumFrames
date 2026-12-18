module
public import Solution.CoherentRecords
public import Solution.TwoStepRecovery
@[expose] public section

/-!
# Two supported labels and the independent coherent test

Use the same spatial-swap parent throughout. Replace the D033 input by the
fixed probe density in one ordinary recording run. Its two supported
two-step labels have equal weights at every parameter. Their signed
squared separation determines the whole labelled table. The parameter can
be read from a *separate* coherent register test on the same preparation.
The prescribed temporal input is not replaced in any statement of D033.
-/

namespace PalomarChallenge.Part9Draft.PositiveProbe
open Part8Draft ArcFamily RecordGeometry TwoStepRecovery ColumnBridge CoherentRecords
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 170000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- D033 diagonal history calculation with a specified window input. -/
def weight (p : Arc) (ρ : WindowOperator) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : ℝ :=
  let K := continuation (parent p) k j n η
  (Matrix.trace (K * ρ * Kᴴ)).re

theorem original_input (p : Arc) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    weight p (pauliLine 0) k j n η = historyWeight (parent p) k j n η := rfl

private theorem into_temporal (p : Arc) (μ : Fin 4) :
    pauliLine 0 * recordedBlock (parent p 0 ()) μ = recordedBlock (parent p 0 ()) μ := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (pauliLine 0 * recordedBlock (parent p 0 ()) μ) =
    markedPauliCoordinates (recordedBlock (parent p 0 ()) μ)
  rw [map_mul, line_pauli, block_pauli, ← Matrix.mul_assoc,
    Matrix.single_mul_single_same, one_mul]

private theorem successor (p : Arc) (k : ℕ) (j : Word k) (n : ℕ)
    (η : Word (n+1)) (μ : Fin 4) :
    continuation (parent p) k j (n+2) (η,μ) =
      if μ = 0 then continuation (parent p) k j (n+1) η else 0 := by
  rcases η with ⟨ξ,ν⟩
  let K := continuation (parent p) k j (n+1) (ξ,ν)
  have h : pauliLine 0 * K = K := by
    change pauliLine 0 * (recordedBlock (parent p 0 ()) ν *
      continuation (parent p) k j n ξ) = _
    rw [← Matrix.mul_assoc, into_temporal]
    rfl
  change recordedBlock (parent p 0 ()) μ * K = if μ = 0 then K else 0
  nth_rw 1 [← h]
  rw [← Matrix.mul_assoc, root_block]
  split <;> simp [h]

/-- All ordinary history effects agree, including for input states other
than the prescribed temporal corner. -/
theorem all_effects (p q : Arc) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    (continuation (parent p) k j n η)ᴴ * continuation (parent p) k j n η =
    (continuation (parent q) k j n η)ᴴ * continuation (parent q) k j n η := by
  cases n with
  | zero =>
    cases η
    simp only [continuation]
  | succ n =>
    induction n with
    | zero =>
      rcases η with ⟨⟨⟩,μ⟩
      simp only [continuation, Matrix.mul_one]
      exact effects_equal_at p q _ _ μ
    | succ n ih =>
      rcases η with ⟨ξ,μ⟩
      rw [successor p, successor q]
      split
      · exact ih ξ
      · rfl

theorem ordinary_blind (p q : Arc) (ρ : WindowOperator) (k : ℕ) (j : Word k)
    (n : ℕ) (η : Word n) :
    weight p ρ k j n η = weight q ρ k j n η := by
  unfold weight
  dsimp only
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (continuation (parent q) k j n η),
    all_effects p q]

/-- The original probe density expressed in window coordinates. -/
def input : WindowOperator := markedPauliCoordinates.symm probeInput

private theorem trace_pauli (X : WindowOperator) :
    Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
  simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul]
    using markedPauliCoordinates_pairing 1 X

theorem input_valid : IsProjection input ∧ Matrix.trace input = 1 := by
  have h : markedPauliCoordinates input = probeInput := StarAlgEquiv.apply_symm_apply _ _
  have hinj : Function.Injective markedPauliCoordinates := markedPauliCoordinates.injective
  refine ⟨⟨hinj ?_, hinj ?_⟩, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose, h]
    exact probe_input_valid.1.1
  · rw [map_mul, h]
    exact probe_input_valid.1.2
  · rw [← trace_pauli, h, probe_input_valid.2]

/-- Ordinary two-step recording on the probe has exactly two supported labels. -/
theorem two_weights (p : Arc) (μ ν : Fin 4) :
    weight p input 0 () 2 (((),μ),ν) =
      if (μ = 0 ∨ μ = 2) ∧ ν = 0 then 1/2 else 0 := by
  have h : markedPauliCoordinates input = probeInput := StarAlgEquiv.apply_symm_apply _ _
  unfold weight
  dsimp only
  rw [successor]
  by_cases hn : ν = 0
  · subst ν
    simp only [ite_true, continuation, Matrix.mul_one, and_true]
    change (Matrix.trace (recordedBlock (parent p 0 ()) μ * input *
      (recordedBlock (parent p 0 ()) μ)ᴴ)).re = _
    rw [← trace_pauli, map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
      Matrix.star_eq_conjTranspose, block_pauli, h]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc _ (ColumnBridge.swap p)ᴴ (Matrix.single μ (0 : Fin 4) (1 : ℂ)),
      Matrix.mul_assoc _ probeInput, Matrix.mul_assoc _ (ColumnBridge.swap p),
      Matrix.single_mul_mul_single, Matrix.trace_single_eq_same]
    fin_cases μ <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        probeInput, ColumnBridge.swap, Matrix.vecMul, dotProduct, phase]
    nlinarith [p.circle]
  · simp [hn]

/-- The reference σₜσₜ has the same coordinates at all parameters. -/
theorem tt_point (p : Arc) :
    (geometry p).events 0 () 2 (((),0),0) = ![2,0,0,0] := by
  rw [RootVariation.two_original]
  change Pi.single 0 (1 : ℝ) + (1 : EventMatrix)⁻¹ *ᵥ Pi.single 0 1 = _
  rw [inv_one, Matrix.one_mulVec]
  funext i
  fin_cases i <;> norm_num [Pi.single_apply]

theorem yt_point (p : Arc) :
    (geometry p).events 0 () 2 (((),2),0) = ![1/p.A,0,1,p.B/p.A] := by
  have he : transport p 2 *ᵥ ![1/p.A,0,0,p.B/p.A] = Pi.single 0 1 := by
    have ha := p.ha.ne'
    funext i
    fin_cases i <;>
      norm_num [transport, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] <;>
      field_simp <;> nlinarith [p.circle]
  have hd : (transport p 2).det ≠ 0 := (realizes_geometry p).step_invertible 0 () 2
  rw [RootVariation.two_original, ← he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  funext i
  fin_cases i <;> norm_num [Pi.single_apply]

/-- The actual geometric comparison of the two supported labels. -/
def separation (p : Arc) : ℂ :=
  geometricIntervalComponents (geometry p) 0 () 2
    ((geometry p).events 0 () 2 (((),0),0)) (((),2),0)

theorem separation_value (p : Arc) :
    separation p = ((4 - 4/p.A : ℝ) : ℂ) := by
  unfold separation
  rw [calibrated_interval (realizes_geometry p) (arc_calibrated p), tt_point, yt_point]
  apply congrArg Complex.ofReal
  have ha := p.ha.ne'
  norm_num [minkowskiInterval]
  field_simp
  nlinarith [p.circle]

/-- The coherence-sensitive probability q comes from a separate register test. -/
theorem separation_from_probe (p : Arc) :
    separation p = ((4 - 4/(2*probeWeight p-1) : ℝ) : ℂ) := by
  rw [separation_value, probe_value, show 2*((1+p.A)/2)-1 = p.A by ring]

theorem separation_injective : Function.Injective separation := by
  intro p q h
  rw [separation_value, separation_value] at h
  have he := Complex.ofReal_injective h
  have hp := p.ha.ne'
  have hq := q.ha.ne'
  field_simp at he
  apply probeWeight_injective
  rw [probe_value, probe_value]
  linarith

/-- On this family, the two positive labels already separate the full tables. -/
theorem supported_iff (p q : Arc) :
    separation p = separation q ↔ SameIntervals p q :=
  separation_injective.eq_iff.trans (sameIntervals_iff p q).symm

/-- For each pair of distinct arcs every ordinary label weight agrees for
every fixed input. The two positive labels still have different separations. -/
theorem obstruction (p q : Arc) (hne : p ≠ q) :
    (∀ ρ k j n η, weight p ρ k j n η = weight q ρ k j n η) ∧
    (∀ r : Arc, weight r input 0 () 2 (((),0),0) = 1/2 ∧
      weight r input 0 () 2 (((),2),0) = 1/2) ∧
    separation p ≠ separation q :=
  ⟨ordinary_blind p q, fun r => by simp [two_weights], fun h => hne (separation_injective h)⟩

end
end PalomarChallenge.Part9Draft.PositiveProbe
