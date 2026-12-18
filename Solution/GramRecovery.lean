module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# Reconstruction from the six D052 face quadratics in the ordered arc family

The input is the actual right Gram operator of each window defect, before
any event coordinates. In the ordered Pauli basis a single entry of one
face determines the arc parameter. Keeping all six faces separately also
determines the two-dimensional block containing the temporal line. Its
other Pauli line and the spectral gap recover the intrinsic signed source.

These are operator data. The calculation makes no claim about passive
branch probabilities, occupied carrier counts or arbitrary tangent choices.
-/

namespace PalomarChallenge.Part9Draft.GramRecovery
open Part8Draft ArcFamily
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- D052 in the fixed normalized Pauli coordinates of the window. -/
def gram (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    BoundaryV2.BoundaryMatrix :=
  markedPauliCoordinates (rightGram V k j μ ν)

private def gramOf (U : BoundaryV2.BoundaryMatrix) : BoundaryV2.BoundaryMatrix :=
  (8 : ℂ) • (1 : BoundaryV2.BoundaryMatrix) - Uᴴ.trace • U - U.trace • Uᴴ

private theorem trace_pauli (X : WindowOperator) :
    Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
  simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
    markedPauliCoordinates_pairing (1 : WindowOperator) X

section
open ParentDerivedFullCarrier ParentDerivedGeneral

/-- Expansion on the full matrix-unit basis followed by the Pauli change of basis. -/
private theorem actual_formula (V : ChallengeIV.U4) (f : ChallengeIV.Face) :
    markedPauliCoordinates (ChallengeIV.faceLeftGram V f) =
      gramOf (markedPauliCoordinates (W V f)) := by
  let U : WindowOperator := W V f
  have h : ChallengeIV.faceLeftGram V f =
      (8 : ℂ) • (1 : WindowOperator) - Uᴴ.trace • U - U.trace • Uᴴ :=
    ActualJointSpectrum.gram_formula V f.val.1 f.val.2
  have hs : markedPauliCoordinates (Uᴴ) = (markedPauliCoordinates U)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star]
  change _ = gramOf (markedPauliCoordinates U)
  simp only [h, gramOf, map_sub, map_smul, map_one]
  rw [← trace_pauli (Uᴴ), ← trace_pauli U, hs]
end

private theorem face_formula (p : Arc) (k : ℕ) (j : Word k) (n : Fin 6) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    gram (parent p) k j f.1 f.2 =
      gramOf (BoundaryV2.spatialSwapPlaquetteInPauli (phase p) n) := by
  dsimp only
  rw [gram, rightGram_source _ (parent_unitary p) k j (BoundaryV2.orientedPlaquetteEquiv n),
    actual_formula, pauli_face, Equiv.symm_apply_apply, BoundaryV2.spatialSwapParent_plaquette]

def low (p : Arc) : ℝ := 8 * p.B^2
def high (p : Arc) : ℝ := low p + (r p)^2

theorem distinct_levels (p : Arc) : low p < high p :=
  lt_add_of_pos_right _ (pow_pos (rpos p) 2)

private def lower (w : ℂ) := 8 - 2 * (2 + (w + star w))
private def upper (w : ℂ) := 8 - (2 + (w + star w)) * (w + star w)

private theorem phase_sum (p : Arc) :
    (phase p : ℂ)^2 + star ((phase p : ℂ)^2) = 2 - 4 * (p.B : ℂ)^2 := by
  apply Complex.ext <;> norm_num [phase, Complex.star_def, pow_two] <;>
    nlinarith [p.circle]

private theorem lower_value (p : Arc) :
    lower ((phase p : ℂ)^2) = (low p : ℂ) := by
  rw [lower, phase_sum, low]
  push_cast
  ring

private theorem upper_value (p : Arc) :
    upper ((phase p : ℂ)^2) = (high p : ℂ) := by
  have hc : (p.A : ℂ)^2 + (p.B : ℂ)^2 = 1 := by exact_mod_cast p.circle
  rw [upper, phase_sum, high, low, r]
  push_cast
  linear_combination (-16 * (p.B : ℂ)^2) * hc

private theorem xy_arithmetic (w : ℂ) :
    gramOf (Matrix.diagonal ![star w,1,1,w]) =
      Matrix.diagonal ![upper w,lower w,lower w,upper w] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gramOf, upper, lower, Matrix.diagonal_conjTranspose,
      Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply] <;> ring

private theorem tz_arithmetic (w : ℂ) :
    gramOf (Matrix.diagonal ![1,star w,w,1]) =
      Matrix.diagonal ![lower w,upper w,upper w,lower w] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gramOf, upper, lower, Matrix.diagonal_conjTranspose,
      Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply] <;> ring

theorem xy_formula (p : Arc) (k : ℕ) (j : Word k) :
    gram (parent p) k j 1 2 =
      Matrix.diagonal ![(high p : ℂ),(low p : ℂ),(low p : ℂ),(high p : ℂ)] := by
  have h := face_formula p k j 3
  change gram (parent p) k j 1 2 =
    gramOf (Matrix.diagonal ![star (phase p : ℂ)^2,1,1,(phase p : ℂ)^2]) at h
  rw [h, ← star_pow, xy_arithmetic, upper_value, lower_value]

theorem tz_formula (p : Arc) (k : ℕ) (j : Word k) :
    gram (parent p) k j 0 3 =
      Matrix.diagonal ![(low p : ℂ),(high p : ℂ),(high p : ℂ),(low p : ℂ)] := by
  have h := face_formula p k j 2
  change gram (parent p) k j 0 3 =
    gramOf (Matrix.diagonal ![1,star (phase p : ℂ)^2,(phase p : ℂ)^2,1]) at h
  rw [h, ← star_pow, tz_arithmetic, upper_value, lower_value]

theorem other_faces (p : Arc) (k : ℕ) (j : Word k) (n : Fin 6)
    (h2 : n ≠ 2) (h3 : n ≠ 3) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    gram (parent p) k j f.1 f.2 = 0 := by
  dsimp only
  have hf := face_formula p k j n
  dsimp only at hf
  rw [hf]
  simp only [BoundaryV2.spatialSwapPlaquetteInPauli, ite_eq_right h2, ite_eq_right h3, gramOf,
    Matrix.conjTranspose_one]
  ext a b
  by_cases h : a = b <;> norm_num [Matrix.trace_one, Matrix.smul_apply, Matrix.one_apply, h]

private theorem plus_coordinates :
    markedPauliCoordinates (plusProjection 3) =
      Matrix.diagonal ![(1 : ℂ),0,0,1] := by
  have hp (s : Fin 4) :
      markedPauliCoordinates (pauliLine s) = BoundaryV2.boundaryMatrixUnit s s :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine s
  rw [plusProjection, map_add, hp, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [BoundaryV2.boundaryMatrixUnit, Matrix.single_apply, Matrix.diagonal_apply]

private theorem pauli_injective : Function.Injective markedPauliCoordinates :=
  markedPauliCoordinates.injective

/-- The projector here is the D050 projector on the original window. -/
theorem xy_resolution (p : Arc) (k : ℕ) (j : Word k) :
    rightGram (parent p) k j 1 2 =
      (low p : ℂ) • (1 : WindowOperator) + (r p : ℂ)^2 • plusProjection 3 := by
  apply pauli_injective
  rw [map_add, map_smul, map_one, map_smul, plus_coordinates]
  rw [show markedPauliCoordinates (rightGram (parent p) k j 1 2) = _ from xy_formula p k j]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [high, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem tz_resolution (p : Arc) (k : ℕ) (j : Word k) :
    rightGram (parent p) k j 0 3 =
      (low p : ℂ) • (1 : WindowOperator) + (r p : ℂ)^2 • (1 - plusProjection 3) := by
  apply pauli_injective
  rw [map_add, map_smul, map_smul, map_sub, map_one, plus_coordinates]
  rw [show markedPauliCoordinates (rightGram (parent p) k j 0 3) = _ from tz_formula p k j]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [high, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- Agreement on every face with the temporal line. No spatial partner is named. -/
def MatchesTemporal (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) : Prop :=
  ∀ n : Fin 6, let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    (gram V k j f.1 f.2 s s).re = (gram V k j f.1 f.2 0 0).re

theorem temporal_profile (p : Arc) (k : ℕ) (j : Word k) (s : Fin 4) :
    MatchesTemporal (parent p) k j s ↔ s = 0 ∨ s = 3 := by
  constructor
  · intro h
    have hx := h 3
    change (gram (parent p) k j 1 2 s s).re = (gram (parent p) k j 1 2 0 0).re at hx
    rw [xy_formula] at hx
    have hne := (distinct_levels p).ne
    fin_cases s <;> norm_num [Matrix.diagonal_apply, hne] at hx <;> decide
  · rintro (rfl | rfl)
    · exact fun _ => rfl
    intro n
    dsimp only
    by_cases h2 : n = 2
    · subst n
      change (gram (parent p) k j 0 3 3 3).re = (gram (parent p) k j 0 3 0 0).re
      rw [tz_formula]
      simp
    by_cases h3 : n = 3
    · subst n
      change (gram (parent p) k j 1 2 3 3).re = (gram (parent p) k j 1 2 0 0).re
      rw [xy_formula]
      simp
    have ho := other_faces p k j n h2 h3
    dsimp only at ho
    rw [ho]
    rfl

theorem unique_partner (p : Arc) (k : ℕ) (j : Word k) :
    ∃! s : Fin 4, s ≠ 0 ∧ MatchesTemporal (parent p) k j s := by
  refine ⟨3, ⟨by decide, (temporal_profile p k j 3).mpr (Or.inr rfl)⟩, ?_⟩
  rintro s ⟨hs,hm⟩
  exact ((temporal_profile p k j s).mp hm).resolve_left hs

open scoped Classical

def plane (V : ParentDirections) (k : ℕ) (j : Word k) : WindowOperator :=
  ∑ s : Fin 4, if MatchesTemporal V k j s then pauliLine s else 0

theorem plane_recovered (p : Arc) (k : ℕ) (j : Word k) :
    plane (parent p) k j = plusProjection 3 := by
  norm_num [plane, Fin.sum_univ_four, temporal_profile, plusProjection]

/-- Difference of the two diagonal readings on the xy face. -/
def gap (V : ParentDirections) (k : ℕ) (j : Word k) : ℝ :=
  (gram V k j 1 2 0 0).re - (gram V k j 1 2 1 1).re

theorem gap_value (p : Arc) (k : ℕ) (j : Word k) :
    gap (parent p) k j = (r p)^2 := by
  rw [gap, xy_formula]
  change (↑(high p) : ℂ).re - (↑(low p) : ℂ).re = _
  rw [Complex.ofReal_re, Complex.ofReal_re, high, add_sub_cancel_left]

theorem gap_positive (p : Arc) (k : ℕ) (j : Word k) :
    0 < gap (parent p) k j := by
  rw [gap_value]
  exact pow_pos (rpos p) 2

def recoveredSource (V : ParentDirections) (k : ℕ) (j : Word k) : EventMatrix :=
  Matrix.diagonal fun s =>
    if s = 0 then -Real.sqrt (gap V k j)
    else if MatchesTemporal V k j s then Real.sqrt (gap V k j) else 0

theorem source_from_gap (p : Arc) (k : ℕ) (j : Word k) :
    intrinsicSource (parent p) k j = recoveredSource (parent p) k j := by
  unfold intrinsicSource sourceCoefficients recoveredSource
  rw [source_value, gap_value, Real.sqrt_sq (rpos p).le]
  apply congrArg Matrix.diagonal
  funext s
  fin_cases s <;> norm_num [temporal_profile]

theorem curvature_from_gap (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry p) k j L η = 2 * Real.sqrt (gap (parent p) k j) := by
  rw [ArcFamily.scalar, gap_value, Real.sqrt_sq (rpos p).le]

/-- One fixed real reading, with no event coordinates or curvature in its input. -/
def reading (V : ParentDirections) : ℝ := (gram V 0 () 1 2 1 1).re

theorem reading_value (p : Arc) : reading (parent p) = 8 * p.B^2 := by
  rw [reading, xy_formula]
  exact Complex.ofReal_re (low p)

theorem arc_of_reading {p q : Arc} (h : reading (parent p) = reading (parent q)) :
    p = q := by
  rw [reading_value, reading_value] at h
  have hsq : p.B^2 = q.B^2 := by linarith
  have hb : p.B = q.B := by
    apply mul_right_cancel₀ (add_pos p.hb q.hb).ne'
    nlinarith only [hsq]
  have hsq' : p.A^2 = q.A^2 := by linarith [p.circle, q.circle]
  have ha : p.A = q.A := by
    apply mul_right_cancel₀ (add_pos p.ha q.ha).ne'
    nlinarith only [hsq']
  rcases p with ⟨a,b,_,_,_⟩
  rcases q with ⟨c,d,_,_,_⟩
  change a = c at ha
  change b = d at hb
  subst c
  subst d
  rfl

theorem arc_of_xy {p q : Arc}
    (h : rightGram (parent p) 0 () 1 2 = rightGram (parent q) 0 () 1 2) : p = q :=
  arc_of_reading (congrArg (fun G : WindowOperator => (markedPauliCoordinates G 1 1).re) h)

/-- Every labelled interval of the canonical ordered family is determined
by one fixed entry of a single face quadratic, including zero-weight labels. -/
theorem intervals_of_xy {p q : Arc}
    (h : reading (parent p) = reading (parent q))
    (k : ℕ) (j : Word k) (L : ℕ) (y : EventPoint) (η : Word L) :
    geometricIntervalComponents (geometry p) k j L y η =
      geometricIntervalComponents (geometry q) k j L y η := by
  rw [arc_of_reading h]

/-! ## The three face readings at the temporal corner

These are D052 operator readings on the specified temporal line. Neither the
sum nor its three summands use an event coordinate, a scalar curvature or a
choice of spatial partner. They require the face operators. They are not
statistics of a diagonal record of the prescribed input. -/

/-- The temporal matrix entry used below is the trace against the actual
rank-one window projection, before the change to Pauli coordinates. -/
theorem temporal_entry_trace (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) :
    gram V k j 0 s 0 0 = Matrix.trace (pauliLine 0 * rightGram V k j 0 s) := by
  have ht : markedPauliCoordinates (pauliLine 0) = Matrix.single 0 0 (1 : ℂ) :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine 0
  rw [← trace_pauli, map_mul, ht, Matrix.trace_single_mul, one_smul]
  rfl

/-- Sum over the three Pauli symbols different from the temporal symbol. -/
def temporalReading (V : ParentDirections) (k : ℕ) (j : Word k) : ℝ :=
  ∑ s : Fin 3, (gram V k j 0 s.succ 0 0).re

theorem temporalReading_trace (V : ParentDirections) (k : ℕ) (j : Word k) :
    temporalReading V k j =
      ∑ s : Fin 3, (Matrix.trace (pauliLine 0 * rightGram V k j 0 s.succ)).re := by
  simp only [temporalReading, temporal_entry_trace]

theorem temporal_entry_value (p : Arc) (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) :
    (gram (parent p) k j 0 s 0 0).re = if s = 3 then low p else 0 := by
  have hx : gram (parent p) k j 0 1 = 0 :=
    other_faces p k j 0 (by decide) (by decide)
  have hy : gram (parent p) k j 0 2 = 0 :=
    other_faces p k j 1 (by decide) (by decide)
  fin_cases s
  · exact (hs rfl).elim
  · change (gram (parent p) k j 0 1 0 0).re = 0
    rw [hx]
    rfl
  · change (gram (parent p) k j 0 2 0 0).re = 0
    rw [hy]
    rfl
  · change (gram (parent p) k j 0 3 0 0).re = low p
    rw [tz_formula]
    exact Complex.ofReal_re (low p)

/-- On the arc, positivity on a single temporal face is equivalent to
membership of its non-temporal label in the temporal six-face class. -/
theorem temporal_positive_iff (p : Arc) (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) :
    0 < (gram (parent p) k j 0 s 0 0).re ↔ MatchesTemporal (parent p) k j s := by
  have hpos : 0 < low p := mul_pos (by norm_num) (pow_pos p.hb 2)
  rw [temporal_entry_value p k j s hs, temporal_profile]
  by_cases hz : s = 3 <;> simp [hs, hz, hpos]

theorem unique_positive_partner (p : Arc) (k : ℕ) (j : Word k) :
    ∃! s : Fin 4, s ≠ 0 ∧ 0 < (gram (parent p) k j 0 s 0 0).re := by
  obtain ⟨s,⟨hs,hm⟩,hu⟩ := unique_partner p k j
  refine ⟨s,⟨hs,(temporal_positive_iff p k j s hs).mpr hm⟩,?_⟩
  rintro t ⟨ht,hp⟩
  exact hu t ⟨ht,(temporal_positive_iff p k j t ht).mp hp⟩

theorem temporalReading_value (p : Arc) (k : ℕ) (j : Word k) :
    temporalReading (parent p) k j = 8 * p.B^2 := by
  unfold temporalReading
  simp only [temporal_entry_value p k j _ (Fin.succ_ne_zero _)]
  norm_num [Fin.sum_univ_three, low]

/-- The two readings may even be made at distinct histories and depths. -/
theorem arc_of_temporalReading {p q : Arc} {k k' : ℕ} {j : Word k} {j' : Word k'}
    (h : temporalReading (parent p) k j = temporalReading (parent q) k' j') : p = q := by
  apply arc_of_reading
  rwa [reading_value, reading_value, ← temporalReading_value p k j, ← temporalReading_value q k' j']

theorem temporal_curvature (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry p) k j L η ^ 2 =
      temporalReading (parent p) k j * (8 - temporalReading (parent p) k j) := by
  rw [ArcFamily.scalar, temporalReading_value, r]
  linear_combination (64 * p.B^2) * p.circle

end
end PalomarChallenge.Part9Draft.GramRecovery
