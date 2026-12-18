module
public import Solution.RecordGeometry
public import Solution.RootVariation
public import Solution.ColumnBridge
@[expose] public section

/-!
# Five references, one separating interval and the actual initial support

A calibrated representation has the original Pauli form at every leaf.
The two-step intervals to zero and the four one-step events determine every
comparison matrix. On the ordered arc, one labelled interval suffices.
The prescribed initial corner gives that label zero weight.
-/

namespace PalomarChallenge.Part9Draft.TwoStepRecovery
open Part8Draft RecordGeometry
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section General
variable {V W : ParentDirections} {g h : EventRepresentation}

theorem calibrated_metric (hg : RealizesGeometry V g) (cg : Calibrated g)
    (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafMetric g k j L η = minkowskiForm := by
  have he : g.events = (rootedRepresentation g.transport g.tangent).events := by
    funext k j n ξ
    exact forced_positions hg cg n k j ξ
  have hb : eventBasis g k j L η =
      eventBasis (rootedRepresentation g.transport g.tangent) k j L η := by
    unfold eventBasis
    rw [he]
  have hr := rooted_metric g.transport hg.step_invertible hg.metric_compatible
    g.tangent L k j η
  unfold leafMetric
  rw [hb]
  exact hr

private theorem form_value (v : EventPoint) :
    dotProduct v (minkowskiForm *ᵥ v) = minkowskiInterval v := by
  norm_num [minkowskiForm, minkowskiInterval, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

/-- Take the actual leaf-basis inverse into account before simplifying. -/
theorem calibrated_interval (hg : RealizesGeometry V g) (cg : Calibrated g)
    (k : ℕ) (j : Word k) (L : ℕ) (y : EventPoint) (η : Word L) :
    geometricIntervalComponents g k j L y η =
      (minkowskiInterval (g.events k j L η - y) : ℂ) := by
  have he := event_interval g k j L η (g.events k j L η - y)
  rw [calibrated_metric hg cg, form_value, (pauli_interval _).2] at he
  exact he.symm

theorem two_step (hg : RealizesGeometry V g) (cg : Calibrated g)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    g.events k j 2 (((),μ),ν) =
      Pi.single μ 1 + (g.transport k j μ)⁻¹ *ᵥ Pi.single ν 1 := by
  have hf : firstWord 1 μ ((),ν) = (((),μ),ν) := firstWord_succ 0 μ () ν
  rw [← hf, affine_update hg, (calibrated_iff g).mp cg k j μ,
    (calibrated_iff g).mp cg (k+1) (j,μ) ν]

/-- Polarisation with the four signed Pauli components separates all points. -/
theorem five_references {u v : EventPoint}
    (hzero : minkowskiInterval u = minkowskiInterval v)
    (he : ∀ α : Fin 4, minkowskiInterval (u - Pi.single α 1) =
      minkowskiInterval (v - Pi.single α 1)) : u = v := by
  funext α
  have hα := he α
  fin_cases α <;>
    norm_num [minkowskiInterval, Pi.single_apply] at hzero hα ⊢ <;> nlinarith only [hzero, hα]

def SameFive (g h : EventRepresentation) (k : ℕ) (j : Word k) : Prop :=
  ∀ μ ν : Fin 4,
    geometricIntervalComponents g k j 2 0 (((),μ),ν) =
      geometricIntervalComponents h k j 2 0 (((),μ),ν) ∧
    ∀ α : Fin 4, geometricIntervalComponents g k j 2 (Pi.single α 1) (((),μ),ν) =
      geometricIntervalComponents h k j 2 (Pi.single α 1) (((),μ),ν)

/-- The five reference events recover exactly the four transport matrices
at a frame. The two parent families and tangent maps may be different. -/
theorem five_reference_iff (hg : RealizesGeometry V g) (cg : Calibrated g)
    (hh : RealizesGeometry W h) (ch : Calibrated h) (k : ℕ) (j : Word k) :
    SameFive g h k j ↔ g.transport k j = h.transport k j := by
  constructor
  · intro htest
    funext μ
    have hinv : (g.transport k j μ)⁻¹ = (h.transport k j μ)⁻¹ := by
      apply Matrix.ext
      intro i ν
      obtain ⟨hz,ha⟩ := htest μ ν
      have hv : g.events k j 2 (((),μ),ν) = h.events k j 2 (((),μ),ν) := by
        apply five_references
        · simp only [calibrated_interval hg cg, calibrated_interval hh ch, sub_zero] at hz
          exact Complex.ofReal_injective hz
        · intro α
          have hα := ha α
          rw [calibrated_interval hg cg, calibrated_interval hh ch] at hα
          exact Complex.ofReal_injective hα
      rw [two_step hg cg, two_step hh ch, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one] at hv
      exact congrFun (add_left_cancel hv) i
    have hv : ((g.transport k j μ)⁻¹)⁻¹ = ((h.transport k j μ)⁻¹)⁻¹ :=
      congrArg (fun B : EventMatrix => B⁻¹) hinv
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.step_invertible k j μ)),
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh.step_invertible k j μ))] at hv
    exact hv
  · intro hT μ ν
    have hall (y : EventPoint) :
        geometricIntervalComponents g k j 2 y (((),μ),ν) =
        geometricIntervalComponents h k j 2 y (((),μ),ν) := by
      rw [calibrated_interval hg cg, calibrated_interval hh ch, two_step hg cg,
        two_step hh ch, hT]
    exact ⟨hall 0, fun α => hall (Pi.single α 1)⟩

theorem five_reference_all (hg : RealizesGeometry V g) (cg : Calibrated g)
    (hh : RealizesGeometry W h) (ch : Calibrated h) :
    (∀ k j, SameFive g h k j) ↔
    ∀ k j L y, geometricIntervalComponents g k j L y =
      geometricIntervalComponents h k j L y := by
  constructor
  · intro htest
    have hT : g.transport = h.transport := by
      funext k j
      exact (five_reference_iff hg cg hh ch k j).mp (htest k j)
    intro k j L y
    funext η
    rw [calibrated_interval hg cg, calibrated_interval hh ch, forced_positions hg cg,
      forced_positions hh ch, hT]
  · intro hall k j μ ν
    exact ⟨congrFun (hall k j 2 0) (((),μ),ν),
      fun α => congrFun (hall k j 2 (Pi.single α 1)) (((),μ),ν)⟩

end General

section Arc
open ArcFamily

def xx (p : Arc) : ℂ := geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1)

private theorem inverse_x (p : Arc) :
    (transport p 1)⁻¹ *ᵥ Pi.single 1 (1 : ℝ) = ![0,-p.A,-p.B,0] := by
  have he : transport p 1 *ᵥ ![0,-p.A,-p.B,0] = Pi.single 1 1 := by
    funext i
    fin_cases i <;>
      norm_num [transport, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] <;>
      nlinarith [p.circle]
  have hd : (transport p 1).det ≠ 0 := (realizes_geometry p).step_invertible 0 () 1
  rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

theorem xx_value (p : Arc) : xx p = ((-2 + 2 * p.A : ℝ) : ℂ) := by
  unfold xx
  rw [calibrated_interval (realizes_geometry p) (arc_calibrated p),
    RootVariation.two_original, sub_zero, inverse_x]
  apply congrArg Complex.ofReal
  norm_num [minkowskiInterval, Pi.single_apply]
  nlinarith [p.circle]

theorem xx_injective : Function.Injective xx := by
  intro p q he
  rw [xx_value, xx_value] at he
  have ha : p.A = q.A := by linarith [Complex.ofReal_injective he]
  have hp := p.circle
  rw [ha] at hp
  have hz : (p.B - q.B) * (p.B + q.B) = 0 := by nlinarith [q.circle]
  have hb : p.B = q.B := sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_right (add_pos p.hb q.hb).ne')
  rcases p with ⟨a,b,_,_,_⟩
  rcases q with ⟨c,d,_,_,_⟩
  change a = c at ha
  change b = d at hb
  subst c
  subst d
  rfl

def SameIntervals (p q : Arc) : Prop :=
  ∀ k j L y, geometricIntervalComponents (geometry p) k j L y =
    geometricIntervalComponents (geometry q) k j L y

theorem sameIntervals_iff (p q : Arc) : SameIntervals p q ↔ p = q := by
  constructor
  · intro h
    apply xx_injective
    exact congrFun (h 0 () 2 0) (((),1),1)
  · rintro rfl
    exact fun _ _ _ _ => rfl

theorem single_interval_iff (p q : Arc) : xx p = xx q ↔ SameIntervals p q :=
  xx_injective.eq_iff.trans (sameIntervals_iff p q).symm

/-- The unique supported D033 word in the ordered stationary arc. -/
def temporalWord : (L : ℕ) → Word L
  | 0 => ()
  | L+1 => (temporalWord L,0)

theorem continuation_temporal (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    continuation (parent p) k j L η * pauliLine 0 =
      if η = temporalWord L then pauliLine 0 else 0 := by
  induction L with
  | zero =>
    cases η
    simp [continuation, temporalWord]
  | succ n ih =>
    rcases η with ⟨ξ,μ⟩
    change (recordedBlock (parent p 0 ()) μ * continuation (parent p) k j n ξ) *
      pauliLine 0 = _
    rw [Matrix.mul_assoc, ih]
    have eq : (show Word (n+1) from (ξ,μ)) = temporalWord (n+1) ↔ ξ = temporalWord n ∧ μ = 0 :=
      Prod.mk.injEq .. |>.to_iff
    by_cases h : ξ = temporalWord n
    · rw [ite_eq_left h, ColumnBridge.root_block]
      by_cases hm : μ = 0
      · rw [ite_eq_left hm, ite_eq_left (eq.mpr ⟨h,hm⟩)]
      · rw [ite_eq_right hm, ite_eq_right (fun hw => hm (eq.mp hw).2)]
    · rw [ite_eq_right h, Matrix.mul_zero, ite_eq_right (fun hw => h (eq.mp hw).1)]

private theorem omega_formula (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η ξ : Word L) :
    omegaBlock (parent p) k j L η ξ =
      if η = temporalWord L ∧ ξ = temporalWord L then pauliLine 0 else 0 := by
  have hs : (pauliLine 0)ᴴ = pauliLine 0 := BoundaryV2.pauliLine_selfadjoint 0
  have hi : pauliLine 0 * pauliLine 0 = pauliLine 0 := by simp [pauliLine_product]
  have he : omegaBlock (parent p) k j L η ξ =
      (continuation (parent p) k j L η * pauliLine 0) *
        (continuation (parent p) k j L ξ * pauliLine 0)ᴴ := by
    rw [omegaBlock, Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (pauliLine 0) (pauliLine 0), hi]
  rw [he, continuation_temporal, continuation_temporal]
  by_cases hη : η = temporalWord L <;> by_cases hξ : ξ = temporalWord L <;>
    simp [hη, hξ, hs, hi]

/-- This includes off-diagonal history blocks and the entire window factor. -/
theorem omega_independent (p q : Arc) (k : ℕ) (j : Word k) (L : ℕ) :
    Omega (parent p) k j L = Omega (parent q) k j L := by
  apply Matrix.ext
  rintro ⟨η,a⟩ ⟨ξ,b⟩
  simp only [Omega, omega_formula]

theorem weight_formula (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    historyWeight (parent p) k j L η = if η = temporalWord L then 1 else 0 := by
  have ht : (Matrix.trace (pauliLine 0)).re = 1 := by
    have h := RootVariation.temporal_weight p
    simpa [historyWeight, omega_formula, temporalWord] using h
  by_cases he : η = temporalWord L <;> simp [historyWeight, omega_formula, he, ht]

theorem xx_weight (p : Arc) : historyWeight (parent p) 0 () 2 (((),1),1) = 0 := by
  have hn : (show Word 2 from (((),1),1)) ≠ temporalWord 2 := by decide
  rw [weight_formula, ite_eq_right hn]

private theorem temporal_first (n : ℕ) :
    temporalWord (n+1) = firstWord n 0 (temporalWord n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (temporalWord (n+1), (0 : Fin 4)) = firstWord (n+1) 0 (temporalWord n,0)
    rw [firstWord_succ, ← ih]

theorem temporal_position (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) :
    (geometry p).events k j L (temporalWord L) = (L : ℝ) • (Pi.single 0 1 : EventPoint) := by
  induction L generalizing k with
  | zero =>
    rw [show temporalWord 0 = () from rfl, (realizes_geometry p).origin]
    simp
  | succ n ih =>
    rw [temporal_first n, affine_update (realizes_geometry p),
      (calibrated_iff _).mp (arc_calibrated p) k j 0, ih,
      show (geometry p).transport k j 0 = 1 from rfl, inv_one, Matrix.one_mulVec,
      Nat.cast_succ, add_smul, one_smul]
    exact add_comm _ _

theorem temporal_interval (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) :
    geometricIntervalComponents (geometry p) k j L 0 (temporalWord L) =
      (((L : ℝ)^2 : ℝ) : ℂ) := by
  rw [calibrated_interval (realizes_geometry p) (arc_calibrated p), temporal_position,
    sub_zero]
  norm_num [minkowskiInterval, Pi.single_apply]

theorem on_support (p q : Arc) (k : ℕ) (j : Word k) (L : ℕ) (y : EventPoint) (η : Word L)
    (hp : 0 < historyWeight (parent p) k j L η) :
    geometricIntervalComponents (geometry p) k j L y η =
      geometricIntervalComponents (geometry q) k j L y η := by
  by_cases he : η = temporalWord L
  · subst η
    rw [calibrated_interval (realizes_geometry p) (arc_calibrated p),
      calibrated_interval (realizes_geometry q) (arc_calibrated q),
      temporal_position, temporal_position]
  · rw [weight_formula, ite_eq_right he] at hp
    exact (lt_irrefl _ hp).elim

end Arc
end
end PalomarChallenge.Part9Draft.TwoStepRecovery
