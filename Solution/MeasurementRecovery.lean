module
public import Solution.CoherentRecords
public import Solution.GramRecovery
public import Solution.TwoStepRecovery
@[expose] public section

/-!
# Independent tests and labelled intervals
The same fixed tests are applied at both parameters before comparing events.
The family uses the ordered tangent and the unit one-hop rule of ArcFamily.
The probability calculation uses a separate input preparation.

Ordered fixes the phase arc and the tangent axes. For this family,
a self-adjoint test separates all labelled intervals exactly when it
couples the y branch to a different branch. A set of tests suffices
when it contains such a test. The outcome effects alone agree throughout
the family. RootVariation and TwoHopCount exhibit the freedom left by
the update rule alone, including the change from fifteen to sixteen
distinct events among the sixteen two-step histories.
-/

namespace PalomarChallenge.Part9Draft.MeasurementRecovery
open Part8Draft ArcFamily CoherentRecords TwoStepRecovery
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def measured (V : ParentDirections) (F : Operator (Fin 4)) : WindowOperator :=
  (closedColumn (V 0 ()))ᴴ * (F ⊗ₖ (1 : WindowOperator)) * closedColumn (V 0 ())

def pauliUnit (i j : Fin 4) : WindowOperator :=
  ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft j)ᴴ * pauliLine j)

/-- The four indices are Pauli labels. Their definitions also make the
shared formal statement independent of compiler-generated numeral proofs. -/
abbrev σt : Fin 4 := (Fin.last 0).castSucc.castSucc.castSucc
abbrev σx : Fin 4 := (Fin.last 1).castSucc.castSucc
abbrev σy : Fin 4 := (Fin.last 2).castSucc
abbrev σz : Fin 4 := Fin.last 3

def orderedAxes (a b : ℝ) : Fin 4 → WindowOperator :=
  ![pauliLine σt, pauliUnit σt σz + pauliUnit σz σt, (-Complex.I) • pauliUnit σt σz + Complex.I • pauliUnit σz σt,
    (-1/(b : ℂ)) • pauliLine σt + ((a : ℂ)/b) • pauliLine σz]

def Ordered (V : ParentDirections) (g : EventRepresentation) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ a^2 + b^2 = 1 ∧ ∀ k j,
    V k j = pauliLine σt + pauliUnit σx σy + ((a : ℂ) + b * Complex.I) • pauliUnit σy σx + pauliLine σz ∧
    ∀ v : EventPoint, g.tangent k j v = ∑ i, (v i : ℂ) • orderedAxes a b i

theorem pauliUnit_entry (i j : Fin 4) :
    markedPauliCoordinates (pauliUnit i j) = Matrix.single i j 1 := by
  rw [pauliUnit, map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
    ColumnBridge.orientation, ColumnBridge.orientation, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, one_mul]

theorem axes_entry (p : Arc) (i : Fin 4) :
    markedPauliCoordinates (orderedAxes p.A p.B i) = tangentPauli p i := by
  fin_cases i <;>
    simp [orderedAxes, show σt = 0 from rfl, show σz = 3 from rfl, tangentPauli, map_add, map_smul, pauliUnit_entry, ColumnBridge.line_pauli] <;>
    ext x y <;> fin_cases x <;> fin_cases y <;>
    norm_num [tangentX, tangentY, Matrix.single_apply, Matrix.diagonal_apply, Matrix.smul_apply]

theorem parent_form (p : Arc) (k : ℕ) (j : Word k) :
    parent p k j = pauliLine 0 + pauliUnit 1 2 +
      ((p.A : ℂ) + p.B * Complex.I) • pauliUnit 2 1 + pauliLine 3 := by
  change parent p 0 () = _
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (parent p 0 ()) =
    markedPauliCoordinates (pauliLine 0 + pauliUnit 1 2 +
      ((p.A : ℂ) + p.B * Complex.I) • pauliUnit 2 1 + pauliLine 3)
  simp only [ColumnBridge.parent_pauli, map_add, map_smul, ColumnBridge.line_pauli, pauliUnit_entry]
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [ColumnBridge.swap, phase, Matrix.single_apply, Matrix.smul_apply]

theorem tangent_form (p : Arc) (v : EventPoint) :
    tangent p v = ∑ i, (v i : ℂ) • orderedAxes p.A p.B i := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (markedPauliCoordinates.symm (tangentInPauli p v)) =
    markedPauliCoordinates (∑ i, (v i : ℂ) • orderedAxes p.A p.B i)
  rw [StarAlgEquiv.apply_symm_apply]
  simp only [map_sum, map_smul, axes_entry p]
  change (∑ i, (v i : ℝ) • tangentPauli p i) = _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem ordered_level (c : Level) :
    Ordered (parent (atLevel c)) (geometry (atLevel c)) := by
  let p := atLevel c
  refine ⟨p.A,p.B,p.hb,?_,p.circle,fun k j => ⟨parent_form p k j,tangent_form p⟩⟩
  change (plusRoot c - minusRoot c)/2 ≤ (plusRoot c + minusRoot c)/2
  have h : 0 ≤ minusRoot c := Real.sqrt_nonneg _
  linarith

/-- The ordered convention fixes the embedding from the same two coefficients
as the parent. It does not prescribe any positions or transport matrices. -/
theorem ordered_parameter {V : ParentDirections} {g : EventRepresentation}
    (ho : Ordered V g) :
    ∃ p : Arc, V = parent p ∧ g.tangent = (fun _ _ => tangent p) := by
  obtain ⟨a,b,hb,hab,hu,h⟩ := ho
  let p : Arc := ⟨a,b,lt_of_lt_of_le hb hab,hb,hu⟩
  refine ⟨p,?_,?_⟩
  · funext k j
    exact (h k j).1.trans (parent_form p k j).symm
  · funext k j
    apply LinearMap.ext
    intro v
    exact ((h k j).2 v).trans (tangent_form p v).symm

/-- Pairwise uniqueness without supplying a level, a parameter, any event
coordinates or a previously chosen tangent map as measurement data. -/
theorem pair_from_tests {tests : Set Test} (hc : Couples tests)
    {U V : ParentDirections} {g h : EventRepresentation}
    (og : Ordered U g) (oh : Ordered V h)
    (cg : RecordGeometry.Calibrated g) (ch : RecordGeometry.Calibrated h)
    (hg : RealizesGeometry U g) (hh : RealizesGeometry V h)
    (hd : ∀ F ∈ tests, measured U F = measured V F) : U = V ∧ g = h := by
  obtain ⟨p,hp,hi⟩ := ordered_parameter og
  obtain ⟨q,hq,hj⟩ := ordered_parameter oh
  subst U
  subst V
  have he : p = q := recovers (p := p) (q := q) hc hd
  subst q
  exact ⟨rfl,RecordGeometry.representation_unique hg hh (hi.trans hj.symm) cg ch⟩

/-- Hold the state and the record observable fixed. All regions, including
zero-weight regions, have identical pushforward weights and numerators. -/
theorem pushforward_from_records {tests : Set Test} (hc : Couples tests)
    {U V : ParentDirections} {g h : EventRepresentation}
    (og : Ordered U g) (oh : Ordered V h)
    (cg : RecordGeometry.Calibrated g) (ch : RecordGeometry.Calibrated h)
    (hg : RealizesGeometry U g) (hh : RealizesGeometry V h)
    (hd : ∀ F ∈ tests, measured U F = measured V F)
    (k : ℕ) (j : Word k) (L m : ℕ) (ρ : Operator (Word L × Copies SourceIndex m))
    (o : Word L → ℂ) (M : Set EventPoint) :
    eventWeight L m ρ (g.events k j L) M = eventWeight L m ρ (h.events k j L) M ∧
    eventNumerator L m ρ (g.events k j L) o M = eventNumerator L m ρ (h.events k j L) o M := by
  have he := (pair_from_tests hc og oh cg ch hg hh hd).2
  subst h
  exact ⟨rfl,rfl⟩

/-- Competing representations supply neither the parameter nor an equality
of tangent maps. The tests, convention, calibration and geometry rules suffice. -/
theorem unique_from_tests (c : Level) (tests : Set Test) (hc : Couples tests) :
    ∃! W : ParentDirections × EventRepresentation, Ordered W.1 W.2 ∧
      RecordGeometry.Calibrated W.2 ∧ RealizesGeometry W.1 W.2 ∧
      ∀ F ∈ tests, measured W.1 F = measured (parent (atLevel c)) F := by
  refine ⟨(parent (atLevel c),geometry (atLevel c)), ⟨ordered_level c,
    RecordGeometry.arc_calibrated _,realizes_geometry _,fun _ _ => rfl⟩,?_⟩
  rintro ⟨U,g⟩ ⟨ho,hcal,hg,hd⟩
  have eq := pair_from_tests (U := U) (g := g) hc ho (ordered_level c) hcal
    (RecordGeometry.arc_calibrated _) hg (realizes_geometry _) hd
  exact Prod.ext eq.1 eq.2

theorem measured_arc (p : Arc) (F : Test) :
    measured (parent p) F = ColumnBridge.pullback p F := rfl

/-- The criterion holds over the entire positive quadrant, including both
parameters at the same nonmaximal scalar curvature. -/
theorem interval_criterion (tests : Set Test) (herm : ∀ F ∈ tests, Fᴴ = F) :
    (∀ p q : Arc, DataEqual tests p q → SameIntervals p q) ↔ Couples tests := by
  constructor
  · intro hi
    apply (separates_iff tests herm).mp
    exact fun p q hd => (sameIntervals_iff p q).mp (hi p q hd)
  · intro hc p q hd
    exact (sameIntervals_iff p q).mpr (recovers hc hd)

/-- The selected witnesses at prescribed scalar levels form a subfamily.
Necessity on this smaller family needs two different levels. -/
theorem level_criterion (tests : Set Test) (herm : ∀ F ∈ tests, Fᴴ = F) :
    (∀ a b : Level, (∀ F ∈ tests, measured (parent (atLevel a)) F =
      measured (parent (atLevel b)) F) → SameIntervals (atLevel a) (atLevel b)) ↔
      Couples tests := by
  constructor
  · intro hi
    by_contra hc
    let a : Level := ⟨1, by norm_num [Set.mem_Ioc]⟩
    let b : Level := ⟨4, by norm_num [Set.mem_Ioc]⟩
    have hd := (data_iff tests herm (atLevel a) (atLevel b)).mpr (Or.inr hc)
    have e := (sameIntervals_iff _ _).mp (hi a b hd)
    have z : a.val = b.val :=
      (parameter a).symm.trans ((congrArg (fun p : Arc => 2 * r p) e).trans (parameter b))
    norm_num [a,b] at z
  · intro hc a b hd
    exact (interval_criterion tests herm).mpr hc (atLevel a) (atLevel b) hd

theorem xx_from_probe (p : Arc) :
    xx p = ((4 * probeWeight p - 4 : ℝ) : ℂ) := by
  rw [xx_value, probe_value]
  apply congrArg Complex.ofReal
  ring

theorem probe_intervals_iff (p q : Arc) :
    probeWeight p = probeWeight q ↔ SameIntervals p q := by
  rw [sameIntervals_iff]
  exact probeWeight_injective.eq_iff

def inferredScalar (w : ℝ) : ℝ := 8 * (2*w - 1) * Real.sqrt (1 - (2*w - 1)^2)

theorem probe_scalar (p : Arc) : inferredScalar (probeWeight p) = 2 * r p := by
  have ha : 2 * probeWeight p - 1 = p.A := by rw [probe_value]; ring
  have hb : 1 - p.A^2 = p.B^2 := by linarith [p.circle]
  rw [inferredScalar, ha, hb, Real.sqrt_sq p.hb.le, r]
  ring

theorem inferred_curvature (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry p) k j L η = inferredScalar (probeWeight p) :=
  (scalar p k j L η).trans (probe_scalar p).symm

/-- This counts active Gram rows. It makes no assertion about particle occupation. -/
theorem inferred_rows (p : Arc) :
    (activeRows p).card = if inferredScalar (probeWeight p) = 4 then 10 else 12 := by
  rw [probe_scalar]
  exact ArcFamily.count p

/-- Equal C028 effects and even equal D033 history operators can coexist
with different scalar curvatures and different labelled interval tables. -/
theorem effects_obstruction :
    ∃ p q : Arc,
      (∀ k j μ, measurementEffect (parent p k j) μ = measurementEffect (parent q k j) μ) ∧
      (∀ k j L, Omega (parent p) k j L = Omega (parent q) k j L) ∧
      leafScalar (geometry p) 0 () 1 ((),0) ≠ leafScalar (geometry q) 0 () 1 ((),0) ∧
      xx p ≠ xx q ∧ historyWeight (parent p) 0 () 2 (((),1),1) = 0 ∧
      historyWeight (parent q) 0 () 2 (((),1),1) = 0 := by
  let p : Arc := ⟨4/5,3/5,by norm_num,by norm_num,by norm_num⟩
  let q : Arc := ⟨12/13,5/13,by norm_num,by norm_num,by norm_num⟩
  refine ⟨p,q,effects_equal_at p q,omega_independent p q,?_,?_,xx_weight p,xx_weight q⟩
  · rw [scalar, scalar]
    norm_num [p,q,r]
  · intro e
    have ha := congrArg Arc.A (xx_injective e)
    norm_num [p,q] at ha

end
end PalomarChallenge.Part9Draft.MeasurementRecovery
