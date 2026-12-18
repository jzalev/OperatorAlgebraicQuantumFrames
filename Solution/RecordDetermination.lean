module
public import Solution.WindowSymmetry
public import Solution.EdgeIntegration
public import Solution.TwoHopCount
public import Solution.MeasurementRecovery
public import Solution.ConditionedClass
public import Solution.AxisRotation
public import Solution.CommonWindow
public import Solution.PositiveProbe
public import Solution.ColumnReading
public import Solution.WindowQuestions
public import Solution.SharpPushforward
public import Solution.PreparedRecord
@[expose] public section

/-!
For each curvature the proof chooses one arc parameter.
The full recording columns and ordered tangent convention determine a unique
representation of the joint spectrum. The older update alone allows another.
The same parent determines its four child actions at every history.
The intrinsic source entry distinguishes different values of the parameter.
A nonzero source entry alone gives no lower bound on a regional particle count.
-/

namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft ArcFamily
open scoped Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- MD C045, G029, G030, G031, G033, G034. Joint realization for every scalar curvature in (0,4]. -/
theorem record_determination :
  (∀ (ι D : Type) [Fintype ι] [Fintype D] [DecidableEq D] (_ : D) (X Y : Matrix (D × WindowIndex) ι ℂ), Submodule.span ℂ (Set.range X.col) = ⊤ →
    let q := fun A : Operator D => Xᴴ * (A ⊗ₖ (1 : WindowOperator)) * X = Yᴴ * (A ⊗ₖ (1 : WindowOperator)) * Y
    ((∀ i, q (E i i)) ∧ q (fun _ _ => 1)) ↔ ∃! W : WindowOperator, IsMatrixUnitary W ∧ ((1 : Operator D) ⊗ₖ W) * X = Y) ∧
  (∀ n (ι : Type) [Fintype ι] [DecidableEq ι] (F : ι → Operator (Word n)) (z : ι → EventPoint) (X : EventQuery n), (∀ a, (F a).PosSemidef) → (∑ a, F a) = 1 →
    (∀ a b, F a * F b = if a = b then F a else 0) → ((∀ i, ∑ a, (z a i : ℂ) • F a = coordinateObservable n X i) ↔
      ∀ M : Set EventPoint, (∑ a, if z a ∈ M then F a else 0) = eventProjection n X M)) ∧
  (∀ U : WindowOperator, IsMatrixUnitary U → ∀ x, RecordGeometry.JointValue U x ↔ ∃! μ : Fin 4, x = Pi.single μ 1) ∧
  (∀ (U : ParentDirections) (a b : EventRepresentation), RealizesGeometry U a → RealizesGeometry U b → a.tangent = b.tangent → (a = b ↔ ∀ k j μ, a.events k j 1 ((),μ) = b.events k j 1 ((),μ))) ∧
  (∃ I : Type, Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧ ∃ (P : Set.Ioc (0 : ℝ) 4 → ParentDirections) (G : Set.Ioc (0 : ℝ) 4 → EventRepresentation),
    (∀ tests : Set (Operator (Fin 4)), (∀ F ∈ tests, Fᴴ = F) → ((∀ a b, (∀ F ∈ tests, MeasurementRecovery.measured (P a) F = MeasurementRecovery.measured (P b) F) →
        ∀ k j L y, geometricIntervalComponents (G a) k j L y = geometricIntervalComponents (G b) k j L y) ↔ ∃ F ∈ tests, ∃ i : Fin 4, i ≠ 2 ∧ F i 2 ≠ 0)) ∧
    (∀ a b k j l i, CommonWindow.reading (P a) k j = CommonWindow.reading (P b) l i → P a = P b ∧ G a = G b) ∧ (∀ a b, rightGram (P a) 0 () 1 2 = rightGram (P b) 0 () 1 2 → G a = G b) ∧
    (∀ a b k j μ, measurementEffect (P a k j) μ = measurementEffect (P b k j) μ) ∧ (∀ a b k j L, Omega (P a) k j L = Omega (P b) k j L) ∧
    ∀ R : ℝ, ∀ (hR : 0 < R) (hmax : R ≤ 4), ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧ RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧ V = P ⟨R,hR,hmax⟩ ∧ g = G ⟨R,hR,hmax⟩ ∧ MeasurementRecovery.Ordered V g ∧
      (∀ tests : Set (Operator (Fin 4)), (∃ F ∈ tests, ∃ i : Fin 4, i ≠ 2 ∧ F i 2 ≠ 0) → ∃! W : ParentDirections × EventRepresentation, MeasurementRecovery.Ordered W.1 W.2 ∧
          RecordGeometry.Spectral W.1 W.2 ∧ RealizesGeometry W.1 W.2 ∧ ∀ F ∈ tests, MeasurementRecovery.measured W.1 F = MeasurementRecovery.measured V F) ∧ RecordGeometry.Spectral V g ∧
      (∃! W : ParentDirections × EventRepresentation, UnitaryDirections W.1 ∧ (∀ k j, closedColumn (W.1 k j) = closedColumn (V k j)) ∧
        RealizesGeometry W.1 W.2 ∧ (∀ k j v, W.2.tangent k j v = ∑ i, (v i : ℂ) • MeasurementRecovery.readAxes (W.1 k j) i) ∧ RecordGeometry.Spectral W.1 W.2) ∧ (∃ h : EventRepresentation, h.tangent = g.tangent ∧ h.transport = g.transport ∧
        RealizesStartingRules I S r V h ∧ (∀ k j L η, leafScalar h k j L η = R) ∧ g.events 0 () 2 (((),0),3) = g.events 0 () 2 (((),3),0) ∧ h.events 0 () 2 (((),0),3) ≠ h.events 0 () 2 (((),3),0) ∧
        historyWeight V 0 () 1 ((),0) = 1 ∧ geometricIntervalComponents g 0 () 1 0 ((),0) = 1 ∧ geometricIntervalComponents h 0 () 1 0 ((),0) = 4) ∧
      (∃ u : EventRepresentation, RealizesStartingRules I S r V u ∧ RecordGeometry.Spectral V u ∧
        (∀ k j μ, u.events k j 1 ((),μ) = g.events k j 1 ((),μ)) ∧ (∀ k j L η, leafScalar u k j L η = leafScalar g k j L η) ∧
        u.tangent ≠ g.tangent ∧ geometricIntervalComponents u 0 () 2 0 (((),1),1) ≠ geometricIntervalComponents g 0 () 2 0 (((),1),1)) ∧
      (∀ k j, R^2 = CommonWindow.reading V k j * (8 - CommonWindow.reading V k j)) ∧
      (∃! s : Fin 4, CommonWindow.Partner V s ∧ ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M) ∧
      (∀ k j, Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12) ∧ (∀ k j, (intrinsicSource V k j 0 0)^2 = ∑ c : TypeAt V k j, CommonWindow.weight V k j c) ∧
      (∀ k j, ∃! c : TypeAt V k j, 0 < CommonWindow.weight V k j c) ∧ (∀ h ell k j L m, 0 < m → jointState V h ell k j L m = 0) ∧
      (∀ h ell (c : TypeAt V h ell) k j L m x M, regionalValue V h ell c k j L m x M = 0) ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by
  refine ⟨fun _ _ _ _ _ d X Y hx => WindowExhaustion.tensor_response_questions_only d X Y hx,
    fun _ _ _ _ F z X hp ht ho => SharpPushforward.projective_iff (F := F) (z := z) (X := X) ⟨hp,ht⟩ ho,
    fun _ hu x => RecordGeometry.joint_values hu x, fun _ _ _ ha hb hi => RecordGeometry.one_step_complete ha hb hi, ⟨ℕ, inferInstance⟩, ?_⟩
  intro I hI
  refine ⟨ambient_infinite_dimension I, (fun c => parent (atLevel c)), (fun c => geometry (atLevel c)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tests herm
    exact MeasurementRecovery.level_criterion tests herm
  · intro a b k j l i he
    exact CommonWindow.from_reading (MeasurementRecovery.ordered_level a)
      (MeasurementRecovery.ordered_level b) (CommonWindow.arc_spectral _)
      (CommonWindow.arc_spectral _) (realizes_geometry _) (realizes_geometry _) he
  · intro a b h
    exact congrArg geometry (GramRecovery.arc_of_xy (p := atLevel a) (q := atLevel b) h)
  · intro a b
    exact CoherentRecords.effects_equal_at (atLevel a) (atLevel b)
  · intro a b
    exact TwoStepRecovery.omega_independent (atLevel a) (atLevel b)
  intro R hR hmax
  let c : Level := ⟨R, hR, hmax⟩
  obtain ⟨_, S, r, V, g, hV, hg, hr, hdec, ha, hd, hfaith, hm⟩ :=
    phase_challenge (atLevel c) I
  subst V
  subst g
  obtain ⟨halt,hsame,hdiff⟩ := RootVariation.alternative (atLevel c) hr
  have hscalar : ∀ k j L η, leafScalar (RootVariation.changed (atLevel c)) k j L η = R := by
    intro k j L η
    exact (hsame k j L η).trans (invariant c k j L η)
  obtain ⟨u,hu,hcu,ut,us,ui,ux⟩ := AxisRotation.ambiguity (atLevel c) hr
  refine ⟨S, r, parent (atLevel c), geometry (atLevel c), invariant c, ?_, hr, hdec,
    ha, hd, hfaith, rfl, rfl, MeasurementRecovery.ordered_level c,
    CommonWindow.spectral_tests c, CommonWindow.arc_spectral _, MeasurementRecovery.unique_column_reading _, ⟨RootVariation.changed (atLevel c), rfl, rfl, halt, hscalar, hdiff⟩,
    ⟨u,hu,(RecordGeometry.spectral_iff (parent_unitary _) u).mpr hcu,ut,us,ui,ux⟩,
    CommonWindow.reading_level c, CommonWindow.selected_comparison _,
    fun k j => level_typeAt_count k j c, CommonWindow.source_sectors _,
    CommonWindow.source_sector_unique _, EmptyCompression.joint_zero _,
    EmptyCompression.regional_zero_all _, hm⟩
  intro k j
  unfold intrinsicSource sourceCoefficients
  rw [ArcFamily.source_value]
  norm_num [Matrix.diagonal_apply]
  have e : 2 * ArcFamily.r (atLevel c) = R := parameter c
  linarith

end
end PalomarChallenge.GaugeStatements
