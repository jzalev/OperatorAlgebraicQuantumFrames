module
public import Solution.WindowSymmetry
public import Solution.EventDetermination
@[expose] public section

/-!
A prescribed scalar curvature fixes the parameter of the parent window.
The same parent determines its four child actions at every history.
The intrinsic source entry distinguishes different values of the parameter.
The same family realizes the unit Pauli readings, transport and conditional
event equation of S.III. For the prescribed D033 input, the joint carrier
operator vanishes for m ≥ 1. Every regional count is zero, including at
m = 0 where the number operator is the empty sum. The nonzero source
entry and these counts are evaluated on the same windows.
-/

namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft ArcFamily
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- MD C045, G029, G030, G031, G033, G034. Joint realization for every scalar curvature in (0,4]. -/
theorem palomar_challenge : (∃ I : Type, Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧
    ∀ R : ℝ, 0 < R → R ≤ 4 → ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      DeterminesEvents V g ∧
      (∀ h ell k j L m, 0 < m → jointState V h ell k j L m = 0) ∧
      (∀ h ell (c : TypeAt V h ell) k j L m x M, regionalValue V h ell c k j L m x M = 0) ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by
  refine ⟨⟨ℕ, inferInstance⟩, ?_⟩
  intro I hI
  refine ⟨ambient_infinite_dimension I, ?_⟩
  intro R hR hmax
  let c : Level := ⟨R, hR, hmax⟩
  obtain ⟨_, S, r, V, g, hV, hg, hr, hdec, ha, hd, hfaith, hm⟩ :=
    phase_challenge (atLevel c) I
  subst V
  subst g
  refine ⟨S, r, parent (atLevel c), geometry (atLevel c), invariant c, ?_, hr, hdec, ha, hd, hfaith,
    determination_for_arc (atLevel c) hr.2.2.2.2.2.2.1,
    EmptyCompression.joint_zero (atLevel c), EmptyCompression.regional_zero_all (atLevel c), hm⟩
  intro k j
  unfold intrinsicSource sourceCoefficients
  rw [ArcFamily.source_value]
  norm_num [Matrix.diagonal_apply]
  have e : 2 * ArcFamily.r (atLevel c) = R := parameter c
  linarith

end
end PalomarChallenge.GaugeStatements
