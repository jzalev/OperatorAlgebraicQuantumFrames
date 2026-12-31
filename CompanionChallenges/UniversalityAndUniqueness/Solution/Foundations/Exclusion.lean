module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Proofs
@[expose] public section

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- E1–E3. Given unitary inherited comparisons, matching arc columns and
loop consistency, the pair satisfies the field and marked sector tests. Forward
regional sums include zero weight. Conversely, varying the positive joint probe
separates every label even when a single event fibre contains many labels. -/
theorem comparison_exclusion (P : (k : ℕ) → Word k → Arc)
    (M : (k : ℕ) → Word k → Superoperator (FrameIndex (k+1)))
    (hm : ∀ k j, IsMatrixUnitary (M k j) ∧ WindowExhaustion.Preserves k (M k j))
    (hz : ∀ k j, ∃ z : Address k, closedColumn (sampledWindow k (M k j) z) = column (P k j))
    (hl : LoopTest P) :
    let fits := fun W : ParentDirections × EventRepresentation =>
      (∀ k j, M k j = PalomarChallenge.liftWindow k (W.1 k j)) ∧
      Fits (columns W.1) W.1 W.2
    (∃! W, fits W) ∧ ∀ W, fits W →
      W = (rowParents P, rowGeometry P) ∧ FieldIdentity W.1 W.2 ∧
      CanonicalDefectDecomposition W.1 ∧ Matched.DetectsAction W.1 ∧
      Moving.DetectsGenerators W.1 ∧
      ∀ k j L,
        (∀ F : Word L → EventMatrix,
          AgreeOnEvents (W.2.events k j L) F (leafSource W.1 W.2 k j L) ↔
            F = leafEinstein W.2 k j L) ∧
        (∀ m (ρ : Operator (Word L × Copies SourceIndex m)) (U : Set EventPoint) (α β : Fin 4),
          eventNumerator L m ρ (W.2.events k j L) (fun η => (leafEinstein W.2 k j L η α β : ℂ)) U =
          eventNumerator L m ρ (W.2.events k j L) (fun η => (leafSource W.1 W.2 k j L η α β : ℂ)) U) ∧
        (∀ η (a κ : ℝ),
          leafRicci W.2 k j L η - (a * leafScalar W.2 k j L η) • leafMetric W.2 k j L η =
            κ • leafSource W.1 W.2 k j L η ↔ a = 1/2 ∧ κ = 1) ∧
        (∀ a κ : Word L → ℝ,
          AgreeOnEvents (W.2.events k j L)
            (fun η => leafRicci W.2 k j L η -
              (a η * leafScalar W.2 k j L η) • leafMetric W.2 k j L η)
            (fun η => κ η • leafSource W.1 W.2 k j L η) ↔
            ∀ η, a η = 1/2 ∧ κ η = 1) := by
  intro fits
  obtain ⟨hu, hall⟩ := (comparison_joint_iff P M hm hz).2.mp hl
  refine ⟨hu, ?_⟩
  intro W hw
  obtain ⟨he, hf, hd, ha, hg⟩ := hall W hw
  refine ⟨he, hf, hd, ha, hg, ?_⟩
  have hc : ∀ k j, columns W.1 k j = column (P k j) := by
    rw [he]
    exact fun _ _ => rfl
  intro k j L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    have eq : leafEinstein W.2 k j L = leafSource W.1 W.2 k j L := by
      funext η
      simpa only [sourceNormalization_eq_one, one_smul] using hf.2 k j L η
    rw [agreeOnEvents_iff, eq]
  · intro m ρ U α β
    simpa [sourceNormalization_eq_one] using (field_pushforward W.1 W.2 hf k j L m ρ α β).2.1 U
  · intro η a κ
    exact terminal_column_iff hw.2 k j L η (hc _ _) a κ
  · exact (variable_joint_law hw.2 (fun n i => ⟨P n i,hc n i⟩)).2.2.2.2 k j L

end
end PalomarChallenge.Uniqueness
