module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.PriorResults
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.OrderedReading
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- In the original marked Pauli coordinates the arc has one ordered label triple.
The active reflected parent has two positive imaginary entries, so any temporal
partner would give two triples. This separates this pair without a field equation.
It does not assert that an arbitrary state supplies a unique ordered triple. -/
theorem ordered_label_separation (p : Arc) (k : ℕ) (j : Word k) :
    (∃! m : Labels, Identifies (parent p) k j m) ∧
    ¬ (∃! m : Labels, Identifies (RelativePhase.W p) k j m) := by
  refine ⟨labels_unique p k j, ?_⟩
  rintro ⟨m, hm, unique⟩
  have hxy : 0 < (coefficient (RelativePhase.W p k j) 1 2).im := by
    rw [coefficient, RelativePhase.matrix]
    change 0 < (ArcFamily.phase p : ℂ).im
    simpa [ArcFamily.phase] using p.hb
  have hyx : 0 < (coefficient (RelativePhase.W p k j) 2 1).im := by
    rw [coefficient, RelativePhase.matrix]
    change 0 < ((ArcFamily.phase p : ℂ)^2).im
    simp [ArcFamily.phase, pow_two]
    nlinarith [mul_pos p.ha p.hb]
  have left := unique (1,2,m.2.2) ⟨hxy,hm.2⟩
  have right := unique (2,1,m.2.2) ⟨hyx,hm.2⟩
  have bad : (1 : Fin 4) = 2 := congrArg Prod.fst (left.trans right.symm)
  exact (by decide : (1 : Fin 4) ≠ 2) bad

end
end PalomarChallenge.Uniqueness.Joint
