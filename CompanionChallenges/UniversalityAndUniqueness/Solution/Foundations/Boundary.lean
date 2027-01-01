module
public import Solution.ExclusionChain
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# An independent obstruction to existence of the ordered reading

Start with the unchanged comparison on the complete operator space.
The window below is recovered by uniqueness of the lift. We do not
assert that these data arise from the prescribed nonzero-curvature family.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft WindowExhaustion AdmissionAudit
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Any family fitting the ordered reading must have a nonzero imaginary part in
the specified off-diagonal coefficient at every frame. A zero value would collapse
a tangent axis and violate injectivity. This gives a test on the parent before
solving for geometry. -/
theorem axes_need_nonzero_imaginary {C : Data} {V : ParentDirections} {g : EventRepresentation}
    (h : Fits C V g) (k : ℕ) (j : Word k) :
    (OrderedReading.coefficient (V k j) 1 2).im ≠ 0 := by
  intro hz
  have hz' : (Matrix.trace (pauliUnit σx σy * V k j)).im = 0 := by
    rw [matrix_element]
    exact hz
  have h3 : readAxes (V k j) 3 = 0 := by
    simp [readAxes, orderedAxes, hz']
  have he : g.tangent k j (Pi.single 3 1) = g.tangent k j 0 := by
    rw [h.axes, map_zero]
    simp [Pi.single_apply, h3]
  have ht := congrFun (h.geometry.tangent_injective k j he) 3
  norm_num at ht

/-- Lifting the identity window yields the identity comparison. -/
private theorem lift_one (k : ℕ) : PalomarChallenge.liftWindow k 1 = 1 := by
  simp [PalomarChallenge.liftWindow]

/-- The identity comparison preserves every inherited unit but cannot supply the
ordered axes. -/
theorem unchanged_comparison (I : Type) [Infinite I] (S : ℕ → FiniteSupport I)
    (r : ∀ k, SupportAdvance (S k)) (base : (S 0).space = initialSupport I)
    (next : ∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) :
    (∀ k, IsMatrixUnitary (1 : Superoperator (FrameIndex (k+1))) ∧
      WindowExhaustion.Preserves k 1) ∧
    ∃ V : ParentDirections, UnitaryDirections V ∧ AmbientWindowRealization I S V ∧
      (∀ k j, PalomarChallenge.liftWindow k (V k j) = 1) ∧
      (∀ W : ParentDirections, (∀ k j, PalomarChallenge.liftWindow k (W k j) = 1) → W = V) ∧
      ∀ (C : Data) (g : EventRepresentation), ¬ Fits C V g := by
  let V : ParentDirections := fun _ _ => 1
  have hu : UnitaryDirections V := by
    intro k j
    simp [V, IsMatrixUnitary]
  refine ⟨?_,V,hu,every_window S r base next V hu,fun k _ => lift_one k,?_,?_⟩
  · intro k
    simp [IsMatrixUnitary, WindowExhaustion.Preserves]
  · intro W hw
    funext k j
    exact window_injective k ((hw k j).trans (lift_one k).symm)
  · intro C g h
    apply axes_need_nonzero_imaginary h 0 ()
    norm_num [V, OrderedReading.coefficient, Matrix.one_apply]

/-- There exists a growing support chain whose operator space has dimension four to
the power of the grade at every step. Its unitary window family realizes the
identity comparisons in the ambient space, yet every ordered reading fails. The
obstruction persists through all finite grades. -/
theorem admitted_comparison_without_reading :
    ∃ (S : ℕ → FiniteSupport ℕ) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections),
      (S 0).space = initialSupport ℕ ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Module.finrank ℂ (Module.End ℂ (S k).space) = 4^k) ∧
      UnitaryDirections V ∧ AmbientWindowRealization ℕ S V ∧
      (∀ k j, PalomarChallenge.liftWindow k (V k j) = 1) ∧
      ∀ (C : Data) (g : EventRepresentation), ¬ Fits C V g := by
  obtain ⟨V,hu,ha,hl,_,hn⟩ := (unchanged_comparison ℕ (realizedSupports ℕ)
    (realizedAdvances ℕ) (realizedSupports_zero ℕ) (realizedSupports_next ℕ)).2
  exact ⟨realizedSupports ℕ,realizedAdvances ℕ,V,realizedSupports_zero ℕ,
    realizedSupports_next ℕ,fun k => (every_admitted_chain ℕ _ _
      (realizedSupports_zero ℕ) (realizedSupports_next ℕ) k).2,hu,ha,hl,hn⟩

end
end PalomarChallenge.Uniqueness
