module
public import Solution.ExclusionChain
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# Nondegeneracy of the ordered axes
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

end
end PalomarChallenge.Uniqueness
