module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Coefficients
public import Solution.ExclusionChain
@[expose] public section

/-!
# A table of columns indexed by the entire history

There need not be a single stationary parameter. The law is local in the
input column at the terminal frame. The hypotheses here do not assert
that every possible choice of columns has a consistent geometry.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {C : Data} {V : ParentDirections} {g : EventRepresentation}

/-- A measured arc column and unitarity fix the parent at that history. -/
private theorem local_parent (h : Fits C V g) (k : ℕ) (j : Word k)
    {p : Arc} (e : C k j = column p) : V k j = parent p k j := by
  apply parent_unique (h.unitary k j) (parent_unitary p k j)
  exact (congrFun (congrFun h.data k) j).trans e

/-- At a history whose column matches an arc, use the recovered parent and ordered
tangent axes. They fix the local transport, defect source and sector support
together, so all three use the same parent. -/
theorem local_transfer (h : Fits C V g) (k : ℕ) (j : Word k)
    {p : Arc} (e : C k j = column p) :
    g.transport k j = transport p ∧
    intrinsicSource V k j = intrinsicSource (parent p) k j ∧
    typeSupport V k j = typeSupport (parent p) k j := by
  have hv := local_parent h k j e
  have hi : g.tangent k j = tangent p := by
    apply LinearMap.ext
    intro v
    rw [h.axes, hv, read_axes, tangent_form]
  refine ⟨?_,?_,?_⟩
  · funext μ
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply h.geometry.tangent_injective k j
    rw [← h.geometry.step_action, hi]
    have hw : childWindow V k j μ = childWindow (parent p) k j μ := by
      rw [childWindow, childWindow, hv]
    rw [hw, ArcFamily.step_action]
  · have hd : windowDefect V k j = windowDefect (parent p) k j := by
      funext μ ν
      simp only [windowDefect, childWindow, hv]
    rw [intrinsicSource, intrinsicSource, hd]
  · rw [typeSupport_source V h.unitary, typeSupport_source (parent p) (parent_unitary p)]
    exact congrArg ParentDerivedActiveResolution.activeSupport (Subtype.ext hv)

/-- In a fitting realization, require only the terminal column of the chosen record
to come from the arc. The equation at that record holds exactly for trace
coefficient one half and source coefficient one. -/
theorem terminal_column_iff (h : Fits C V g) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) {p : Arc}
    (e : C (k+L) (appendWord j L η) = column p) (a κ : ℝ) :
    leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η =
      κ • leafSource V g k j L η ↔ a = 1/2 ∧ κ = 1 := by
  obtain ⟨ht,hs,_⟩ := local_transfer h _ _ e
  have eq : leafSource V g k j L η = leafSource (parent p) g k j L η := by
    rw [leafSource, leafSource, hs]
  rw [eq]
  exact single_record_coefficients p g k j L η (h.geometry.nondegenerate k j L η) ht a κ

/-- Assume the ordered realization fits its table and each column comes from some
arc parameter. The same parent family supplies the field identity, defect sectors
and action tests. Agreement for all positive-weight event probes forces both
coefficients at every label, even if they are allowed to vary by record. -/
theorem variable_joint_law (h : Fits C V g) (hc : ∀ k j, ∃ p : Arc, C k j = column p) :
    FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧
    Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧
    ∀ k j L (a κ : Word L → ℝ),
      (AgreeOnEvents (g.events k j L)
        (fun η => leafRicci g k j L η -
          (a η * leafScalar g k j L η) • leafMetric g k j L η)
        (fun η => κ η • leafSource V g k j L η) ↔
      ∀ η, a η = 1/2 ∧ κ η = 1) := by
  refine ⟨?_,canonical_defect_decomposition V,?_,?_,?_⟩
  · unfold FieldIdentity
    rw [sourceNormalization_eq_one]
    refine ⟨one_ne_zero,?_⟩
    intro k j L η
    obtain ⟨p,e⟩ := hc (k+L) (appendWord j L η)
    simpa only [leafEinstein, one_div, inv_mul_eq_div] using
      (terminal_column_iff h k j L η e (1/2) 1).mpr ⟨rfl,rfl⟩
  · intro k j s hs G
    obtain ⟨p,e⟩ := hc k j
    rw [(local_transfer h k j e).2.2]
    exact Matched.ArcProof.swap_detects p k j s hs G
  · intro k j s hs A
    obtain ⟨p,e⟩ := hc k j
    rw [(local_transfer h k j e).2.2, local_parent h k j e]
    exact Matched.ArcProof.swap_detects_generators p k j s hs A
  · intro k j L a κ
    rw [agreeOnEvents_iff, funext_iff]
    apply forall_congr'
    intro η
    obtain ⟨p,e⟩ := hc (k+L) (appendWord j L η)
    exact terminal_column_iff h k j L η e (a η) (κ η)

end
end PalomarChallenge.Uniqueness
