module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.StateHistories
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Coefficients
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Reflection
@[expose] public section

/-!
# The full recorded joint law and the limit of unmarked calibration
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements AdmissionAudit
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.RecordGeometry MeasuredIntervals
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Fix a complete complex recording column from the prescribed arc. A unitary
parent family and an event representation pass the column and ordered reading tests
exactly when they equal the constructed pair. This identifies the pair before
checking a field law. -/
theorem matches_iff (p : Arc) (W : ParentDirections × EventRepresentation) :
    Matches (column p) W ↔ W = (parent p, geometry p) := by
  constructor
  · rintro ⟨hu,hc,hr⟩
    apply Prod.ext
    · funext k j
      exact parent_unique (hu k j) (parent_unitary p k j) (hc k j)
    · exact (reads_iff p W.2).mp hr
  · rintro rfl
    exact ⟨parent_unitary p, fun _ _ => rfl, constructed p⟩

/-- The same arc pair carries the joint witness across all admitted support chains.
-/
theorem arc_on_every_chain (p : Arc) :
    OnEveryChain (parent p) (geometry p) (2 * r p) := by
  obtain ⟨S,q,V,g,rfl,rfl,hs,hd,_,hfull,hdet,hmarks⟩ := (phase_challenge p ℕ).2
  refine ⟨scalar p, ?_, ?_, hd, hfull, hdet, hmarks⟩
  · intro k j
    unfold intrinsicSource sourceCoefficients
    rw [source_value]
    norm_num [Matrix.diagonal_apply] ; ring
  · intro I hI T u b n
    exact ⟨transfer_rules T u b n hs, every_record T u b n⟩

/-- For each column in the arc image there is exactly one pair of parents and
ordered event geometry that matches it. This pair satisfies the joint conclusions
on every admitted chain, and each terminal record forces the trace coefficient to
be one half and the source coefficient to be one. -/
theorem recorded_joint_law : RecordedJointLaw := by
  rintro _ ⟨p,rfl⟩
  constructor
  · exact ⟨(parent p,geometry p), (matches_iff p _).mpr rfl,
      fun W h => (matches_iff p W).mp h⟩
  · intro W h
    rw [(matches_iff p W).mp h]
    constructor
    · change OnEveryChain (parent p) (geometry p) (leafScalar (geometry p) 0 () 0 ())
      erw [ArcFamily.scalar p 0 () 0 ()]
      exact arc_on_every_chain p
    · intro k j L η a κ
      exact single_record_coefficients p (geometry p) k j L η
        ((realizes_geometry p).nondegenerate k j L η) rfl a κ

/-- For a fixed matched column, a candidate tensor passes every source probe iff it
equals the Einstein tensor record by record. A single reduced state need not
separate the labels. -/
theorem recorded_output_iff {p : Arc} {W : ParentDirections × EventRepresentation}
    (h : Matches (column p) W) (k : ℕ) (j : Word k) (L : ℕ)
    (F : Word L → EventMatrix) :
    AgreeOnEvents (W.2.events k j L) F (leafSource W.1 W.2 k j L) ↔
      F = leafEinstein W.2 k j L := by
  rw [agreeOnEvents_iff, (matches_iff p W).mp h]
  have e : leafEinstein (geometry p) k j L = leafSource (parent p) (geometry p) k j L := by
    funext η
    simpa only [sourceNormalization_eq_one, one_smul] using (field p).2 k j L η
  exact iff_of_eq (congrArg (fun G => F = G) e.symm)

/-- Express the measured phase of an arc column by its reciprocal and use the
inverse map to decode it. A pair matches an arc with that reciprocal reading
exactly when it equals the original parent and geometry. This proves invariance
under the change of coordinate. -/
theorem reciprocal_chart_iff (p : Arc) (W : ParentDirections × EventRepresentation) :
    (∃ q : Arc, (phaseReading (column q))⁻¹ = (phaseReading (column p))⁻¹ ∧
      Matches (column q) W) ↔ W = (parent p, geometry p) := by
  constructor
  · rintro ⟨q,he,hq⟩
    have eq : q = p := parameter_of_reading (by simpa using congrArg (fun z : ℂ => z⁻¹) he)
    subst q
    exact (matches_iff p W).mp hq
  · exact fun h => ⟨p, rfl, (matches_iff p W).mpr h⟩

/-- With the decoder fixed, the inverse phase lies outside the positive arc. -/
theorem active_inverse_outside_arc (p q : Arc) :
    (phaseReading (column p))⁻¹ ≠ phaseReading (column q) := by
  rw [phaseReading_column, phaseReading_column]
  have h : (phase p : ℂ)⁻¹ = star (phase p : ℂ) :=
    inv_eq_of_mul_eq_one_right (phase p).property.2
  rw [h]
  intro he
  have hi := congrArg Complex.im he
  norm_num [ArcFamily.phase, Complex.star_def] at hi
  linarith [p.hb, q.hb]

/-- For any arc parameter, reflecting the tangent while retaining the same column
changes the assigned axes. The reflected geometry fails the ordered reading, so
this operation cannot produce a second matching pair for that column. -/
theorem reflection_fails_reading (p : Arc) : ¬ Reads (column p) (reflectedGeometry p) := by
  intro hr
  exact reflected_axes_differ p (congrArg EventRepresentation.tangent
    ((reads_iff p _).mp hr))

/-- Calibration without the ordered axes does not force the coupling sign. -/
theorem unmarked_sign_false : ¬ UnmarkedSign := by
  intro all
  let p := atLevel ⟨1, by constructor <;> norm_num⟩
  exact reflected_not_field p
    (all p (reflectedGeometry p) (reflected_realizes p) (rooted_calibrated _ _))

/-- Fix one arc parent with its canonical defect sectors and detected action. At
every terminal record the original geometry gives the source and the reflected
geometry gives the negative of its corresponding source. Both calculations use the
same parent and sector data. -/
theorem same_sectors_opposite_couplings (p : Arc) :
    CanonicalDefectDecomposition (parent p) ∧ Matched.DetectsAction (parent p) ∧
    ∀ k j L η,
      leafEinstein (geometry p) k j L η = leafSource (parent p) (geometry p) k j L η ∧
      leafEinstein (reflectedGeometry p) k j L η =
        -leafSource (parent p) (reflectedGeometry p) k j L η := by
  have h := (arc_on_every_chain p).2.2.2
  refine ⟨h.1,h.2.2.1,?_⟩
  intro k j L η
  constructor
  · simpa only [sourceNormalization_eq_one, one_smul] using (field p).2 k j L η
  · simpa only [neg_one_smul] using reflected_coupling p k j L η

end
end PalomarChallenge.Uniqueness
