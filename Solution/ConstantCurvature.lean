module
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# Constant scalar curvature for the implemented source

The positive range theorem and the source contraction come from WindowRigidity.
The comparison of support chains comes from AdmissibleBootstrap.

The sign uses the actual oriented source of Solution.JointBase. The zero case
uses the uniqueness of the coefficient of the scalar term in G028(d).
It excludes an identically zero scalar under the full starting rules. It says
nothing against a zero scalar at a single event, a vacuum model with different
rules, or a geometry with nonzero curvature tensor and zero scalar.
-/
namespace PalomarChallenge.Part9Draft.Necessity
open Part8Draft Part10Draft GaugeStatements AdmissionAudit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A contraction and the three nonnegative spatial source entries fix
the sign already at the empty continuation of any parent. -/
theorem scalar_sign (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (hf : FieldIdentity V g) (k : ℕ) (j : Word k) :
    let T := intrinsicSource V k j
    leafScalar g k j 0 () = 2 * (T 1 1 + T 2 2 + T 3 3) ∧
    0 ≤ leafScalar g k j 0 () := by
  intro T
  have ht := source_tt_of_scalar V g hg hf k j _ rfl
  obtain ⟨_,hpos,hsum⟩ := source_structure V k j
  have h : leafScalar g k j 0 () = 2 * (T 1 1 + T 2 2 + T 3 3) := by
    dsimp only [T]
    linarith only [hsum,ht]
  refine ⟨h, ?_⟩
  rw [h]
  exact mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (hpos 1 (by decide)) (hpos 2 (by decide))) (hpos 3 (by decide)))

/-- If the scalar vanished everywhere, the same equation would also
hold with coefficient zero. This contradicts coefficient uniqueness. -/
theorem scalar_not_identically_zero (I : Type) [Infinite I]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (V : ParentDirections) (g : EventRepresentation)
    (hs : RealizesStartingRules I S r V g) :
    ¬ ∀ k j L η, leafScalar g k j L η = 0 := by
  intro hz
  obtain ⟨_,_,_,_,_,_,_,_,hu,_⟩ := hs
  have he := (hu (1/2) 1).mpr ⟨rfl,rfl⟩
  have bad : (0 : ℝ) = 1/2 := by
    refine ((hu 0 1).mp ?_).1
    intro k j L η
    simpa only [hz k j L η, mul_zero] using he k j L η
  norm_num at bad

/-- Necessity needs neither a positivity premise nor a prescribed tt entry. -/
theorem starting_rules_range (I : Type) [Infinite I]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (V : ParentDirections) (g : EventRepresentation) (R : ℝ)
    (hs : RealizesStartingRules I S r V g)
    (hr : ∀ k j L η, leafScalar g k j L η = R) :
    R ∈ Set.Ioc (0:ℝ) 4 := by
  have nn : 0 ≤ R := by
    obtain ⟨_,_,_,_,_,hg,hf,_⟩ := hs
    exact (scalar_sign V g hg hf 0 ()).2.trans_eq (hr 0 () 0 ())
  have hp : 0 < R := lt_of_le_of_ne nn (by
    intro h
    exact scalar_not_identically_zero I S r V g hs
      (fun k j L η => (hr k j L η).trans h.symm))
  exact ⟨hp,(starting_rules_consequences I S r V g R hp hs hr).1⟩

/-- Characterization over all real constants for the joint obligation. -/
theorem joint_constant_range (I : Type) [Infinite I] (R : ℝ) :
    JointRealizationAt I R ↔ R ∈ Set.Ioc (0:ℝ) 4 := by
  constructor
  · rintro ⟨S,r,V,g,hr,_,hs,_⟩
    exact starting_rules_range I S r V g R hs hr
  · intro h
    exact ((joint_positive_range I R).mpr h).2

/-- At each admissible level the very same window family and event
representation work simultaneously on every admitted support chain. -/
theorem constant_range_every_chain (R : ℝ) :
    (∃ V g, OnEveryChain V g R) ↔ R ∈ Set.Ioc (0:ℝ) 4 := by
  rw [← one_iff_every_chain ℕ R]
  exact joint_constant_range ℕ R

end
end PalomarChallenge.Part9Draft.Necessity
