module
public import Solution.WindowSymmetry
public import Solution.EventDetermination
public import Solution.MeasuredIntervals
public import Solution.ChildReading
public import PartV6CouplingEvaluationCases
public import Solution.AdmissibleBootstrap
public import Solution.WindowExhaustion
public import Solution.WindowRigidity
public import Solution.SectorIdentity
public import Solution.MeasurementRecovery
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

/-!
## From tree distance to event coordinates and particle counts

### Local displacements and transported intervals · S.III.3(ii, vi)

In Solution/FrameReadings.lean, `PalomarChallenge.FrameReadings` proves
that the four changes in tree distance identify the first outcome of
a continuation. `indicator_spectrum` relates the resulting indicators
to the eigenvalues of the measurement effects. `reading_iff_tree` gives
the precise condition under which the local coordinate readings agree
with those indicators. `continuation_reading` expresses the rest of the
continuation in the initial frame by inverse transport. With the same
coherent recording columns and both readings specified by `Fits`,
`intervals_from_data` gives equality of the labelled squared intervals.

### Tree distance of a particle selected at an event · S.V.4(iv)

In `PartVParticleTreeDistance`, `covariant_distance_difference` compares
the distance observable of one occurrence in successive frames.
`represented_increment_square` shows that the squared change is the
identity. `event_selected_particle_unit_change` proves that its second
moment, weighted by the regional count operator, equals the regional
expectation even when the occurrences are correlated.

### Particle contributions in event space · S.V.4(i–v), S.V.5(iii)

`PartVRegionalCount.value_leaf_sum` sums the contributions of all
histories selected by an event region. Given the Pauli–Fourier event
coordinates in the two frames, `PartVParticleEventUpdate` resolves the
updated density into event blocks in `generated_particle_density` and
recovers each sector count at the receiving event in
`generated_particle_count`, including the cross terms.
`generated_coordinate_change` gives the coordinate difference on each
block. S.V.7 separately treats first arrival at the local origin.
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
  refine ⟨S, r, parent (atLevel c), geometry (atLevel c), invariant c, ?_, hr, hdec, ha, hd, hfaith, hm⟩
  intro k j
  unfold intrinsicSource sourceCoefficients
  rw [ArcFamily.source_value]
  norm_num [Matrix.diagonal_apply]
  have e : 2 * ArcFamily.r (atLevel c) = R := parameter c
  linarith

open scoped Kronecker in
/-- G029, D032 and S.III.3(ii,vi). Use the same witnesses as the joint proof.
The constructed geometry reconstructs each labelled child by the trace
calculation. For these windows and ordered tangent axes, reconstruction
characterizes that geometry at every continuation length. No positivity
of a history weight is required. This is a separate conclusion about
the construction, not a uniqueness assertion for unlabelled geometries. -/
theorem joint_child_recovery (I : Type) [Infinite I] (R : ℝ) (hR : 0 < R) (hmax : R ≤ 4) :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      (∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M) ∧
      ∀ h : EventRepresentation, RealizesGeometry V h → h.tangent = g.tangent →
        ((∀ k j μ, Q k j ⊗ₖ pauliCarrier (h.events k j 1 ((),μ)) = Q (k+1) (j,μ)) ↔ h = g) := by
  let c : Level := ⟨R, hR, hmax⟩
  obtain ⟨_, S, r, V, g, hV, hg, hr, hdec, ha, hd, hfaith, hm⟩ :=
    phase_challenge (atLevel c) I
  subst V
  subst g
  refine ⟨S, r, parent (atLevel c), geometry (atLevel c), invariant c, ?_, hr, hdec,
    ha, hd, hfaith, hm, ?_⟩
  · intro k j
    unfold intrinsicSource sourceCoefficients
    rw [ArcFamily.source_value]
    norm_num [Matrix.diagonal_apply]
    have e : 2 * ArcFamily.r (atLevel c) = R := parameter c
    linarith
  · intro h hh axes
    constructor
    · intro children
      exact ChildReading.unique_for_children hh (realizes_geometry (atLevel c)) axes
        children (ChildReading.reconstructs (atLevel c))
    · rintro rfl
      exact ChildReading.reconstructs (atLevel c)

end
end PalomarChallenge.GaugeStatements

/-! ## Sector contributions to the intrinsic source -/

namespace PalomarChallenge.Examples
open Part8Draft Part9Draft Part9Draft.MeasurementRecovery GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
open Part9Draft.ArcFamily
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def arcWindow (a b : ℝ) : ParentDirections := fun _ _ =>
  pauliLine 0 + pauliUnit 1 2 + ((a : ℂ) + b * Complex.I) • pauliUnit 2 1 + pauliLine 3
def response (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :=
  (hsLength (act c.val (act (windowDefect V k j 1 2) (pauliUnit 0 3))))^2

private theorem as_parent (p : Arc) : arcWindow p.A p.B = parent p := by
  funext k j
  exact (parent_form p k j).symm

open scoped Kronecker in
/-- G025–G029 and S.III.2–3. For the very same ordered family used in
phase_challenge, the event coordinates recover the child operators of
D032. The four effect equalities follow from that reconstruction.
DeterminesEvents compares all continuations with equal coherent columns
and both readings of EventReading. Its regional pushforward sums every
history in the region. Its pointwise conditional value requires positive
event weight. -/
theorem measured_event_recovery (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a^2+b^2=1) :
    let V := arcWindow a b
    ∃ g, UnitaryDirections V ∧ RealizesGeometry V g ∧ FieldIdentity V g ∧
      DeterminesEvents V g ∧
      ∀ k j μ, Q k j ⊗ₖ pauliCarrier (g.events k j 1 ((),μ)) = Q (k+1) (j,μ) := by
  let p : Arc := ⟨a,b,ha,hb,h⟩
  have he : arcWindow a b = parent p := as_parent p
  rw [he]
  have children := ChildReading.reconstructs p
  have recovery := determination_for_arc p (field p)
  refine ⟨geometry p, parent_unitary p, realizes_geometry p, field p,
    ⟨⟨?_, recovery.1.2⟩, recovery.2⟩, children⟩
  intro k j
  exact (child_reading_iff k j (parent p k j) (parent_unitary p k j)
    (fun μ => (geometry p).events k j 1 ((),μ))).mp (children k j)

private theorem as_contribution : response = SectorIdentity.contribution := by
  have hu : pauliUnit 0 3 = SectorIdentity.temporalZ := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (pauliUnit 0 3) = markedPauliCoordinates SectorIdentity.temporalZ
    rw [pauliUnit_entry, SectorIdentity.temporalZ, StarAlgEquiv.apply_symm_apply]
    rfl
  unfold response SectorIdentity.contribution SectorIdentity.excitation
  rw [hu]

/-- G028 and S.IV.2. On the positive phase arc the same windows give the event reduction and the sector resolution of the squared temporal source. -/
theorem source_sector_identity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a^2+b^2=1) :
  let V := arcWindow a b
  ∃ g, RealizesGeometry V g ∧ FieldIdentity V g ∧ DeterminesEvents V g ∧ ∀ k j L (η : Word L),
    let s := ∑ c : TypeAt V k j, response V k j c
    (intrinsicSource V k j 0 0)^2 = s ∧ s = (leafScalar g k j L η)^2/4 ∧ 0 < s := by
  let p : Arc := ⟨a,b,ha,hb,h⟩
  have he : arcWindow a b = parent p := as_parent p
  rw [he, as_contribution]
  exact ⟨geometry p, realizes_geometry p, field p, determination_for_arc p (field p), SectorIdentity.source_sector_identity p⟩

/-- For this excitation exactly one sector contributes. Its squared response is distinct from a particle occupation probability. -/
theorem unique_contributor (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a^2+b^2=1) (k : ℕ) (j : Word k) :
  ∃! c : TypeAt (arcWindow a b) k j, 0 < response (arcWindow a b) k j c := by
  let p : Arc := ⟨a,b,ha,hb,h⟩
  have he : arcWindow a b = parent p := as_parent p
  rw [he, as_contribution]
  exact SectorIdentity.unique_contributor p k j

/-! ## Ordered products on a central sector -/

/-- S.V.5(vi). For the actual plaquettes of one parent the projected product agrees with the full product on each central sector, including the retained sectors. -/
theorem actual_type_dyson (V : ParentDirections) (k : ℕ) (j : Word k) (P : SourceOperator)
    (h : IsCentralProjection (typeAlgebra V k j) P) (ps : List {q : Fin 4 × Fin 4 // q.1 < q.2}) :
  let U := ps.map fun q => barred (windowPlaquette V k j q.val.1 q.val.2)
  (U.map fun A => 1 + P*(A-1)*P).prod * P = U.prod * P := by
  intro U
  have horder (xs : List SourceOperator) : PartVInteractionSequence.ordered xs = xs.prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [PartVInteractionSequence.ordered, List.prod_cons, ih]
  have hc : ∀ A ∈ U, Commute A P := by
    intro A hA
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hA
    exact (h.2.2 _ (StarAlgebra.mem_adjoin_of_mem ℂ
      ⟨q.val.1,q.val.2,q.property,Or.inr (Or.inr rfl)⟩)).symm
  rw [← horder, ← horder]
  exact PartVProjectedDyson.ordered_projected_on_reducing_support P h.2.1.2 U hc

/-! ## Partner measurements and sector transport -/

/-- S.V.3(v). With R the selected incoming block, U the branch comparison and A the
partner observable, the unnormalized trace includes the weight of arrival at the
zero event. The identity holds for all matrices, including mixed joint states. -/
theorem partner_at_origin (L m : ℕ) (x : EventQuery L)
    (R U A : Operator (Word L × Copies SourceIndex m)) :
  let P := Part9Draft.recordLift L m (eventProjection L x {0})
  (P * adjointAction U R * P * A).trace = (R * adjointAction Uᴴ (P * A * P)).trace := by
  intro P
  unfold adjointAction
  rw [Matrix.conjTranspose_conjTranspose]
  have he := Matrix.trace_mul_comm (P*U) (R*Uᴴ*P*A)
  simpa only [Matrix.mul_assoc] using he

/-- S.V.3(i). The actual comparison between histories carries distinct retained
sectors to orthogonal projections. Unitarity follows from the branch operators. -/
theorem sector_transport (V : ParentDirections) (hV : UnitaryDirections V) (h : ℕ) (ℓ : Word h) (k : ℕ) (j : Word k) :
  let U := barred (rootPath V k j * (rootPath V h ℓ)ᴴ)
  IsMatrixUnitary U ∧ ∀ c d : TypeAt V h ℓ, c ≠ d → adjointAction U c.val * adjointAction U d.val = 0 := by
  intro U
  have hr (n : ℕ) (i : Word n) : IsMatrixUnitary (rootPath V n i) := by
    induction n with
    | zero => cases i; exact matrixUnitary_one
    | succ n ih =>
      obtain ⟨i, μ⟩ := i
      exact matrixUnitary_mul (childWindow_unitary V hV n i μ) (ih i)
  have hu : IsMatrixUnitary U :=
    barred_unitary (matrixUnitary_mul (hr k j) (matrixUnitary_adjoint (hr h ℓ)))
  refine ⟨hu, ?_⟩
  intro c d hcd
  have hcd' := (derived_type_resolution V hV h ℓ).2.1 c d hcd
  unfold adjointAction
  calc
    _ = U * c.val * (Uᴴ * U) * d.val * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hu.1, Matrix.mul_one, Matrix.mul_assoc U c.val d.val, hcd', Matrix.mul_zero, Matrix.zero_mul]

/-! ## Spectral mass ratios -/

/-- S.IV.3(vi). The positive reference level makes the mass ratio well defined.
The nonnegativity needed for the square root is proved for the sector quadratic. -/
theorem spectral_mass_ratio (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) (i t : Fin 3) :
  let levels := Part10Draft.spectralLevels V k j c
  0 < levels t → Real.sqrt (levels i) / Real.sqrt (levels t) = Real.sqrt (levels i / levels t) := by
  intro levels _
  exact (Real.sqrt_div ((Part10Draft.three_root_spectrum V k j c).1 i) (levels t)).symm

end
end PalomarChallenge.Examples
