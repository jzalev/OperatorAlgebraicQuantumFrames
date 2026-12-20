module
public import Solution.AxisRotation
public import Solution.ExclusionChain
@[expose] public section

/-!
# What determines the labelled intervals?

The starting rules G029 in release 0.2.0 allow different squared intervals
for the same support advances, windows and measurement operators. The
spatial-swap construction fixes two further choices. It reads the local
basis columns from the four measurement effects and the ordered tangent
map from the coherent recording operators in fixed Pauli representatives.
With both rules, the same operator data determine every labelled interval.
The theorem `labelled_interval_recovery` exhibits the ambiguity left by
each rule separately and proves uniqueness when both are imposed.

The distinction matters when following a carrier. A change of distance in
the configuration tree, an interval between events and the first arrival
of a carrier at the local frame answer three different questions.

* How does the distance to a fixed leaf change? This is a question about
  the configuration tree. One measurement advances the local history from
  j to (j,μ). For each fixed continuation the tree distance changes by one
  edge, with a sign determined by prefix membership [S.III.1, S.V.4(iv)].
* Which event is represented? The four commuting coordinate observables
  act on all 4^L continuations η in Λ^L, with L = Δk. Distinct continuations
  can contribute to a single event. A one-step coordinate column compares
  the origin with the event assigned to a branch in the same local basis.
  At horizon L the joint spectral representation is

      A_{k+L}^{(j|α)} = ∑_{η ∈ Λ^L} x_{(j,η)|j}^α E^J_{(j,η),(j,η)}.

  By itself it says nothing about how far a particular particle has moved.
* When does a given carrier first contribute at the local origin?
  Along η, after n further measurements the local history is
  j_{k+n} = (j,η₁,…,ηₙ). The zero-event projector in this receiving
  frame selects every remaining continuation contributing at its origin
  [S.V.2(ii–iii), S.V.6(iii)(d)]. For source q and occurrence a, the
  incident weight is

      Tr[P^J_{j_{k+n}}(0) ρ^{q,a}_{L−n|j_{k+n}} P^J_{j_{k+n}}(0)].

  S.V.7(i–ii) groups the continuations by the first n for which this
  trace is positive. A return contributes again to the snapshot at that
  step, but the first-arrival distribution counts the continuation once.
  This calculation uses the event coordinates to form the projector.
  It therefore presupposes the geometry whose recovery is at issue here.

The two-clock notation of J. Zalev, Technical Review §4.2.7,
https://doi.org/10.6084/m9.figshare.32900999.v2, gives a useful form of
the interval. The question about determination is whether the supplied
frame data fix the arguments of that formula. See the two explicit
alternatives and the recovery theorem below.
-/
namespace PalomarChallenge.FrameReadings
open Part8Draft Part9Draft Part9Draft.RecordGeometry
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Configuration distance and the four one-step readings -/

/-- A statement about every fixed continuation of j, before choosing an
event map. The new letter μ indexes the update, while η is a whole word. -/
theorem one_edge (j η : BoundaryV2.BranchWord) (μ : Fin 4) :
    |(BoundaryV2.treeEdgeDistance (j ++ [μ]) (j ++ η) : ℤ) -
      (BoundaryV2.treeEdgeDistance j (j ++ η) : ℤ)| = 1 :=
  BoundaryV2.forward_tree_distance_abs j η μ

/-- For every suffix ξ, exactly the first symbol μ gives the shortening
step. Applying (1 − Δd)/2 to all four possible steps gives the same four
numbers as the joint eigenvalues of the C028 effects on the μ subspace.
There is no event assignment g or choice of input state in this equality. -/
theorem indicator_spectrum {B : WindowOperator} (hu : IsMatrixUnitary B)
    (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    let b := distanceIndicators (wordList (n+1) (firstWord n μ ξ))
    b = Pi.single μ 1 ∧
    ∀ i, measurementEffect B i * measurementEffect B μ =
      (b i : ℂ) • measurementEffect B μ := by
  dsimp only
  exact ⟨definite_indicator n μ ξ, (effect_eigenvalue hu μ _).mpr
    (definite_indicator n μ ξ)⟩

/-- The precise additional identification. An event assignment uses
the same one-step numbers as the selected effects exactly when its local
columns reproduce the tree indicators for every suffix. -/
theorem reading_iff_tree {V : ParentDirections} (hv : UnitaryDirections V)
    (g : EventRepresentation) :
    Spectral V g ↔ ∀ k (j : Word k) n (μ : Fin 4) (ξ : Word n),
      g.events k j 1 ((),μ) =
        distanceIndicators (wordList (n+1) (firstWord n μ ξ)) := by
  rw [spectral_iff hv, calibrated_iff]
  constructor
  · intro h k j n μ ξ
    exact (h k j μ).trans (definite_indicator n μ ξ).symm
  · intro h k j μ
    exact (h k j 0 μ ()).trans (definite_indicator 0 μ ())

/-- With unitary parent windows, reading the joint eigenvalues of the
four C028 effects gives exactly the local identity basis of S.III.3(ii).
The four effects are orthogonal projections. Their eigenvalues on a
specified outcome subspace are independent of its Born weight. -/
theorem reading_iff_identity {V : ParentDirections} {g : EventRepresentation}
    (hv : UnitaryDirections V) (hg : RealizesGeometry V g) :
    Spectral V g ↔ ∀ k (j : Word k), eventBasis g k j 0 () = 1 := by
  rw [spectral_iff hv, calibrated_iff]
  constructor
  · intro h k j
    ext i μ
    simp [eventBasis, hg.origin, h, Matrix.one_apply, Pi.single_apply]
  · intro h k j μ
    funext i
    have he := congrArg (fun A : EventMatrix => A i μ) (h k j)
    simpa [eventBasis, hg.origin, Matrix.one_apply, Pi.single_apply] using he

/-- The effect eigenvalues determine the first summand if g reads
those eigenvalues. The second summand depends on the entire suffix, in
the receiving basis, transported back to the frame at j [S.III.3(vi)]. -/
theorem continuation_reading {V : ParentDirections} {g : EventRepresentation}
    (hv : UnitaryDirections V) (hg : RealizesGeometry V g) (hs : Spectral V g)
    (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    g.events k j (n+1) (firstWord n μ ξ) =
      distanceIndicators (wordList (n+1) (firstWord n μ ξ)) +
      (g.transport k j μ)⁻¹ *ᵥ g.events (k+1) (j,μ) n ξ := by
  rw [affine_update hg, (reading_iff_tree hv g).mp hs k j n μ ξ]

/-! ## Spatial magnitude and the signed interval

In a local orthonormal Pauli basis write v = (nₜ,nₓ,nᵧ,n_z).
The two-clock form uses nω² = nₓ² + nᵧ² + n_z². For nω > 0 the direction
is ω̂ = (nₓ,nᵧ,n_z)/nω. The spatial term is zero at nω = 0, where
no unit direction is required. In length units the event matrix is

    X = ℓP (nₜ σₜ + nω ω̂ · (σₓ, σᵧ, σ_z)),
    det X = ℓP² (nₜ² − nω²),
    Aω = √(Ax² + Ay² + Az²).

Here the argument is a real four-vector expressed in the local basis.
No equality between the spatial norm and a tree-edge count is assumed.
No relation between a length unit and a measurement probability is used.
-/

def spatialMagnitude (v : EventPoint) : ℝ :=
  Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2)

theorem magnitude_sq (v : EventPoint) :
    spatialMagnitude v ^ 2 = (v 1)^2 + (v 2)^2 + (v 3)^2 :=
  Real.sq_sqrt (by positivity)

theorem two_clock_interval (v : EventPoint) :
    minkowskiInterval v = (v 0)^2 - spatialMagnitude v ^ 2 := by
  rw [magnitude_sq, minkowskiInterval]
  ring

/-- The two-clock determinant in any common length unit u. This change
of units rescales all four components together. -/
theorem two_clock_determinant (u : ℝ) (v : EventPoint) :
    Matrix.det (pauliCarrier (u • v)) =
      ((u^2 * ((v 0)^2 - spatialMagnitude v ^ 2) : ℝ) : ℂ) := by
  rw [(pauli_interval _).2, magnitude_sq]
  apply congrArg Complex.ofReal
  simp only [minkowskiInterval, Pi.smul_apply, smul_eq_mul]
  ring

/-- D062(e) first expresses the separation from the reference event y
in the leaf basis. This version needs no calibration assumption. -/
theorem local_interval (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (y : EventPoint) (η : Word L) :
    let v := (eventBasis g k j L η)⁻¹ *ᵥ (g.events k j L η - y)
    geometricIntervalComponents g k j L y η =
      (((v 0)^2 - spatialMagnitude v ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [geometricIntervalComponents, two_clock_interval]

/-- Spatial magnitude in a common orthonormal frame. The four event
coordinates are simultaneous diagonal entries on each continuation.
Take the norm on each entry before forming any expectation. -/
def spatialObservable (L : ℕ) (x : EventQuery L) : Operator (Word L) :=
  Matrix.diagonal fun η => (spatialMagnitude (x η) : ℂ)

/-- The positive square root Aω of Ax² + Ay² + Az², with the full
multiplicity of each event retained in the history basis. -/
theorem spatial_observable (L : ℕ) (x : EventQuery L) :
    (spatialObservable L x).PosSemidef ∧
    spatialObservable L x ^ 2 =
      coordinateObservable L x 1 ^ 2 + coordinateObservable L x 2 ^ 2 +
      coordinateObservable L x 3 ^ 2 := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro η
    change 0 ≤ (spatialMagnitude (x η) : ℂ)
    have hs : 0 ≤ spatialMagnitude (x η) := Real.sqrt_nonneg _
    exact_mod_cast hs
  · simp only [pow_two, spatialObservable, coordinateObservable,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1
    funext η
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, pow_two] using
      congrArg Complex.ofReal (magnitude_sq (x η))

/-! ## The origin test in the receiving frame -/

/-- S.V.2(iii) and S.V.7(ii). The zero-event projector P selects the
whole preimage of the local origin. The trace of P R P sums the weights
of all those continuations. This is the incidence test at a single step.
S.V.7(i) uses its first positive value along each continuation to define
first supported arrival. The full density R continues to propagate. -/
theorem origin_weight (L m : ℕ) (x : EventQuery L)
    (R : Operator (Word L × Copies SourceIndex m)) :
    let P := recordLift L m (eventProjection L x {0})
    Matrix.trace (P * R * P) = eventWeight L m R x {0} ∧
    eventWeight L m R x {0} =
      ∑ η : Word L, if x η = 0 then Matrix.trace (R * recordLift L m (E η η)) else 0 := by
  classical
  have he : eventProjection L x {0} * eventProjection L x {0} =
      eventProjection L x {0} := by
    rw [eventProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext η
    split <;> simp
  have hp : recordLift L m (eventProjection L x {0}) *
      recordLift L m (eventProjection L x {0}) = recordLift L m (eventProjection L x {0}) := by
    simp only [recordLift, ← Matrix.mul_kronecker_mul, he, one_mul]
  dsimp only
  constructor
  · rw [Matrix.trace_mul_comm, ← mul_assoc, hp, Matrix.trace_mul_comm,
      eventWeight, eventNumerator, recordObservable, Matrix.diagonal_one, mul_one]
  · rw [eventWeight, event_pushforward, eventPushforward]
    simp

/-! ## Which conclusions follow from the selected geometry requirements?

Fix the submitted spatial-swap family. The parameter p is arbitrary on
its stated arc. The following two examples satisfy RealizesStartingRules
on the same support chain as the displayed geometry. Each preserves one
reading rule and violates the other. Neither changes the tree or the
measurement operators. Their event coordinates still give the spatial
magnitude observable and the determinant calculation above.
-/
open ArcFamily

/-- Why does the G025 update leave the initial column free? It subtracts
the position of the selected child from each position in that branch.
Changing both by the same amount leaves every difference unchanged. Here
the alternative geometry doubles each initial column and adjusts every
continuation of that branch accordingly. This compares two assignments
of event coordinates to the same data. It describes no physical motion. -/
theorem translate_block (p : Arc) (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    (RootVariation.changed p).events 0 () (n+1) (firstWord n μ ξ) =
      (geometry p).events 0 () (n+1) (firstWord n μ ξ) + Pi.single μ 1 ∧
    (RootVariation.changed p).events 0 () (n+1) (firstWord n μ ξ) -
      (RootVariation.changed p).events 0 () 1 ((),μ) =
      (geometry p).events 0 () (n+1) (firstWord n μ ξ) -
      (geometry p).events 0 () 1 ((),μ) := by
  have shift : (RootVariation.changed p).events 0 () (n+1) (firstWord n μ ξ) =
      (geometry p).events 0 () (n+1) (firstWord n μ ξ) + Pi.single μ 1 := by
    simp only [RootVariation.changed, RootVariation.offset, splitFirst_firstWord, ite_true]
  refine ⟨shift, ?_⟩
  rw [shift, RootVariation.one_changed, (calibrated_iff _).mp (arc_calibrated p)]
  abel

/-- Keeping the ordered tangent and the same parent leaves the squared
interval to the event indexed by σₜ undetermined. It is 1 in the displayed
construction and 4 in the alternative. The prescribed state gives σₜ
probability one in both. The alternative fails the effect reading at the
initial frame. Here σₜ denotes the identity Pauli outcome. -/
theorem root_test (p : Arc) :
    OrderedReading.Reads (parent p) (RootVariation.changed p).tangent ∧
    (¬ Spectral (parent p) (RootVariation.changed p)) ∧
    historyWeight (parent p) 0 () 1 ((),0) = 1 ∧
    geometricIntervalComponents (geometry p) 0 () 1 0 ((),0) = 1 ∧
    geometricIntervalComponents (RootVariation.changed p) 0 () 1 0 ((),0) = 4 := by
  refine ⟨(OrderedReading.reads_iff p _).mpr rfl, ?_, (RootVariation.distinguishes p).2.2⟩
  intro hs
  have h := (calibrated_iff _).mp ((spectral_iff (parent_unitary p) _).mp hs) 0 () 0
  rw [RootVariation.one_changed] at h
  have h0 := congrFun h 0
  norm_num at h0

/-- The second alternative preserves every one-step value and changes
the ordered tangent by a quarter turn in the xy plane. The change is
visible on the labelled word xx, whose weight in this state is zero.
Here x denotes the outcome σₓ. The label σₜ and the Bures polar arrow
have different roles even when the identity outcome has probability one. -/
theorem axes_test (p : Arc) :
    Spectral (parent p) (AxisRotation.geometry p) ∧
    (¬ OrderedReading.Reads (parent p) (AxisRotation.geometry p).tangent) ∧
    historyWeight (parent p) 0 () 2 (((),1),1) = 0 ∧
    geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) =
      ((-2 + 2 * p.A : ℝ) : ℂ) ∧
    geometricIntervalComponents (AxisRotation.geometry p) 0 () 2 0 (((),1),1) =
      ((-2 - 2 * p.A : ℝ) : ℂ) := by
  exact ⟨(spectral_iff (parent_unitary p) _).mpr (AxisRotation.calibrated p),
    fun h => AxisRotation.tangent_ne p ((OrderedReading.reads_iff p _).mp h),
    TwoStepRecovery.xx_weight p, TwoStepRecovery.xx_value p, AxisRotation.xx_interval p⟩

/-- The phase used in the README's spatial-swap example. -/
def examplePhase : Arc :=
  ⟨4/5, 3/5, by norm_num, by norm_num, by norm_num⟩

/-- Both steps have the same label and unit local spatial norm. To
express the second contribution in the first frame, the displayed
transport gives (−4/5,−3/5,0) and its alternative gives (4/5,3/5,0).
Consequently even nω² differs. This cannot be a common rotation of the
final vector. It is a calculation on a label of zero weight, not the
trajectory of an occupied particle. -/
theorem spatial_example :
    let p := examplePhase
    let x := (geometry p).events 0 () 2 (((),1),1)
    let y := (AxisRotation.geometry p).events 0 () 2 (((),1),1)
    x = ![0,1/5,-3/5,0] ∧ y = ![0,9/5,3/5,0] ∧
    spatialMagnitude x ^ 2 = 2/5 ∧ spatialMagnitude y ^ 2 = 18/5 ∧
    historyWeight (parent p) 0 () 2 (((),1),1) = 0 := by
  let p := examplePhase
  have inv (T : EventMatrix) (w : EventPoint) (hd : T.det ≠ 0)
      (he : T *ᵥ w = Pi.single 1 1) : T⁻¹ *ᵥ Pi.single 1 1 = w := by
    rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  have a : (transport p 1)⁻¹ *ᵥ Pi.single 1 1 = ![0,-4/5,-3/5,0] := by
    apply inv (transport p 1) _ ((realizes_geometry p).step_invertible 0 () 1)
    funext i
    fin_cases i <;> norm_num [transport,p,examplePhase,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,Pi.single_apply]
  have b : (AxisRotation.transport p 1)⁻¹ *ᵥ Pi.single 1 1 = ![0,4/5,3/5,0] := by
    apply inv (AxisRotation.transport p 1) _ ((AxisRotation.realizes_geometry p).step_invertible 0 () 1)
    funext i
    fin_cases i <;> norm_num [AxisRotation.transport,p,examplePhase,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,Pi.single_apply]
  have hx : (geometry p).events 0 () 2 (((),1),1) = ![0,1/5,-3/5,0] := by
    rw [RootVariation.two_original, a]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply]
  have hy : (AxisRotation.geometry p).events 0 () 2 (((),1),1) = ![0,9/5,3/5,0] := by
    rw [TwoStepRecovery.two_step (AxisRotation.realizes_geometry p) (AxisRotation.calibrated p)]
    change (Pi.single 1 1 : EventPoint) + (AxisRotation.transport p 1)⁻¹ *ᵥ Pi.single 1 1 = _
    rw [b]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply]
  refine ⟨hx,hy,?_,?_,TwoStepRecovery.xx_weight p⟩
  · rw [hx, magnitude_sq]
    norm_num
  · rw [hy, magnitude_sq]
    norm_num

/-- No hypothetical countermodel is assumed. Obtain the actual supports
and advances from the release and exhibit all three geometries on them.
The scalar at every leaf is unchanged. Each alternative also satisfies
the field identity, which is part of RealizesStartingRules. -/
theorem alternatives_on_same_support (p : Arc) (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      RealizesStartingRules I S r (parent p) (geometry p) ∧
      RealizesStartingRules I S r (parent p) (RootVariation.changed p) ∧
      RealizesStartingRules I S r (parent p) (AxisRotation.geometry p) ∧
      (∀ k j L η, leafScalar (RootVariation.changed p) k j L η =
          leafScalar (geometry p) k j L η ∧
        leafScalar (AxisRotation.geometry p) k j L η =
          leafScalar (geometry p) k j L η) ∧
      RootVariation.Distinguishes (parent p) (geometry p) (RootVariation.changed p) ∧
      geometricIntervalComponents (AxisRotation.geometry p) 0 () 2 0 (((),1),1) ≠
        geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) := by
  obtain ⟨S,r,V,g,hV,hg,hr,_⟩ := (GaugeStatements.phase_challenge p I).2
  subst V
  subst g
  obtain ⟨hr₁,hs₁,hd⟩ := RootVariation.alternative p hr
  exact ⟨S,r,hr,hr₁,AxisRotation.starting_rules p hr,
    fun k j L η => ⟨hs₁ k j L η, AxisRotation.scalar_same p k j L η⟩,
    hd, AxisRotation.xx_ne p⟩

/-- In fixed normalized Pauli representatives, the unique positive
imaginary parent entry supplies an ordered input and output. The face
signatures pick out the remaining partner of the temporal line.
The resulting ordered triple is (1,2,3). The rule for constructing the
actual tangent operators from these data is OrderedReading.read. -/
theorem read_labels (p : Arc) (k : ℕ) (j : Word k) :
    ∀ m, OrderedReading.Identifies (parent p) k j m ↔ m = (1,2,3) :=
  OrderedReading.identifies_iff p k j

/-- With the same parent, the spectral reading and the ordered Pauli
reading together characterize the displayed geometry exactly, including
all suffixes and the full transport. No competitor is given the answer
as a tangent map. This is uniqueness under the two rules, with fixed
Pauli representatives, for this family. -/
theorem recover_displayed (p : Arc) (g : EventRepresentation)
    (hg : RealizesGeometry (parent p) g) :
    (Spectral (parent p) g ∧ OrderedReading.Reads (parent p) g.tangent) ↔
      g = geometry p := by
  rw [spectral_iff (parent_unitary p), OrderedReading.reads_iff]
  constructor
  · rintro ⟨hc,ht⟩
    exact representation_unique hg (realizes_geometry p) ht hc (arc_calibrated p)
  · rintro rfl
    exact ⟨arc_calibrated p,rfl⟩

/-- The data can instead be given as the four coherent record blocks
at every history. These blocks retain relative phases. A single list
of Born probabilities does not supply them. The comparison permits an
unknown competing parent and checks both readings from the same blocks. -/
theorem recover_from_columns (p : Arc) :
    ∃! W : ParentDirections × EventRepresentation,
      UnitaryDirections W.1 ∧
      (∀ k j, closedColumn (W.1 k j) = closedColumn (parent p k j)) ∧
      RealizesGeometry W.1 W.2 ∧ OrderedReading.Reads W.1 W.2.tangent ∧
      Spectral W.1 W.2 :=
  OrderedReading.unique_from_columns p

/-!
## How the construction fixes the two choices

**Local basis.** At the current frame j write b_μ = x_{(j,μ)|j} − x_{j|j}
for the one-hop column of D062(d) and S.III.3(ii). The origin is zero.
The G025 update subtracts b_μ from the selected branch. On the empty
suffix the difference is b_μ − b_μ, so the update gives no value for b_μ.
The construction requires the coordinate readings to reproduce the C028
measurement effects F_i as operators,

    ∑_μ b_μ^i F_μ = F_i.

Multiplication by the nonzero projection F_ν gives b_ν^i F_ν = δ_ν^i F_ν.
This fixes the four columns to the identity in the local basis.

**Ordered spatial tangent.** G026 fixes the temporal vector and requires
the tangent map to intertwine the window and event actions. The quarter
turn in `axes_test` satisfies both requirements. To fix the spatial axes
the construction uses the four coherent recording blocks K_μ at each
history. Left Pauli multiplication L_μ recovers the parent window by
V = ∑_μ L_μ K_μ [`ParentRecovery.decode_closedColumn`].

For the spatial-swap arc, the unique matrix entry with positive imaginary
part identifies the input σₓ and output σᵧ. The six D052 face signatures
identify σ_z as the unique other line sharing the signature of σₜ.
Write E_ab for the matrix units in these fixed Pauli representatives.
The coefficient Tr(E_xy V) = a + i b, with b > 0, gives the ordered
operators used by `MeasurementRecovery.readAxes`,

    T_t = E_tt,                 T_x = E_tz + E_zt,
    T_y = i(E_zt − E_tz),       T_z = (a E_zz − E_tt)/b.

The second choice is to take ι(v) = ∑_i v^i T_i. Injectivity of ι and
the window action then fix the transport. Together with the local columns,
this determines positions along every continuation by the affine recursion
[S.III.3(vi)]. D062(e) gives the squared intervals. S.V.7 uses these same
positions to test incidence at each successive local origin.
-/
open ExclusionChain MeasurementRecovery

/-- What fixes the local one-hop basis [D062(d), S.III.3(ii)]?
The four candidate coordinate columns reproduce the C028 effects if and
only if the local basis is the identity. This condition supplies the
normalization left open by the G025 update. -/
theorem local_basis_from_effects {V : ParentDirections} {g : EventRepresentation}
    (hv : UnitaryDirections V) (hg : RealizesGeometry V g) :
    (∀ k j, Reproduces (V k j) (fun μ => g.events k j 1 ((),μ))) ↔
    ∀ k j, eventBasis g k j 0 () = 1 :=
  (spectral_iff_reproduces hv g).symm.trans (reading_iff_identity hv hg)

/-- How is the ordered tangent recovered from the frame data?
For a realization satisfying `Fits`, decode the parent from the coherent
recording column C at (k,j), then apply `readAxes` to that parent. The
complex phase is retained in C. No separate phase parameter or candidate
tangent is supplied to the decoding formula. The identification of this
formula with the tangent is the second condition in `Fits`. -/
theorem tangent_from_data {C : Data} {V : ParentDirections} {g : EventRepresentation}
    (a : Fits C V g) (k : ℕ) (j : Word k) (v : EventPoint) :
    g.tangent k j v = ∑ i, (v i : ℂ) • readAxes (decoded C k j) i := by
  rw [a.decode]
  exact a.axes k j v

/-- Among G029 realizations with the same coherent recording columns as
the spatial-swap family, reproducing the effects and using the ordered
axes together characterize the displayed parent and geometry. The reverse
implication verifies both prescriptions on the construction itself. -/
theorem selection_iff (p : Arc) {I : Type} [Infinite I]
    {S : ℕ → FiniteSupport I} {r : ∀ k, SupportAdvance (S k)}
    {V : ParentDirections} {g : EventRepresentation}
    (h : RealizesStartingRules I S r V g) (hc : columns V = columns (parent p)) :
    ((∀ k j, Reproduces (V k j) (fun μ => g.events k j 1 ((),μ))) ∧
      (∀ k j v, g.tangent k j v = ∑ i, (v i : ℂ) • readAxes (V k j) i)) ↔
      V = parent p ∧ g = geometry p := by
  obtain ⟨_,_,_,hv,_,hg,_⟩ := h
  constructor
  · rintro ⟨he,ha⟩
    have fit : Fits (columns (parent p)) V g := ⟨hv,hc,hg,he,ha⟩
    exact ExclusionChain.unique fit (actual p)
  · rintro ⟨rfl,rfl⟩
    exact ⟨(actual p).readings,(actual p).axes⟩

/-- Do the G029 starting rules alone determine the displayed intervals?
No. For every parameter on the spatial-swap arc, a single support chain
admits the displayed construction and two alternatives with the same
parent windows. Omitting the local basis condition allows the squared
interval to the σₜ event to change from 1 to 4 at probability one.
Omitting the ordered tangent condition allows a quarter turn that changes
the squared interval for (σₓ,σₓ). That label has zero weight in this state.

With both conditions in `Fits`, the same coherent recording columns
determine exactly one parent and geometry on this chain. The claim is
about labelled intervals. S.V.7 separately computes the distribution of
first supported arrival for a specified carrier in a given geometry. -/
theorem labelled_interval_recovery (p : Arc) (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (∃! W : ParentDirections × EventRepresentation,
        RealizesStartingRules I S r W.1 W.2 ∧
        Fits (columns (parent p)) W.1 W.2) ∧
      (∃ g, RealizesStartingRules I S r (parent p) g ∧
        (∀ k j v, g.tangent k j v = ∑ i, (v i : ℂ) • readAxes (parent p k j) i) ∧
        ¬ Spectral (parent p) g ∧
        historyWeight (parent p) 0 () 1 ((),0) = 1 ∧
        geometricIntervalComponents (geometry p) 0 () 1 0 ((),0) = 1 ∧
        geometricIntervalComponents g 0 () 1 0 ((),0) = 4) ∧
      (∃ g, RealizesStartingRules I S r (parent p) g ∧
        Spectral (parent p) g ∧ ¬ OrderedReading.Reads (parent p) g.tangent ∧
        historyWeight (parent p) 0 () 2 (((),1),1) = 0 ∧
        geometricIntervalComponents g 0 () 2 0 (((),1),1) ≠
          geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1)) := by
  obtain ⟨S,r,h,h₁,h₂,_,_,hne⟩ := alternatives_on_same_support p I
  obtain ⟨ha,hns,hw,hx,hy⟩ := root_test p
  obtain ⟨hs,hna,hw',_⟩ := axes_test p
  refine ⟨S,r,⟨(parent p,geometry p),⟨h,actual p⟩,?_⟩,
    ⟨RootVariation.changed p,h₁,(read_iff p _).mpr ha,hns,hw,hx,hy⟩,
    ⟨AxisRotation.geometry p,h₂,hs,hna,hw',hne⟩⟩
  rintro ⟨V,g⟩ ⟨hr,fit⟩
  obtain ⟨hV,hg⟩ := (selection_iff p hr fit.data).mp ⟨fit.readings,fit.axes⟩
  exact Prod.ext hV hg

/-- For any two realizations satisfying `Fits` for the same coherent
recording columns, the D062(e) squared intervals agree at every local
history j, continuation η and reference event y. This implication
requires no spatial-swap hypothesis. Existence for the spatial-swap
family is established in `labelled_interval_recovery`. -/
theorem intervals_from_data {C : Data} {U V : ParentDirections}
    {g h : EventRepresentation} (a : Fits C U g) (b : Fits C V h)
    (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (y : EventPoint) :
    geometricIntervalComponents g k j L y η = geometricIntervalComponents h k j L y η :=
  congrFun (all_intervals a b k j L y) η

#print axioms local_basis_from_effects
#print axioms tangent_from_data
#print axioms selection_iff
#print axioms labelled_interval_recovery
#print axioms intervals_from_data

#print axioms one_edge
#print axioms indicator_spectrum
#print axioms reading_iff_tree
#print axioms reading_iff_identity
#print axioms continuation_reading
#print axioms magnitude_sq
#print axioms two_clock_interval
#print axioms two_clock_determinant
#print axioms local_interval
#print axioms spatial_observable
#print axioms origin_weight
#print axioms translate_block
#print axioms root_test
#print axioms axes_test
#print axioms spatial_example
#print axioms alternatives_on_same_support
#print axioms read_labels
#print axioms recover_displayed
#print axioms recover_from_columns
end
end PalomarChallenge.FrameReadings
end
