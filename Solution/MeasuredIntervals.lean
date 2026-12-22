module
public import Solution.EventDetermination
@[expose] public section

/-!
# From the recording column to intervals between two local frames

C028, G024–G026 and S.III.3(ii,vi). The data are the four complex blocks
of the recording column in the fixed Pauli representatives. The first
reading uses their Gram matrices. The second uses the ordered Pauli axes
of the recovered parent and the conjugation action of its branches.
Neither reading takes a metric, a displacement vector or a state as input.

The construction below concerns the stationary family of G029. The
necessity claim concerns the specified observables. G025(a) alone also
admits other assignments to the same history labels.

Fourier.unique_expansion and Fourier.recovery give the construction in
coefficient form. Fourier.exchanged_coefficient locates the first change
in the proposed exchange. Fourier.swap_supported checks its effect on
the particular input of D033.
-/

namespace PalomarChallenge.MeasuredIntervals
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.RecordGeometry
open Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The Gram matrix of the μ block of the coherent column [C028]. -/
def effect (C : Column) (μ : Fin 4) : WindowOperator := (block C μ)ᴴ * block C μ

/-- Read component i on the μ subspace. Each effect has trace one. -/
def displacement (C : Column) (μ : Fin 4) : EventPoint :=
  fun i => (Matrix.trace (effect C i * effect C μ)).re

variable {U : WindowOperator}

theorem effect_eq (hu : IsMatrixUnitary U) (i : Fin 4) :
    effect (closedColumn U) i = measurementEffect U i := by
  have e : block (closedColumn U) i = recordedBlock U i := (closed_dilation U hu).2 i
  rw [effect, e, measurementEffect]

/-- Both evaluations use the same outcome labels. For each continuation,
component i is (1 − Δᵢd)/2. The common prefix cancels in the tree distance.
This identity uses no event representation or assumption on its basis. -/
theorem tree_reading (hu : IsMatrixUnitary U) (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    displacement (closedColumn U) μ =
      distanceIndicators (wordList (n+1) (firstWord n μ ξ)) := by
  funext i
  rw [displacement, effect_eq hu, effect_eq hu,
    (FrameReadings.indicator_spectrum hu n μ ξ).2 i, Matrix.trace_smul,
    effect_trace_one hu, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- The same reading with the entire shared prefix j retained. -/
theorem shared_tree_reading (hu : IsMatrixUnitary U) (j : BoundaryV2.BranchWord)
    (n : ℕ) (μ : Fin 4) (ξ : Word n) (i : Fin 4) :
    let η := wordList (n+1) (firstWord n μ ξ)
    displacement (closedColumn U) μ i =
      (1 - (((BoundaryV2.treeEdgeDistance (j ++ [i]) (j ++ η) : ℤ) -
        (BoundaryV2.treeEdgeDistance j (j ++ η) : ℤ)) : ℝ)) / 2 := by
  dsimp only
  rw [tree_reading hu n μ ξ, ← Int.cast_sub]
  simp only [distanceIndicators, BoundaryV2.forward_tree_distance_identity,
    BoundaryV2.append_child_prefix_iff, BoundaryV2.forwardDistanceChange_eq]

theorem displacement_eq (hu : IsMatrixUnitary U) (μ : Fin 4) :
    displacement (closedColumn U) μ = Pi.single μ 1 :=
  (tree_reading hu 0 μ ()).trans (definite_indicator 0 μ ())

/-- C028 fixes the coefficients of its own four effects uniquely. This is
an equality of operators on the whole input space. -/
theorem readings_iff (hu : IsMatrixUnitary U) (b : Fin 4 → EventPoint) :
    Reproduces U b ↔ b = displacement (closedColumn U) := by
  rw [reproduces_iff hu, funext_iff]
  simp only [displacement_eq hu]

/-- Ordered tangent in the fixed Pauli representatives of S.III.3(ii). -/
def axes (C : Column) (v : EventPoint) : WindowOperator :=
  ∑ i, (v i : ℂ) • readAxes (decode C) i

/-- The matrix T must express the actual branch action on these four
operators. No condition on the signature or determinant of T occurs here. -/
def ExpressesAction (C : Column) (μ : Fin 4) (T : EventMatrix) : Prop :=
  ∀ v, act (barred (childWindow (fun _ _ => decode C) 0 () μ)) (axes C v) =
    axes C (T *ᵥ v)

variable (p : Arc)

theorem axes_eq (v : EventPoint) : axes (column p) v = tangent p v := by
  rw [axes, column, decode_closedColumn _ (parent_unitary p 0 ()), read_axes]
  exact (tangent_form p v).symm

theorem action_iff (μ : Fin 4) (T : EventMatrix) :
    ExpressesAction (column p) μ T ↔ T = transport p μ := by
  have hd : decode (column p) = parent p 0 () :=
    decode_closedColumn _ (parent_unitary p 0 ())
  unfold ExpressesAction
  simp only [axes_eq, hd]
  change (∀ v, act (barred (childWindow (parent p) 0 () μ)) (tangent p v) =
    tangent p (T *ᵥ v)) ↔ _
  constructor
  · intro h
    exact Matrix.ext_iff_mulVec.mpr fun v =>
      tangent_injective p ((h v).symm.trans (ArcFamily.step_action p 0 () μ v))
  · rintro rfl
    exact ArcFamily.step_action p 0 () μ

private theorem transport_det (μ : Fin 4) : (transport p μ).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det (transport_lorentz p μ)
  rw [Matrix.det_mul, hz, mul_zero] at h
  norm_num [minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four] at h

/-- Lorentz compatibility is a consequence of the operator action.
The proof of transport_lorentz uses the arc identity A² + B² = 1. -/
theorem action_preserves_form (μ : Fin 4) {T : EventMatrix}
    (h : ExpressesAction (column p) μ T) :
    T.det ≠ 0 ∧ Tᵀ * minkowskiForm * T = minkowskiForm := by
  rw [(action_iff p μ T).mp h]
  exact ⟨transport_det p μ, transport_lorentz p μ⟩

/-- The tests on a candidate are operator equalities, the local origin
and the forward coordinate update. There is no prescribed value for a
displacement, no inverse and no geometric compatibility hypothesis.
The stationary column C is used at every history. -/
structure Reads (C : Column) (g : EventRepresentation) : Prop where
  origin : ∀ k j, g.events k j 0 () = 0
  effects : ∀ k j i, (∑ μ, (g.events k j 1 ((),μ) i : ℂ) • effect C μ) = effect C i
  ordered : ∀ k j v, g.tangent k j v = axes C v
  action : ∀ k j μ, ExpressesAction C μ (g.transport k j μ)
  advance : ∀ k j n μ (ξ : Word n),
    g.transport k j μ *ᵥ (g.events k j (n+1) (firstWord n μ ξ) -
      g.events k j 1 ((),μ)) = g.events (k+1) (j,μ) n ξ

private theorem at_origin (k : ℕ) (j : Word k) : (geometry p).events k j 0 () = 0 := rfl

private theorem first_position (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    (geometry p).events k j (n+1) (firstWord n μ ξ) =
      Pi.single μ 1 + (transport p μ)⁻¹ *ᵥ (geometry p).events (k+1) (j,μ) n ξ := by
  simp only [geometry, rootedRepresentation, rootedEventPosition, splitFirst_firstWord]

private theorem single_position (k : ℕ) (j : Word k) (μ : Fin 4) :
    (geometry p).events k j 1 ((),μ) = Pi.single μ 1 := by
  change (geometry p).events k j (0+1) (firstWord 0 μ ()) = _
  rw [first_position, at_origin p, Matrix.mulVec_zero, add_zero]

/-- Existence. The exhibited geometry passes both tests. -/
theorem constructed : Reads (column p) (geometry p) := by
  refine ⟨at_origin p, ?_, fun _ _ v => (axes_eq p v).symm,
    fun _ _ μ => (action_iff p μ _).mpr rfl, ?_⟩
  · intro k j i
    simp only [column, effect_eq (parent_unitary p 0 ())]
    exact (reproduces_iff (parent_unitary p 0 ())
      (fun μ => (geometry p).events k j 1 ((),μ))).mpr (single_position p k j) i
  · intro k j n μ ξ
    rw [first_position, single_position, add_sub_cancel_left]
    change transport p μ *ᵥ ((transport p μ)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (transport p μ)
      (isUnit_iff_ne_zero.mpr (transport_det p μ)),
      Matrix.one_mulVec]

/-- Necessity for the specified measurements. Even the invertibility
needed to solve the forward step follows from the branch action. -/
theorem reads_iff (g : EventRepresentation) : Reads (column p) g ↔ g = geometry p := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ constructed p⟩
  have ht : ∀ k j μ, g.transport k j μ = transport p μ :=
    fun k j μ => (action_iff p μ _).mp (h.action k j μ)
  have hb (k : ℕ) (j : Word k) (μ : Fin 4) : g.events k j 1 ((),μ) = Pi.single μ 1 := by
    apply (reproduces_iff (parent_unitary p 0 ()) (fun ν => g.events k j 1 ((),ν))).mp _ μ
    simpa only [Reproduces, column, effect_eq (parent_unitary p 0 ())] using h.effects k j
  have hx (n k : ℕ) (j : Word k) (η : Word n) :
      g.events k j n η = (geometry p).events k j n η := by
    induction n generalizing k with
    | zero =>
      cases η
      exact (h.origin k j).trans (at_origin p k j).symm
    | succ n ih =>
      obtain ⟨μ,ξ,e⟩ : ∃ μ ξ, firstWord n μ ξ = η :=
        ⟨_,_,firstWord_splitFirst n η⟩
      rw [← e, first_position]
      have a := h.advance k j n μ ξ
      rw [ht, hb, ih] at a
      have d : (transport p μ).det ≠ 0 := transport_det p μ
      rw [← a, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),
        Matrix.one_mulVec, add_sub_cancel]
  have he : g.events = (geometry p).events := funext fun k => funext fun j =>
    funext fun n => funext fun η => hx n k j η
  have ha : g.tangent = (geometry p).tangent := by
    funext k j
    exact LinearMap.ext fun v => (h.ordered k j v).trans (axes_eq p v)
  have hm : g.transport = (geometry p).transport := funext fun k =>
    funext fun j => funext fun μ => ht k j μ
  suffices ∀ a b : EventRepresentation, a.events = b.events →
      a.tangent = b.tangent → a.transport = b.transport → a = b from this _ _ he ha hm
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl
  rfl

theorem unique_reading : ∃! g, Reads (column p) g :=
  ⟨geometry p, constructed p, fun g => (reads_iff p g).mp⟩

/-! ## The affine comparison of two frames through a shared history -/

/-- Polarize the determinant of the Hermitian Pauli carrier. No signs
or metric coefficients occur in this definition. -/
def polar (u v : EventPoint) : ℝ :=
  ((pauliCarrier (u + v)).det.re - (pauliCarrier u).det.re -
    (pauliCarrier v).det.re) / 2

theorem polar_eq (u v : EventPoint) :
    polar u v = dotProduct u (minkowskiForm *ᵥ v) := by
  unfold polar
  rw [(pauli_interval _).2, (pauli_interval _).2, (pauli_interval _).2]
  simp only [Complex.ofReal_re]
  norm_num [minkowskiForm, minkowskiInterval, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

/-- The pairing extracted from the Pauli determinant has exactly one
matrix. Its signature follows by computing that matrix [G024(a)]. -/
theorem metric_forced (M : EventMatrix) :
    (∀ u v, polar u v = dotProduct u (M *ᵥ v)) ↔ M = minkowskiForm := by
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    funext i
    have e := (h (Pi.single i 1) v).symm.trans (polar_eq _ _)
    simpa using e
  · rintro rfl
    exact polar_eq

private theorem basis_det (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    (eventBasis (geometry p) k j L η).det ≠ 0 :=
  rooted_basis_invertible (fun _ _ => transport p) (fun _ _ => transport_det p)
    (fun _ _ => tangent p) L k j η

private theorem basis_interval (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafMetric (geometry p) k j L η = minkowskiForm :=
  rooted_metric (fun _ _ => transport p) (fun _ _ => transport_det p)
    (fun _ _ => transport_lorentz p) (fun _ _ => tangent p) L k j η

private theorem quadratic (v : EventPoint) :
    dotProduct v (minkowskiForm *ᵥ v) = minkowskiInterval v := by
  norm_num [minkowskiForm, minkowskiInterval, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

private theorem inverse_basis_interval (k : ℕ) (j : Word k) (L : ℕ) (η : Word L)
    (v : EventPoint) :
    minkowskiInterval ((eventBasis (geometry p) k j L η)⁻¹ *ᵥ v) =
      minkowskiInterval v := by
  have h := event_interval (geometry p) k j L η v
  rw [basis_interval, quadratic, (pauli_interval _).2] at h
  exact Complex.ofReal_injective h.symm

/-- G024(a) and G025(b) applied to every continuation. In particular,
the Lorentzian signature and nonsingularity of the displacement basis
are conclusions for every representation that passes the operator tests. -/
theorem interval_recovery {g : EventRepresentation} (h : Reads (column p) g)
    (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (y : EventPoint) :
    (eventBasis g k j L η).det ≠ 0 ∧
    IsLorentzMetric (leafMetric g k j L η) ∧
    leafMetric g k j L η = minkowskiForm ∧
    geometricIntervalComponents g k j L y η =
      Matrix.det (pauliCarrier (g.events k j L η - y)) := by
  rw [(reads_iff p g).mp h]
  have hd := basis_det p k j L η
  refine ⟨hd, leafMetric_lorentzian _ _ _ _ _ hd, basis_interval p k j L η, ?_⟩
  rw [geometricIntervalComponents, inverse_basis_interval, (pauli_interval _).2]

variable {k L N : ℕ} (j : Word k) (η : Word L) (ξ : Word N)

/-- Express the point v of the frame reached by η in the shared frame j.
The basis is computed by differences of the event observables [D062(d)]. -/
def inShared (v : EventPoint) : EventPoint :=
  (geometry p).events k j L η + eventBasis (geometry p) k j L η *ᵥ v

/-- Express the same point in the frame reached by ξ. -/
def betweenFrames (v : EventPoint) : EventPoint :=
  (eventBasis (geometry p) k j N ξ)⁻¹ *ᵥ
    (inShared p j η v - (geometry p).events k j N ξ)

theorem same_point (v : EventPoint) :
    inShared p j ξ (betweenFrames p j η ξ v) = inShared p j η v := by
  rw [inShared, betweenFrames, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (basis_det p k j N ξ)),
    Matrix.one_mulVec, add_sub_cancel]

theorem shared_injective : Function.Injective (inShared p j η) := by
  intro v w h
  have e := add_left_cancel (show _ + _ = _ + _ from h)
  have a := congrArg (fun u => (eventBasis (geometry p) k j L η)⁻¹ *ᵥ u) e
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (basis_det p k j L η)),
    Matrix.one_mulVec] using a

theorem inverse_comparison (v : EventPoint) :
    betweenFrames p j ξ η (betweenFrames p j η ξ v) = v := by
  apply shared_injective p j η
  rw [same_point, same_point]

/-- A translation of the origin followed by a linear change of frame
preserves the signed squared interval between any two events. -/
theorem affine_isometry (v w : EventPoint) :
    minkowskiInterval (betweenFrames p j η ξ v - betweenFrames p j η ξ w) =
      minkowskiInterval (v - w) := by
  unfold betweenFrames
  rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right, inverse_basis_interval]
  unfold inShared
  rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
  rw [← inverse_basis_interval p k j L η (eventBasis (geometry p) k j L η *ᵥ (v - w)),
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (basis_det p k j L η)),
    Matrix.one_mulVec]

/-- Compare the two origins. The signed interval in the receiving frame
equals the Pauli determinant of the event separation in the shared frame. -/
theorem pair_interval :
    (minkowskiInterval (betweenFrames p j η ξ 0) : ℂ) =
      Matrix.det (pauliCarrier ((geometry p).events k j L η -
        (geometry p).events k j N ξ)) := by
  rw [betweenFrames, inShared, Matrix.mulVec_zero, add_zero,
    inverse_basis_interval, (pauli_interval _).2]

private theorem shared_step (μ : Fin 4) (v : EventPoint) :
    inShared p j (firstWord L μ η) v =
      Pi.single μ 1 + (transport p μ)⁻¹ *ᵥ
        inShared p (k := k+1) (j,μ) η v := by
  have hb : eventBasis (geometry p) k j (L+1) (firstWord L μ η) =
      (transport p μ)⁻¹ * eventBasis (geometry p) (k+1) (j,μ) L η :=
    rooted_basis_first (fun _ _ => transport p) (fun _ _ => tangent p) k j L μ η
  rw [inShared, first_position, hb, inShared, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    add_assoc]

/-- A common first outcome can be absorbed into j. Iterating gives the
comparison through the longest common prefix. The cancellation works for
the whole affine map, including both origins. -/
theorem cancel_common_step (μ : Fin 4) (v : EventPoint) :
    betweenFrames p j (firstWord L μ η) (firstWord N μ ξ) v =
      betweenFrames p (k := k+1) (j,μ) η ξ v := by
  apply shared_injective p j (firstWord N μ ξ)
  rw [same_point, shared_step, shared_step, same_point]

/-- Two different continuations at positive tree distance can even have
the same event position. This is the many-to-one reduction of S.III.2. -/
theorem distinct_labels_same_event :
    BoundaryV2.treeEdgeDistance [0,3] [3,0] = 4 ∧
    (geometry p).events 0 () 2 (((),0),3) = (geometry p).events 0 () 2 (((),3),0) ∧
    betweenFrames p (k := 0) () (L := 2) (N := 2) (((),0),3) (((),3),0) 0 = 0 := by
  have e := (RootVariation.distinguishes p).1
  refine ⟨by decide, e, ?_⟩
  rw [betweenFrames, inShared, Matrix.mulVec_zero, add_zero, e, sub_self, Matrix.mulVec_zero]

/-! ## Exchange of the x and z displacement columns at fixed transport -/

namespace Exchange

/-- Change just the one-step assignment in every frame. -/
def swapped (μ : Fin 4) : EventPoint := Pi.single (Equiv.swap (1 : Fin 4) 3 μ) 1

/-- The x test is decisive. The original x effect has trace one on its
own subspace. The substituted x coordinate reads zero on that subspace. -/
theorem fails_effect (hu : IsMatrixUnitary U) :
    Matrix.trace (measurementEffect U 1 * measurementEffect U 1) = 1 ∧
    Matrix.trace (effectReadout U (fun μ => swapped μ 1) * measurementEffect U 1) = 0 ∧
    ¬ Reproduces U swapped := by
  refine ⟨?_, ?_, ?_⟩
  · simp [effect_prod hu, effect_trace_one hu]
  · rw [effectReadout_trace hu]
    norm_num [swapped, Pi.single_apply]
  · intro h
    have e := congrFun ((reproduces_iff hu swapped).mp h 1) 1
    norm_num [swapped, Pi.single_apply] at e

/-- Keep the same transport on every branch, including the x branch. -/
def path : (n : ℕ) → EventQuery n
  | 0, _ => 0
  | n+1, w =>
    let (μ,ζ) := splitFirst n w
    swapped μ + (transport p μ)⁻¹ *ᵥ path n ζ

def alternative : EventRepresentation :=
  { geometry p with events := fun _ _ => path p }

theorem first (n : ℕ) (μ : Fin 4) (ζ : Word n) :
    path p (n+1) (firstWord n μ ζ) =
      swapped μ + (transport p μ)⁻¹ *ᵥ path p n ζ := by
  simp only [path, splitFirst_firstWord]

theorem one (μ : Fin 4) : path p 1 ((),μ) = swapped μ := by
  change path p (0+1) (firstWord 0 μ ()) = _
  rw [first, path, Matrix.mulVec_zero, add_zero]

/-- The forward update still holds at every length. -/
theorem update (n : ℕ) (μ : Fin 4) (ζ : Word n) :
    transport p μ *ᵥ (path p (n+1) (firstWord n μ ζ) - path p 1 ((),μ)) =
      path p n ζ := by
  rw [first, one, add_sub_cancel_left, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (transport p μ)
      (isUnit_iff_ne_zero.mpr ((realizes_geometry p).step_invertible 0 () μ)),
    Matrix.one_mulVec]

theorem not_reading : ¬ Reads (column p) (alternative p) := by
  intro h
  apply (fails_effect (parent_unitary p 0 ())).2.2
  have e := h.effects 0 ()
  simpa only [alternative, one, column, effect_eq (parent_unitary p 0 ()), Reproduces] using e

/-- At an arbitrary history the changed basis is the original basis
with its columns permuted. This checks the basis used in D062(e). -/
theorem basis (n k : ℕ) (j : Word k) (ζ : Word n) (a μ : Fin 4) :
    eventBasis (alternative p) k j n ζ a μ =
      eventBasis (geometry p) k j n ζ a (Equiv.swap (1 : Fin 4) 3 μ) := by
  induction n generalizing k a with
  | zero =>
    cases ζ
    change path p 1 ((),μ) a - path p 0 () a = _
    rw [one, path, eventBasis, single_position, (realizes_geometry p).origin]
    rfl
  | succ n ih =>
    obtain ⟨ν,ω,e⟩ : ∃ ν ω, firstWord n ν ω = ζ := ⟨_,_,firstWord_splitFirst n ζ⟩
    have hb : eventBasis (geometry p) k j (n+1) (firstWord n ν ω) =
        (transport p ν)⁻¹ * eventBasis (geometry p) (k+1) (j,ν) n ω :=
      rooted_basis_first (fun _ _ => transport p) (fun _ _ => tangent p) k j n ν ω
    rw [← e, hb, Matrix.mul_apply]
    change path p (n+2) (firstWord n ν ω,μ) a - path p (n+1) (firstWord n ν ω) a = _
    rw [← firstWord_succ, first, first]
    simp only [← ih (k+1) (j,ν) ω]
    simp only [eventBasis, alternative, Pi.add_apply,
      add_sub_add_left_eq_sub, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

def P : EventMatrix := !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0]

theorem basis_matrix (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) :
    eventBasis (alternative p) k j n ζ = eventBasis (geometry p) k j n ζ * P := by
  ext i μ
  rw [basis, Matrix.mul_apply]
  fin_cases μ <;> norm_num [Fin.sum_univ_four, P, Equiv.swap_apply_def]

theorem P_inv : P⁻¹ = P := by
  apply Matrix.inv_eq_right_inv
  ext i l
  fin_cases i <;> fin_cases l <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.one_apply]

theorem P_form : Pᵀ * minkowskiForm * P = minkowskiForm := by
  ext i l
  fin_cases i <;> fin_cases l <;> norm_num [P, minkowskiForm, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.diagonal_apply]

theorem metric (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) :
    leafMetric (alternative p) k j n ζ = minkowskiForm := by
  rw [← TwoStepRecovery.calibrated_metric (realizes_geometry p) (arc_calibrated p) k j n ζ]
  unfold leafMetric
  rw [basis_matrix, Matrix.mul_inv_rev, P_inv, Matrix.transpose_mul]
  let B := (eventBasis (geometry p) k j n ζ)⁻¹
  change Bᵀ * Pᵀ * minkowskiForm * (P * B) = _
  calc
    _ = Bᵀ * (Pᵀ * minkowskiForm * P) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [P_form]

theorem nonsingular (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) :
    (eventBasis (alternative p) k j n ζ).det ≠ 0 := by
  have hp := congrArg Matrix.det P_form
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hp
  rw [basis_matrix, Matrix.det_mul]
  apply mul_ne_zero ((realizes_geometry p).nondegenerate k j n ζ)
  intro hz
  simp [hz, minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four] at hp

open GaugeStatements

theorem realizes : RealizesGeometry (parent p) (alternative p) := by
  have h := realizes_geometry p
  refine ⟨fun _ _ => rfl, ?_, nonsingular p, h.tangent_injective, h.temporal_line,
    h.step_action, h.step_invertible, h.metric_compatible, h.successive_loop,
    fun k j n u v _ => (metric p k j n u).trans (metric p k j n v).symm, ?_⟩
  · intro k j n μ α
    ext u v
    by_cases e : u = v
    · subst v
      have a := congrFun (update p n μ u) α
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply] at a
      simp only [advanceEventObservable, coordinateObservable, alternative,
        geometry, rootedRepresentation, Matrix.diagonal_apply_eq, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      exact_mod_cast a.symm
    · have hf : firstWord n μ u ≠ firstWord n μ v := fun e' =>
        e (by simpa only [splitFirst_firstWord, Prod.mk.injEq, true_and] using
          congrArg (splitFirst n) e')
      simp [advanceEventObservable, coordinateObservable, Matrix.diagonal_apply_ne _ hf, e]
  · intro k j n ζ
    apply leaf_riemann_symmetries_of_intrinsic _ _ _ _ _ (nonsingular p k j n ζ)
    convert ArcFamily.intrinsic_riemann p using 1
    funext α β μ ν
    simp [intrinsicLoweredRiemann, tangentCurvature, minkowskiForm,
      Matrix.diagonal_apply, ite_mul, alternative, geometry, rootedRepresentation]

theorem field_identity : FieldIdentity (parent p) (alternative p) := by
  unfold FieldIdentity
  rw [sourceNormalization_eq_one]
  exact ⟨one_ne_zero, all_leaves p _ (fun _ _ => rfl) (nonsingular p)⟩

/-- A simultaneous change of coordinates acts on the vector and on
the transport. The second term uses P T⁻¹ P⁻¹ in the new coordinates.
This preserves the two-step interval for every e and inverse transport B. -/
theorem consistent_change (B : EventMatrix) (e : EventPoint) :
    minkowskiInterval (P *ᵥ e + (P * B * P⁻¹) *ᵥ (P *ᵥ e)) =
      minkowskiInterval (e + B *ᵥ e) := by
  have hp : P * P = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [P, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.one_apply]
  have h (v : EventPoint) : minkowskiInterval (P *ᵥ v) = minkowskiInterval v := by
    norm_num [P, minkowskiInterval, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [P_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * B), hp, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, h]

/-- G028(d) continues to fix the coefficients. At the origin the new
basis is P. Conjugation by P exchanges the original x and z entries. -/
private theorem coefficients (a κ : ℝ) :
    (∀ k j n ζ, leafRicci (alternative p) k j n ζ -
      (a * leafScalar (alternative p) k j n ζ) • leafMetric (alternative p) k j n ζ =
      κ • leafSource (parent p) (alternative p) k j n ζ) ↔ a = 1/2 ∧ κ = 1 := by
  constructor
  · intro h
    have hb : eventBasis (alternative p) 0 () 0 () = P := by
      rw [basis_matrix]
      have hb : eventBasis (geometry p) 0 () 0 () = 1 :=
        rooted_basis_origin (fun _ _ => transport p) (fun _ _ => tangent p) 0 ()
      rw [hb, Matrix.one_mul]
    have he := nonsingular p 0 () 0 ()
    have hs : leafScalar (alternative p) 0 () 0 () = leafScalar (geometry p) 0 () 0 () :=
      (leafScalar_intrinsic _ _ _ _ _ he).trans (leafScalar_intrinsic _ _ _ _ _
        ((realizes_geometry p).nondegenerate 0 () 0 ())).symm
    have eq := h 0 () 0 ()
    rw [leafRicci_intrinsic _ 0 () 0 () he, hs, ArcFamily.scalar p, metric] at eq
    unfold leafSource intrinsicSource sourceCoefficients at eq
    erw [ArcFamily.source_value p, hb, intrinsicRicci_value p (alternative p) 0 () rfl,
      P_inv] at eq
    have h33 := congrArg (fun M : EventMatrix => M 3 3) eq
    have h00 := congrArg (fun M : EventMatrix => M 0 0) eq
    norm_num [P, minkowskiForm, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_four] at h33 h00
    have ha : a = 1/2 := by
      apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
      linarith
    refine ⟨ha,?_⟩
    subst a
    apply mul_right_cancel₀ (ArcFamily.rpos p).ne'
    linarith
  · rintro ⟨rfl, rfl⟩ k j n ζ
    simpa only [leafEinstein, sourceNormalization_eq_one, one_div, inv_mul_eq_div]
      using (field_identity p).2 k j n ζ

/-- The exchange passes even the starting rules on exactly the same
support and windows. The extra reading in S.III.3 is essential. -/
theorem same_support {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)}
    (h : RealizesStartingRules I S r (parent p) (geometry p)) :
    RealizesStartingRules I S r (parent p) (alternative p) ∧
      ¬ Reads (column p) (alternative p) := by
  obtain ⟨h0, hs, hd, hu, hw, _, _, _, _, hc, hr⟩ := h
  exact ⟨⟨h0, hs, hd, hu, hw, realizes p, field_identity p,
    path_snapshot_contract _ hu _, coefficients p, hc, hr⟩, not_reading p⟩

/-- Use the inverse of the exchanged displacement basis in D062(e). -/
theorem interval (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (y : EventPoint) :
    geometricIntervalComponents (alternative p) k j n y ζ =
      (minkowskiInterval (path p n ζ - y) : ℂ) := by
  have h := event_interval (alternative p) k j n ζ (path p n ζ - y)
  rw [metric, (pauli_interval _).2] at h
  rw [quadratic] at h
  exact h.symm

theorem xx_position :
    path p 2 (((),1),1) = ![-p.B/p.A,0,0,1-1/p.A] := by
  have z : swapped 1 = Pi.single 3 1 := by simp [swapped]
  have hz : transport p 1 *ᵥ ![-p.B/p.A,0,0,-1/p.A] = Pi.single 3 1 := by
    have h := p.ha.ne'
    funext i
    fin_cases i <;> norm_num [transport, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Pi.single_apply] <;> field_simp <;> nlinarith [p.circle]
  have hi : (transport p 1)⁻¹ *ᵥ Pi.single 3 1 = ![-p.B/p.A,0,0,-1/p.A] := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (transport p 1)
      (isUnit_iff_ne_zero.mpr ((realizes_geometry p).step_invertible 0 () 1)),
      Matrix.one_mulVec]
  change swapped 1 + (transport p 1)⁻¹ *ᵥ path p 1 ((),1) = _
  rw [one, z, hi]
  funext i
  fin_cases i <;> norm_num [Pi.single_apply]
  ring

/-- For every admissible phase A + i B the two results have opposite signs. -/
theorem xx_separation :
    geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) = ((-2 + 2*p.A : ℝ) : ℂ) ∧
    geometricIntervalComponents (alternative p) 0 () 2 0 (((),1),1) = ((-2 + 2/p.A : ℝ) : ℂ) ∧
    -2 + 2*p.A < 0 ∧ 0 < -2 + 2/p.A := by
  have h : p.A < 1 := by nlinarith [p.circle, p.hb]
  refine ⟨TwoStepRecovery.xx_value p, ?_, by linarith, ?_⟩
  · rw [interval, sub_zero, xx_position]
    apply congrArg Complex.ofReal
    have ha := p.ha.ne'
    norm_num [minkowskiInterval]
    field_simp
    nlinarith [p.circle]
  · have ha := p.ha
    field_simp
    linarith

/-- Exact values at the phase (4+3i)/5. The word xx is a labelled test
with zero weight in the specified input state [D033]. -/
theorem example_values :
    let q := FrameReadings.examplePhase
    (geometry q).events 0 () 2 (((),1),1) = ![0,1/5,-3/5,0] ∧
    (alternative q).events 0 () 2 (((),1),1) = ![-3/4,0,0,-1/4] ∧
    geometricIntervalComponents (geometry q) 0 () 2 0 (((),1),1) = -2/5 ∧
    geometricIntervalComponents (alternative q) 0 () 2 0 (((),1),1) = 1/2 ∧
    historyWeight (parent q) 0 () 2 (((),1),1) = 0 := by
  let q := FrameReadings.examplePhase
  refine ⟨FrameReadings.spatial_example.1, ?_, ?_, ?_, TwoStepRecovery.xx_weight q⟩
  · change path q 2 (((),1),1) = _
    rw [xx_position]
    norm_num [q, FrameReadings.examplePhase]
  · rw [(xx_separation q).1]
    norm_num [q, FrameReadings.examplePhase]
  · rw [(xx_separation q).2.1]
    norm_num [q, FrameReadings.examplePhase]

/-- Both assignments satisfy the original existence conditions with the
same support. Exactly one passes the specified measurement reading.
No geometry, metric or measurement agreement is supplied as a premise. -/
theorem comparison (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      RealizesStartingRules I S r (parent p) (geometry p) ∧
      RealizesStartingRules I S r (parent p) (alternative p) ∧
      Reads (column p) (geometry p) ∧ ¬ Reads (column p) (alternative p) ∧
      (∀ g, Reads (column p) g → g = geometry p ∧
        geometricIntervalComponents g = geometricIntervalComponents (geometry p)) ∧
      geometricIntervalComponents (geometry p) 0 () 2 0 (((),1),1) = ((-2 + 2*p.A : ℝ) : ℂ) ∧
      geometricIntervalComponents (alternative p) 0 () 2 0 (((),1),1) = ((-2 + 2/p.A : ℝ) : ℂ) ∧
      -2 + 2*p.A < 0 ∧ 0 < -2 + 2/p.A := by
  obtain ⟨S,r,V,g,hV,hg,hr,_⟩ := (GaugeStatements.phase_challenge p I).2
  subst V
  subst g
  obtain ⟨ha,hn⟩ := same_support p hr
  refine ⟨S,r,hr,ha,constructed p,hn,fun g h => ?_,xx_separation p⟩
  exact ⟨(reads_iff p g).mp h, congrArg geometricIntervalComponents ((reads_iff p g).mp h)⟩

end Exchange

/-! ## Which Pauli–Fourier coefficients does the measurement supply?

G021 inverts a given array. The one-step input here is the spectral
test for a decrease of tree distance [S.III.1]. Its pullback along the
recording column and its Fourier coefficients are calculated below.
For longer continuations the receiving frame acts on the whole suffix
[S.III.3(vi)]. No coordinate array is included in these input data.
-/

namespace Fourier

/-- The test for outcome α is the indicator of a decrease of tree
distance under refinement by α. Its values come from the tree. -/
def shortening : EventQuery 1 := fun w => distanceIndicators (wordList 1 w)

theorem shortening_value (μ : Fin 4) :
    shortening ((),μ) = Pi.single μ 1 := definite_indicator 0 μ ()

/-- The test on the first symbol is unchanged by every further continuation.
Reproduction of the full C028 effects is a conclusion here. -/
theorem shortening_reproduces (hu : IsMatrixUnitary U) (n : ℕ) (ξ : Word n) :
    Reproduces U (fun μ => distanceIndicators (wordList (n+1) (firstWord n μ ξ))) :=
  (readings_iff hu _).mpr (funext fun μ => (tree_reading hu n μ ξ).symm)

/-- D057(a) on the one-symbol register, reindexed by the four outcomes. -/
def register (x : EventQuery 1) (α : Fin 4) : Operator (Fin 4) :=
  (coordinateObservable 1 x α).submatrix (fun μ => ((),μ)) (fun μ => ((),μ))

theorem shortening_projector (α : Fin 4) :
    register shortening α = Matrix.single α α 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst ν
    by_cases ha : α = μ
    · subst μ
      simp [register, coordinateObservable, shortening_value]
    · simp [register, coordinateObservable, shortening_value, ha]
  · have hn : (show Word 1 from ((),μ)) ≠ ((),ν) := fun he =>
      h (congrArg (fun w : Unit × Fin 4 => w.2) he)
    rw [register, Matrix.submatrix_apply, coordinateObservable, Matrix.diagonal_apply_ne _ hn]
    by_cases ha : α = μ
    · subst μ
      simp [h]
    · simp [ha]

/-- Pulling the tree test back through the actual coherent column gives
the corresponding effect on the input space, before any state is used. -/
theorem shortening_pullback (α : Fin 4) :
    ColumnBridge.pullback p (register shortening α) = measurementEffect (parent p 0 ()) α := by
  rw [shortening_projector, ColumnBridge.pullback_effect]

/-- D057(c). The coefficient of the first-symbol test is one quarter
of the Pauli conjugation sign. No displacement is supplied. -/
theorem first_coefficient (α s : Fin 4) :
    fourierCoefficient 1 shortening α ((),s) = pauliCharacter s α / 4 := by
  unfold fourierCoefficient
  rw [Finset.sum_eq_single (show Word 1 from ((),α))]
  · simp [shortening_value, fourierKernel]
    ring
  · rintro ⟨⟨⟩,ν⟩ _ h
    have hn : ν ≠ α := by intro e; subst ν; exact h rfl
    simp [shortening_value, Ne.symm hn]
  · simp

private theorem rows (L : ℕ) (s r : Word L) :
    ∑ η, fourierKernel L s η * fourierKernel L r η =
      if s = r then (4 ^ L : ℝ) else 0 := by
  simp only [fourierKernel_source]
  rw [(wordSourceEquiv L).sum_comp (fun η =>
    BoundaryV2.pauliFourierKernel L (wordSourceEquiv L s) η *
      BoundaryV2.pauliFourierKernel L (wordSourceEquiv L r) η),
    BoundaryV2.pauliFourierKernel_orthogonality]
  simp only [Equiv.apply_eq_iff_eq]

/-- The reverse direction of G021, for an arbitrary coefficient table. -/
theorem recover_coefficients (L : ℕ) (a : Fin 4 → Word L → ℝ) :
    fourierCoefficient L (fourierPosition L a) = a := by
  funext α s
  simp only [fourierCoefficient, fourierPosition, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, rows, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

theorem coefficients_iff (L : ℕ) (a : Fin 4 → Word L → ℝ) (x : EventQuery L) :
    fourierPosition L a = x ↔ a = fourierCoefficient L x := by
  constructor
  · rintro rfl
    exact (recover_coefficients L a).symm
  · rintro rfl
    exact (fourier_trace_representation L x).1

/-- For a diagonal one-step observable the recording column computes its
weighted sum against the four effects. This is an operator identity. -/
theorem register_pullback (x : EventQuery 1) (α : Fin 4) :
    ColumnBridge.pullback p (register x α) =
      ∑ μ, (x ((),μ) α : ℂ) • measurementEffect (parent p 0 ()) μ := by
  rw [ColumnBridge.pullback_blocks]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.sum_eq_single μ]
  · simp [register, coordinateObservable, measurementEffect]
  · intro ν _ h
    have e : (show Word 1 from ((),μ)) ≠ ((),ν) :=
      fun he => h.symm (congrArg (fun w : Unit × Fin 4 => w.2) he)
    rw [register, Matrix.submatrix_apply, coordinateObservable, Matrix.diagonal_apply_ne _ e,
      zero_smul]
  · simp

/-- Equality of the four operator tests and equality of the four
coefficient rows are equivalent. No input-state weight enters this test. -/
theorem first_table_iff (a : Fin 4 → Word 1 → ℝ) :
    (∀ α, ColumnBridge.pullback p (register (fourierPosition 1 a) α) =
      measurementEffect (parent p 0 ()) α) ↔
    ∀ α s, a α ((),s) = pauliCharacter s α / 4 := by
  simp only [register_pullback]
  change Reproduces (parent p 0 ()) (fun μ => fourierPosition 1 a ((),μ)) ↔ _
  rw [reproduces_iff (parent_unitary p 0 ())]
  have e : (∀ μ, fourierPosition 1 a ((),μ) = Pi.single μ 1) ↔
      fourierPosition 1 a = shortening := by
    constructor
    · intro h
      funext w
      rcases w with ⟨⟨⟩,μ⟩
      exact (h μ).trans (shortening_value μ).symm
    · intro h μ
      rw [h, shortening_value]
  rw [e, coefficients_iff]
  constructor
  · rintro rfl
    exact first_coefficient
  · intro h
    funext α w
    rcases w with ⟨⟨⟩,s⟩
    exact (h α s).trans (first_coefficient α s).symm

private def firstEquiv (n : ℕ) : Fin 4 × Word n ≃ Word (n+1) where
  toFun w := firstWord n w.1 w.2
  invFun := splitFirst n
  left_inv := by rintro ⟨μ,ζ⟩; exact splitFirst_firstWord n μ ζ
  right_inv := firstWord_splitFirst n

private theorem kernel_first (n : ℕ) (s μ : Fin 4) (r η : Word n) :
    fourierKernel (n+1) (firstWord n s r) (firstWord n μ η) =
      pauliCharacter s μ * fourierKernel n r η := by
  induction n with
  | zero => cases r; cases η; simp [firstWord_zero, fourierKernel]
  | succ n ih =>
    rcases r with ⟨r,t⟩
    rcases η with ⟨η,ν⟩
    rw [firstWord_succ, firstWord_succ, fourierKernel, ih, fourierKernel, mul_assoc]

private theorem character_inverse (d : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ s, ((∑ ν, d ν * pauliCharacter s ν) / 4) * pauliCharacter s μ = d μ := by
  fin_cases μ <;> norm_num [Fin.sum_univ_four, pauliCharacter] <;> ring

/-- The index with all Pauli letters equal to the identity indexes the
constant Fourier mode. This is a statement about a kernel row. -/
private theorem constant_row (n : ℕ) (η : Word n) :
    fourierKernel n (TwoStepRecovery.temporalWord n) η = 1 := by
  induction n with
  | zero => cases η; rfl
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    simp [TwoStepRecovery.temporalWord, fourierKernel, ih, pauliCharacter]

/-- Add the local contribution to the constant mode of the suffix.
Transport every suffix coefficient back into the current frame. -/
def suffix (C : Column) (T : Fin 4 → EventMatrix) (n : ℕ)
    (a : Fin 4 → Word n → ℝ) (μ : Fin 4) (r : Word n) : EventPoint :=
  (if r = TwoStepRecovery.temporalWord n then displacement C μ else 0) +
    (T μ)⁻¹ *ᵥ (fun i => a i r)

/-- Apply the four Pauli signs at the first letter. -/
def prepend (n : ℕ) (d : Fin 4 → Word n → EventPoint)
    (α : Fin 4) (s : Word (n+1)) : ℝ :=
  let (u,r) := splitFirst n s
  (∑ ν, d ν r α * pauliCharacter u ν) / 4

/-- Coefficient recursion for the stationary family. Its inputs are
the recording column, its branch matrices and the number of steps. -/
def coefficients (C : Column) (T : Fin 4 → EventMatrix) :
    (n : ℕ) → Fin 4 → Word n → ℝ
  | 0 => 0
  | n+1 => prepend n (suffix C T n (coefficients C T n))

private theorem expand_first (n : ℕ) (d : Fin 4 → Word n → EventPoint)
    (μ : Fin 4) (η : Word n) (α : Fin 4) :
    fourierPosition (n+1) (prepend n d) (firstWord n μ η) α =
      ∑ r, d μ r α * fourierKernel n r η := by
  unfold fourierPosition
  rw [← (firstEquiv n).sum_comp (fun w => prepend n d α w *
    fourierKernel (n+1) w (firstWord n μ η)), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [firstEquiv, Equiv.coe_fn_mk, prepend, splitFirst_firstWord, kernel_first,
    ← mul_assoc, ← Finset.sum_mul]
  rw [character_inverse (fun ν => d ν r α)]

private theorem expand_suffix (C : Column) (T : Fin 4 → EventMatrix) (n : ℕ)
    (a : Fin 4 → Word n → ℝ) (μ : Fin 4) (η : Word n) (α : Fin 4) :
    ∑ r, suffix C T n a μ r α * fourierKernel n r η =
      (displacement C μ + (T μ)⁻¹ *ᵥ fourierPosition n a η) α := by
  simp only [suffix, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (TwoStepRecovery.temporalWord n)]
    · simp [constant_row]
    · intro r _ hr
      simp [hr]
    · simp
  · simp only [Matrix.mulVec, dotProduct, fourierPosition, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]

theorem expand (C : Column) (T : Fin 4 → EventMatrix) (n : ℕ) (μ : Fin 4) (η : Word n) :
    fourierPosition (n+1) (coefficients C T (n+1)) (firstWord n μ η) =
      displacement C μ + (T μ)⁻¹ *ᵥ fourierPosition n (coefficients C T n) η := by
  funext α
  rw [coefficients, expand_first, expand_suffix]

/-- Recover every labelled position from the recording column in the
ordered axes. Neither a candidate position nor an effect-reproduction
condition is supplied. The coefficient table is unique for this observable. -/
theorem from_column (T : Fin 4 → EventMatrix)
    (hT : ∀ μ, ExpressesAction (column p) μ (T μ)) (L k : ℕ) (j : Word k) :
    fourierPosition L (coefficients (column p) T L) = (geometry p).events k j L := by
  induction L generalizing k with
  | zero =>
    funext η
    cases η
    change _ = (0 : EventPoint)
    funext α
    simp [coefficients, fourierPosition]
  | succ n ih =>
    funext η
    obtain ⟨μ,ξ,e⟩ : ∃ μ ξ, firstWord n μ ξ = η := ⟨_,_,firstWord_splitFirst n η⟩
    rw [← e, expand, ih (k+1) (j,μ), (action_iff p μ _).mp (hT μ)]
    have hb : displacement (column p) μ = Pi.single μ 1 :=
      displacement_eq (parent_unitary p 0 ()) μ
    rw [hb]
    exact (first_position p k j n μ ξ).symm

/-- A test stated purely in terms of the empty history, the four changes
in tree distance, and the action on the ordered operators. The update subtracts the indicator of the branch that
shortens the distance. This selects the observable being reconstructed.
The equality with the measurement effects is proved in recovery. -/
def TreeExpansion (C : Column) (a : (n : ℕ) → Fin 4 → Word n → ℝ) : Prop :=
  ∃ T : Fin 4 → EventMatrix, (∀ μ, ExpressesAction C μ (T μ)) ∧
    fourierPosition 0 (a 0) () = 0 ∧
    ∀ n μ (η : Word n), fourierPosition n (a n) η =
      T μ *ᵥ (fourierPosition (n+1) (a (n+1)) (firstWord n μ η) -
        distanceIndicators (wordList (n+1) (firstWord n μ η)))

/-- Uniqueness of the entire family. For the stationary column, the
four refinement tests and the branch action select one sequence of
coefficient tables from all the reversible D057 transforms. -/
theorem tree_expansion_iff (a : (n : ℕ) → Fin 4 → Word n → ℝ) :
    TreeExpansion (column p) a ↔ a = coefficients (column p) (transport p) := by
  constructor
  · rintro ⟨T,hT,h0,hs⟩
    funext n
    suffices fourierPosition n (a n) =
        fourierPosition n (coefficients (column p) (transport p) n) by
      exact ((coefficients_iff _ _ _).mp this).trans (recover_coefficients _ _)
    induction n with
    | zero =>
      funext w
      cases w
      rw [h0]
      funext α
      simp [fourierPosition, coefficients]
    | succ n ih =>
      funext w
      obtain ⟨μ,η,e⟩ : ∃ μ η, firstWord n μ η = w := ⟨_,_,firstWord_splitFirst n w⟩
      have hh := hs n μ η
      rw [(action_iff p μ _).mp (hT μ), ih] at hh
      rw [← e, expand, hh, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (transport p μ)
          (isUnit_iff_ne_zero.mpr (action_preserves_form p μ
            ((action_iff p μ _).mpr rfl)).1),
        Matrix.one_mulVec, column, tree_reading (parent_unitary p 0 ()) n μ η, add_sub_cancel]
  · rintro rfl
    refine ⟨transport p,fun μ => (action_iff p μ _).mpr rfl,?_,?_⟩
    · funext α
      simp [coefficients, fourierPosition]
    · intro n μ η
      have hd : displacement (column p) μ =
          distanceIndicators (wordList (n+1) (firstWord n μ η)) :=
        tree_reading (parent_unitary p 0 ()) n μ η
      rw [expand, hd, add_sub_cancel_left, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (transport p μ)
          (isUnit_iff_ne_zero.mpr (action_preserves_form p μ
            ((action_iff p μ _).mpr rfl)).1), Matrix.one_mulVec]

theorem unique_expansion : ∃! a, TreeExpansion (column p) a :=
  ⟨_, (tree_expansion_iff p _).mpr rfl, fun a => (tree_expansion_iff p a).mp⟩

/-- From the tree expansion obtain C028, the event observable at each
length, and D062(e) for every reference point. -/
theorem recovery (a : (n : ℕ) → Fin 4 → Word n → ℝ) (ha : TreeExpansion (column p) a)
    (k : ℕ) (j : Word k) (n : ℕ) :
    (∀ α, ColumnBridge.pullback p (register (fourierPosition 1 (a 1)) α) =
      measurementEffect (parent p 0 ()) α) ∧
    a n = fourierCoefficient n ((geometry p).events k j n) ∧
    ∀ y η, geometricIntervalComponents (geometry p) k j n y η =
      Matrix.det (pauliCarrier (fourierPosition n (a n) η - y)) := by
  rw [(tree_expansion_iff p a).mp ha]
  have ht (μ : Fin 4) := (action_iff p μ (transport p μ)).mpr rfl
  have hx := from_column p (transport p) ht n k j
  refine ⟨?_, (coefficients_iff n _ _).mp hx, ?_⟩
  · have hs : fourierPosition 1 (coefficients (column p) (transport p) 1) = shortening := by
      funext w
      rcases w with ⟨⟨⟩,μ⟩
      rw [from_column p (transport p) ht 1 0 (), shortening_value]
      exact single_position p 0 () μ
    rw [hs]
    exact shortening_pullback p
  · intro y η
    rw [hx]
    exact (interval_recovery p (constructed p) k j n η y).2.2.2

/-- Both assignments admit exact Fourier inversion. They disagree
already in the x coefficient at the x character of the one-step table. -/
theorem exchanged_coefficient :
    fourierCoefficient 1 ((geometry p).events 0 () 1) 1 ((),1) = 1/4 ∧
    fourierCoefficient 1 ((Exchange.alternative p).events 0 () 1) 1 ((),1) = -1/4 := by
  have e : (geometry p).events 0 () 1 = shortening := by
    funext w
    rcases w with ⟨⟨⟩,μ⟩
    rw [shortening_value]
    exact single_position p 0 () μ
  constructor
  · rw [e, first_coefficient]
    norm_num [pauliCharacter]
  · change fourierCoefficient 1 (Exchange.path p 1) 1 ((),1) = _
    unfold fourierCoefficient
    rw [Finset.sum_eq_single (show Word 1 from ((),3))]
    · norm_num [Exchange.one, Exchange.swapped, Equiv.swap_apply_def, fourierKernel,
        pauliCharacter, Pi.single_apply]
    · rintro ⟨⟨⟩,ν⟩ _ h
      have hn : ν ≠ 3 := by intro e'; subst ν; exact h rfl
      fin_cases ν <;> first | exact False.elim (hn rfl) |
        norm_num [Exchange.one, Exchange.swapped, Equiv.swap_apply_def, Pi.single_apply]
    · simp

open TwoStepRecovery

/-- For this particular D033 input the two assignments agree on every
history of positive weight. Hence a test on that state alone cannot
replace the operator test. No claim is made for an arbitrary input. -/
theorem swap_supported (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (y : EventPoint) (η : Word L)
    (hw : 0 < historyWeight (parent p) k j L η) :
    (Exchange.alternative p).events k j L η = (geometry p).events k j L η ∧
    geometricIntervalComponents (Exchange.alternative p) k j L y η =
      geometricIntervalComponents (geometry p) k j L y η := by
  have h (n : ℕ) : Exchange.path p n (temporalWord n) = (n : ℝ) • (Pi.single 0 1 : EventPoint) := by
    have first (m : ℕ) : temporalWord (m+1) = firstWord m 0 (temporalWord m) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        change (temporalWord (m+1), (0 : Fin 4)) = firstWord (m+1) 0 (temporalWord m,0)
        rw [firstWord_succ, ← ih]
    induction n with
    | zero => simp [Exchange.path]
    | succ n ih =>
      rw [first n, Exchange.first, ih, show transport p 0 = 1 from rfl,
          inv_one, Matrix.one_mulVec, Nat.cast_succ, add_smul, one_smul]
      have hz : Exchange.swapped 0 = Pi.single 0 1 := by
        norm_num [Exchange.swapped, Equiv.swap_apply_def]
      rw [hz, add_comm]
  by_cases e : η = temporalWord L
  · subst η
    constructor
    · exact (h L).trans (temporal_position p k j L).symm
    · rw [Exchange.interval, calibrated_interval (realizes_geometry p) (arc_calibrated p),
          h, temporal_position]
  · rw [weight_formula, ite_eq_right e] at hw
    exact (lt_irrefl _ hw).elim

end Fourier

end
end PalomarChallenge.MeasuredIntervals
