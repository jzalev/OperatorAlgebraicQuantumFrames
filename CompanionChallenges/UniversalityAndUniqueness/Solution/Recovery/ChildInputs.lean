module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.HistoryLaw
@[expose] public section

/-!
# The four actual children supply the measurements

D032 fixes all four input operators. G012 fixes their outputs under each
completed, aligned comparison. We use branch 0 to express the common parent
in its own coordinates. Every branch on these same four inputs determines
the same parent. No state sampling schedule is selected in this argument.
-/

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements AdmissionAudit
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- C6. The inputs are the four D032 child operators at the next grade,
written as columns in the original operator coordinates. -/
def childInputs (k : ℕ) (j : Word k) : Records k (Fin 4) :=
  fun a μ => vec (Q (k+1) (j,μ)) a

/-- G012. Apply the actual completed comparison for branch μ to all four
children. The branch index and the column index have separate roles. -/
def childOutputs (V : ParentDirections) (μ : Fin 4) (k : ℕ) (j : Word k) :
    Records k (Fin 4) :=
  alignedChild V k j μ * childInputs k j

/-- C033 to C6. A nonzero entry of the parent multiplies every Pauli
vector by the same nonzero scalar. Those four slices span at every grade,
including the empty parent. No full span of the enlarged space is required. -/
theorem child_inputs_span (k : ℕ) (j : Word k) : WindowSpan k (childInputs k j) := by
  obtain ⟨a,b,h⟩ : ∃ a b, Q k j a b ≠ 0 := by
    by_contra! hz
    exact Q_ne_zero k j (Matrix.ext hz)
  let c := Q k j a b
  let T : Operator (Fin 2) →ₗ[ℂ] (WindowIndex → ℂ) :=
    { toFun := fun A i => c * A i.1 i.2
      map_add' := by intros; funext i; simp [mul_add]
      map_smul' := by intros; funext i; simp [mul_left_comm] }
  have onto : Function.Surjective T := by
    intro v
    refine ⟨fun x y => c⁻¹ * v (x,y), ?_⟩
    funext i
    exact mul_inv_cancel_left₀ h _
  have top : Submodule.span ℂ (Set.range (T ∘ pauli)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, pauli_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr onto]
  unfold WindowSpan CompleteData
  refine top_unique (le_trans (le_of_eq top.symm) (Submodule.span_mono ?_))
  rintro _ ⟨μ,rfl⟩
  refine ⟨((a,b),μ), ?_⟩
  funext i
  rfl

/-- C7. In the temporal branch the Pauli left action is the identity.
The lifted parent equation follows from cancellation of the aligned
endpoint, including the root step. -/
theorem child_outputs_zero (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    childOutputs V 0 k j = PalomarChallenge.liftWindow k (V k j) * childInputs k j := by
  rw [childOutputs, alignedChild_eq_lift V hv, Necessity.PatternRays.parent_is_child]

/-- C7. Fix any one branch at a parent. Equality of its completed action
on the four actual child inputs is equivalent to equality of the parents
there, even if the two earlier endpoint histories differ. -/
theorem child_outputs_iff (V U : ParentDirections) (hv : UnitaryDirections V)
    (hu : UnitaryDirections U) (μ : Fin 4) (k : ℕ) (j : Word k) :
    childOutputs V μ k j = childOutputs U μ k j ↔ V k j = U k j := by
  unfold childOutputs
  rw [alignedChild_eq_lift V hv, alignedChild_eq_lift U hu]
  constructor
  · intro h
    have e := window_eq_of_span k _ (child_inputs_span k j) _ _ h
    have unrotate (B : ParentDirections) :
        (windowLeft μ)ᴴ * childWindow B k j μ * windowLeft μ = B k j := by
      rw [childWindow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (windowLeft_unitary μ).1,
        Matrix.one_mul, Matrix.mul_assoc, (windowLeft_unitary μ).1, Matrix.mul_one]
    rw [← unrotate V, ← unrotate U, e]
  · intro e
    rw [childWindow,childWindow,e]

/-- C7. Every branch of every unitary parent family passes the Gram
test, and the unique recovered unitary is its original G012 child. -/
theorem child_gram (V : ParentDirections) (hv : UnitaryDirections V)
    (μ : Fin 4) (k : ℕ) (j : Word k) :
    (windowTable k (childInputs k j))ᴴ * windowTable k (childInputs k j) =
      (windowTable k (childOutputs V μ k j))ᴴ * windowTable k (childOutputs V μ k j) := by
  apply (window_gram_iff _ _ _ (child_inputs_span k j)).mpr
  have e : PalomarChallenge.liftWindow k (childWindow V k j μ) * childInputs k j =
      childOutputs V μ k j := by rw [childOutputs, alignedChild_eq_lift V hv]
  refine ⟨_,⟨childWindow_unitary V hv k j μ,e⟩,?_⟩
  intro B h
  exact window_eq_of_span k _ (child_inputs_span k j) _ _ (h.2.trans e.symm)

/-- C4 and F6. For any unitary reference family, the response test on
the actual four children together with the ordered reading is equivalent
to the original full coherent column test. No arc or field enters. -/
theorem child_fit_iff (V : ParentDirections) (hv : UnitaryDirections V)
    (W : ParentDirections × EventRepresentation) :
    FitsResponses childInputs (childOutputs V 0) W ↔ Fits (columns V) W.1 W.2 := by
  constructor
  · rintro ⟨hr,hw⟩
    have he : W.1 = V := by
      funext k j
      exact window_eq_of_span k _ (child_inputs_span k j) _ _
        ((hr k j).trans (child_outputs_zero V hv k j))
    rw [← he]
    exact hw
  · intro h
    have he : W.1 = V := h.decode.symm.trans (decode_columns hv)
    refine ⟨?_,?_⟩
    · intro k j
      rw [he,child_outputs_zero V hv]
    · rw [he]
      rwa [he] at h

/-- C6–C9. For the prescribed parent, the original ordered realization
supplies the entire recovery certificate. This includes a right inverse,
the four marked entries and the path test for every matching parameter
table, without any of these as hypotheses. -/
theorem prescribed_measurements (p : Arc) :
    let Y := childOutputs (parent p) 0
    (∀ k j, WindowSpan k (childInputs k j)) ∧
    (∀ k j, (windowTable k (childInputs k j))ᴴ * windowTable k (childInputs k j) =
      (windowTable k (Y k j))ᴴ * windowTable k (Y k j)) ∧
    ∃ Z : (k : ℕ) → Word k → Matrix (Address k × Fin 4) WindowIndex ℂ,
      (∀ k j, windowTable k (childInputs k j) * Z k j = 1) ∧
      let V : ParentDirections := fun k j => windowTable k (Y k j) * Z k j
      (∀ k j, MarkedTest (V k j)) ∧
      (∀ P : (k : ℕ) → Word k → Arc,
        (∀ k j, columns V k j = column (P k j)) → LoopTest P) := by
  intro Y
  have hg := child_gram _ (parent_unitary p) 0
  choose Z hz using fun k j => right_inverse (X := windowTable k (childInputs k j))
    (child_inputs_span k j)
  refine ⟨child_inputs_span,hg,Z,hz,?_⟩
  apply (measured_fit_iff childInputs Y child_inputs_span hg Z hz).mpr
  refine ⟨(parent p,geometry p),(child_fit_iff _ (parent_unitary p) _).mpr
    (ExclusionChain.actual p),?_⟩
  intro k j
  exact (marked_test_iff _ (parent_unitary p k j)).mpr
    ⟨p,rfl,fun _ h => parameter_unique h.symm⟩

/-- F6. Use the coherent columns of any ordered realization. The
prescribed child inputs supply span. Every nonempty law passing the
ordered and event tests has exactly the source record of this realization.
This holds even when the reference family is outside the marked arc. -/
theorem coherent_source_law (V : ParentDirections) (g : EventRepresentation)
    (h : Fits (columns V) V g)
    (Law : (ParentDirections × EventRepresentation) →
      ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop) :
    ((∃ U F, Law U F) ∧ ∀ U F, Law U F →
      Fits (columns V) U.1 U.2 ∧ ∀ k j L, AgreeOnEvents (U.2.events k j L)
        (F k j L) (leafSource U.1 U.2 k j L)) ↔
      (∀ U F, Law U F ↔ U = (V,g) ∧ F = leafSource V g) := by
  have hw := (child_fit_iff V h.unitary (V,g)).mpr h
  simpa only [PassesReadout, child_fit_iff V h.unitary] using
    one_fit_forces_output _ _ child_inputs_span (V,g) hw Law

/-- D6 and F7. Every parameter of the original construction supplies the
full result on every admitted chain. A rival is any nonempty relation on
recorded pairs and tensors. It need only pass the original ordered column
and joint event tests. No field equation is included in those tests. -/
theorem prescribed_exclusion (p : Arc) :
    let V := parent p
    let g := geometry p
    OnEveryChain V g (2 * ArcFamily.r p) ∧
    FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧
    Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧
    (∀ k j L (a κ : Word L → ℝ),
      AgreeOnEvents (g.events k j L)
        (fun η => leafRicci g k j L η - (a η * leafScalar g k j L η) • leafMetric g k j L η)
        (fun η => κ η • leafSource V g k j L η) ↔
      ∀ η, a η = 1/2 ∧ κ η = 1) ∧
    ∀ Law : (ParentDirections × EventRepresentation) →
      ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop,
      ((∃ U F, Law U F) ∧ ∀ U F, Law U F →
        Fits (columns V) U.1 U.2 ∧ ∀ k j L, AgreeOnEvents (U.2.events k j L)
          (F k j L) (leafSource U.1 U.2 k j L)) ↔
        (∀ U F, Law U F ↔ U = (V,g) ∧ F = leafEinstein g) := by
  intro V g
  have hw := (child_fit_iff V (parent_unitary p) (V,g)).mpr (ExclusionChain.actual p)
  have marks (k) (j : Word k) : MarkedTest (V k j) :=
    (marked_test_iff _ (parent_unitary p k j)).mpr ⟨p,rfl,fun _ h => parameter_unique h.symm⟩
  obtain ⟨hf,hd,ha,hg,hc,law⟩ :=
    one_marked_fit_excludes _ _ child_inputs_span (V,g) hw marks
  refine ⟨arc_on_every_chain p,hf,hd,ha,hg,hc,?_⟩
  simpa only [PassesReadout, child_fit_iff V (parent_unitary p)] using law

/-- D6 to F7 with no fixed reference table. Each output may come with
different parents, and the parameter may vary with the history. Ordered
fit, the marked entry tests and all event probes characterize exactly the
outputs of unique compatible parameter tables, including the attached
sector decomposition, action and generator conclusions. -/
theorem marked_output_iff (V : ParentDirections) (g : EventRepresentation)
    (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) :
    (Fits (columns V) V g ∧ (∀ k j, MarkedTest (V k j)) ∧
      ∀ k j L, AgreeOnEvents (g.events k j L) (F k j L) (leafSource V g k j L)) ↔
    ∃! P : (k : ℕ) → Word k → Arc,
      LoopTest P ∧ V = rowParents P ∧ g = rowGeometry P ∧ F = leafEinstein g ∧
      CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ Moving.DetectsGenerators V := by
  constructor
  · rintro ⟨h,m,probe⟩
    obtain ⟨P,⟨hp,hl⟩,uniq⟩ := marked_fit_recovers_loop (V,g) h m
    have eq : columns V = columns (rowParents P) := by funext k j; exact hp k j
    have hv : Fits (columns (rowParents P)) V g := by rw [← eq]; exact h
    obtain ⟨ev,eg⟩ := ExclusionChain.unique hv (fit_from_loop P hl)
    obtain ⟨hf,hd,ha,hg,_⟩ := variable_joint_law h (fun k j => ⟨P k j,hp k j⟩)
    have ef : F = leafEinstein g := by
      funext k j L
      rw [(agreeOnEvents_iff _ _ _).mp (probe k j L)]
      funext η
      simpa only [sourceNormalization_eq_one,one_smul] using (hf.2 k j L η).symm
    refine ⟨P,⟨hl,ev,eg,ef,hd,ha,hg⟩,?_⟩
    intro B hb
    apply uniq B
    refine ⟨?_,hb.1⟩
    change ∀ k j, columns V k j = column (B k j)
    rw [hb.2.1]
    exact fun _ _ => rfl
  · rintro ⟨P,⟨hl,rfl,rfl,rfl,_⟩,_⟩
    have h := fit_from_loop P hl
    refine ⟨h,?_,?_⟩
    · intro k j
      exact (marked_test_iff _ (h.unitary k j)).mpr
        ⟨P k j,rfl,fun _ e => parameter_unique e.symm⟩
    · intro k j L
      apply (agreeOnEvents_iff _ _ _).mpr
      funext η
      simpa only [sourceNormalization_eq_one,one_smul] using
        ((law_from_loop P hl).1.2 k j L η)

end
end PalomarChallenge.Uniqueness
