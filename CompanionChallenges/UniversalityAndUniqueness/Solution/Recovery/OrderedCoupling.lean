module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.ChildInputs
@[expose] public section

/-!
# Reciprocal reflection of the spatial exchange

The earlier signed-family calculation sends c to b² conjugate(c).
Here b is the (Y,X) entry and c the (X,Y) entry. W specializes the
positive lift to c = 1. This is the same reciprocal pair.

The theorem reciprocal_chart_iff in JointLaw.lean encodes the
arc reading by its inverse and decodes it again. The parent stays fixed.
The active operation changes c while keeping the decoder and b fixed.
chart_and_partner connects those results to the fixed-parent tangent
test. inverse_faces uses the same ratio calculation in the particle proof.

Theorems no_scalar_rule and no_common_coefficients concern loss of
coherent data. They do not compare two fits on the same full child table.
both_columns proves uniqueness on either full column. separation rules out
a scalar-preserving identification at positive-weight events. These results
neither exhaust all parents nor settle the universal classification.

This module extends the earlier companion to the solution at 9600968.
See CompanionChallenges.JointUniqueness.Targets for the joint question.
-/

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open Part9Draft.MeasurementRecovery Part9Draft.Necessity
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Data} {V : ParentDirections} {g : EventRepresentation}

private theorem axes_read (h : Fits C V g) (k : ℕ) (j : Word k) (v : EventPoint) :
    let z := markedPauliCoordinates (V k j) 2 1
    g.tangent k j v = ∑ i, (v i : ℂ) • orderedAxes z.re z.im i := by
  rw [h.axes]
  simp only [readAxes,matrix_element,OrderedReading.coefficient]

/-- The two real components of the measured entry must both be nonzero for an injective tangent. -/
theorem entry_nonzero (h : Fits C V g) (k : ℕ) (j : Word k) :
    let z := markedPauliCoordinates (V k j) 2 1
    z.re ≠ 0 ∧ z.im ≠ 0 := by
  intro z
  have ax (v : EventPoint) : g.tangent k j v =
      ∑ i, (v i : ℂ) • orderedAxes z.re z.im i := axes_read h k j v
  have hb : z.im ≠ 0 := axes_need_nonzero_imaginary h k j
  refine ⟨?_,hb⟩
  intro e
  have bad : g.tangent k j ![1/z.im,0,0,1] = g.tangent k j 0 := by
    rw [ax, map_zero]
    simp [orderedAxes,Fin.sum_univ_four,e,neg_div,← Complex.ofReal_inv,-Complex.coe_smul]
  have := congrFun (h.geometry.tangent_injective k j bad) 3
  norm_num at this

private theorem trace_read (h : Fits C V g) (k : ℕ) (j : Word k) (v : EventPoint) :
    let z := markedPauliCoordinates (V k j) 2 1
    let w : EventPoint := ![z.im,0,0,1-z.re]
    (z.im : ℂ) * Matrix.trace (g.tangent k j v) =
       (((minkowskiForm *ᵥ w) ⬝ᵥ v : ℝ) : ℂ) := by
  intro z w
  have tr (X : WindowOperator) : Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
      markedPauliCoordinates_pairing (1 : WindowOperator) X
  have ax : g.tangent k j v = ∑ i, (v i : ℂ) • orderedAxes z.re z.im i := axes_read h k j v
  have hb : z.im ≠ 0 := (entry_nonzero h k j).2
  rw [← tr, ax]
  simp only [Fin.sum_univ_four, orderedAxes, map_add, map_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, pauliUnit_entry, ColumnBridge.line_pauli]
  norm_num [Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.smul_apply, Fin.sum_univ_four,
     σt,σz,pauliUnit_entry, ColumnBridge.line_pauli, map_smul, map_add,minkowskiForm,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,w]
  have hb' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp [hb']
  ring

private theorem fixes_trace_axis (h : Fits C V g) (k : ℕ) (j : Word k) (μ : Fin 4) :
    let z := markedPauliCoordinates (V k j) 2 1
    let w : EventPoint := ![z.im,0,0,1-z.re]
    g.transport k j μ *ᵥ w = w := by
  intro z w
  let T := g.transport k j μ
  have f (v : EventPoint) :
      (minkowskiForm *ᵥ w) ⬝ᵥ (T *ᵥ v) = (minkowskiForm *ᵥ w) ⬝ᵥ v := by
    apply Complex.ofReal_injective
    unfold w z T
    rw [← trace_read h k j, ← trace_read h k j, ← h.geometry.step_action, barred_apply,
      adjointAction, Matrix.trace_mul_cycle, (childWindow_unitary V h.unitary k j μ).1, Matrix.one_mul]
  have ht : Tᵀ *ᵥ (minkowskiForm *ᵥ w) = minkowskiForm *ᵥ w := by
    rw [Matrix.mulVec_transpose]
    funext i
    simpa only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] using f (Pi.single i 1)
  have ht' : Tᵀ *ᵥ (minkowskiForm *ᵥ (T *ᵥ w)) = Tᵀ *ᵥ (minkowskiForm *ᵥ w) := by
    rw [ht, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [show Tᵀ * minkowskiForm * T = minkowskiForm from h.geometry.metric_compatible k j μ]
  have et : Tᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact h.geometry.step_invertible k j μ
  have em : minkowskiForm.det ≠ 0 := by
    norm_num [minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four]
  exact Matrix.mulVec_injective_of_det_ne_zero em (Matrix.mulVec_injective_of_det_ne_zero et ht')

private theorem crossed_nonzero (U : WindowOperator) :
    markedPauliCoordinates (windowLeft 1 * U * (windowLeft 1)ᴴ) 3 0 =
      Complex.I * markedPauliCoordinates U 2 1 := by
  rw [PhaseCalculation.child_matrix]
  norm_num [PhaseCalculation.child, BoundaryV2.leftPauliInPauliBasis,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,Matrix.vecMul,dotProduct]

private theorem commutes_axis (h : Fits C V g) (k : ℕ) (j : Word k) (μ : Fin 4) :
    let z := markedPauliCoordinates (V k j) 2 1
    let w : EventPoint := ![z.im,0,0,1-z.re]
    let T := g.tangent k j w
    childWindow V k j μ * T = T * childWindow V k j μ := by
  intro z w T
  have e := h.geometry.step_action k j μ w
  rw [barred_apply,adjointAction,show g.transport k j μ *ᵥ w = w from fixes_trace_axis h k j μ] at e
  have l := congrArg (fun A => A * childWindow V k j μ) e
  rw [Matrix.mul_assoc _ _ (childWindow V k j μ), (childWindow_unitary V h.unitary k j μ).1,
       Matrix.mul_one] at l
  exact l

private theorem axis_diagonal (h : Fits C V g) (k : ℕ) (j : Word k) :
    let z := markedPauliCoordinates (V k j) 2 1
    let w : EventPoint := ![z.im,0,0,1-z.re]
    markedPauliCoordinates (g.tangent k j w) =
      Matrix.diagonal ![((z.im - (1-z.re)/z.im : ℝ) : ℂ),0,0,
        (((1-z.re)*z.re/z.im : ℝ) : ℂ)] := by
  intro z w
  have ax : g.tangent k j w = ∑ i, (w i : ℂ) • orderedAxes z.re z.im i := axes_read h k j w
  rw [ax]
  simp only [Fin.sum_univ_four,map_add,map_smul,orderedAxes,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,ColumnBridge.line_pauli,pauliUnit_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,orderedAxes,w,σt,σz,pauliUnit_entry,ColumnBridge.line_pauli,
      Matrix.single_apply,Matrix.diagonal_apply,Matrix.smul_apply,map_smul,map_add,-Complex.coe_smul] <;> ring

/-- For any ordered axis reading satisfying Fits, the read entry is on the unit circle.
Trace invariance fixes a metric dual vector. Commuting its image with one child
equates two diagonal entries. No source or field equation occurs here. -/
theorem fits_forces_circle (h : Fits C V g) (k : ℕ) (j : Word k) :
    let z := markedPauliCoordinates (V k j) 2 1
    z.re ≠ 0 ∧ z.im ≠ 0 ∧ z.re^2 + z.im^2 = 1 := by
  intro z
  obtain ⟨ha,hb⟩ : z.re ≠ 0 ∧ z.im ≠ 0 := entry_nonzero h k j
  refine ⟨ha,hb,?_⟩
  have comm := congrArg markedPauliCoordinates (commutes_axis h k j 1)
  rw [map_mul,map_mul,axis_diagonal h k j] at comm
  have test := congrArg (fun M : Operator (Fin 4) => M 3 0) comm
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,childWindow,crossed_nonzero] at test
  have nz : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero (fun e => hb (by rw [e]; rfl))
  have eq : z.im - (1-z.re)/z.im = (1-z.re)*z.re/z.im := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ nz
    rw [mul_comm (Complex.I * z) (↑((1-z.re)*z.re/z.im) : ℂ)]
    exact test
  field_simp at eq
  nlinarith

namespace RelativePhase
open Part9Draft.RecordGeometry

/-- In the signed spatial exchange the entry b is read on (Y,X).
Reflect the entry c on (X,Y) about b. This is the earlier active reciprocal operation. -/
def reflectEntry (b c : ℂ) : ℂ := b^2 * star c

/-- Reflecting twice restores the original entry. -/
theorem reflect_involution (b c : ℂ) (hb : star b * b = 1) :
    reflectEntry b (reflectEntry b c) = c := by
  unfold reflectEntry
  rw [star_mul,star_star,star_pow,mul_comm c,← mul_assoc,← mul_pow,mul_comm b,hb,one_pow,one_mul]

/-- The ratio b/c used by the phase table is inverted. The temporal entry
(c/b)² of the ordered comparison is inverted as well. The read entry b stays fixed. -/
theorem active_ratio (b c : ℂ) (hb : star b * b = 1) (hc : star c * c = 1) :
    star (reflectEntry b c) * reflectEntry b c = 1 ∧
    b / reflectEntry b c = (b/c)⁻¹ ∧
    (reflectEntry b c / b)^2 = ((c/b)^2)⁻¹ := by
  have nb := PhaseCalculation.ne_phase hb
  have nc := PhaseCalculation.ne_phase hc
  have h : reflectEntry b c = b^2 / c := by
    rw [reflectEntry,div_eq_mul_inv,← inv_eq_of_mul_eq_one_left hc]
  rw [h]
  refine ⟨?_,?_,?_⟩
  · rw [star_div₀,div_mul_div_comm,star_pow,← mul_pow,hb,hc,one_pow,div_one]
  · rw [inv_div]
    field_simp
  · rw [← inv_pow,inv_div]
    congr 1
    field_simp

/-- Exactly the two possible lifts of the reciprocal squared ratio.
This classifies entries sharing this invariant, without assuming every transition has it. -/
theorem reciprocal_lifts (b c d : ℂ) (hb : star b * b = 1) (hc : star c * c = 1) :
    (d/b)^2 = ((c/b)^2)⁻¹ ↔ d = reflectEntry b c ∨ d = -reflectEntry b c := by
  rw [← (active_ratio b c hb hc).2.2,sq_eq_sq_iff_eq_or_eq_neg,← neg_div]
  exact or_congr (div_left_inj₀ (PhaseCalculation.ne_phase hb)) (div_left_inj₀ (PhaseCalculation.ne_phase hb))

/-- This is the specialization c = 1 that the particle calculation needs. -/
theorem reflected_ratio (b : ℂ) (hb : star b * b = 1) :
    b / b^2 = star (b / 1) := by
  have e := (active_ratio b 1 hb (by simp)).2.1
  simpa only [reflectEntry,star_one,mul_one,div_one,inv_eq_of_mul_eq_one_left hb] using e

variable (p : Arc)
/-- Change the entry in row X and column Y from 1 to z², retaining the entry z in row Y and column X. -/
def M : Operator (Fin 4) :=
  !![1,0,0,0; 0,0,(ArcFamily.phase p : ℂ)^2,0; 0,(ArcFamily.phase p : ℂ),0,0; 0,0,0,1]
/-- One parent at each history. The original childWindow definition supplies all four children. -/
def W : ParentDirections := fun _ _ => markedPauliCoordinates.symm (M p)
/-- The exchanged transports act on the original tangent. The event positions use the rooted recursion. -/
def G := rootedRepresentation (fun _ _ => reflectedTransport p) (fun _ _ => tangent p)
/-- The marked coordinates recover exactly the reflected parent. -/
theorem matrix (k : ℕ) (j : Word k) : markedPauliCoordinates (W p k j) = M p :=
  StarAlgEquiv.apply_symm_apply _ _
/-- The reflected parent is unitary at every grade. This does not impose a coherent entry test. -/
theorem unit : UnitaryDirections (W p) := by
  have hu : star (ArcFamily.phase p : ℂ) * (ArcFamily.phase p : ℂ) = 1 := (ArcFamily.phase p).property.1
  have hv : (ArcFamily.phase p : ℂ) * star (ArcFamily.phase p : ℂ) = 1 := (ArcFamily.phase p).property.2
  have h2 : star ((ArcFamily.phase p : ℂ)^2) * (ArcFamily.phase p : ℂ)^2 = 1 := by rw [star_pow, ← mul_pow, hu, one_pow]
  have h3 : (ArcFamily.phase p : ℂ)^2 * star ((ArcFamily.phase p : ℂ)^2) = 1 := by rw [star_pow, ← mul_pow, hv, one_pow]
  have hm : IsMatrixUnitary (M p) := by
    unfold M
    generalize (ArcFamily.phase p : ℂ)^2 = c at h2 h3 ⊢
    generalize (ArcFamily.phase p : ℂ) = z at hu hv ⊢
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four] <;>
      simp <;>
        first | exact hu | exact hv | exact h2 | exact h3
  intro k j
  constructor
  · simpa only [W, ← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg markedPauliCoordinates.symm hm.1
  · simpa only [W, ← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg markedPauliCoordinates.symm hm.2

/-- The ordered tangent reading depends on the unchanged entry in row Y and column X. -/
theorem same_axes (k : ℕ) (j : Word k) : readAxes (W p k j) = orderedAxes p.A p.B := by
  simp [readAxes,matrix_element,OrderedReading.coefficient,matrix,M,ArcFamily.phase]

private theorem restricted (μ : Fin 4) :
    ∃ d : ℂ, d * star d = 1 ∧
      ∀ i j : Fin 4, j = 0 ∨ j = 3 →
      markedPauliCoordinates (childWindow (W p) 0 () μ) i j =
        d * markedPauliCoordinates (childWindow (parent p) 0 () (swapXY μ)) i j := by
  let d := if μ = 1 ∨ μ = 2 then -(ArcFamily.phase p : ℂ) else 1
  refine ⟨d,?_,?_⟩
  · dsimp only [d]
    split
    · simpa only [star_neg,neg_mul_neg] using (ArcFamily.phase p).property.2
    · simp
  intro i j hj
  rw [childWindow,childWindow,PhaseCalculation.child_matrix,PhaseCalculation.child_matrix,
    matrix,ColumnBridge.parent_pauli]
  unfold M ColumnBridge.swap d
  generalize (ArcFamily.phase p : ℂ) = z
  rcases hj with rfl|rfl <;> fin_cases μ <;> fin_cases i <;>
    simp only [PhaseCalculation.child, Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_four] <;>
    simp [swapXY,BoundaryV2.leftPauliInPauliBasis] <;> ring

private theorem tangent_support (v : EventPoint) (i j : Fin 4)
    (h : ¬((i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3))) :
    markedPauliCoordinates (tangent p v) i j = 0 := by
  change markedPauliCoordinates (markedPauliCoordinates.symm (tangentInPauli p v)) i j = _
  rw [StarAlgEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    simp [tangentInPauli,tangentPauli,tangentX,tangentY,
      Fin.sum_univ_four,Matrix.smul_apply]

/-- On the tangent, the two spatial child actions are exchanged. Their common scalar cancels in the adjoint action. -/
theorem stepeq (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow (W p) 0 () μ)) (tangent p v) =
      tangent p (reflectedTransport p μ *ᵥ v) := by
  unfold reflectedTransport
  rw [← step_action p 0 (),barred_apply,barred_apply]
  obtain ⟨d,hd,he⟩ := restricted p μ
  let X := markedPauliCoordinates (tangent p v)
  let B := markedPauliCoordinates (childWindow (W p) 0 () μ)
  let A := markedPauliCoordinates (childWindow (parent p) 0 () (swapXY μ))
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (adjointAction (childWindow (W p) 0 () μ) (tangent p v)) =
    markedPauliCoordinates (adjointAction (childWindow (parent p) 0 () (swapXY μ)) (tangent p v))
  simp only [adjointAction,map_mul,← Matrix.star_eq_conjTranspose,map_star]
  change B * X * Bᴴ = A * X * Aᴴ
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : (a = 0 ∨ a = 3) ∧ (b = 0 ∨ b = 3)
  · have ea : B i a = d * A i a := he i a hs.1
    have eb : B j b = d * A j b := he j b hs.2
    rw [ea,eb,star_mul]
    linear_combination (A i a * X a b * star (A j b)) * hd
  · have ez : X a b = 0 := tangent_support p v a b hs
    rw [ez,mul_zero,zero_mul,mul_zero,zero_mul]

/-- Apply the original single-parent theorem, including the two-step loop and Riemann conditions. -/
theorem realizes : RealizesGeometry (W p) (G p) := by
  have rev (μ ν : Fin 4) : area (swapXY μ) (swapXY ν) = -area μ ν := by
    fin_cases μ <;> fin_cases ν <;> norm_num [area,swapXY]
  refine geometry_of_single_parent _ (unit p 0 ()) (reflectedTransport p) (tangent p)
    (tangent_injective p) (temporal_line p)
    (fun μ => (realizes_geometry p).step_invertible 0 () (swapXY μ))
    (fun μ => transport_lorentz p (swapXY μ)) (stepeq p) ?_
  simp only [reflectedTransport, lowering, rev]
  simp only [RiemannSymmetries,area]
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c d <;> ring

/-- This family fits its own coherent columns and the original axis and effect reading tests. -/
theorem fits : Fits (columns (W p)) (W p) (G p) := by
  refine ⟨unit p,rfl,realizes p,?_,?_⟩
  · apply (spectral_iff_reproduces (unit p) _).mp
    exact (spectral_iff (unit p) _).mpr (rooted_calibrated _ _)
  · intro k j v
    rw [same_axes]
    exact tangent_form p v

private theorem transport_ricci (g h : EventRepresentation) (he : g.transport = h.transport)
    (k : ℕ) (j : Word k) : intrinsicRicci g k j = intrinsicRicci h k j := by
  ext b ν
  simp only [intrinsicRicci,tangentCurvature,he]

/-- The transport contractions agree with the earlier reflected geometry. The tangent readings differ. -/
theorem ricci_eq (k : ℕ) (j : Word k) :
    intrinsicRicci (G p) k j = intrinsicRicci (reflectedGeometry p) k j :=
  transport_ricci _ _ (by simp only [G,reflectedGeometry,rootedRepresentation]) _ _

/-- The scalar has the opposite sign at every leaf, including the empty word at grade zero. -/
theorem negative_scalar (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (G p) k j L η = -(2 * ArcFamily.r p) :=
  by
    rw [leafScalar_intrinsic _ _ _ _ _ ((realizes p).nondegenerate k j L η)]
    have rr := reflected_scalar p k j L η
    rw [leafScalar_intrinsic _ _ _ _ _ ((reflected_realizes p).nondegenerate k j L η)] at rr
    rw [ricci_eq]
    exact rr

/-- The positive source normalization fails already at the root. -/
theorem not_field : ¬ FieldIdentity (W p) (G p) := by
  intro hf
  have e := source_tt_of_scalar _ _ (realizes p) hf 0 () _ (negative_scalar p 0 () 0 ())
  obtain ⟨_,s,t⟩ := source_structure (W p) 0 ()
  have le := add_nonneg (add_nonneg (s 1 (by decide)) (s 2 (by decide))) (s 3 (by decide))
  rw [t,e] at le
  linarith only [le,rpos p]

open PhaseCalculation
private theorem swapped_columns (k : ℕ) (j : Word k) :
    let z : ℂ := ArcFamily.phase p
    markedPauliCoordinates (W p k j) = exchange (labels 0 1) (labels 0 2) (labels 0 3) 1 1 z (z^2) := by
  intro z
  rw [matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M,z,labels,exchange,Matrix.single_apply]

/-- Compute the source from the reflected window defects. Inverting the phase ratio preserves the source. -/
theorem source_eq (k : ℕ) (j : Word k) : intrinsicSource (W p) k j =
    intrinsicSource (parent p) k j := by
  let z : ℂ := ArcFamily.phase p
  have hz : star z * z = 1 := (ArcFamily.phase p).property.1
  have hs : star (z^2) * z^2 = 1 := by rw [star_pow, ← mul_pow, hz, one_pow]
  have h : markedPauliCoordinates (W p k j) =
      Matrix.single 0 0 1 + Matrix.single 3 3 1 +
      Matrix.single 2 1 z + Matrix.single 1 2 (z^2) := swapped_columns p k j
  have h1 := phase_formula (W p) k j 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1 1 z (z^2) (by simp) (by simp) hz hs h
  have h2 := phase_formula (W p) k j 2 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1 1 (z^2) z (by simp) (by simp) hs hz
    (by rw [h]; abel)
  have ratio : z^2 / z = z := by rw [sq,mul_div_cancel_right₀ _ (PhaseCalculation.ne_phase hz)]
  have norm : ‖z^4 - 1‖ = ArcFamily.r p := by
    rw [show 4 = 2 * 2 from rfl,pow_mul]; exact norm_phase p
  obtain ⟨h11,h33⟩ := h1
  have h22 := h2.1
  rw [ratio,norm] at h33
  norm_num at h11 h22
  obtain ⟨off,_,tt⟩ := source_structure (W p) k j
  rw [h11,h22,h33] at tt
  change _ = sourceCoefficients (windowDefect (parent p) k j)
  unfold sourceCoefficients
  rw [source_value]
  ext i l
  by_cases e : i = l
  · subst l
    fin_cases i <;> norm_num [Matrix.diagonal_apply,h11,h22,h33]
    linarith
  · rw [off i l e,Matrix.diagonal_apply_ne _ e]

/-- In the event basis of each leaf the Einstein contraction equals minus the source derived there. -/
theorem opposite (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafEinstein (G p) k j L η = (-1:ℝ) • leafSource (W p) (G p) k j L η := by
  have e := (leaf_source_iff_branch_source (reflectedGeometry p)
    (reflected_realizes p).nondegenerate (intrinsicSource (parent p)) (-1)).mp
    (reflected_coupling p)
  suffices ∀ n w d ξ, leafEinstein (G p) n w d ξ =
      (-1:ℝ) • leafSource (W p) (G p) n w d ξ from this k j L η
  apply (leaf_source_iff_branch_source (G p) (realizes p).nondegenerate
    (intrinsicSource (W p)) (-1)).mpr
  intro n w
  dsimp only
  rw [ricci_eq,source_eq]
  exact e n w

/-- Coherent recording distinguishes the two parents since decoding recovers the changed entry. -/
theorem distinct_columns : columns (W p) ≠ columns (parent p) := by
  intro he
  have hw := (decode_columns (unit p)).symm.trans
    ((congrArg decoded he).trans (decode_columns (parent_unitary p)))
  have hh := matrix p 0 ()
  rw [hw,ColumnBridge.parent_pauli] at hh
  have eq := congrArg (fun T => T 1 2) hh
  change (1:ℂ) = (ArcFamily.phase p : ℂ)^2 at eq
  have norm := norm_phase p
  rw [← eq] at norm
  norm_num at norm
  linarith [rpos p]

/-- An axis reading and coherent recovery for a family’s own data do not force the positive field identity. -/
theorem fits_obstruction :
    Fits (columns (W p)) (W p) (G p) ∧
    (∀ k j, readAxes (W p k j) = readAxes (parent p k j)) ∧
    PathSnapshotContract (W p) (G p) ∧
    CanonicalDefectDecomposition (W p) ∧
    (∀ k j L η, leafEinstein (G p) k j L η =
      (-1:ℝ) • leafSource (W p) (G p) k j L η) ∧
    ¬FieldIdentity (W p) (G p) ∧ columns (W p) ≠ columns (parent p) :=
  ⟨fits p,fun k j => (same_axes p k j).trans (read_axes p k j).symm,
    path_snapshot_contract _ (unit p) _,canonical_defect_decomposition _,opposite p,
    not_field p,distinct_columns p⟩

open AdmissionAudit WindowExhaustion

/-- Use the admitted-chain dimension and ambient realization theorems together with the four child input tests. -/
theorem every_support {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (r : ∀ k, SupportAdvance (S k)) (b : (S 0).space = initialSupport I)
    (n : ∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) :
    (∀ k, Module.finrank ℂ (S k).space = 2 ^ k ∧
      Module.finrank ℂ (Module.End ℂ (S k).space) = 4 ^ k) ∧
    (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
    Matched.AllRecordUnitaries I S ∧ AmbientWindowRealization I S (W p) ∧
    (∀ k j μ, alignedChild (W p) k j μ = PalomarChallenge.liftWindow k (childWindow (W p) k j μ)) ∧
    FitsResponses childInputs (childOutputs (W p) 0) (W p,G p) :=
  ⟨every_admitted_chain I S r b n,every_frame S r b n, every_record S r b n, every_window S r b n _ (unit p), alignedChild_eq_lift _ (unit p),
    (child_fit_iff _ (unit p) _).mpr (fits p)⟩

/-- For these fixed coherent columns the only nonempty relation passing all joint probes returns the negative Einstein record. -/
theorem negative_law (Law : (ParentDirections × EventRepresentation) →
    ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop) :
    ((∃ U F, Law U F) ∧ ∀ U F, Law U F →
      Fits (columns (W p)) U.1 U.2 ∧ ∀ k j L, AgreeOnEvents (U.2.events k j L)
        (F k j L) (leafSource U.1 U.2 k j L)) ↔
      (∀ U F, Law U F ↔ U = (W p,G p) ∧
        F = fun k j L η => -leafEinstein (G p) k j L η) := by
  have e : leafSource (W p) (G p) = fun k j L η => -leafEinstein (G p) k j L η := by
    funext k j L η
    rw [opposite,neg_one_smul,neg_neg]
  rw [coherent_source_law _ _ (fits p),e]

/-- Each recorded block changes only by multiplication by a unit scalar.
The scalar may differ from one branch to another. -/
theorem block_relation (k : ℕ) (j : Word k) (μ : Fin 4) :
    ∃ d : ℂ, star d * d = 1 ∧ recordedBlock (W p k j) μ = d • recordedBlock (parent p k j) μ := by
  let d : ℂ := if μ = 1 then (ArcFamily.phase p : ℂ)^2 else 1
  have hd : star d * d = 1 := by
    unfold d
    split
    · rw [star_pow,← mul_pow,(ArcFamily.phase p).property.1,one_pow]
    · simp
  have h : recordedBlock (W p k j) μ = d • recordedBlock (parent p k j) μ := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (recordedBlock (W p k j) μ) =
      markedPauliCoordinates (d • recordedBlock (parent p 0 ()) μ)
    rw [map_smul,recordedBlock,recordedBlock,map_mul,ColumnBridge.orientation,matrix,
      map_mul,ColumnBridge.orientation,ColumnBridge.parent_pauli]
    ext i l
    rw [Matrix.smul_apply]
    by_cases e : i = 0
    · subst i
      rw [Matrix.single_mul_apply_same,Matrix.single_mul_apply_same]
      fin_cases μ <;> fin_cases l <;> simp [M,ColumnBridge.swap,d]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ e, Matrix.single_mul_apply_of_ne _ _ _ _ _ e,smul_zero]
  exact ⟨d,hd,h⟩

/-- All four effects agree because each recorded block enters together with its adjoint. -/
theorem same_effects (k : ℕ) (j : Word k) (μ : Fin 4) :
    measurementEffect (W p k j) μ = measurementEffect (parent p k j) μ := by
  obtain ⟨d,hd,h⟩ := block_relation p k j μ
  rw [measurementEffect,measurementEffect,h,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hd,one_smul]

/-- Push the signed equation from all refinement labels to regions and event snapshots using the submitted linearity theorem. -/
theorem event_sign (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (α β : Fin 4) :
    let g := G p
    let V := W p
    einsteinRecord g k j L α β = (-1 : ℂ) • sourceRecord V g k j L α β ∧
    (∀ D : Set EventPoint,
      eventNumerator L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) D =
      (-1 : ℂ) * eventNumerator L m ρ (g.events k j L)
        (fun η => (leafSource V g k j L η α β : ℂ)) D) ∧
    ∀ x : EventPoint,
      snapshotValue L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) x =
      (-1 : ℂ) * snapshotValue L m ρ (g.events k j L)
        (fun η => (leafSource V g k j L η α β : ℂ)) x := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,einsteinRecord,sourceRecord] using
    (event_component_pushforward L m ρ ((G p).events k j L) (leafEinstein (G p) k j L)
      (leafSource (W p) (G p) k j L) (-1) (opposite p k j L) α β)

/-- At every event with positive weight, the reduced metric contraction retains the negative scalar. -/
theorem reduced_negative (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventPoint)
    (hx : 0 < (eventWeight L m ρ ((G p).events k j L) {x}).re) :
    reducedScalar (G p) k j L m ρ x = -(2 * ArcFamily.r p) := by
  have hw := positive_weight_nonzero L m ρ ((G p).events k j L) x hx
  obtain ⟨η,hη⟩ := event_exists_of_weight_ne_zero L m ρ ((G p).events k j L) x hw
  rw [← leafScalar_snapshot _ _ (realizes p) k j L m ρ x hw η hη]
  simp only [negative_scalar]
  exact realSnapshot_const L m ρ ((G p).events k j L) _ x hw

/-- The two intrinsic Ricci matrices are negatives of each other. Use
the same event basis on both sides of this purely algebraic comparison. -/
theorem coefficient_at (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (a κ : ℝ) :
    leafRicci (G p) k j L η - (a * leafScalar (G p) k j L η) • leafMetric (G p) k j L η =
      κ • leafSource (W p) (G p) k j L η ↔ a = 1/2 ∧ κ = -1 := by
  let B : EventRepresentation := {G p with transport := fun _ _ => transport p}
  have same : eventBasis B k j L η = eventBasis (G p) k j L η := by
    ext i l
    simp only [eventBasis,B]
  have hd := (realizes p).nondegenerate k j L η
  have hb : (eventBasis B k j L η).det ≠ 0 := by rw [same]; exact hd
  have h := single_record_coefficients p B k j L η hb rfl a (-κ)
  have hr : intrinsicRicci (G p) (k+L) (appendWord j L η) =
      -intrinsicRicci B (k+L) (appendWord j L η) := by
    rw [ricci_eq,reflected_ricci,ArcFamily.intrinsicRicci_value p B _ _ rfl,
      ArcFamily.intrinsicRicci_value p (geometry p) _ _ rfl]
  have hs : leafScalar (G p) k j L η = -leafScalar B k j L η := by
    rw [leafScalar_intrinsic _ _ _ _ _ hd,leafScalar_intrinsic _ _ _ _ _ hb,hr,
      Matrix.transpose_neg,mul_neg,Matrix.trace_neg]
  rw [leafRicci_intrinsic _ _ _ _ _ hb,leafMetric,leafSource,same,neg_smul] at h
  rw [leafRicci_intrinsic _ _ _ _ _ hd,leafMetric,leafSource,source_eq,hr,hs,
    mul_neg,neg_mul,mul_neg,neg_smul,neg_sub_neg]
  rw [← neg_inj,neg_sub,h]
  exact and_congr_right fun _ => neg_eq_iff_eq_neg

/-- Joint event probes separate the two coefficients at each record,
including when several labels have the same event coordinates. -/
theorem event_coefficients (k : ℕ) (j : Word k) (L : ℕ) (a κ : Word L → ℝ) :
    AgreeOnEvents ((G p).events k j L)
      (fun η => leafRicci (G p) k j L η - (a η * leafScalar (G p) k j L η) • leafMetric (G p) k j L η)
      (fun η => κ η • leafSource (W p) (G p) k j L η) ↔
    ∀ η, a η = 1/2 ∧ κ η = -1 := by
  rw [agreeOnEvents_iff,funext_iff]
  exact forall_congr' (fun η => coefficient_at p k j L η (a η) (κ η))

/-- Within the two-coefficient tensor equation the unique pair for this family is (1/2, −1). -/
theorem coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci (G p) k j L η -
      (a * leafScalar (G p) k j L η) • leafMetric (G p) k j L η =
      κ • leafSource (W p) (G p) k j L η) ↔
      a = 1/2 ∧ κ = -1 := by
  exact ⟨fun h => (coefficient_at p 0 () 0 () a κ).mp (h 0 () 0 ()),
    fun h k j L η => (coefficient_at p k j L η a κ).mpr h⟩

/-- The coherent entry test fails at every history. -/
theorem fails_marked (k : ℕ) (j : Word k) : ¬ MarkedTest (W p k j) := by
  intro h
  have e := h.2.1
  rw [matrix] at e
  change ((ArcFamily.phase p : ℂ)^2).re = 1 at e
  simp [ArcFamily.phase,pow_two] at e
  nlinarith [p.circle,p.hb]

/-- The more restrictive Ordered predicate would imply the positive equation and hence excludes this parent. -/
theorem outside_ordered : ¬ MeasurementRecovery.Ordered (W p) (G p) :=
  fun ho => not_field p (ordered_forces_field ho (realizes p))

/-- The two spatial transports have a nonzero commutator at the root. -/
theorem genuine_curvature : ∃ k j μ ν, μ < ν ∧ ∃ v : EventPoint,
    tangentCurvature (G p) k j μ ν *ᵥ v ≠ 0 := by
  refine ⟨0,(),1,2,by decide,Pi.single 1 1,?_⟩
  change (transport p 2 * transport p 1 - transport p 1 * transport p 2) *ᵥ Pi.single 1 1 ≠ 0
  rw [← neg_sub,Matrix.neg_mulVec,neg_ne_zero]
  exact ArcFamily.curvature_nonzero p

/-- The reduced scalars disagree across all positive-weight events of the two
families, even at different grades, parameters, horizons and input states. -/
theorem separation (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventPoint)
    (hx : 0 < (eventWeight L m ρ ((geometry p).events k j L) {x}).re)
    (q : Arc) (n : ℕ) (w : Word n) (d b : ℕ)
    (τ : Operator (Word d × Copies SourceIndex b)) (y : EventPoint)
    (hy : 0 < (eventWeight d b τ ((G q).events n w d) {y}).re) :
    reducedScalar (geometry p) k j L m ρ x ≠ reducedScalar (G q) n w d b τ y := by
  have hw := positive_weight_nonzero L m ρ ((geometry p).events k j L) x hx
  obtain ⟨η,hη⟩ := event_exists_of_weight_ne_zero L m ρ ((geometry p).events k j L) x hw
  rw [reduced_negative q _ _ _ _ _ _ hy,
    ← leafScalar_snapshot _ _ (realizes_geometry p) k j L m ρ x hw η hη]
  simp only [ArcFamily.scalar]
  rw [realSnapshot_const L m ρ ((geometry p).events k j L) _ x hw]
  linarith [rpos p,rpos q]

private theorem initial_columns (k : ℕ) (j : Word k) :
    let z : ℂ := ArcFamily.phase p
    markedPauliCoordinates (parent p k j) = exchange (labels 0 1) (labels 0 2) (labels 0 3) 1 1 z 1 := by
  intro z
  change markedPauliCoordinates (parent p 0 ()) = _
  rw [ColumnBridge.parent_pauli]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ColumnBridge.swap,z,labels,exchange,Matrix.single_apply]

private theorem inverse_model (u v : unitary ℂ) (he : (u : ℂ) = star (v : ℂ)) (n : Fin 6) :
    BoundaryV2.spatialSwapPlaquetteInPauli u n =
      (BoundaryV2.spatialSwapPlaquetteInPauli v n)ᴴ := by
  unfold BoundaryV2.spatialSwapPlaquetteInPauli
  split_ifs
  all_goals
    try exact Matrix.conjTranspose_one.symm
  all_goals
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp [he]

private theorem unmark (A B : WindowOperator) (D : Operator (Fin 4))
    (ha : markedPauliCoordinates A = Dᴴ ∨ markedPauliCoordinates A = -Dᴴ)
    (hb : markedPauliCoordinates B = D ∨ markedPauliCoordinates B = -D) :
    A = Bᴴ ∨ A = -Bᴴ := by
  have e : markedPauliCoordinates Bᴴ = (markedPauliCoordinates B)ᴴ := map_star _ _
  have hn : markedPauliCoordinates (-Bᴴ) = -(markedPauliCoordinates B)ᴴ := by rw [map_neg,e]
  rcases ha with h|h <;> rcases hb with q|q
  · exact Or.inl (markedPauliCoordinates.injective (h.trans (e.trans (by rw [q])).symm))
  · right
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates A = markedPauliCoordinates (-Bᴴ)
    rw [h,hn,q,Matrix.conjTranspose_neg,neg_neg]
  · right
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates A = markedPauliCoordinates (-Bᴴ)
    rw [h,hn,q]
  · left
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates A = markedPauliCoordinates Bᴴ
    rw [h,e,q,Matrix.conjTranspose_neg]

/-- The original phase table gives adjoint plaquettes up to a central sign, for every ordered pair of child labels. -/
theorem inverse_faces (k : ℕ) (j : Word k) (μ ν : Fin 4) (h : μ < ν) :
    let A := windowPlaquette (W p) k j μ ν
    let B := windowPlaquette (parent p) k j μ ν
    A = Bᴴ ∨ A = -Bᴴ := by
  let z : ℂ := ArcFamily.phase p
  have hz : star z * z = 1 := (ArcFamily.phase p).property.1
  have hs : star (z^2) * z^2 = 1 := by rw [star_pow, ← mul_pow, hz, one_pow]
  have ho : star (1 : ℂ) * 1 = 1 := by simp
  have eq : (modelPhase z (z^2) hz hs : ℂ) = star (modelPhase z 1 hz ho : ℂ) :=
    reflected_ratio z hz
  obtain ⟨n,hen⟩ := (faces 0).surjective (⟨(μ,ν),h⟩ : ChallengeIV.Face)
  have a := face_table 0 (W p) (unit p) k j 1 1 z (z^2) ho hz hs (Or.inl rfl) (swapped_columns p k j) n
  have b := face_table 0 (parent p) (parent_unitary p) k j 1 1 z 1 ho hz ho (Or.inl rfl) (initial_columns p k j) n
  have id0 : PhaseCalculation.axes 0 = Equiv.refl _ := by ext i; fin_cases i <;> rfl
  simp only [hen,id0,Equiv.coe_refl,Matrix.submatrix_id_id,BoundaryV2.spatialSwapParent_plaquette] at a b
  rw [inverse_model _ _ eq n] at a
  exact unmark _ _ _ a b

private theorem gram_reversed (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k) (μ ν : Fin 4) (hlt : μ < ν)
    (hf : windowPlaquette V k j μ ν = (windowPlaquette U k j μ ν)ᴴ ∨
      windowPlaquette V k j μ ν = -(windowPlaquette U k j μ ν)ᴴ) :
    leftGram V k j μ ν = leftGram U k j μ ν ∧ rightGram V k j μ ν = rightGram U k j μ ν := by
  let f : ChallengeIV.Face := ⟨(μ,ν),hlt⟩
  have formula (A : ParentDirections) (ha : UnitaryDirections A) :
      let P := windowPlaquette A k j μ ν
      ChallengeIV.faceLeftGram (sourceParent A ha k j) f =
        (8 : ℂ) • (1 : WindowOperator) - Pᴴ.trace • P - P.trace • Pᴴ :=
    ActualJointSpectrum.gram_formula (sourceParent A ha k j) μ ν
  have he : ChallengeIV.faceLeftGram (sourceParent V hV k j) f =
      ChallengeIV.faceLeftGram (sourceParent U hU k j) f := by
    rw [formula,formula]
    rcases hf with h|h <;> rw [h] <;>
      simp only [Matrix.conjTranspose_neg,Matrix.conjTranspose_conjTranspose,
        Matrix.trace_neg,neg_smul,smul_neg,neg_neg] <;> abel
  exact ⟨(leftGram_source V hV k j f).trans (he.trans (leftGram_source U hU k j f).symm),
    (rightGram_source V hV k j f).trans (he.trans (rightGram_source U hU k j f).symm)⟩

/-- Taking the adjoint up to sign takes the two-sided operator to its adjoint. -/
theorem barred_reversed (P Q : WindowOperator) (h : P = Qᴴ ∨ P = -Qᴴ) :
    barred P = star (barred Q) := by
  rw [Matrix.star_eq_conjTranspose,barred_adjoint]
  rcases h with rfl|rfl
  · rfl
  · ext i l
    simp [barred,twoSided, Matrix.kroneckerMap_apply]

private theorem algebra_le_reversed (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k)
    (hf : ∀ μ ν : Fin 4, μ < ν →
      let P := windowPlaquette V k j μ ν
      let Q := windowPlaquette U k j μ ν
      P = Qᴴ ∨ P = -Qᴴ) :
    typeAlgebra V k j ≤ typeAlgebra U k j := by
  apply StarAlgebra.adjoin_le
  rintro A ⟨μ,ν,hlt,he⟩
  have h := hf μ ν hlt
  obtain ⟨hl,hr⟩ := gram_reversed V U hV hU k j μ ν hlt h
  change A ∈ typeAlgebra U k j
  rcases he with rfl|rfl|rfl
  · rw [hl]
    apply StarAlgebra.subset_adjoin ℂ _
    exact ⟨μ,ν,hlt,Or.inl rfl⟩
  · rw [hr]
    apply StarAlgebra.subset_adjoin ℂ _
    exact ⟨μ,ν,hlt,Or.inr (Or.inl rfl)⟩
  · rw [barred_reversed _ _ h]
    apply star_mem
    apply StarAlgebra.subset_adjoin ℂ _
    exact ⟨μ,ν,hlt,Or.inr (Or.inr rfl)⟩

/-- Reversing the plaquettes preserves both Gram generators and replaces the third
generator by its adjoint. The generated star algebra is therefore unchanged. -/
theorem same_algebra (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k)
    (hf : ∀ μ ν : Fin 4, μ < ν →
      let P := windowPlaquette V k j μ ν
      let Q := windowPlaquette U k j μ ν
      P = Qᴴ ∨ P = -Qᴴ) :
    typeAlgebra V k j = typeAlgebra U k j := by
  refine le_antisymm (algebra_le_reversed V U hV hU k j hf)
    (algebra_le_reversed U V hU hV k j ?_)
  intro μ ν hlt
  dsimp only
  rcases hf μ ν hlt with e | e <;> simp [e]

private theorem reverse_image (P Q : WindowOperator) (hQ : IsMatrixUnitary Q)
    (h : P = Qᴴ ∨ P = -Qᴴ) (X : WindowOperator) :
    ∃ Y : WindowOperator, act (barred P - 1) X = act (barred Q - 1) Y := by
  refine ⟨-(Qᴴ * X * Q), ?_⟩
  have e : act (barred P) X = Qᴴ * X * Q := by
    rcases h with rfl | rfl <;> simp [barred_apply, adjointAction]
  rw [act_sub,act_sub,act_one,act_one,e,barred_apply,adjointAction]
  rw [mul_neg,neg_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hQ.2,Matrix.one_mul,
    Matrix.mul_assoc X Q Qᴴ,hQ.2,Matrix.mul_one]
  abel

private theorem defect_images (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k) (μ ν : Fin 4)
    (hf : let P := windowPlaquette V k j μ ν; let Q := windowPlaquette U k j μ ν; P = Qᴴ ∨ P = -Qᴴ) (Z : WindowOperator) :
    (∃ X, Z = act (windowDefect V k j μ ν) X) ↔
    (∃ Y, Z = act (windowDefect U k j μ ν) Y) := by
  have hu (L : ParentDirections) (hL : UnitaryDirections L) :
      IsMatrixUnitary (windowPlaquette L k j μ ν) := by
    have a := childWindow_unitary L hL k j μ
    have b := childWindow_unitary L hL k j ν
    exact matrixUnitary_mul (matrixUnitary_mul (matrixUnitary_mul a b)
      (BoundaryV2.isMatrixUnitary_adjoint a)) (BoundaryV2.isMatrixUnitary_adjoint b)
  have hr : windowPlaquette U k j μ ν = (windowPlaquette V k j μ ν)ᴴ ∨
      windowPlaquette U k j μ ν = -(windowPlaquette V k j μ ν)ᴴ := by
    rcases hf with h|h
    · left; rw [h,Matrix.conjTranspose_conjTranspose]
    · right; rw [h,Matrix.conjTranspose_neg,Matrix.conjTranspose_conjTranspose,neg_neg]
  constructor
  · rintro ⟨X,rfl⟩
    exact reverse_image _ _ (hu U hU) hf X
  · rintro ⟨Y,rfl⟩
    exact reverse_image _ _ (hu V hV) hr Y

/-- Taking each plaquette to its adjoint up to sign preserves the entire defect space. -/
theorem same_space (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k)
    (hf : ∀ μ ν : Fin 4, μ < ν → let P := windowPlaquette V k j μ ν; let Q := windowPlaquette U k j μ ν; P = Qᴴ ∨ P = -Qᴴ) :
    defectSpace V k j = defectSpace U k j := by
  unfold defectSpace defectSeed
  apply congrArg ternaryHull
  apply congrArg (Submodule.span ℂ)
  ext Z
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun μ => exists_congr fun ν =>
    and_congr_right fun h => defect_images V U hV hU k j μ ν (hf μ ν h) Z

/-- Activity of an arbitrary test depends only on the defect images. -/
theorem same_activity (V U : ParentDirections) (hV : UnitaryDirections V)
    (hU : UnitaryDirections U) (k : ℕ) (j : Word k)
    (hf : ∀ μ ν : Fin 4, μ < ν → let P := windowPlaquette V k j μ ν; let Q := windowPlaquette U k j μ ν; P = Qᴴ ∨ P = -Qᴴ) (A : SourceOperator) :
    active V k j A ↔ active U k j A := by
  constructor
  · rintro ⟨μ,ν,h,X,hX⟩
    obtain ⟨Y,e⟩ := (defect_images V U hV hU k j μ ν (hf μ ν h) _).mp ⟨X,rfl⟩
    exact ⟨μ,ν,h,Y,by rw [← e]; exact hX⟩
  · rintro ⟨μ,ν,h,Y,hY⟩
    obtain ⟨X,e⟩ := (defect_images V U hV hU k j μ ν (hf μ ν h) _).mpr ⟨Y,rfl⟩
    exact ⟨μ,ν,h,X,by rw [← e]; exact hY⟩

/-- Both constructions retain exactly the same minimal central projections at every history. -/
theorem type_equality (k : ℕ) (j : Word k) :
    retainedTypes (W p) k j = retainedTypes (parent p) k j := by
  apply Finset.ext
  intro A
  rw [retainedTypes_spec,retainedTypes_spec,
    same_algebra _ _ (unit p) (parent_unitary p) k j (inverse_faces p k j),
    same_activity _ _ (unit p) (parent_unitary p) k j (inverse_faces p k j)]

/-- Use the earlier arc enumeration via equality of the projection sets. This counts types, independent of occupation. -/
theorem active_count (k : ℕ) (j : Word k) :
    Fintype.card (TypeAt (W p) k j) = if 2 * ArcFamily.r p = 4 then 10 else 12 := by
  rw [← ArcFamily.typeAt_count p k j]
  unfold TypeAt
  rw [type_equality]

/-- Summing the same retained projections gives the same active support. -/
theorem support_eq (k : ℕ) (j : Word k) :
    typeSupport (W p) k j = typeSupport (parent p) k j := by
  unfold typeSupport
  rw [type_equality]

/-- The defect space remains full because the image of every ordered defect is unchanged. -/
theorem full_defect (k : ℕ) (j : Word k) : defectSpace (W p) k j = ⊤ :=
  (same_space _ _ (unit p) (parent_unitary p) k j (inverse_faces p k j)).trans
    (ArcFamily.swap_defectSpace p k j)

open Moving Matched

/-- The common support has the original action kernel on the marked matrices. -/
theorem detects : DetectsAction (W p) := by
  intro k j s hs H
  rw [support_eq]
  exact Matched.ArcProof.swap_detects p k j s hs H

/-- Injectivity of each recording map transfers the infinitesimal kernel test. -/
theorem detects_generators : DetectsGenerators (W p) := by
  intro k j s hs h
  have hi := matrixRecord_injective _ (unit p k j) s hs
  have hj := matrixRecord_injective _ (parent_unitary p k j) s hs
  simpa only [support_eq,map_eq_zero_iff _ hi,map_eq_zero_iff _ hj] using
    Matched.ArcProof.swap_detects_generators p k j s hs h

/-- Construct the recorded marked action for each spatial label, using the common defect space and the new recording map. -/
theorem recorded (s : Fin 4) (hs : s ≠ 0) : ∃ N : MarkedComparison (W p) s,
    Nonempty (RetainedComparison N) ∧ Recorded N := by
  have hc (k : ℕ) (j : Word k) : MarkedComplete (W p) k j s := by
    unfold MarkedComplete
    rw [same_space _ _ (unit p) (parent_unitary p) k j (inverse_faces p k j)]
    exact swap_marked_complete p k j s
  let N := comparisonFor (W p) (unit p) (fun _ _ => rfl) s hs hc
  refine ⟨N,⟨retainedFor (unit p) N⟩,pairHom s hs,
    closedPair (W p 0 ()) (unit p 0 ()) s hs,?_⟩
  refine ⟨?_,fun k j => detects_generators p k j s hs,?_⟩
  · intro h
    obtain ⟨γ,hγ⟩ := generator_record h
    exact ⟨γ,fun k j X => hγ (W p k j) (unit p k j) s hs X⟩
  · intro H
    have recH (k : ℕ) (j : Word k) :
        barred (closedPair (W p 0 ()) (unit p 0 ()) s hs H).val * linkRecordInclusion (W p k j) =
          linkRecordInclusion (W p k j) * barred (pairHom s hs H).val :=
      closed_record _ (unit p k j) s hs H
    exact ⟨Matched.records _ (unit p) _ _ recH,
      fun X => (pair_upper s hs H X).trans (N.matrix_action H X).symm,
      fun X => (pair_lower s hs H X).trans (N.matrix_adjoint H X).symm,
      fun k j => ⟨recH k j,recorded_defect _ (unit p) k j s hs H⟩⟩

/-- The example passes every other entry of MarkedTest. The real part in row X and column Y falls below one. -/
theorem other_entries (k : ℕ) (j : Word k) :
    let A := markedPauliCoordinates (W p k j)
    (A 0 0).re = 1 ∧ (A 3 3).re = 1 ∧ 0 < (A 2 1).re ∧ 0 < (A 2 1).im ∧ (A 1 2).re < 1 := by
  rw [matrix]
  change (1:ℂ).re = 1 ∧ (1:ℂ).re = 1 ∧ 0 < (ArcFamily.phase p : ℂ).re ∧
    0 < (ArcFamily.phase p : ℂ).im ∧ ((ArcFamily.phase p : ℂ)^2).re < 1
  simp [ArcFamily.phase,pow_two,p.ha,p.hb]
  nlinarith [p.circle,p.hb]

/-- The retained projections agree and the marked action, generator and recording tests still hold. -/
theorem recorded_rigidity :
    (∀ k j, retainedTypes (W p) k j = retainedTypes (parent p) k j) ∧
    (∀ k j, defectSpace (W p) k j = ⊤) ∧
    CanonicalDefectDecomposition (W p) ∧
    DetectsAction (W p) ∧ DetectsGenerators (W p) ∧
    OrderedActions (W p) (unit p) (G p) ∧
    (∀ s : Fin 4, s ≠ 0 → ∃ N : MarkedComparison (W p) s,
      Nonempty (RetainedComparison N) ∧ Recorded N) ∧
    Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 :=
  ⟨type_equality p,full_defect p,canonical_defect_decomposition _,detects p,
    detects_generators p,recorded_everywhere _ (unit p) (fun _ _ => rfl) _,recorded p,
    twelve_generators⟩

open Part9Draft.OccurrenceAndSharedRoot.ConditionalObstruction

/-- Induct from the empty continuation. Every word acquires one scalar
of modulus one, even when the word has zero weight in the generated state. -/
theorem continuation_phase (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    ∃ d : ℂ, star d * d = 1 ∧ continuation (W p) k j L η =
      d • continuation (parent p) k j L η := by
  induction L with
  | zero =>
    cases η
    exact ⟨1,by simp,by simp [continuation]⟩
  | succ n ih =>
    rcases η with ⟨ξ,μ⟩
    obtain ⟨c,hc,e⟩ := ih ξ
    obtain ⟨d,hd,f⟩ := block_relation p (k+n) (appendWord j n ξ) μ
    refine ⟨d*c,?_,?_⟩
    · rw [star_mul,mul_assoc,← mul_assoc (star d),hd,one_mul,hc]
    · rw [continuation,continuation,e,f,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

/-- All branch operations agree for every input matrix. This tests each
label separately. Interference between distinct labels is a different test. -/
theorem same_operations (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (X : WindowOperator) :
    adjointAction (continuation (W p) k j L η) X =
      adjointAction (continuation (parent p) k j L η) X := by
  obtain ⟨d,hd,e⟩ := continuation_phase p k j L η
  rw [e,adjointAction,adjointAction,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm d,hd,one_smul]

/-- Transfer the temporal block and inactivity tests without assuming the field equation. -/
theorem recording_conditions : RecordingConditions (W p) := by
  have hc := arc_conditions p
  refine ⟨unit p,?_,?_,?_⟩
  · intro k j
    obtain ⟨d,_,e⟩ := block_relation p k j 0
    obtain ⟨c,h⟩ := hc.row k j
    exact ⟨d*c,by rw [e,h,smul_smul]⟩
  · intro k j μ h
    obtain ⟨d,_,e⟩ := block_relation p k j μ
    rw [e,Matrix.smul_mul,hc.others k j μ h,smul_zero]
  · intro k j
    rw [support_eq]
    exact hc.inactive k j

/-- Reuse the original D033 formula. The generated density agrees even
on off-diagonal blocks. This refers to the temporal initial corner. -/
theorem same_density (k : ℕ) (j : Word k) (L : ℕ) :
    Omega (W p) k j L = Omega (parent p) k j L := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  change omegaBlock (W p) k j L η ξ a b = omegaBlock (parent p) k j L η ξ a b
  rw [recording_omega_block _ (recording_conditions p),recording_omega_block _ (arc_conditions p)]

/-- The first symbol is read by the shared-root distance indicator. The
rest is transported from the child, with no inverse of the event map. -/
theorem from_tree (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (ξ : Word n) :
    (G p).events k j (n+1) (firstWord n μ ξ) =
      distanceIndicators (wordList (n+1) (firstWord n μ ξ)) +
        ((G p).transport k j μ)⁻¹ *ᵥ (G p).events (k+1) (j,μ) n ξ :=
  FrameReadings.continuation_reading (unit p) (realizes p) (fits p).spectrum k j n μ ξ

/-- No common pair of coefficients exists in this weaker class of fits, even with
the entire generated D033 density and every individual branch operation fixed.
The two witnesses have different coherent columns. The positive result for
a fixed arc column and the marked output theorem remain unchanged. -/
theorem no_common_coefficients :
    ¬ ∃ a κ : ℝ, ∀ (V : ParentDirections) (g : EventRepresentation),
      Fits (columns V) V g → PathSnapshotContract V g →
      (∀ k j μ, measurementEffect (V k j) μ = measurementEffect (parent p k j) μ) →
      (∀ k j, readAxes (V k j) = readAxes (parent p k j)) →
      (∀ k j, retainedTypes V k j = retainedTypes (parent p) k j) →
      (∀ k j L, Omega V k j L = Omega (parent p) k j L) →
      (∀ k j L η X, adjointAction (continuation V k j L η) X =
        adjointAction (continuation (parent p) k j L η) X) →
      DetectsAction V → DetectsGenerators V →
      (∀ k j L η, leafRicci g k j L η -
        (a * leafScalar g k j L η) • leafMetric g k j L η = κ • leafSource V g k j L η) := by
  rintro ⟨a,κ,h⟩
  have hp := (ArcFamily.coefficients p a κ).mp
    (h _ _ (ExclusionChain.actual p) (path_snapshot_contract _ (parent_unitary p) _)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (Matched.ArcProof.swap_detects p) (Matched.ArcProof.swap_detects_generators p))
  have hn := (coefficients p a κ).mp
    (h _ _ (fits p) (path_snapshot_contract _ (unit p) _) (same_effects p)
      (fun k j => (same_axes p k j).trans (read_axes p k j).symm)
      (type_equality p) (same_density p) (same_operations p) (detects p) (detects_generators p))
  linarith [hp.2,hn.2]


/-- No function of the individual branch operations can return the signed
root scalar for every fit when the coherent column is omitted. It suffices to test the pair at one arc parameter.
Full child tables distinguish the two inputs by different_child_tables. -/
theorem no_scalar_rule :
    ¬ ∃ f : ((k : ℕ) → Word k → (L : ℕ) → Word L → WindowOperator → WindowOperator) → ℝ,
      ∀ (V : ParentDirections) (g : EventRepresentation), Fits (columns V) V g →
        f (fun k j L η X => adjointAction (continuation V k j L η) X) =
          leafScalar g 0 () 0 () := by
  rintro ⟨f,h⟩
  let q := FrameReadings.examplePhase
  have same : (fun k (j : Word k) L (η : Word L) X =>
      adjointAction (continuation (W q) k j L η) X) =
      (fun k (j : Word k) L (η : Word L) X =>
      adjointAction (continuation (parent q) k j L η) X) := by
    funext k j L η X
    exact same_operations q k j L η X
  have e := (h _ _ (fits q)).symm.trans ((congrArg f same).trans (h _ _ (ExclusionChain.actual q)))
  rw [negative_scalar,ArcFamily.scalar] at e
  linarith only [e,rpos q]

/-- Fixing the full recording columns resolves the ambiguity. Any other
fit on either column recovers the same parent, geometry and signed law. -/
theorem both_columns :
    (∀ V g, Fits (columns (parent p)) V g →
      V = parent p ∧ g = geometry p ∧ FieldIdentity V g) ∧
    (∀ V g, Fits (columns (W p)) V g →
      V = W p ∧ g = G p ∧ ∀ k j L η, leafEinstein g k j L η =
        (-1:ℝ) • leafSource V g k j L η) := by
  constructor
  · intro V g h
    obtain ⟨rfl,rfl⟩ := ExclusionChain.unique (ExclusionChain.actual p) h
    exact ⟨rfl,rfl,ArcFamily.field p⟩
  · intro V g h
    obtain ⟨rfl,rfl⟩ := ExclusionChain.unique (fits p) h
    exact ⟨rfl,rfl,opposite p⟩


/-- With the labels and decoder fixed, W uses the earlier lift c ↦ b² conjugate(c)
at c = 1. Its read entry b is unchanged. The inverse ratio is relative to c. -/
theorem active_parent (k : ℕ) (j : Word k) :
    let b : ℂ := ArcFamily.phase p
    markedPauliCoordinates (W p k j) =
      PhaseCalculation.exchange 1 2 3 1 1 b (reflectEntry b 1) ∧
    phaseReading (columns (W p) k j) = phaseReading (column p) ∧
    b / reflectEntry b 1 = (b / 1)⁻¹ ∧ reflectEntry b (reflectEntry b 1) = 1 := by
  intro b
  have hb : star b * b = 1 := (ArcFamily.phase p).property.1
  refine ⟨?_,?_,(active_ratio b 1 hb (by simp)).2.1,reflect_involution b 1 hb⟩
  · rw [reflectEntry,star_one,mul_one]
    exact swapped_columns p k j
  · rw [phaseReading_column,columns,phaseReading,decode_closedColumn _ (unit p k j)]
    change markedPauliCoordinates (W p k j) 2 1 = _
    rw [matrix]
    rfl

/-- Every branch tested on all four actual child inputs distinguishes these
two parents at every history. No branch operation on a density matrix is used here. -/
theorem different_child_tables (μ : Fin 4) (k : ℕ) (j : Word k) :
    childOutputs (W p) μ k j ≠ childOutputs (parent p) μ k j := by
  intro he
  have eq := (child_outputs_iff _ _ (unit p) (parent_unitary p) μ k j).mp he
  apply distinct_columns p
  funext n w
  exact congrArg closedColumn eq

/-- Passive inversion agrees with the original decoded pair. The active
partner satisfies Fits on its own column but cannot fit the original column.
The earlier fixed-parent tangent reflection still fails its reading. -/
theorem chart_and_partner :
    (∀ U, (∃ q : Arc, (phaseReading (column q))⁻¹ = (phaseReading (column p))⁻¹ ∧
       Matches (column q) U) ↔ U = (parent p, geometry p)) ∧
    (∀ k j, phaseReading (columns (W p) k j) = phaseReading (column p)) ∧
    Fits (columns (W p)) (W p) (G p) ∧
    ¬ Fits (columns (parent p)) (W p) (G p) ∧
    (∀ μ k j, childOutputs (W p) μ k j ≠ childOutputs (parent p) μ k j) ∧
    ¬ MeasuredIntervals.Reads (column p) (reflectedGeometry p) := by
  exact ⟨reciprocal_chart_iff p,fun k j => (active_parent p k j).2.1,
    fits p,fun h => distinct_columns p h.data,different_child_tables p,reflection_fails_reading p⟩



end RelativePhase
end
end PalomarChallenge.Uniqueness
