module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.ChildInputs
@[expose] public section

/-!
# Ordered readings force a unit-circle entry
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

end
end PalomarChallenge.Uniqueness
