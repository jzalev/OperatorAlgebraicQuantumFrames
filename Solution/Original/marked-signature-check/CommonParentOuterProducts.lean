module
public import RotatedRecordBaskets
public import FaceSignatureSurjectivity
@[expose] public section

/-! Outer products in the full four-line window, using ONE parent frame.
The observables below are the actual recorded face observables. This file
does not replace the unrecorded defect bimodule by the full matrix algebra. -/
namespace CommonParentOuterProducts
open ChallengeIV BoundaryV2 MarkedSignatures RotatedRecordBaskets
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Unscaled outer products; the Pauli operators are not normalized. -/
def outer (a b : Fin 4) : M := rawOuter (pauli a) (pauli b)

theorem line_outer (i a b : Fin 4) :
    pauliLine i * outer a b = if i = a then outer a b else 0 := by
  simp only [pauliLine,outer,Matrix.smul_mul,outer_mul,pauli_trace_inner,smul_smul]
  by_cases h : i = a
  · subst a
    simp
  · simp [h]

theorem outer_line (a b i : Fin 4) :
    outer a b * pauliLine i = if b = i then outer a b else 0 := by
  simp only [pauliLine,outer,Matrix.mul_smul,outer_mul,pauli_trace_inner,smul_smul]
  by_cases h : b = i
  · subst i
    simp
  · simp [h]

theorem outer_product (a b c d : Fin 4) :
    outer a b * outer c d = if b = c then (2:ℂ) • outer a d else 0 := by
  simp only [outer,outer_mul,pauli_trace_inner]
  split_ifs <;> simp

theorem outer_nonzero (a b : Fin 4) : outer a b ≠ 0 := by
  intro h
  have hp := outer_product a b b a
  rw [h,Matrix.zero_mul,ite_eq_left rfl] at hp
  have hd : outer a a = (2:ℂ) • pauliLine a := by
    simp [outer,pauliLine,smul_smul]
  rw [hd,smul_smul] at hp
  have ht := congrArg Matrix.trace hp
  simp [Matrix.trace_smul,trace_line] at ht

def rotatedOuter (V : U4) (a b : Fin 4) : M := coordinates (star V) (outer a b)

theorem rotated_nonzero (V : U4) (a b : Fin 4) : rotatedOuter V a b ≠ 0 := by
  intro h
  have he : coordinates V (rotatedOuter V a b) = outer a b := by
    change adjointAction (V:M) (adjointAction (V:M)ᴴ (outer a b)) = _
    rw [adjointAction_comp,(unitary_eqs V).2]
    simp [adjointAction]
  have hh := congrArg (coordinates V) h
  rw [he] at hh
  exact outer_nonzero a b (by simpa [coordinates,adjointAction] using hh)

theorem ball_outer (V : U4) (i a b : Fin 4) :
    ball V i * rotatedOuter V a b = if i = a then rotatedOuter V a b else 0 := by
  rw [ball,rotatedOuter,← coordinate_mul,line_outer]
  split_ifs <;> simp [coordinates,adjointAction]

theorem outer_ball (V : U4) (a b i : Fin 4) :
    rotatedOuter V a b * ball V i = if b = i then rotatedOuter V a b else 0 := by
  rw [ball,rotatedOuter,← coordinate_mul,outer_line]
  split_ifs <;> simp [coordinates,adjointAction]

theorem recorded_left (V : U4) (A : M) (a b : Fin 4) :
    recorded V A * rotatedOuter V a b = response A a • rotatedOuter V a b := by
  unfold recorded
  rw [Matrix.sum_mul,Finset.sum_eq_single a]
  · simp [ball_outer]
  · intro i _ hi
    simp [ball_outer,hi]
  · simp

theorem recorded_right (V : U4) (A : M) (a b : Fin 4) :
    rotatedOuter V a b * recorded V A = response A b • rotatedOuter V a b := by
  unfold recorded
  rw [Matrix.mul_sum,Finset.sum_eq_single b]
  · simp [outer_ball]
  · intro i _ hi
    simp [outer_ball,Ne.symm hi]
  · simp

theorem basket_outer (V : U4) (A B : M) (z w : ℂ) (a b : Fin 4) :
    basket V A z * rotatedOuter V a b * basket V B w =
      if response A a = z ∧ response B b = w then rotatedOuter V a b else 0 := by
  have hl : basket V A z * rotatedOuter V a b =
      if response A a = z then rotatedOuter V a b else 0 := by
    unfold basket
    rw [Matrix.sum_mul,Finset.sum_eq_single a]
    · split_ifs <;> simp [ball_outer]
    · intro i _ hi
      split_ifs <;> simp [ball_outer,hi]
    · simp
  have hr : rotatedOuter V a b * basket V B w =
      if response B b = w then rotatedOuter V a b else 0 := by
    unfold basket
    rw [Matrix.mul_sum,Finset.sum_eq_single b]
    · split_ifs <;> simp [outer_ball]
    · intro i _ hi
      split_ifs <;> simp [outer_ball,Ne.symm hi]
    · simp
  rw [hl]
  by_cases ha : response A a = z <;> by_cases hb : response B b = w <;>
    simp [ha,hb,hr]

theorem nonzero_corner (V : U4) (A B : M) (z w : ℂ) :
    (∃ X : M, basket V A z * X * basket V B w ≠ 0) ↔
      (∃ a : Fin 4, response A a = z) ∧ (∃ b : Fin 4, response B b = w) := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hz : basket V A z = 0 := by
        unfold basket
        exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun ha => hn ⟨a,ha⟩)
      obtain ⟨X,hX⟩ := h
      simp [hz] at hX
    · by_contra hn
      have hw : basket V B w = 0 := by
        unfold basket
        exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun hb => hn ⟨b,hb⟩)
      obtain ⟨X,hX⟩ := h
      simp [hw] at hX
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨rotatedOuter V a b,?_⟩
    rw [basket_outer,ite_eq_left ⟨ha,hb⟩]
    exact rotated_nonzero V a b

def classSize (A : M) (z : ℂ) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => response A a = z).card

theorem basket_idem (V : U4) (A : M) (z : ℂ) :
    basket V A z * basket V A z = basket V A z := by
  have h := bucket_eq V A A z z
  simpa only [bucket,basket,and_self] using h

theorem basket_trace (V : U4) (A : M) (z : ℂ) :
    (basket V A z).trace = (classSize A z : ℂ) := by
  simp [basket,classSize,Matrix.trace_sum,apply_ite Matrix.trace,
    ball_trace,Finset.sum_boole]

/-- On the FULL operator window each pair of present classes has the
product multiplicity. No independent choice of these16 dimensions occurs. -/
theorem corner_rank (V : U4) (A B : M) (z w : ℂ) :
    (twoSided (basket V A z) (basket V B w)).rank = classSize A z * classSize B w := by
  have hi : twoSided (basket V A z) (basket V B w) *
      twoSided (basket V A z) (basket V B w) =
      twoSided (basket V A z) (basket V B w) := by
    rw [twoSided_mul,basket_idem,basket_idem]
  have ht := idempotent_trace_rank hi
  rw [twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,basket_trace,basket_trace] at ht
  exact_mod_cast ht.symm

theorem closed_outer_record (V : U4) (a b : Fin 4) :
    (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) (rotatedOuter V a b) *
      (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b = outer a b := by
  rw [WindowPauliDilation.full_record]
  have hc : coordinates V (rotatedOuter V a b) = outer a b := by
    change adjointAction (V:M) (adjointAction (V:M)ᴴ (outer a b)) = _
    rw [adjointAction_comp,(unitary_eqs V).2]
    simp [adjointAction]
  calc
    _ = pauliLine a * coordinates V (rotatedOuter V a b) * pauliLine b := by
      simp only [WindowPauliDilation.effect,coordinates,adjointAction,
        Matrix.conjTranspose_mul,pauliLine_selfadjoint,Matrix.mul_assoc]
    _ = outer a b := by
      rw [hc,line_outer,ite_eq_left rfl,outer_line,ite_eq_left rfl]

def faceObservable (V : U4) (a b : Fin 4) : M :=
  adjointAction (plaquette V a b) (pauliLine 0)

/-- Both eigenvalues are produced by the SAME parent and its actual faces. -/
theorem actual_face_outer (V : U4) (p q r s a b : Fin 4) :
    recorded V (faceObservable V p q) * rotatedOuter V a b =
      lineWeight (plaquette V p q) a • rotatedOuter V a b ∧
    rotatedOuter V a b * recorded V (faceObservable V r s) =
      lineWeight (plaquette V r s) b • rotatedOuter V a b := by
  exact ⟨recorded_left V _ a b,recorded_right V _ a b⟩





end
end CommonParentOuterProducts
