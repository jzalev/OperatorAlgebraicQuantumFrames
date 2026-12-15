module
public import WindowPauliDilation
public import NeutralResponse
public import ChallengeIV.SpectralResolution
@[expose] public section

/-!
One-basket theorem for the observables obtained from the EXISTING closed
Pauli recording dilation and its blank register. The four balls are its
rotated rank-one input effects, not the fixed Pauli output lines.

This does not assert the same sharpness for unrecorded left/right
operators on the entire defect bimodule. It makes the recording operation
explicit rather than inserting a diagonalization hypothesis.
-/
namespace RotatedRecordBaskets
open ChallengeIV BoundaryV2 WindowPauliDilation MarkedSignatures
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def ball (V : U4) (a : Fin 4) : M := coordinates (star V) (pauliLine a)

theorem ball_product (V : U4) (a b : Fin 4) :
    ball V a * ball V b = if a = b then ball V a else 0 := by
  rw [ball, ball, ← coordinate_mul, pauliLine_product]
  split_ifs <;> simp [coordinates, adjointAction]

theorem ball_star (V : U4) (a : Fin 4) : (ball V a)ᴴ = ball V a := by
  rw [ball, ← coordinate_star, pauliLine_selfadjoint]

theorem ball_sum (V : U4) : (∑ a : Fin 4, ball V a) = 1 := by
  simp only [ball, coordinates, adjointAction, ← Matrix.mul_sum, ← Matrix.sum_mul,
    pauliLine_sum, Matrix.mul_one, (unitary_eqs (star V)).2]

theorem ball_trace (V : U4) (a : Fin 4) : (ball V a).trace = 1 := by
  exact (trace_adjointAction (unitary_eqs (star V)).1).trans (trace_line a)

theorem ball_rank (V : U4) (a : Fin 4) : (ball V a).rank = 1 := by
  have h := idempotent_trace_rank (show ball V a * ball V a = ball V a by
    rw [ball_product, ite_eq_left rfl])
  have ht := ball_trace V a
  rw [h] at ht
  exact_mod_cast ht

theorem ball_ne_zero (V : U4) (a : Fin 4) : ball V a ≠ 0 := by
  intro h
  have ht := ball_trace V a
  rw [h, Matrix.trace_zero] at ht
  norm_num at ht

theorem input_effect (V : U4) (a : Fin 4) :
    (effect V a)ᴴ * effect V a = ball V a := by
  simp only [effect, ball, coordinates, adjointAction, Matrix.conjTranspose_mul, pauliLine_selfadjoint,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliLine a) (pauliLine a),
    pauliLine_product, ite_true]
  simp [Matrix.star_eq_conjTranspose]

def response (A : M) (a : Fin 4) : ℂ := (pauliLine a * A).trace

def recorded (V : U4) (A : M) : M := ∑ a : Fin 4, response A a • ball V a

def pullback (V : U4) (A : M) : M :=
  ((closed V)ᴴ * (Matrix.diagonal (fun _ : Fin 4 => A) : Block) * closed V) 0 0

theorem from_closed_dilation (V : U4) (A : M) : pullback V A = recorded V A := by
  unfold pullback
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, blank_register,
    Matrix.star_eq_conjTranspose]
  unfold recorded response
  apply Finset.sum_congr rfl
  intro a _
  simp only [effect, Matrix.conjTranspose_mul, pauliLine_selfadjoint]
  calc
    _ = coordinates (star V) (pauliLine a * A * pauliLine a) := by
      simp [coordinates, adjointAction, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
    _ = _ := by
      rw [line_compression]
      simp [ball, coordinates, adjointAction]

theorem same_rotation_aligns_all (V : U4) (a : Fin 4) :
    coordinates V (ball V a) = pauliLine a := by
  unfold ball coordinates
  rw [adjointAction_comp]
  simp [Matrix.star_eq_conjTranspose, (unitary_eqs V).2, adjointAction]

theorem aligned_cell (V : U4) (a mu nu : Fin 4) :
    pauliLine mu * coordinates V (ball V a) * pauliLine nu =
      if mu = a ∧ nu = a then pauliLine a else 0 := by
  rw [same_rotation_aligns_all]
  by_cases hm : mu = a <;> by_cases hn : nu = a <;>
    simp [hm, hn, pauliLine_product, Ne.symm]

theorem recorded_ball (V : U4) (A : M) (a : Fin 4) :
    recorded V A * ball V a = response A a • ball V a := by
  unfold recorded
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · simp [ball_product]
  · intro b _ hba
    simp [ball_product, hba]
  · simp

def basket (V : U4) (A : M) (z : ℂ) : M :=
  ∑ a : Fin 4, if response A a = z then ball V a else 0

theorem basket_ball (V : U4) (A : M) (z : ℂ) (a : Fin 4) :
    basket V A z * ball V a = if response A a = z then ball V a else 0 := by
  unfold basket
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · split_ifs <;> simp [ball_product]
  · intro b _ hba
    split_ifs <;> simp [ball_product, hba]
  · simp

theorem ball_basket (V : U4) (A : M) (z : ℂ) (a : Fin 4) :
    ball V a * basket V A z = if response A a = z then ball V a else 0 := by
  unfold basket
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · split_ifs <;> simp [ball_product]
  · intro b _ hba
    split_ifs <;> simp [ball_product, Ne.symm hba]
  · simp

theorem one_basket (V : U4) (A B : M) (z w : ℂ) (a : Fin 4) :
    basket V A z * ball V a * basket V B w =
      if response A a = z ∧ response B a = w then ball V a else 0 := by
  rw [basket_ball]
  by_cases ha : response A a = z <;> by_cases hb : response B a = w <;>
    simp [ha, hb, ball_basket]

theorem exactly_one_basket (V : U4) (A B : M) (z w : ℂ) (a : Fin 4) :
    basket V A z * ball V a * basket V B w = ball V a ↔
      response A a = z ∧ response B a = w := by
  rw [one_basket]
  by_cases h : response A a = z ∧ response B a = w
  · simp [h]
  · simp [h, Ne.symm (ball_ne_zero V a)]

theorem basket_eigen (V : U4) (A : M) (z : ℂ) :
    recorded V A * basket V A z = z • basket V A z := by
  unfold basket
  rw [Matrix.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : response A a = z <;> simp [h, recorded_ball]

def levels (A : M) : Finset ℂ := Finset.univ.image (response A)

theorem baskets_complete (V : U4) (A : M) :
    (∑ z ∈ levels A, basket V A z) = 1 := by
  unfold basket
  rw [Finset.sum_comm]
  have h (a : Fin 4) : response A a ∈ levels A :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hi (a : Fin 4) :
      (∑ z ∈ levels A, if response A a = z then ball V a else 0) = ball V a := by
    rw [Finset.sum_eq_single (response A a)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · intro hn
      exact (hn (h a)).elim
  simpa only [hi] using ball_sum V

def bucket (V : U4) (A B : M) (z w : ℂ) : M :=
  ∑ a : Fin 4, if response A a = z ∧ response B a = w then ball V a else 0

theorem bucket_eq (V : U4) (A B : M) (z w : ℂ) :
    basket V A z * basket V B w = bucket V A B z w := by
  unfold basket
  rw [Matrix.mul_sum]
  change (∑ a : Fin 4, (∑ b : Fin 4, if response A b = z then ball V b else 0) *
    (if response B a = w then ball V a else 0)) = bucket V A B z w
  change (∑ a : Fin 4, basket V A z * (if response B a = w then ball V a else 0)) = _
  unfold bucket
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : response A a = z <;> by_cases hb : response B a = w <;>
    simp [ha, hb, basket_ball]

theorem bucket_ball (V : U4) (A B : M) (z w : ℂ) (a : Fin 4) :
    bucket V A B z w * ball V a =
      if response A a = z ∧ response B a = w then ball V a else 0 := by
  unfold bucket
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · split_ifs <;> simp [ball_product]
  · intro b _ hba
    split_ifs <;> simp [ball_product, hba]
  · simp

theorem bucket_idempotent (V : U4) (A B : M) (z w : ℂ) :
    bucket V A B z w * bucket V A B z w = bucket V A B z w := by
  nth_rw 2 [bucket]
  rw [Matrix.mul_sum]
  unfold bucket
  apply Finset.sum_congr rfl
  intro a _
  change bucket V A B z w * (if response A a = z ∧ response B a = w then ball V a else 0) = _
  by_cases h : response A a = z ∧ response B a = w <;> simp [h, bucket_ball]

def multiplicity (A B : M) (z w : ℂ) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => response A a = z ∧ response B a = w).card

theorem bucket_rank (V : U4) (A B : M) (z w : ℂ) :
    (bucket V A B z w).rank = multiplicity A B z w := by
  have ht : (bucket V A B z w).trace = (multiplicity A B z w : ℂ) := by
    simp [bucket, multiplicity, Matrix.trace_sum, apply_ite Matrix.trace,
      ball_trace, Finset.sum_boole]
  have hr := idempotent_trace_rank (bucket_idempotent V A B z w)
  exact_mod_cast hr.symm.trans ht

def jointValues (A B : M) : Finset (ℂ × ℂ) :=
  Finset.univ.image fun a : Fin 4 => (response A a, response B a)

theorem four_ball_total (A B : M) :
    (∑ p ∈ jointValues A B, multiplicity A B p.1 p.2) = 4 := by
  have h := Finset.card_eq_sum_card_image
    (fun a : Fin 4 => (response A a, response B a)) Finset.univ
  simpa [jointValues, multiplicity, Prod.ext_iff] using h.symm











end
end RotatedRecordBaskets
