module
public import FiveSeven
public import ChallengeIV.SpectralResolution
public import ChallengeIV.IV4SignatureProfiles
public import Mathlib.Data.Nat.Sqrt
import all Mathlib.Data.List.Sort
@[expose] public section

/-!
Matched record resolutions on the full boundary matrix algebra.

Both hands group the very same Pauli-line projectors. A class label with no
line contributes the zero projector and zero width. No identification with
a particular parent, face observable, or represented particle is asserted.
The ranks below are on M₄. They do not assert full contribution of a defect
subspace or that the seven profiles arise as six-face spectral data.
-/
namespace R1672SevenRecovery
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

abbrev Assignment := Line → Line
def block (w : Assignment) (i : Line) : M :=
  ∑ a : Line, if w a = i then pauliLine a else 0

theorem line_trace (a : Line) : Matrix.trace (pauliLine a) = 1 := by
  have h : Matrix.trace (rawOuter (pauli a) (pauli a)) =
      Matrix.trace ((pauli a)ᴴ * pauli a) := by
    rw [← trace_pair]
    simp only [Matrix.trace, Matrix.diag, rawOuter, Matrix.vecMulVec_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  simp [pauliLine,Matrix.trace_smul,h,pauli_trace_inner]

theorem selfadjoint (w : Assignment) (i : Line) : (block w i)ᴴ = block w i := by
  rw [block, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [pauliLine_selfadjoint]

theorem line_block (w : Assignment) (a i : Line) :
    pauliLine a * block w i = if w a = i then pauliLine a else 0 := by
  rw [block, Matrix.mul_sum, Finset.sum_eq_single a]
  · split_ifs <;> simp [pauliLine_product]
  · intro b _ hba
    split_ifs <;> simp [pauliLine_product,Ne.symm hba]
  · simp

theorem block_line (w : Assignment) (i a : Line) :
    block w i * pauliLine a = if w a = i then pauliLine a else 0 := by
  have h := congrArg Matrix.conjTranspose (line_block w a i)
  rw [Matrix.conjTranspose_mul, selfadjoint, pauliLine_selfadjoint] at h
  split_ifs at h ⊢ <;> simpa only [pauliLine_selfadjoint,Matrix.conjTranspose_zero] using h

theorem orthogonal (w : Assignment) (i n : Line) :
    block w i * block w n = if i = n then block w i else 0 := by
  rw [block, Matrix.sum_mul]
  by_cases h : i = n
  · subst n
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with ha <;> simp [line_block,ha]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with ha
    · rw [line_block,ha,ite_eq_right h]
    · simp

theorem complete (w : Assignment) : ∑ i, block w i = 1 := by
  unfold block
  rw [Finset.sum_comm]
  simpa using pauliLine_sum

def resolution (w : Assignment) : ProjectionResolution Line Index where
  proj := block w
  support := 1
  selfadjoint := selfadjoint w
  orthogonal := orthogonal w
  sum_eq := complete w

theorem block_rank (w : Assignment) (i : Line) :
    (block w i).rank = signatureClassSize w i := by
  have ht := idempotent_trace_rank (show block w i * block w i = block w i by
    rw [orthogonal, ite_eq_left rfl])
  have hu : Matrix.trace (block w i) = (signatureClassSize w i : ℂ) := by
    rw [block,Matrix.trace_sum]
    simp [apply_ite Matrix.trace,line_trace,signatureClassSize,Finset.sum_boole]
  exact_mod_cast ht.symm.trans hu

/-- All ordered joint corners on the full window, retaining the actual
recorded row and column. The same line label is used on the two hands. -/
theorem recorded_corner (w : Assignment) (i n a b : Line) (X : M) :
    pauliLine a * act (cornerProjection (resolution w) (resolution w) i n) X * pauliLine b =
      if w a = i ∧ w b = n then pauliLine a * X * pauliLine b else 0 := by
  rw [cornerProjection_apply]
  change pauliLine a * (block w i * X * block w n) * pauliLine b = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,line_block,Matrix.mul_assoc _ (block w n),
    block_line]
  by_cases ha : w a = i <;> by_cases hb : w b = n <;> simp [ha,hb]

def multiplicity (w : Assignment) (i n : Line) : ℕ :=
  (cornerProjection (resolution w) (resolution w) i n).rank

theorem joint_rank (w : Assignment) (i n : Line) :
    multiplicity w i n = signatureClassSize w i * signatureClassSize w n := by
  rw [multiplicity,joint_corner_rank]
  exact congrArg₂ Nat.mul (block_rank w i) (block_rank w n)

def recovered (w : Assignment) (i : Line) : ℕ := Nat.sqrt (multiplicity w i i)

theorem recover_sizes (w : Assignment) : recovered w = signatureClassSize w := by
  funext i
  rw [recovered, joint_rank, Nat.sqrt_eq]

def marked (w : Assignment) : ℕ × List ℕ :=
  (recovered w (w 0),
    ((([0,1,2,3] : List Line).filter (fun i => i ≠ w 0 ∧ recovered w i ≠ 0) |>.map
      (recovered w)).insertionSort (· ≤ ·)))

theorem recover_marked (w : Assignment) : marked w = signatureProfile w := by
  simp only [marked, recover_sizes, signatureProfile]

def unmark (s : ℕ × List ℕ) := (s.1 :: s.2).insertionSort (· ≤ ·)

def shapes : Shape → ℕ × List ℕ :=
  ![(4,[]),(3,[1]),(2,[2]),(2,[1,1]),(1,[3]),(1,[1,2]),(1,[1,1,1])]

theorem shape_values (p : MarkedSignatures.Part) : marked (row p) = shapes (shape p) := by
  rw [recover_marked]
  fin_cases p <;> decide +kernel

theorem recover_classification (p q : MarkedSignatures.Part) :
    (marked (row p) = marked (row q) ↔
       ∃ a : Fin 6, pairs (row p) = pairs (row q ∘ perm a)) ∧
    (unmark (marked (row p)) = unmark (marked (row q)) ↔
       ∃ t : Line, ∃ a : Fin 6, pairs (row p) = pairs (row q ∘ unmarked t a)) := by
  rw [← marked_classification,← unmarked_classification,shape_values,shape_values]
  have h : ∀ x y : Shape, (shapes x = shapes y ↔ x = y) ∧
      (unmark (shapes x) = unmark (shapes y) ↔ forgetMark x = forgetMark y) := by
    decide +kernel
  exact h _ _

theorem recovered_counts :
    ((Finset.univ : Finset MarkedSignatures.Part).image (fun p => unmark (marked (row p)))).card = 5 ∧
    ((Finset.univ : Finset MarkedSignatures.Part).image (fun p => marked (row p))).card = 7 := by
  simp_rw [shape_values]
  decide +kernel

theorem recovered_all_assignments :
    (signatureAssignments.map marked).toFinset =
      {(4,[]),(3,[1]),(2,[2]),(2,[1,1]),(1,[3]),(1,[1,2]),(1,[1,1,1])} := by
  rw [show marked = signatureProfile from funext recover_marked]
  exact seven_signature_profiles









end
end R1672SevenRecovery
