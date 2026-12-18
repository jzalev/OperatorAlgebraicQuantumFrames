module
public import Solution.JointBase
public import WindowPauliDilation
@[expose] public section

/-!
# An ordered conditional network for the OAQF recording column

An arbitrary local prefix controls the next closed gate. The previous gates
act trivially on the fresh register until its turn. The resulting unitary's
blank column contains all D033 continuation operators simultaneously.
-/

namespace PalomarChallenge.BranchNetwork
noncomputable section
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem control_card (n : ℕ) : Fintype.card (Word n) = 4^n := by
  induction n with
  | zero => exact (Fintype.card_unit).trans (pow_zero _).symm
  | succ n ih =>
    change Fintype.card (Word n × Fin 4) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

section Controlled
variable {I C A : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype A] [DecidableEq A]

/-- Rearrange the registers of a block-diagonal matrix by the specified bijection. -/
def blocks (e : I ≃ A × C) (B : C → Operator A) : Operator I :=
  (Matrix.blockDiagonal B).submatrix e e

theorem blocks_unitary (e : I ≃ A × C) (B : C → Operator A)
    (h : ∀ c, IsMatrixUnitary (B c)) : IsMatrixUnitary (blocks e B) := by
  have hl : (fun c => (B c)ᴴ * B c) = (1 : C → Operator A) :=
    funext fun c => (h c).1
  have hr : (fun c => B c * (B c)ᴴ) = (1 : C → Operator A) :=
    funext fun c => (h c).2
  constructor
  · rw [blocks, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hl,
        Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]
  · rw [blocks, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hr,
        Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

theorem unitary_product (X Y : Operator I) (hx : IsMatrixUnitary X) (hy : IsMatrixUnitary Y) :
    IsMatrixUnitary (X * Y) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, hx.1,
        Matrix.one_mul, hy.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y Yᴴ, hy.2,
        Matrix.one_mul, hx.2]

end Controlled

abbrev Gate := Operator (Fin 4 × WindowIndex)
abbrev Circuit (n : ℕ) := Operator (Word n × WindowIndex)

/-- At layer n the prefix, not the fresh symbol, selects the gate. -/
def prefixOrder (n : ℕ) :
    (Word (n+1) × WindowIndex) ≃ ((Fin 4 × WindowIndex) × Word n) where
  toFun := fun ((η, μ), a) => ((μ, a), η)
  invFun := fun ((μ, a), η) => ((η, μ), a)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def freshOrder (n : ℕ) :
    (Word (n+1) × WindowIndex) ≃ ((Word n × WindowIndex) × Fin 4) where
  toFun := fun ((η, μ), a) => ((η, a), μ)
  invFun := fun ((η, a), μ) => ((η, μ), a)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def controlled (n : ℕ) (G : Word n → Gate) : Circuit (n+1) := blocks (prefixOrder n) G

def padded (n : ℕ) (N : Circuit n) : Circuit (n+1) := blocks (freshOrder n) (fun _ => N)

theorem controlled_unitary (n : ℕ) (G : Word n → Gate) (h : ∀ η, IsMatrixUnitary (G η)) :
    IsMatrixUnitary (controlled n G) :=
  blocks_unitary (prefixOrder n) G h

theorem step_entry (n : ℕ) (G : Word n → Gate) (N : Circuit n)
    (η ξ : Word n) (μ ν : Fin 4) (a b : WindowIndex) :
    (controlled n G * padded n N) ((η, μ), a) ((ξ, ν), b) =
      ∑ c, G η (μ, a) (ν, c) * N (η, c) (ξ, b) := by
  rw [Matrix.mul_apply]
  change (∑ p : (Word n × Fin 4) × WindowIndex,
      (if η = p.1.1 then G η (μ, a) (p.1.2, p.2) else 0) *
      (if p.1.2 = ν then N (p.1.1, p.2) (ξ, b) else 0)) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (η, ν)]
  · simp only [↓reduceIte]
  · rintro ⟨ζ, τ⟩ _ h
    by_cases hz : η = ζ
    · subst ζ
      have ht : τ ≠ ν := fun eq => h (Prod.ext rfl eq)
      simp [ht]
    · simp [hz]
  · simp

def blank : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => (blank n, 0)

variable (V : ParentDirections) (k : ℕ) (j : Word k)

def gates (n : ℕ) (η : Word n) : Gate :=
  closedDilation (V (k+n) (appendWord j n η))

def network : (n : ℕ) → Circuit n
  | 0 => 1
  | n+1 => controlled n (gates V k j n) * padded n (network n)

theorem network_unitary
    (h : ∀ l i, IsMatrixUnitary (closedDilation (V l i))) (n : ℕ) :
    IsMatrixUnitary (network V k j n) := by
  induction n with
  | zero => simp [network, IsMatrixUnitary]
  | succ n ih =>
    rw [network]
    exact unitary_product _ _ (controlled_unitary _ _ (fun η => h _ _))
      (blocks_unitary (freshOrder n) (fun _ => network V k j n) (fun _ => ih))

theorem blank_entry (n : ℕ) (η : Word n) (a b : WindowIndex) :
    network V k j n (η, a) (blank n, b) = continuation V k j n η a b := by
  induction n generalizing a with
  | zero =>
    change Unit at η
    cases η
    simp [network, continuation, blank, Matrix.one_apply]
  | succ n ih =>
    rcases η with ⟨η, μ⟩
    rw [network, blank, step_entry, continuation, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun c _ => by rw [ih]; simp [gates, closedDilation, recordedBlock])

/-- Embed an incoming window with all outcome registers blank. -/
def prepare (n : ℕ) : Matrix (Word n × WindowIndex) WindowIndex ℂ :=
  Matrix.of fun p b => if p = (blank n, b) then 1 else 0

theorem prepare_isometry (n : ℕ) : (prepare n)ᴴ * prepare n = 1 := by
  ext a b : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (blank n, b)]
  · simp [prepare, Matrix.one_apply, eq_comm]
  · intro c _ hc
    simp [prepare, hc]
  · simp

theorem prepared_column (n : ℕ) (η : Word n) (a b : WindowIndex) :
    (network V k j n * prepare n) (η, a) b = continuation V k j n η a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (blank n, b)]
  · simp [prepare, blank_entry]
  · intro c _ hc
    simp [prepare, hc]
  · simp

/-- The entire D033 operator including the off-diagonal history entries. -/
theorem joint_state (n : ℕ) :
    let C := network V k j n * prepare n
    C * pauliLine 0 * Cᴴ = Omega V k j n := by
  dsimp only
  ext ⟨η, a⟩ ⟨ξ, b⟩ : 1
  rw [Omega, omegaBlock, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, prepared_column,
    Matrix.mul_apply, Matrix.mul_apply]
  simp only [prepared_column]

section OneStep

/-- Convert the original 4-by-4 Pauli dilation of matrix blocks to G008 coordinates. -/
def flatten (X : WindowPauliDilation.Block) : Gate :=
  Matrix.of fun p q => X p.1 q.1 p.2 q.2

theorem flatten_mul (X Y : WindowPauliDilation.Block) :
    flatten (X * Y) = flatten X * flatten Y := by
  ext ⟨μ, a⟩ ⟨ν, b⟩ : 1
  simp only [flatten, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.of_apply]

theorem flatten_adj (X : WindowPauliDilation.Block) : flatten Xᴴ = (flatten X)ᴴ := by
  ext ⟨μ, a⟩ ⟨ν, b⟩ : 1
  simp only [flatten, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.of_apply]

theorem flatten_identity : flatten 1 = 1 := by
  ext ⟨μ, a⟩ ⟨ν, b⟩ : 1
  by_cases he : μ = ν <;> simp [flatten, Matrix.one_apply, he]

def orient : Gate :=
  blocks (Equiv.prodComm (Fin 4) WindowIndex) (fun μ => (windowLeft μ)ᴴ)

theorem orient_unitary : IsMatrixUnitary orient := by
  apply blocks_unitary
  intro μ
  rw [IsMatrixUnitary, Matrix.conjTranspose_conjTranspose]
  exact ⟨(BoundaryV2.windowBranch_unitary μ).2, (BoundaryV2.windowBranch_unitary μ).1⟩

theorem gate_formula (W : ChallengeIV.U4) :
    closedDilation (W : WindowOperator) =
      orient * flatten (WindowPauliDilation.closed W) := by
  ext ⟨μ, a⟩ ⟨ν, b⟩ : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single μ]
  · simp only [orient, blocks, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.blockDiagonal_apply_eq, flatten, Matrix.of_apply,
      WindowPauliDilation.closed, WindowPauliDilation.parent, Matrix.mul_diagonal,
      BoundaryV2.measurementDilation]
    change (((windowLeft μ)ᴴ * pauliLine (μ-ν)) * (W : WindowOperator)) a b =
      ((windowLeft μ)ᴴ * (pauliLine (μ-ν) * (W : WindowOperator))) a b
    rw [Matrix.mul_assoc]
  · intro τ _ ht
    simp [orient, blocks, Matrix.blockDiagonal_apply, Ne.symm ht]
  · simp

/-- Proved independently of the Challenge's proof obligation closed_dilation. -/
theorem gate_unitary (W : WindowOperator) (hW : IsMatrixUnitary W) :
    IsMatrixUnitary (closedDilation W) := by
  let U : ChallengeIV.U4 := ⟨W, hW⟩
  rw [gate_formula U]
  apply unitary_product _ _ orient_unitary
  constructor
  · rw [← flatten_adj, ← flatten_mul, (WindowPauliDilation.closed_unitary U).1,
      flatten_identity]
  · rw [← flatten_adj, ← flatten_mul, (WindowPauliDilation.closed_unitary U).2,
      flatten_identity]

end OneStep

theorem network_of_directions (hV : UnitaryDirections V) (n : ℕ) :
    IsMatrixUnitary (network V k j n) :=
  network_unitary V k j (fun l i => gate_unitary _ (hV l i)) n

/-- Compare the same window state before and after the *complete coherent* network. -/
theorem forward_and_inverse (hV : UnitaryDirections V) (n : ℕ) (ρ : WindowOperator) :
    let N := network V k j n
    let B := prepare n
    let C := N * B
    let Y := C * ρ * Cᴴ
    Cᴴ * C = 1 ∧ adjointAction N (B * ρ * Bᴴ) = Y ∧
      adjointAction Nᴴ Y = B * ρ * Bᴴ ∧ Cᴴ * Y * C = ρ := by
  have hN := (network_of_directions V k j hV n).1
  have hC : (network V k j n * prepare n)ᴴ * (network V k j n * prepare n) = 1 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (network V k j n),
      hN, Matrix.mul_one, prepare_isometry]
  dsimp only
  refine ⟨hC, ?_, ?_, ?_⟩
  · simp only [adjointAction, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp only [adjointAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hN, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hN, Matrix.one_mul]
  · simp only [Matrix.mul_assoc, hC, Matrix.mul_one]
    rw [← Matrix.mul_assoc (network V k j n) (prepare n), ← Matrix.mul_assoc, hC, Matrix.one_mul]

/-- The D033 special case. Replacing Ω by a diagonal mixture is not covered. -/
theorem recover_blank_state (hV : UnitaryDirections V) (n : ℕ) :
    adjointAction (network V k j n)ᴴ (Omega V k j n) =
      prepare n * pauliLine 0 * (prepare n)ᴴ := by
  rw [← joint_state V k j n]
  exact (forward_and_inverse V k j hV n (pauliLine 0)).2.2.1

/-- A single circuit with all prefix-controlled gates and all D033 entries.
This does not assert positive weight for every possible record. -/
theorem all_prefixes (hV : UnitaryDirections V) (n : ℕ) :
    Fintype.card (Word n) = 4^n ∧
      IsMatrixUnitary (network V k j n) ∧
      (∀ η a b, network V k j n (η, a) (blank n, b) = continuation V k j n η a b) ∧
      adjointAction (network V k j n) (prepare n * pauliLine 0 * (prepare n)ᴴ) =
        Omega V k j n ∧
      adjointAction (network V k j n)ᴴ (Omega V k j n) =
        prepare n * pauliLine 0 * (prepare n)ᴴ :=
  ⟨control_card n, network_of_directions V k j hV n, blank_entry V k j n,
    (forward_and_inverse V k j hV n (pauliLine 0)).2.1.trans (joint_state V k j n),
    recover_blank_state V k j hV n⟩


end
end PalomarChallenge.BranchNetwork
