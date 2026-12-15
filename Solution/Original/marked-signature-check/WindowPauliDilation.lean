module
public import WindowPauliAdjoints
@[expose] public section

/-! Attach one arbitrary window direction to the existing closed Pauli
dilation. The four unitary directions and the four resolved blocks have
one common input. The change between them is the derived sign transform. -/
namespace WindowPauliDilation
open ChallengeIV BoundaryV2 WindowPauliAdjoints
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false

def direction (V : U4) (mu : Fin 4) : WindowOperator := conjugation mu * (V : M)

theorem direction_unitary (V : U4) (mu : Fin 4) : IsMatrixUnitary (direction V mu) := by
  apply isMatrixUnitary_mul
  · exact ⟨by rw [selfadjoint, square], by rw [selfadjoint, square]⟩
  · exact unitary_eqs V

theorem direction_pairing (V : U4) (mu nu : Fin 4) :
    Matrix.trace ((direction V mu)ᴴ * direction V nu) = if mu = nu then 4 else 0 := by
  have h := trace_adjointAction
    (isMatrixUnitary_adjoint (unitary_eqs V)).1
    (X := (conjugation mu)ᴴ * conjugation nu)
  calc
    _ = Matrix.trace (adjointAction (V : M)ᴴ ((conjugation mu)ᴴ * conjugation nu)) := by
      simp only [direction, Matrix.conjTranspose_mul, adjointAction,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := h.trans (orthogonal mu nu)

def effect (V : U4) (a : Fin 4) : WindowOperator := pauliLine a * (V : M)

theorem fourier_effect (V : U4) (a : Fin 4) :
    effect V a = (1/4 : ℂ) • ∑ mu : Fin 4, signs mu a • direction V mu := by
  rw [effect, fourier_inverse]
  simp only [Matrix.smul_mul, Matrix.sum_mul, direction]

abbrev Block := Matrix (Fin 4) (Fin 4) WindowOperator

def parent (V : U4) : Block := Matrix.diagonal (fun _ => (V : M))

theorem parent_unitary (V : U4) : (parent V)ᴴ * parent V = 1 ∧
    parent V * (parent V)ᴴ = 1 := by
  have hs : (parent V)ᴴ = Matrix.diagonal (fun _ : Fin 4 => (V : M)ᴴ) := by
    ext a b : 1
    by_cases h : a = b <;> simp [parent, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, h, Ne.symm]
  constructor
  · rw [hs, parent, Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply, (unitary_eqs V).1, Matrix.one_apply]
  · rw [hs, parent, Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply, (unitary_eqs V).2, Matrix.one_apply]

def closed (V : U4) : Block := measurementDilation * parent V

theorem closed_unitary (V : U4) : (closed V)ᴴ * closed V = 1 ∧
    closed V * (closed V)ᴴ = 1 := by
  constructor
  · rw [closed, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc measurementDilationᴴ measurementDilation,
      measurementDilation_unitary.1, Matrix.one_mul, (parent_unitary V).1]
  · rw [closed, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (parent V) (parent V)ᴴ,
      (parent_unitary V).2, Matrix.one_mul, measurementDilation_unitary.2]

theorem blank_register (V : U4) (a : Fin 4) : closed V a 0 = effect V a := by
  simp [closed, parent, Matrix.mul_diagonal, measurementDilation_at_zero, effect]

theorem full_record (V : U4) (X : WindowOperator) (a b : Fin 4) :
    (closed V * Matrix.single (0 : Fin 4) (0 : Fin 4) X * (closed V)ᴴ) a b =
      effect V a * X * (effect V b)ᴴ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same, blank_register]
    change _ * (closed V b 0)ᴴ = _
    rw [blank_register]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · simp






end
end WindowPauliDilation
