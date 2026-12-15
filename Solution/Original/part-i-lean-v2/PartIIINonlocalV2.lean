module
public import EnsemblePartI
public import PartIIIV2
@[expose] public section

/-!
# Shared-root comparison and the coherent local record

These are identities for the window products and dilation already used in
Parts I–III. They leave open whether the closed-system identity implies that
this dilation is the evolution of the observer.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

theorem sharedRootWindow_comparison
    (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (sourceDepth targetDepth : ℕ)
    (ell : Word sourceDepth) (j : Word targetDepth) (X : WindowOperator) :
    adjointAction
        (sharedRootWindowTransport W k r targetDepth j *
          (sharedRootWindowTransport W k r sourceDepth ell)ᴴ)
        (adjointAction (sharedRootWindowTransport W k r sourceDepth ell) X) =
      adjointAction (sharedRootWindowTransport W k r targetDepth j) X := by
  rw [adjointAction_comp, mul_assoc,
    (sharedRootWindowTransport_unitary W k r sourceDepth ell).1, mul_one]

/-- A comparison of the same root operator in the two frames is determined on
every operator of the represented window. This uses two already represented
paths, which can diverge immediately from their common root. -/
theorem sharedRootWindow_comparison_eq
    (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (sourceDepth targetDepth : ℕ) (ell : Word sourceDepth) (j : Word targetDepth)
    (F : WindowOperator → WindowOperator) :
    F ∘ adjointAction (sharedRootWindowTransport W k r sourceDepth ell) =
        adjointAction (sharedRootWindowTransport W k r targetDepth j) ↔
      F = adjointAction (sharedRootWindowTransport W k r targetDepth j) ∘
        adjointAction (sharedRootWindowTransport W k r sourceDepth ell)ᴴ := by
  constructor
  · intro h
    funext X
    have hSurj := congrFun
      (adjointAction_adjoint_inverse
        (sharedRootWindowTransport_unitary W k r sourceDepth ell)).2 X
    have hX := congrFun h
      (adjointAction (sharedRootWindowTransport W k r sourceDepth ell)ᴴ X)
    change adjointAction (sharedRootWindowTransport W k r sourceDepth ell)
      (adjointAction (sharedRootWindowTransport W k r sourceDepth ell)ᴴ X) = X at hSurj
    change F (adjointAction (sharedRootWindowTransport W k r sourceDepth ell)
      (adjointAction (sharedRootWindowTransport W k r sourceDepth ell)ᴴ X)) = _ at hX
    rwa [hSurj] at hX
  · rintro rfl
    funext X
    rw [Function.comp_apply, Function.comp_apply, adjointAction_comp]
    exact sharedRootWindow_comparison W k r sourceDepth targetDepth ell j X

/-- Transport of an operator action represented in the source frame gives
its representation in the observer's frame. -/
theorem sharedRootWindow_transport_action
    (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (sourceDepth targetDepth : ℕ) (ell : Word sourceDepth) (j : Word targetDepth)
    (A : WindowOperator → WindowOperator) :
    let source := sharedRootWindowTransport W k r sourceDepth ell
    let target := sharedRootWindowTransport W k r targetDepth j
    (adjointAction target ∘ adjointAction sourceᴴ) ∘
      (adjointAction source ∘ A ∘ adjointAction sourceᴴ) ∘
      (adjointAction source ∘ adjointAction targetᴴ) =
      adjointAction target ∘ A ∘ adjointAction targetᴴ := by
  dsimp only
  funext X
  have inverse (Y : WindowOperator) :
      adjointAction (sharedRootWindowTransport W k r sourceDepth ell)ᴴ
        (adjointAction (sharedRootWindowTransport W k r sourceDepth ell) Y) = Y :=
    congrFun (adjointAction_adjoint_inverse
      (sharedRootWindowTransport_unitary W k r sourceDepth ell)).1 Y
  simp only [Function.comp_apply, inverse]

section CoherentRecord

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "RecordBlock" => Operator ((Fin 2 × Fin 2) × κ)

/-- The existing dilation on the next label, extended by the identity on
the unresolved degrees of freedom. -/
def measurementDilationWithSuffix :
    Matrix (Fin 4) (Fin 4) RecordBlock :=
  Matrix.of fun μ ν => measurementDilation μ ν ⊗ₖ (1 : Operator κ)

omit [Fintype κ] in
@[simp] theorem measurementDilationWithSuffix_at_zero (μ : Fin 4) :
    (measurementDilationWithSuffix (κ := κ)) μ 0 =
      pauliLine μ ⊗ₖ (1 : Operator κ) := by
  simp [measurementDilationWithSuffix]

theorem measurementDilationWithSuffix_block (X : RecordBlock) (μ ν : Fin 4) :
    (measurementDilationWithSuffix (κ := κ) * Matrix.single (0 : Fin 4) 0 X *
      (measurementDilationWithSuffix (κ := κ))ᴴ :
      Matrix (Fin 4) (Fin 4) RecordBlock) μ ν =
      (pauliLine μ ⊗ₖ (1 : Operator κ)) * X *
        (pauliLine ν ⊗ₖ (1 : Operator κ)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same, measurementDilationWithSuffix_at_zero]
    change _ * ((measurementDilationWithSuffix (κ := κ)) ν 0)ᴴ = _
    simp only [measurementDilationWithSuffix_at_zero, Matrix.conjTranspose_kronecker,
      pauliLine_selfadjoint, Matrix.conjTranspose_one]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · simp

end CoherentRecord

section RecordRestriction

variable {κ : Type*} [Fintype κ]

/-- Compression to one recorded value followed by reindexing the suffix. -/
def recordedSuffix (rho : Operator (Fin 4 × κ)) (μ : Fin 4) : Operator κ :=
  rho.submatrix (fun ζ => (μ, ζ)) (fun ξ => (μ, ξ))

omit [Fintype κ] in
theorem recordedSuffix_posSemidef (rho : Operator (Fin 4 × κ)) (μ : Fin 4)
    (h : rho.PosSemidef) : (recordedSuffix rho μ).PosSemidef :=
  h.submatrix (fun ζ => (μ, ζ))

theorem trace_recordedSuffix (rho : Operator (Fin 4 × κ)) (μ : Fin 4)
    (A : Operator κ) :
    Matrix.trace (recordedSuffix rho μ * A) =
      Matrix.trace (rho * (Matrix.single μ μ (1 : ℂ) ⊗ₖ A)) := by
  classical
  have hdiag (i : Fin 4) (ζ : κ) :
      (rho * (Matrix.single μ μ (1 : ℂ) ⊗ₖ A)) (i, ζ) (i, ζ) =
        if μ = i then (recordedSuffix rho μ * A) ζ ζ else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : i = μ
    · subst i
      rw [ite_eq_left rfl, Finset.sum_eq_single μ]
      · simp [Matrix.kroneckerMap_apply, recordedSuffix, Matrix.mul_apply]
      · intro i _ hi
        simp [Matrix.kroneckerMap_apply, Ne.symm hi]
      · simp
    · simp [Matrix.kroneckerMap_apply, Ne.symm h]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hdiag]
  symm
  rw [Finset.sum_eq_single μ]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The selected density block is the only operator reproducing all
expectations supported on the recorded value. -/
theorem recordedSuffix_eq_iff (rho : Operator (Fin 4 × κ)) (μ : Fin 4)
    (sigma : Operator κ) :
    (∀ A : Operator κ, Matrix.trace (sigma * A) =
      Matrix.trace (rho * (Matrix.single μ μ (1 : ℂ) ⊗ₖ A))) ↔
      sigma = recordedSuffix rho μ := by
  classical
  constructor
  · intro h
    ext i j
    have hEntry := h (Matrix.single j i (1 : ℂ))
    rw [← trace_recordedSuffix, Matrix.trace_mul_single, Matrix.trace_mul_single] at hEntry
    simpa using hEntry
  · rintro rfl A
    exact trace_recordedSuffix rho μ A

/-- If a record has nonzero weight, the restricted operator has trace one
after division by its own weight. -/
theorem recordedSuffix_conditional_trace (rho : Operator (Fin 4 × κ)) (μ : Fin 4)
    (h : Matrix.trace (recordedSuffix rho μ) ≠ 0) :
    Matrix.trace ((Matrix.trace (recordedSuffix rho μ))⁻¹ • recordedSuffix rho μ) =
      1 := by
  exact (Matrix.trace_smul _ _).trans (inv_mul_cancel₀ h)

end RecordRestriction







end
end BoundaryV2
