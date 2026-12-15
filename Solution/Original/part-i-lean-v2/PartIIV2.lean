module
public import PartIV2
@[expose] public section

/-!
# Part II · boundary window, curvature, and non-closure, v2

See S.II in docs/Solution/PartII.md.

The frame representatives supplied by II.1 are collected into a `FrameFamily`.
The generic commutant theorem is first stated for `ClosedEnsembleFrameFamily`.
The construction `stationaryRefinementFrames` then recursively generates an
actual family from arbitrary unitary completion directions and proves that
closed-ensemble property, including both frame unitarity and common inherited
action.  Matching recovers the unique factor subsequently denoted by `Uwin`.
The earlier cyclic completion of the finite history shift remains an optional
unitarity check.  The ray used below is instead the ordered sequence of actual
unitary frame transitions and its cumulative product.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

/-! ## II.2(ii): the typed Pauli action on the four-dimensional operator window -/

/-- `B(C²)` has four coordinates.  A matrix here is therefore the proposed
`U(4)` boundary-window operator, not a `U(2)` Hilbert-space operator. -/
abbrev WindowOperator := Superoperator (Fin 2)

/-- The operator-space map `X ↦ σ_μ X`. -/
def windowBranch (μ : Fin 4) : WindowOperator := leftAction (pauli μ)

theorem windowBranch_apply (μ : Fin 4) (X : Operator (Fin 2)) :
    act (windowBranch μ) X = pauli μ * X := by
  rw [windowBranch, leftAction, act_twoSided, mul_one]

theorem windowBranch_unitary (μ : Fin 4) :
    (windowBranch μ)ᴴ * windowBranch μ = 1 ∧
    windowBranch μ * (windowBranch μ)ᴴ = 1 := by
  apply lift_left_unitary
  · rw [pauli_selfadjoint, pauli_square]
  · rw [pauli_selfadjoint, pauli_square]

theorem windowBranch_pairing (μ : Fin 4) (X Y : Operator (Fin 2)) :
    Matrix.trace ((act (windowBranch μ) X)ᴴ * act (windowBranch μ) Y) =
      Matrix.trace (Xᴴ * Y) := by
  rw [windowBranch_apply, windowBranch_apply, Matrix.conjTranspose_mul,
    pauli_selfadjoint]
  rw [mul_assoc Xᴴ (pauli μ) (pauli μ * Y),
    ← mul_assoc (pauli μ) (pauli μ) Y, pauli_square, one_mul]

/-! ## Matrix-unitary and adjoint-action lemmas used by II.2--II.5 -/

section MatrixAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-sided matrix unitarity, kept explicit because the challenge uses both
`U†U=I` and `UU†=I`. -/
def IsMatrixUnitary (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem isMatrixUnitary_one :
    IsMatrixUnitary (1 : Matrix ι ι ℂ) := by
  simp [IsMatrixUnitary]

theorem isMatrixUnitary_adjoint {U : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) : IsMatrixUnitary Uᴴ := by
  constructor
  · simpa [IsMatrixUnitary] using hU.2
  · simpa [IsMatrixUnitary] using hU.1

theorem isMatrixUnitary_mul {U V : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    IsMatrixUnitary (U * V) := by
  constructor
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = 1 := by rw [hU.1, mul_one, hV.1]
  · calc
      (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = 1 := by rw [hV.2, mul_one, hU.2]

/-- The two-sided unitary conjugation denoted by a bar in the challenge. -/
def adjointAction (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ

omit [DecidableEq ι] in
theorem adjointAction_comp (U V X : Matrix ι ι ℂ) :
    adjointAction U (adjointAction V X) = adjointAction (U * V) X := by
  simp only [adjointAction, Matrix.conjTranspose_mul, mul_assoc]

omit [DecidableEq ι] in
theorem adjointAction_comp_function (U V : Matrix ι ι ℂ) :
    (adjointAction U) ∘ (adjointAction V) = adjointAction (U * V) := by
  funext X
  exact adjointAction_comp U V X

theorem adjointAction_adjoint_inverse {U : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) :
    (adjointAction Uᴴ) ∘ (adjointAction U) = id ∧
    (adjointAction U) ∘ (adjointAction Uᴴ) = id := by
  constructor <;> funext X
  · rw [Function.comp_apply, adjointAction_comp, hU.1]
    simp [adjointAction]
  · rw [Function.comp_apply, adjointAction_comp, hU.2]
    simp [adjointAction]

theorem trace_adjointAction {U X : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) :
    Matrix.trace (adjointAction U X) = Matrix.trace X := by
  rw [adjointAction, Matrix.mul_assoc,
    Matrix.trace_mul_comm U (X * Uᴴ), Matrix.mul_assoc, hU, mul_one]

end MatrixAlgebra

/-! ## II.2(i,iii): the identity-prefix calculation -/

section IdentityPrefix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic content of the boxed identity-prefix equation: if the child
is `prefix * branch` and the branch is unitary, multiplying by `branch†`
recovers exactly the prefix. -/
theorem identityPrefix_from_recurrence
    (prefixFactor branch child : Matrix ι ι ℂ)
    (hchild : child = prefixFactor * branch)
    (hbranch : branch * branchᴴ = 1) :
    child * branchᴴ = prefixFactor := by
  rw [hchild, mul_assoc, hbranch, mul_one]

end IdentityPrefix

section TensorPrefix

variable {ι ω : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

/-- `I ⊗ V`, with the inherited factor written first.  At this stage `V` is
an arbitrary boundary unitary; it is named `Uwin` only after child-frame
matching determines it uniquely. -/
def boundaryPrefix (V : Matrix ω ω ℂ) : Matrix (ι × ω) (ι × ω) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ V

omit [Fintype ι] [Fintype ω] [DecidableEq ω] in
theorem boundaryPrefix_injective [Nonempty ι] :
    Function.Injective (boundaryPrefix (ι := ι) :
      Matrix ω ω ℂ → Matrix (ι × ω) (ι × ω) ℂ) := by
  intro U V h
  apply Matrix.ext
  intro a b
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  have hentry := congrArg
    (fun M : Matrix (ι × ω) (ι × ω) ℂ => M (i, a) (i, b)) h
  simpa [boundaryPrefix, Matrix.kroneckerMap_apply, Matrix.one_apply] using hentry

omit [DecidableEq ω] in
theorem boundaryPrefix_mul (U V : Matrix ω ω ℂ) :
    boundaryPrefix (ι := ι) U * boundaryPrefix V = boundaryPrefix (U * V) := by
  simp [boundaryPrefix, ← Matrix.mul_kronecker_mul]

omit [Fintype ι] [Fintype ω] [DecidableEq ω] in
theorem boundaryPrefix_adjoint (U : Matrix ω ω ℂ) :
    (boundaryPrefix (ι := ι) U)ᴴ = boundaryPrefix Uᴴ := by
  simp [boundaryPrefix, Matrix.conjTranspose_kronecker]

theorem boundaryPrefix_unitary {U : Matrix ω ω ℂ}
    (hU : IsMatrixUnitary U) :
    IsMatrixUnitary (boundaryPrefix (ι := ι) U) := by
  constructor
  · rw [boundaryPrefix_adjoint, boundaryPrefix_mul, hU.1]
    simp [boundaryPrefix]
  · rw [boundaryPrefix_adjoint, boundaryPrefix_mul, hU.2]
    simp [boundaryPrefix]

theorem boundaryPrefix_reflects_unitary [Nonempty ι]
    {U : Matrix ω ω ℂ}
    (h : IsMatrixUnitary (boundaryPrefix (ι := ι) U)) :
    IsMatrixUnitary U := by
  constructor
  · apply boundaryPrefix_injective (ι := ι)
    rw [← boundaryPrefix_mul, ← boundaryPrefix_adjoint]
    simpa [boundaryPrefix] using h.1
  · apply boundaryPrefix_injective (ι := ι)
    rw [← boundaryPrefix_mul, ← boundaryPrefix_adjoint]
    simpa [boundaryPrefix] using h.2

/-- The preceding ray embedded with identity on the new window factor. -/
def inheritedOperator (parent : Matrix ι ι ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  parent ⊗ₖ (1 : Matrix ω ω ℂ)

theorem inheritedOperator_unitary {parent : Matrix ι ι ℂ}
    (hparent : IsMatrixUnitary parent) :
    IsMatrixUnitary (inheritedOperator (ω := ω) parent) := by
  constructor
  · simp [inheritedOperator, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hparent.1]
  · simp [inheritedOperator, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hparent.2]

/-- Projector onto one inherited parent line tensored with the complete
boundary operator factor. -/
def boundarySupport (P : Matrix ι ι ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  P ⊗ₖ (1 : Matrix ω ω ℂ)

/-- The compressed operator corresponding to the window action `Uwin`. -/
def supportedWindowOperator (P : Matrix ι ι ℂ) (Uwin : Matrix ω ω ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  P ⊗ₖ Uwin

def HasWindowRestriction (P : Matrix ι ι ℂ)
    (relative : Matrix (ι × ω) (ι × ω) ℂ) (Uwin : Matrix ω ω ℂ) : Prop :=
  boundarySupport P * relative * boundarySupport P =
    supportedWindowOperator P Uwin

omit [DecidableEq ι] in
theorem boundarySupport_projection {P : Matrix ι ι ℂ}
    (hP : P * P = P) (hstar : Pᴴ = P) :
    boundarySupport (ω := ω) P * boundarySupport P = boundarySupport P ∧
    (boundarySupport (ω := ω) P)ᴴ = boundarySupport P := by
  constructor
  · simp [boundarySupport, ← Matrix.mul_kronecker_mul, hP]
  · simp [boundarySupport, Matrix.conjTranspose_kronecker, hstar]

theorem boundaryPrefix_has_window_restriction
    {P : Matrix ι ι ℂ} (hP : P * P = P) (Uwin : Matrix ω ω ℂ) :
    HasWindowRestriction P (boundaryPrefix Uwin) Uwin := by
  simp [HasWindowRestriction, boundarySupport, supportedWindowOperator,
    boundaryPrefix, ← Matrix.mul_kronecker_mul, hP]

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] in
theorem supportedWindowOperator_injective {P : Matrix ι ι ℂ}
    (hP : ∃ a b, P a b ≠ 0) :
    Function.Injective (supportedWindowOperator (ω := ω) P) := by
  obtain ⟨a, b, hab⟩ := hP
  intro U V hUV
  apply Matrix.ext
  intro x y
  have hentry := congrArg
    (fun M : Matrix (ι × ω) (ι × ω) ℂ => M (a, x) (b, y)) hUV
  change P a b * U x y = P a b * V x y at hentry
  exact mul_left_cancel₀ hab hentry

omit [DecidableEq ι] in
theorem window_restriction_unique {P : Matrix ι ι ℂ}
    (hP : ∃ a b, P a b ≠ 0)
    {relative : Matrix (ι × ω) (ι × ω) ℂ} {U V : Matrix ω ω ℂ}
    (hU : HasWindowRestriction P relative U)
    (hV : HasWindowRestriction P relative V) : U = V := by
  apply supportedWindowOperator_injective hP
  rw [← hU, ← hV]

/-- `(I ⊗ K_μ)(U_parent ⊗ I)` in the unbarred recurrence. -/
def extendedBranch (K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  boundaryPrefix K * inheritedOperator parent

theorem extendedBranch_unitary {K : Matrix ω ω ℂ} {parent : Matrix ι ι ℂ}
    (hK : IsMatrixUnitary K) (hparent : IsMatrixUnitary parent) :
    IsMatrixUnitary (extendedBranch K parent) :=
  isMatrixUnitary_mul (boundaryPrefix_unitary hK)
    (inheritedOperator_unitary hparent)

/-- The displayed unbarred child recurrence before alignment is solved.  Its
first argument is the arbitrary `V` in `I ⊗ V`, not a presupposed `Uwin`. -/
def recursiveChild (V K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  boundaryPrefix V * extendedBranch K parent

theorem recursiveChild_relative
    (V K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ)
    (hbranch : extendedBranch K parent * (extendedBranch K parent)ᴴ = 1) :
    recursiveChild V K parent * (extendedBranch K parent)ᴴ =
      boundaryPrefix V := by
  exact identityPrefix_from_recurrence _ _ _ rfl hbranch

theorem recursiveChild_relative_of_unitary
    (V K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ)
    (hK : IsMatrixUnitary K) (hparent : IsMatrixUnitary parent) :
    recursiveChild V K parent * (extendedBranch K parent)ᴴ =
      boundaryPrefix V := by
  exact recursiveChild_relative V K parent
    (extendedBranch_unitary hK hparent).2

end TensorPrefix

/-! ## II.1: relative branch flow from two complete frame representatives -/

section BranchFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F_β F_α†`, with the order fixed as in II.1(i). -/
def branchFlow (Fα Fβ : Matrix ι ι ℂ) : Matrix ι ι ℂ := Fβ * Fαᴴ

theorem branchFlow_unitary {Fα Fβ : Matrix ι ι ℂ}
    (hα : IsMatrixUnitary Fα) (hβ : IsMatrixUnitary Fβ) :
    IsMatrixUnitary (branchFlow Fα Fβ) :=
  isMatrixUnitary_mul hβ (isMatrixUnitary_adjoint hα)

theorem branchFlow_maps_frame {Fα Fβ : Matrix ι ι ℂ}
    (hα : IsMatrixUnitary Fα) :
    branchFlow Fα Fβ * Fα = Fβ := by
  rw [branchFlow, mul_assoc, hα.1, mul_one]

end BranchFlow

/-- Once the prescribed action on the occupied-line span is a well-defined
linear isometry, it extends to a unitary on the complete finite frame.  The
remaining mathematical obligation is therefore the isometry/compatibility of
the simultaneous line assignments, not the complementary extension itself. -/
theorem exists_complete_extension_of_local_isometry
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (S : Submodule ℂ K) (J : S →ₗᵢ[ℂ] K) :
    ∃ U : K ≃ₗᵢ[ℂ] K, ∀ x : S, U x = J x := by
  let U : K ≃ₗᵢ[ℂ] K := J.extend.toLinearIsometryEquiv rfl
  refine ⟨U, ?_⟩
  intro x
  change J.extend x = J x
  rw [J.extend_apply]

/-! A fixed generator can realize a sequence only when its assignments are
compatible.  In particular, once the first step fixes a corner, every later
iterate of that same generator fixes it. -/

section FixedRay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def adjointOrbit (U X : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => X
  | n+1 => adjointAction U (adjointOrbit U X n)

omit [DecidableEq ι] in
@[simp] theorem adjointOrbit_zero (U X : Matrix ι ι ℂ) :
    adjointOrbit U X 0 = X := rfl

omit [DecidableEq ι] in
@[simp] theorem adjointOrbit_succ (U X : Matrix ι ι ℂ) (n : ℕ) :
    adjointOrbit U X (n+1) = adjointAction U (adjointOrbit U X n) := rfl

omit [DecidableEq ι] in
theorem adjointOrbit_of_fixed {U X : Matrix ι ι ℂ}
    (hfixed : adjointAction U X = X) :
    ∀ n, adjointOrbit U X n = X := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [adjointOrbit_succ, ih, hfixed]

/-! ### Optional cyclic completion of the finite history shift

The prefix flag supplies an orthonormal innovation basis.  Cyclically rotating
that basis is one valid way to complete the finite shift to a unitary.  Its
first `k` adjoint steps carry `Cₙ` to `Cₙ₊₁`, but the final cyclic return is
not a forward step and this particular completion is not used in the boundary
recursion. -/

/-- Cyclic shift on the prefix-history subspace in its innovation basis. -/
def historyRayOnSubspace (k : ℕ) (w : Word k) :
    historyCoordinateSubspace k w ≃ₗᵢ[ℂ] historyCoordinateSubspace k w :=
  let b := historyInnovationBasis k w
  b.repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finRotate (k+1))).trans b.repr.symm)

theorem historyRayOnSubspace_apply (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    historyRayOnSubspace k w (historyInnovationInSubspace k w n) =
      historyInnovationInSubspace k w (finRotate (k+1) n) := by
  have hb (i : Fin (k+1)) :
      historyInnovationInSubspace k w i = historyInnovationBasis k w i := by
    apply Subtype.ext
    exact (historyInnovationBasis_apply k w i).symm
  rw [hb n, hb (finRotate (k+1) n)]
  simp [historyRayOnSubspace, LinearIsometryEquiv.piLpCongrLeft_single]

/-- Include the shifted history subspace into the complete operator frame. -/
def historyRayEmbedding (k : ℕ) (w : Word k) :
    historyCoordinateSubspace k w →ₗᵢ[ℂ]
      EuclideanSpace ℂ (FrameIndex k × FrameIndex k) :=
  (historyCoordinateSubspace k w).subtypeₗᵢ.comp
    (historyRayOnSubspace k w).toLinearIsometry

/-- One unitary extension of the common innovation shift to the complete
operator frame. -/
def historyRayUnitary (k : ℕ) (w : Word k) :
    EuclideanSpace ℂ (FrameIndex k × FrameIndex k) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (FrameIndex k × FrameIndex k) :=
  (historyRayEmbedding k w).extend.toLinearIsometryEquiv rfl

theorem historyRayUnitary_apply (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    historyRayUnitary k w (historyInnovation k w n) =
      historyInnovation k w (finRotate (k+1) n) := by
  let x : historyCoordinateSubspace k w := historyInnovationInSubspace k w n
  change (historyRayEmbedding k w).extend x = _
  rw [LinearIsometry.extend_apply]
  change ((historyRayOnSubspace k w x : historyCoordinateSubspace k w) :
    EuclideanSpace ℂ (FrameIndex k × FrameIndex k)) = _
  rw [historyRayOnSubspace_apply]
  rfl

/-- Matrix of the common ray unitary in the ordered Liouville coordinates. -/
def historyRayMatrix (k : ℕ) (w : Word k) : Superoperator (FrameIndex k) :=
  Matrix.toEuclideanLin.symm (historyRayUnitary k w).toLinearEquiv.toLinearMap

theorem historyRayMatrix_mulVec (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    WithLp.toLp 2 (historyRayMatrix k w *ᵥ (historyInnovation k w n).ofLp) =
      historyInnovation k w (finRotate (k+1) n) := by
  change Matrix.toEuclideanLin (historyRayMatrix k w) (historyInnovation k w n) = _
  rw [historyRayMatrix, LinearEquiv.apply_symm_apply]
  exact historyRayUnitary_apply k w n

theorem historyRayMatrix_unitary (k : ℕ) (w : Word k) :
    IsMatrixUnitary (historyRayMatrix k w) := by
  let b := EuclideanSpace.basisFun (FrameIndex k × FrameIndex k) ℂ
  have hmem := (historyRayUnitary k w).toMatrix_mem_unitaryGroup b b
  have hsame :
      (historyRayUnitary k w).toMatrix b.toBasis b.toBasis = historyRayMatrix k w := by
    apply Matrix.toEuclideanLin.injective
    rw [historyRayMatrix, LinearEquiv.apply_symm_apply,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp [b, Matrix.toLin_toMatrix]
  rw [← hsame]
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem
  · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem

private theorem conjugate_vecMulVec_of_mulVec_eq {I : Type*} [Fintype I]
    (A : Matrix I I ℂ) (x y : I → ℂ) (hAx : A *ᵥ x = y) :
    A * Matrix.vecMulVec x (star x) * Aᴴ =
      Matrix.vecMulVec y (star y) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  apply Matrix.ext
  intro p q
  simp only [Matrix.vecMulVec_apply]
  rw [hAx]
  congr 1
  rw [Matrix.vecMul]
  change ∑ i, star (x i) * star (A q i) = star (y q)
  have hq := congrFun hAx q
  rw [← hq]
  simp [Matrix.mulVec, dotProduct, star_mul, mul_comm]

set_option maxHeartbeats 800000 in
theorem historyRayMatrix_corner (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    adjointAction (historyRayMatrix k w) (historyCorner k w n) =
      historyCorner k w (finRotate (k+1) n) := by
  let A := historyRayMatrix k w
  let x := historyInnovation k w n
  let y := historyInnovation k w (finRotate (k+1) n)
  have hAx : A *ᵥ x.ofLp = y.ofLp := by
    have h := congrArg WithLp.ofLp (historyRayMatrix_mulVec k w n)
    simpa [A, x, y] using h
  change A * Matrix.vecMulVec x.ofLp (star x.ofLp) * Aᴴ =
    Matrix.vecMulVec y.ofLp (star y.ofLp)
  exact conjugate_vecMulVec_of_mulVec_eq A x.ofLp y.ofLp hAx

theorem historyRayMatrix_corner_succ
    (k : ℕ) (w : Word k) (n : ℕ) (hn : n < k) :
    adjointAction (historyRayMatrix k w)
        (historyCorner k w ⟨n, by omega⟩) =
      historyCorner k w ⟨n+1, by omega⟩ := by
  rw [historyRayMatrix_corner]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  intro hlast
  have hv := congrArg Fin.val hlast
  simp at hv
  omega

/-- The first `k+1` corners are the successive adjoint iterates of one fixed
unitary; this is the discrete ray required in II.1(iii). -/
theorem historyRayMatrix_orbit (k : ℕ) (w : Word k) :
    ∀ n : ℕ, (hn : n ≤ k) →
      adjointOrbit (historyRayMatrix k w) (historyCorner k w 0) n =
        historyCorner k w ⟨n, Nat.lt_succ_iff.mpr hn⟩ := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [adjointOrbit_succ, ih (by omega)]
      exact historyRayMatrix_corner_succ k w n (by omega)

theorem adjointAction_pairing {U X Y : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) :
    Matrix.trace ((adjointAction U X)ᴴ * adjointAction U Y) =
      Matrix.trace (Xᴴ * Y) := by
  calc
    Matrix.trace ((adjointAction U X)ᴴ * adjointAction U Y) =
        Matrix.trace (adjointAction U (Xᴴ * Y)) := by
          congr 1
          simp only [adjointAction, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, mul_assoc]
          rw [← mul_assoc Uᴴ U (Y * Uᴴ), hU.1, one_mul]
    _ = Matrix.trace (Xᴴ * Y) := trace_adjointAction hU.1

/-- Necessary Gram-shift condition for one fixed unitary to implement all
successive transitions of a proposed ray. -/
theorem commonRay_gram_shift {U : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (C : ℕ → Matrix ι ι ℂ)
    (step : ∀ n, C (n+1) = adjointAction U (C n)) (m n : ℕ) :
    Matrix.trace ((C (m+1))ᴴ * C (n+1)) =
      Matrix.trace ((C m)ᴴ * C n) := by
  rw [step m, step n]
  exact adjointAction_pairing hU

/-- Ordered product for a genuinely step-dependent sequence.  The newest
transition acts on the left, matching the branch-flow convention of II.1. -/
def cumulativeUnitary (step : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | n+1 => step n * cumulativeUnitary step n

/-- Successive corners for arbitrary branch flows, without replacing those
flows by unsupported powers of one fixed generator. -/
def successiveCorner (step : ℕ → Matrix ι ι ℂ) (C₀ : Matrix ι ι ℂ) :
    ℕ → Matrix ι ι ℂ
  | 0 => C₀
  | n+1 => adjointAction (step n) (successiveCorner step C₀ n)

theorem successiveCorner_eq_cumulative
    (step : ℕ → Matrix ι ι ℂ) (C₀ : Matrix ι ι ℂ) :
    ∀ n, successiveCorner step C₀ n =
      adjointAction (cumulativeUnitary step n) C₀ := by
  intro n
  induction n with
  | zero => simp [successiveCorner, cumulativeUnitary, adjointAction]
  | succ n ih =>
      rw [successiveCorner, ih, cumulativeUnitary, adjointAction_comp]

theorem cumulativeUnitary_is_unitary
    (step : ℕ → Matrix ι ι ℂ)
    (hstep : ∀ n, IsMatrixUnitary (step n)) :
    ∀ n, IsMatrixUnitary (cumulativeUnitary step n) := by
  intro n
  induction n with
  | zero => exact isMatrixUnitary_one
  | succ n ih =>
      rw [cumulativeUnitary]
      exact isMatrixUnitary_mul (hstep n) ih

/-! ### The discrete ray from the actual sequence of frame transitions -/

/-- The `n`th forward operator obtained by comparing consecutive complete
ordered frames in one common comparison grade. -/
def frameTransition (F : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  branchFlow (F n) (F (n+1))

theorem frameTransition_unitary
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n)) (n : ℕ) :
    IsMatrixUnitary (frameTransition F n) :=
  branchFlow_unitary (hF n) (hF (n+1))

theorem frameTransition_maps_frame
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n)) (n : ℕ) :
    frameTransition F n * F n = F (n+1) :=
  branchFlow_maps_frame (hF n)

/-- Each actual transition carries the same pointed corner from its incoming
ordered frame to its outgoing ordered frame. -/
theorem frameTransition_maps_aligned_corner
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n))
    (C : Matrix ι ι ℂ) (n : ℕ) :
    adjointAction (frameTransition F n) (adjointAction (F n) C) =
      adjointAction (F (n+1)) C := by
  rw [adjointAction_comp, frameTransition_maps_frame F hF n]

/-- The cumulative product telescopes from the initial ordered frame to the
frame reached after `n` forward steps. -/
theorem cumulative_frameTransition_mul_initial
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n)) :
    ∀ n, cumulativeUnitary (frameTransition F) n * F 0 = F n := by
  intro n
  induction n with
  | zero => simp [cumulativeUnitary]
  | succ n ih =>
      rw [cumulativeUnitary, mul_assoc, ih, frameTransition_maps_frame F hF n]

/-- This is the noncyclic discrete-ray equation used by the challenge: the
successive corners are generated by the cumulative product of the actual
stationary unitary steps, not by powers of one arbitrarily completed shift. -/
theorem successiveCorner_frameTransition
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n))
    (C : Matrix ι ι ℂ) :
    ∀ n, successiveCorner (frameTransition F) (adjointAction (F 0) C) n =
      adjointAction (F n) C := by
  intro n
  rw [successiveCorner_eq_cumulative, adjointAction_comp,
    cumulative_frameTransition_mul_initial F hF n]

theorem cumulative_frameTransition_unitary
    (F : ℕ → Matrix ι ι ℂ) (hF : ∀ n, IsMatrixUnitary (F n)) :
    ∀ n, IsMatrixUnitary (cumulativeUnitary (frameTransition F) n) :=
  cumulativeUnitary_is_unitary (frameTransition F) (frameTransition_unitary F hF)

/-! ### The frame-transition ray specialized to the prefix-history corners

The preceding theorem applies to arbitrary complete ordered frames.  Here those
frames are constructed from the actual prefix-history innovations.  Each frame
aligns the same reference innovation with one specified prefix position.  The
relative of consecutive frames therefore moves the corresponding rank-one
corner.  No common generator and no cyclic return are used. -/

/-- A complete unitary frame carrying the initial prefix innovation to the
innovation at position `n`.  Existence follows from unit norm of the two
orthonormal innovations. -/
noncomputable def prefixAlignedUnitary (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    EuclideanSpace ℂ (FrameIndex k × FrameIndex k) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (FrameIndex k × FrameIndex k) :=
  Classical.choose (exists_aligned_frame
    (historyInnovation k w 0) (historyInnovation k w n)
    ((historyInnovation_orthonormal k w).norm_eq_one 0)
    ((historyInnovation_orthonormal k w).norm_eq_one n))

theorem prefixAlignedUnitary_apply (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    prefixAlignedUnitary k w n (historyInnovation k w 0) =
      historyInnovation k w n :=
  Classical.choose_spec (exists_aligned_frame
    (historyInnovation k w 0) (historyInnovation k w n)
    ((historyInnovation_orthonormal k w).norm_eq_one 0)
    ((historyInnovation_orthonormal k w).norm_eq_one n))

/-- Matrix of the independently completed frame aligned with prefix position
`n`, in the common comparison-grade Liouville coordinates. -/
noncomputable def prefixAlignedFrame (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    Superoperator (FrameIndex k) :=
  Matrix.toEuclideanLin.symm
    (prefixAlignedUnitary k w n).toLinearEquiv.toLinearMap

theorem prefixAlignedFrame_mulVec (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    WithLp.toLp 2
        (prefixAlignedFrame k w n *ᵥ (historyInnovation k w 0).ofLp) =
      historyInnovation k w n := by
  change Matrix.toEuclideanLin (prefixAlignedFrame k w n)
      (historyInnovation k w 0) = historyInnovation k w n
  rw [prefixAlignedFrame, LinearEquiv.apply_symm_apply]
  exact prefixAlignedUnitary_apply k w n

theorem prefixAlignedFrame_unitary (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    IsMatrixUnitary (prefixAlignedFrame k w n) := by
  let b := EuclideanSpace.basisFun (FrameIndex k × FrameIndex k) ℂ
  have hmem := (prefixAlignedUnitary k w n).toMatrix_mem_unitaryGroup b b
  have hsame :
      (prefixAlignedUnitary k w n).toMatrix b.toBasis b.toBasis =
        prefixAlignedFrame k w n := by
    apply Matrix.toEuclideanLin.injective
    rw [prefixAlignedFrame, LinearEquiv.apply_symm_apply,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp [b, Matrix.toLin_toMatrix]
  rw [← hsame]
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hmem
  · simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hmem

theorem prefixAlignedFrame_corner (k : ℕ) (w : Word k) (n : Fin (k+1)) :
    adjointAction (prefixAlignedFrame k w n) (historyCorner k w 0) =
      historyCorner k w n := by
  let A := prefixAlignedFrame k w n
  let x := historyInnovation k w 0
  let y := historyInnovation k w n
  have hAx : A *ᵥ x.ofLp = y.ofLp := by
    have h := congrArg WithLp.ofLp (prefixAlignedFrame_mulVec k w n)
    simpa [A, x, y] using h
  change A * Matrix.vecMulVec x.ofLp (star x.ofLp) * Aᴴ =
    Matrix.vecMulVec y.ofLp (star y.ofLp)
  exact conjugate_vecMulVec_of_mulVec_eq A x.ofLp y.ofLp hAx

/-- Extend the finite prefix-aligned sequence by identity frames after its
endpoint so that it has the natural-number domain used by the generic ray
recursion. -/
noncomputable def prefixAlignedFrames (k : ℕ) (w : Word k) (n : ℕ) :
    Superoperator (FrameIndex k) :=
  if hn : n ≤ k then
    prefixAlignedFrame k w ⟨n, Nat.lt_succ_iff.mpr hn⟩
  else 1

theorem prefixAlignedFrames_unitary (k : ℕ) (w : Word k) :
    ∀ n, IsMatrixUnitary (prefixAlignedFrames k w n) := by
  intro n
  by_cases hn : n ≤ k
  · simp only [prefixAlignedFrames, dite_eq_left hn]
    exact prefixAlignedFrame_unitary k w ⟨n, Nat.lt_succ_iff.mpr hn⟩
  · simp only [prefixAlignedFrames, dite_eq_right hn]
    exact isMatrixUnitary_one

theorem prefixAlignedFrames_corner
    (k : ℕ) (w : Word k) (n : ℕ) (hn : n ≤ k) :
    adjointAction (prefixAlignedFrames k w n) (historyCorner k w 0) =
      historyCorner k w ⟨n, Nat.lt_succ_iff.mpr hn⟩ := by
  simp only [prefixAlignedFrames, dite_eq_left hn]
  exact prefixAlignedFrame_corner k w ⟨n, Nat.lt_succ_iff.mpr hn⟩

/-- Exact specialization of the noncyclic frame-transition recursion to the
prefix-history flag.  The `n`th recursively reached corner is the `n`th
rank-one innovation corner of that flag. -/
theorem prefixHistory_successiveCorner (k : ℕ) (w : Word k) :
    ∀ n, (hn : n ≤ k) →
      successiveCorner (frameTransition (prefixAlignedFrames k w))
          (historyCorner k w 0) n =
        historyCorner k w ⟨n, Nat.lt_succ_iff.mpr hn⟩ := by
  intro n hn
  have hzero :
      adjointAction (prefixAlignedFrames k w 0) (historyCorner k w 0) =
        historyCorner k w 0 := by
    simpa only [Fin.zero_eta] using
      (prefixAlignedFrames_corner k w 0 (Nat.zero_le k))
  calc
    successiveCorner (frameTransition (prefixAlignedFrames k w))
        (historyCorner k w 0) n =
      successiveCorner (frameTransition (prefixAlignedFrames k w))
        (adjointAction (prefixAlignedFrames k w 0)
          (historyCorner k w 0)) n := by
            rw [hzero]
    _ = adjointAction (prefixAlignedFrames k w n)
        (historyCorner k w 0) :=
      successiveCorner_frameTransition (prefixAlignedFrames k w)
        (prefixAlignedFrames_unitary k w) (historyCorner k w 0) n
    _ = historyCorner k w ⟨n, Nat.lt_succ_iff.mpr hn⟩ :=
      prefixAlignedFrames_corner k w n hn

end FixedRay

/-! ## II.2: the ensemble-relative operator and its recursive window -/

/-- Four coordinates of the new `B(ℂ²)` operator factor. -/
abbrev WindowIndex := Fin 2 × Fin 2

/-- Reorder native grade-`k+1` Liouville indices into
`(inherited operator coordinate, boundary operator coordinate)`. -/
def operatorStepIndexEquiv (k : ℕ) :
    (FrameIndex (k+1) × FrameIndex (k+1)) ≃
      ((FrameIndex k × FrameIndex k) × WindowIndex) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv p := by rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨i,j⟩,⟨a,b⟩⟩; rfl

/-- The algebraic identification
`B(B(Hₖ₊₁)) ≅ B(B(Hₖ) ⊗ B(ℂ²))` used by the window theorem. -/
def tensorCoordinates (k : ℕ) :
    Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ]
      Matrix ((FrameIndex k × FrameIndex k) × WindowIndex)
        ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndexEquiv k)

theorem tensorCoordinates_unitary (k : ℕ)
    {U : Superoperator (FrameIndex (k+1))} (hU : IsMatrixUnitary U) :
    IsMatrixUnitary (tensorCoordinates k U) := by
  constructor
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k) hU.1
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k) hU.2

theorem tensorCoordinates_symm_unitary (k : ℕ)
    {U : Matrix ((FrameIndex k × FrameIndex k) × WindowIndex)
      ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ}
    (hU : IsMatrixUnitary U) :
    IsMatrixUnitary ((tensorCoordinates k).symm U) := by
  constructor
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k).symm hU.1
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k).symm hU.2

/-! ### The ensemble commutant and the initially arbitrary `V ∈ U(4)` -/

/-- The same refinement acts on every inherited ensemble copy exactly when
the relative operator commutes with every old superoperator `A ⊗ I`. -/
def UniformOnInheritedFactor
    {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    (R : Matrix (ι × ω) (ι × ω) ℂ) : Prop :=
  ∀ A : Matrix ι ι ℂ,
    R * (A ⊗ₖ (1 : Matrix ω ω ℂ)) = (A ⊗ₖ 1) * R

theorem uniformOnInheritedFactor_iff_factorization
    {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    (base : ι) (R : Matrix (ι × ω) (ι × ω) ℂ) :
    UniformOnInheritedFactor R ↔
      ∃ V : Matrix ω ω ℂ, R = boundaryPrefix V := by
  simpa only [UniformOnInheritedFactor, boundaryPrefix] using
    (tensor_factor_commutant base R)

theorem unitary_uniformOnInheritedFactor_iff
    {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    (base : ι) (R : Matrix (ι × ω) (ι × ω) ℂ) :
    (UniformOnInheritedFactor R ∧ IsMatrixUnitary R) ↔
      ∃ V : Matrix ω ω ℂ, IsMatrixUnitary V ∧
        R = boundaryPrefix V := by
  simpa only [UniformOnInheritedFactor, IsMatrixUnitary, boundaryPrefix] using
    (tensor_factor_unitary_commutant base R)

theorem tensorFactor_unitary_and_matches
    {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    (base : ι) (R : Matrix (ι × ω) (ι × ω) ℂ)
    (hcopies : UniformOnInheritedFactor R) (hunitary : IsMatrixUnitary R) :
    IsMatrixUnitary (tensorFactor base R) ∧
      R = boundaryPrefix (tensorFactor base R) := by
  have hfactor := tensorFactor_eq_of_commutes base R hcopies
  refine ⟨?_, by simpa only [boundaryPrefix] using hfactor⟩
  apply (tensor_factor_unitary_iff base (tensorFactor base R)).mp
  rw [← hfactor]
  exact hunitary

/-! ### Frame families and recursive gauge cancellation -/

/-- One complete ordered operator-frame representative for every finite path. -/
abbrev FrameFamily := (k : ℕ) → Word k → Superoperator (FrameIndex k)

/-- Express a parent frame in its already-solved boundary gauge.  At grade
zero there is no preceding boundary.  At grade `k+1`, this is exactly
`(I ⊗ Uwin†) F`. -/
def gaugeAlignedFrame (F : FrameFamily) :
    (k : ℕ) → Word k → WindowOperator → Superoperator (FrameIndex k)
  | 0, w, _ => F 0 w
  | k+1, w, Uwin =>
      (tensorCoordinates k).symm
        (boundaryPrefix (ι := FrameIndex k × FrameIndex k) Uwinᴴ *
          tensorCoordinates k (F (k+1) w))

@[simp] theorem tensorCoordinates_gaugeAlignedFrame_succ
    (F : FrameFamily) (k : ℕ) (w : Word (k+1)) (Uwin : WindowOperator) :
    tensorCoordinates k (gaugeAlignedFrame F (k+1) w Uwin) =
      boundaryPrefix Uwinᴴ * tensorCoordinates k (F (k+1) w) := by
  simp [gaugeAlignedFrame]

/-- Child/parent relative before the new boundary factor is named.  The
parent is first gauge-aligned, and only then is the Pauli branch appended. -/
def relativeWithParentAlignment (F : FrameFamily) (k : ℕ) (w : Word k)
    (μ : Fin 4) (parentUwin : WindowOperator) :
    Matrix ((FrameIndex k × FrameIndex k) × WindowIndex)
      ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ :=
  tensorCoordinates k (F (k+1) (w,μ)) *
    (extendedBranch (windowBranch μ)
      (gaugeAlignedFrame F k w parentUwin))ᴴ

/-- The global unit-corner alignment is `I₄`.  At every successor path, the
new alignment is read from the relative after the preceding alignment has
already been cancelled. -/
def frameWindowAlignment (F : FrameFamily) :
    (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (w,μ) =>
      tensorFactor (origin k, origin k)
        (relativeWithParentAlignment F k w μ (frameWindowAlignment F k w))

@[simp] theorem frameWindowAlignment_zero (F : FrameFamily) (w : Word 0) :
    frameWindowAlignment F 0 w = 1 := rfl

@[simp] theorem frameWindowAlignment_succ
    (F : FrameFamily) (k : ℕ) (w : Word k) (μ : Fin 4) :
    frameWindowAlignment F (k+1) (w,μ) =
      tensorFactor (origin k, origin k)
        (relativeWithParentAlignment F k w μ (frameWindowAlignment F k w)) := rfl

/-- The actual relative uses the alignment already solved at the parent. -/
def actualBoundaryRelative (F : FrameFamily) (k : ℕ) (w : Word k) (μ : Fin 4) :=
  relativeWithParentAlignment F k w μ (frameWindowAlignment F k w)

/-- This is the finite-grade algebraic statement of a closed ensemble of
identical copies: every frame is unitary, and every simultaneous child update
acts identically on the full inherited matrix algebra. -/
def ClosedEnsembleFrameFamily (F : FrameFamily) : Prop :=
  (∀ k w, IsMatrixUnitary (F k w)) ∧
  ∀ k w μ, UniformOnInheritedFactor (actualBoundaryRelative F k w μ)

/-- Optional cyclic completion of the finite history shift.  It proves that a
cyclic completion is unitary, but it is not the stationary recursive family
used by the boundary theorem. -/
def historyCandidateFrames : FrameFamily := fun k w => historyRayMatrix k w

/-! ### Concrete realization by stationary whole-frame refinement

The abstract predicate above is useful for the commutant theorem, but it must
not be the point at which the closed-ensemble property is assumed.  The data
below are the arbitrary unitary directions supplied by the compatible
completions.  The recursive construction moves the complete inherited frame,
appends the typed Pauli branch, and changes only the new four-dimensional copy
coordinate.  The following theorems prove that the resulting frame family is a
`ClosedEnsembleFrameFamily`.
-/

/-- One arbitrary unitary `U(4)` direction for every parent refinement.
There is deliberately no branch index in this datum: the four child windows
are derived from this one parent value and the four fixed Pauli branch
actions.  Unitarity belongs to the supplied direction rather than being a
later hypothesis about the constructed frame family. -/
structure WindowUnitaryFamily where
  value : (k : ℕ) → Word k → WindowOperator
  unitary : ∀ k w, IsMatrixUnitary (value k w)

/-- The window recovered at child `(w,μ)` from the one direction attached to
its parent `w`. -/
def derivedChildWindow (W : WindowUnitaryFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) : WindowOperator :=
  windowBranch μ * W.value k w * (windowBranch μ)ᴴ

theorem derivedChildWindow_unitary (W : WindowUnitaryFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    IsMatrixUnitary (derivedChildWindow W k w μ) := by
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (windowBranch_unitary μ) (W.unitary k w))
    (isMatrixUnitary_adjoint (windowBranch_unitary μ))

/-- The temporal branch is the identity Pauli action and therefore recovers
the one parent direction itself. -/
@[simp] theorem derivedChildWindow_temporal (W : WindowUnitaryFamily)
    (k : ℕ) (w : Word k) :
    derivedChildWindow W k w 0 = W.value k w := by
  simp [derivedChildWindow, windowBranch, leftAction, twoSided, pauli]

/-- The stationary family in which every parent-window direction is the
identity.  In particular, the all-identity word has identity parents at every
one of its `k` steps. -/
def identityWindowUnitaryFamily : WindowUnitaryFamily where
  value := fun _ _ => 1
  unitary := fun _ _ => isMatrixUnitary_one

@[simp] theorem identityWindowUnitaryFamily_value
    (k : ℕ) (w : Word k) :
    identityWindowUnitaryFamily.value k w = 1 := rfl

@[simp] theorem identityWindowUnitaryFamily_derivedChildWindow
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    derivedChildWindow identityWindowUnitaryFamily k w μ = 1 := by
  rw [derivedChildWindow, identityWindowUnitaryFamily_value, mul_one,
    (windowBranch_unitary μ).2]

/-- The window attached to a finite path.  The global unit corner has the
identity window; a nonempty path carries the direction used in its last
forward step. -/
def prescribedWindow (W : WindowUnitaryFamily) :
    (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (w,μ) => derivedChildWindow W k w μ

/-- Every finite leaf of the identity parent family has identity as its
prescribed window; this includes the all-identity leaf `identityWord k`. -/
@[simp] theorem prescribedWindow_identityWindowUnitaryFamily
    (k : ℕ) (w : Word k) :
    prescribedWindow identityWindowUnitaryFamily k w = 1 := by
  cases k with
  | zero => rfl
  | succ k =>
      obtain ⟨w, μ⟩ := w
      exact identityWindowUnitaryFamily_derivedChildWindow k w μ

/-- Cancel the already supplied boundary orientation of a frame.  This is a
nonrecursive operation on the frame argument. -/
def alignByPrescribedWindow (W : WindowUnitaryFamily) :
    (k : ℕ) → Word k → Superoperator (FrameIndex k) →
      Superoperator (FrameIndex k)
  | 0, _, F => F
  | k+1, (w,μ), F =>
      (tensorCoordinates k).symm
        (boundaryPrefix (derivedChildWindow W k w μ)ᴴ *
          tensorCoordinates k F)

/-- The frame family generated by stationary whole-frame steps.  At each
successor, the preceding boundary orientation is cancelled, one parent
direction is inserted, and then the selected Pauli branch acts.  In the
existing `recursiveChild` coordinates this is represented by the derived
relative `K_μ V K_μ†`, whose adjacent `K_μ† K_μ` cancels.  The definition is
recursive only through the already constructed parent. -/
def stationaryRefinementFrames (W : WindowUnitaryFamily) : FrameFamily
  | 0, _ => 1
  | k+1, (w,μ) =>
      (tensorCoordinates k).symm
        (recursiveChild (derivedChildWindow W k w μ) (windowBranch μ)
          (alignByPrescribedWindow W k w (stationaryRefinementFrames W k w)))

@[simp] theorem tensorCoordinates_stationaryRefinementFrames_succ
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ : Fin 4) :
    tensorCoordinates k (stationaryRefinementFrames W (k+1) (w,μ)) =
      recursiveChild (derivedChildWindow W k w μ) (windowBranch μ)
        (alignByPrescribedWindow W k w (stationaryRefinementFrames W k w)) := by
  simp [stationaryRefinementFrames]

theorem alignByPrescribedWindow_unitary (W : WindowUnitaryFamily) :
    ∀ k w F, IsMatrixUnitary F →
      IsMatrixUnitary (alignByPrescribedWindow W k w F) := by
  intro k
  cases k with
  | zero =>
      intro w F hF
      simpa [alignByPrescribedWindow] using hF
  | succ k =>
      rintro ⟨w,μ⟩ F hF
      apply tensorCoordinates_symm_unitary
      exact isMatrixUnitary_mul
        (boundaryPrefix_unitary
          (isMatrixUnitary_adjoint (derivedChildWindow_unitary W k w μ)))
        (tensorCoordinates_unitary k hF)

theorem stationaryRefinementFrames_unitary (W : WindowUnitaryFamily) :
    ∀ k w, IsMatrixUnitary (stationaryRefinementFrames W k w) := by
  intro k
  induction k with
  | zero =>
      intro w
      simpa [stationaryRefinementFrames] using
        (isMatrixUnitary_one ( ι := FrameIndex 0 × FrameIndex 0))
  | succ k ih =>
      rintro ⟨w,μ⟩
      apply tensorCoordinates_symm_unitary
      exact isMatrixUnitary_mul
        (boundaryPrefix_unitary (derivedChildWindow_unitary W k w μ))
        (extendedBranch_unitary (windowBranch_unitary μ)
          (alignByPrescribedWindow_unitary W k w _ (ih w)))

theorem gaugeAlignedFrame_stationaryRefinementFrames
    (W : WindowUnitaryFamily) :
    ∀ k w,
      gaugeAlignedFrame (stationaryRefinementFrames W) k w
          (prescribedWindow W k w) =
        alignByPrescribedWindow W k w (stationaryRefinementFrames W k w) := by
  intro k
  cases k with
  | zero => intro w; rfl
  | succ k => rintro ⟨w,μ⟩; rfl

/-- If the recursively extracted parent alignment equals its prescribed
value, the next relative is exactly `I ⊗ (K_μ V K_μ†)`.  This is the
stationary identity-prefix calculation, not a commutant assumption. -/
theorem stationaryRefinement_actualRelative_of_parent
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ : Fin 4)
    (hparent : frameWindowAlignment (stationaryRefinementFrames W) k w =
      prescribedWindow W k w) :
    actualBoundaryRelative (stationaryRefinementFrames W) k w μ =
      boundaryPrefix (derivedChildWindow W k w μ) := by
  rw [actualBoundaryRelative, relativeWithParentAlignment, hparent,
    gaugeAlignedFrame_stationaryRefinementFrames,
    tensorCoordinates_stationaryRefinementFrames_succ]
  exact recursiveChild_relative_of_unitary _ _ _ (windowBranch_unitary μ)
    (alignByPrescribedWindow_unitary W k w _
      (stationaryRefinementFrames_unitary W k w))

@[simp] theorem tensorFactor_boundaryPrefix
    {ι ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ω] [DecidableEq ω]
    (base : ι) (V : Matrix ω ω ℂ) :
    tensorFactor base (boundaryPrefix V) = V := by
  apply Matrix.ext
  intro r s
  simp [tensorFactor, boundaryPrefix, Matrix.kroneckerMap_apply]

/-- The window recovered from the child frame is exactly the Pauli conjugate
of the one direction attached to its parent.  Hence no direction is chosen
again after the child frame has been fixed. -/
theorem stationaryRefinement_windowAlignment (W : WindowUnitaryFamily) :
    ∀ k w,
      frameWindowAlignment (stationaryRefinementFrames W) k w =
        prescribedWindow W k w := by
  intro k
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
      rintro ⟨w,μ⟩
      change tensorFactor (origin k, origin k)
        (actualBoundaryRelative (stationaryRefinementFrames W) k w μ) =
          derivedChildWindow W k w μ
      rw [stationaryRefinement_actualRelative_of_parent W k w μ (ih w),
        tensorFactor_boundaryPrefix]

@[simp] theorem stationaryRefinement_windowAlignment_succ
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ : Fin 4) :
    frameWindowAlignment (stationaryRefinementFrames W) (Nat.succ k) (w,μ) =
      derivedChildWindow W k w μ := by
  simpa only [prescribedWindow] using
    (stationaryRefinement_windowAlignment W (Nat.succ k) (w,μ))

theorem stationaryRefinement_actualRelative
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ : Fin 4) :
    actualBoundaryRelative (stationaryRefinementFrames W) k w μ =
      boundaryPrefix (derivedChildWindow W k w μ) :=
  stationaryRefinement_actualRelative_of_parent W k w μ
    (stationaryRefinement_windowAlignment W k w)

theorem boundaryPrefix_uniformOnInheritedFactor
    {ι ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ω] [DecidableEq ω] (V : Matrix ω ω ℂ) :
    UniformOnInheritedFactor (boundaryPrefix ( ι := ι) V) := by
  intro A
  simp only [boundaryPrefix, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- Realization theorem: arbitrary unitary completion directions, applied by
the stationary whole-frame recursion, produce a closed ensemble.  Neither
unitarity of the resulting frames nor their inherited-factor commutation is
assumed. -/
theorem stationaryRefinementFrames_closed (W : WindowUnitaryFamily) :
    ClosedEnsembleFrameFamily (stationaryRefinementFrames W) := by
  constructor
  · exact stationaryRefinementFrames_unitary W
  · intro k w μ
    rw [stationaryRefinement_actualRelative W k w μ]
    exact boundaryPrefix_uniformOnInheritedFactor (derivedChildWindow W k w μ)

/-- Explicit left-to-right realization statement.  Starting only with one
arbitrary unitary direction at every parent, there exists a recursively
generated frame family which is unitary and uniform on the complete inherited
algebra.  Its four child factors are the four Pauli conjugates of that one
direction; the temporal child recovers the parent direction itself. -/
theorem unitaryDirections_realize_closedEnsemble
    (V : (k : ℕ) → Word k → WindowOperator)
    (hV : ∀ k w, IsMatrixUnitary (V k w)) :
    ∃ F : FrameFamily,
      ClosedEnsembleFrameFamily F ∧
      (∀ k w μ,
        actualBoundaryRelative F k w μ =
          boundaryPrefix
            (windowBranch μ * V k w * (windowBranch μ)ᴴ)) ∧
      (∀ k w μ,
        frameWindowAlignment F (k+1) (w,μ) =
          windowBranch μ * V k w * (windowBranch μ)ᴴ) := by
  let W : WindowUnitaryFamily := ⟨V, hV⟩
  refine ⟨stationaryRefinementFrames W, stationaryRefinementFrames_closed W, ?_, ?_⟩
  · exact stationaryRefinement_actualRelative W
  · exact stationaryRefinement_windowAlignment_succ W

/-- The relative update is a literal stationary insertion: applying it and
then its adjoint leaves every complete operator unchanged. -/
theorem stationaryRefinement_identity_insertion
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ : Fin 4)
    (X : Matrix ((FrameIndex k × FrameIndex k) × WindowIndex)
      ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ) :
    (actualBoundaryRelative (stationaryRefinementFrames W) k w μ)ᴴ *
        (actualBoundaryRelative (stationaryRefinementFrames W) k w μ * X) = X := by
  rw [stationaryRefinement_actualRelative, ← mul_assoc,
    (boundaryPrefix_unitary (derivedChildWindow_unitary W k w μ)).1,
    one_mul]

theorem gaugeAlignedFrame_unitary (F : FrameFamily)
    (hF : ∀ k w, IsMatrixUnitary (F k w))
    (k : ℕ) (w : Word k) (Uwin : WindowOperator)
    (hUwin : IsMatrixUnitary Uwin) :
    IsMatrixUnitary (gaugeAlignedFrame F k w Uwin) := by
  cases k with
  | zero => simpa [gaugeAlignedFrame] using hF 0 w
  | succ k =>
      apply tensorCoordinates_symm_unitary k
      apply isMatrixUnitary_mul
      · exact boundaryPrefix_unitary (isMatrixUnitary_adjoint hUwin)
      · exact tensorCoordinates_unitary k (hF (k+1) w)

theorem actualBoundaryRelative_unitary (F : FrameFamily)
    (hF : ∀ k w, IsMatrixUnitary (F k w))
    (k : ℕ) (w : Word k) (μ : Fin 4)
    (hparent : IsMatrixUnitary (frameWindowAlignment F k w)) :
    IsMatrixUnitary (actualBoundaryRelative F k w μ) := by
  apply isMatrixUnitary_mul
  · exact tensorCoordinates_unitary k (hF (k+1) (w,μ))
  · apply isMatrixUnitary_adjoint
    exact extendedBranch_unitary (windowBranch_unitary μ)
      (gaugeAlignedFrame_unitary F hF k w _ hparent)

/-- All recursively solved alignments are unitary. -/
theorem frameWindowAlignment_unitary (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F) :
    ∀ k w, IsMatrixUnitary (frameWindowAlignment F k w) := by
  intro k
  induction k with
  | zero =>
      intro w
      exact isMatrixUnitary_one
  | succ k ih =>
      rintro ⟨w,μ⟩
      change IsMatrixUnitary
        (tensorFactor (origin k, origin k) (actualBoundaryRelative F k w μ))
      exact (tensorFactor_unitary_and_matches (origin k, origin k)
        (actualBoundaryRelative F k w μ) (hF.2 k w μ)
        (actualBoundaryRelative_unitary F hF.1 k w μ (ih w))).1

/-- The ensemble commutant first supplies an arbitrary `V ∈ U(4)`. -/
theorem actualBoundaryRelative_has_generic_boundary (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F) (k : ℕ) (w : Word k) (μ : Fin 4) :
    ∃ V : WindowOperator, IsMatrixUnitary V ∧
      actualBoundaryRelative F k w μ = boundaryPrefix V := by
  apply (unitary_uniformOnInheritedFactor_iff
    (origin k, origin k) (actualBoundaryRelative F k w μ)).mp
  exact ⟨hF.2 k w μ,
    actualBoundaryRelative_unitary F hF.1 k w μ
      (frameWindowAlignment_unitary F hF k w)⟩

/-- Matching the fixed child frame identifies that arbitrary `V` with the
recursively extracted `Uwin`. -/
theorem actualBoundaryRelative_factorization (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F) (k : ℕ) (w : Word k) (μ : Fin 4) :
    actualBoundaryRelative F k w μ =
      boundaryPrefix (frameWindowAlignment F (k+1) (w,μ)) := by
  change actualBoundaryRelative F k w μ =
    boundaryPrefix (tensorFactor (origin k, origin k)
      (actualBoundaryRelative F k w μ))
  exact (tensorFactor_unitary_and_matches (origin k, origin k)
    (actualBoundaryRelative F k w μ) (hF.2 k w μ)
    (actualBoundaryRelative_unitary F hF.1 k w μ
      (frameWindowAlignment_unitary F hF k w))).2

def BoundaryWindowFactorization (F : FrameFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) : Prop :=
  ∃ Uwin : WindowOperator, IsMatrixUnitary Uwin ∧
    actualBoundaryRelative F k w μ = boundaryPrefix Uwin

theorem boundaryWindowFactorization (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F) (k : ℕ) (w : Word k) (μ : Fin 4) :
    BoundaryWindowFactorization F k w μ :=
  ⟨frameWindowAlignment F (k+1) (w,μ),
    frameWindowAlignment_unitary F hF (k+1) (w,μ),
    actualBoundaryRelative_factorization F hF k w μ⟩

theorem boundaryWindow_unique (F : FrameFamily) (k : ℕ) (w : Word k) (μ : Fin 4)
    {U V : WindowOperator}
    (hU : actualBoundaryRelative F k w μ = boundaryPrefix U)
    (hV : actualBoundaryRelative F k w μ = boundaryPrefix V) : U = V := by
  let _ : Nonempty (FrameIndex k × FrameIndex k) := ⟨(origin k, origin k)⟩
  exact boundaryPrefix_injective (hU.symm.trans hV)

/-- The child recurrence now contains the previously missing parent-gauge
cancellation. -/
theorem frameChild_recurrence (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F) (k : ℕ) (w : Word k) (μ : Fin 4) :
    tensorCoordinates k (F (k+1) (w,μ)) =
      recursiveChild (frameWindowAlignment F (k+1) (w,μ))
        (windowBranch μ)
        (gaugeAlignedFrame F k w (frameWindowAlignment F k w)) := by
  let parent := gaugeAlignedFrame F k w (frameWindowAlignment F k w)
  let branch := extendedBranch (windowBranch μ) parent
  have hparent : IsMatrixUnitary parent :=
    gaugeAlignedFrame_unitary F hF.1 k w _
      (frameWindowAlignment_unitary F hF k w)
  have hbranch : IsMatrixUnitary branch :=
    extendedBranch_unitary (windowBranch_unitary μ) hparent
  have hfactor : tensorCoordinates k (F (k+1) (w,μ)) * branchᴴ =
      boundaryPrefix (frameWindowAlignment F (k+1) (w,μ)) := by
    simpa only [actualBoundaryRelative, relativeWithParentAlignment,
      parent, branch] using actualBoundaryRelative_factorization F hF k w μ
  calc
    tensorCoordinates k (F (k+1) (w,μ)) =
        (tensorCoordinates k (F (k+1) (w,μ)) * branchᴴ) * branch := by
          rw [mul_assoc, hbranch.1, mul_one]
    _ = boundaryPrefix (frameWindowAlignment F (k+1) (w,μ)) * branch := by
          rw [hfactor]
    _ = recursiveChild (frameWindowAlignment F (k+1) (w,μ))
        (windowBranch μ) parent := by rfl
    _ = _ := rfl

/-- The four actual child supports are exactly the selected parent line tensored
with the identity on the four-coordinate operator window. -/
theorem childLeafResolution_tensor (k : ℕ) (w : Word k) :
    tensorCoordinates k (∑ μ : Fin 4, leafProjection (k+1) (w,μ)) =
      boundarySupport (leafProjection k w) := by
  apply Matrix.ext
  rintro ⟨p,r⟩ ⟨q,s⟩
  change (∑ μ : Fin 4, leafProjection (k+1) (w,μ)
    ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) = _
  simpa [boundarySupport, Matrix.kroneckerMap_apply] using
    leaf_resolution k w p q r s

theorem windowIndex_card : Fintype.card WindowIndex = 4 := by simp

theorem actualBoundaryRelative_has_window_restriction (F : FrameFamily)
    (hF : ClosedEnsembleFrameFamily F)
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    HasWindowRestriction (leafProjection k w)
      (actualBoundaryRelative F k w μ)
      (frameWindowAlignment F (k+1) (w,μ)) := by
  rw [actualBoundaryRelative_factorization F hF k w μ]
  apply boundaryPrefix_has_window_restriction
  simpa using leafProjection_product k w w

/-- If grade and path labels are erased, the grade-zero identity representative
and the identity-labelled first-child representative collapse to the same line.
The zero-extended prefix history still has dimension two.  This is a regression
test showing why untagged internal representatives cannot serve as the Part-II
corner model; it is not an obstruction for the correctly tagged corners. -/
theorem untagged_identity_representatives_collapse_grade :
    Module.finrank ℂ
        (Submodule.span ℂ ({(1 : Checks.M)} : Set Checks.M)) ≠
      Module.finrank ℂ
        ((Submodule.span ℂ ({Checks.P} : Set Checks.M)) ⊔
          Submodule.span ℂ ({(1 : Checks.M)} : Set Checks.M) :
          Submodule ℂ Checks.M) :=
  ne_of_lt Checks.grade_one_history_comparison

/-! ## II.3--II.5: composition, curvature, plaquette, and non-closure -/

section CurvatureAndPlaquette

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the two-sided unitary adjoint action `X ↦ U X U†`.
If `U` acts on an `N`-dimensional carrier, this matrix acts on the
`N²`-dimensional operator space. -/
def barredUnitary (U : Matrix ι ι ℂ) : Superoperator ι :=
  twoSided U Uᴴ

omit [DecidableEq ι] in
theorem barredUnitary_apply (U X : Matrix ι ι ℂ) :
    act (barredUnitary U) X = adjointAction U X := by
  exact act_twoSided U Uᴴ X

omit [DecidableEq ι] in
theorem barredUnitary_mul (U V : Matrix ι ι ℂ) :
    barredUnitary U * barredUnitary V = barredUnitary (U * V) := by
  rw [barredUnitary, barredUnitary, twoSided_mul, barredUnitary,
    Matrix.conjTranspose_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem barredUnitary_adjoint (U : Matrix ι ι ℂ) :
    (barredUnitary U)ᴴ = barredUnitary Uᴴ := by
  rw [barredUnitary, twoSided_adjoint, barredUnitary,
    Matrix.conjTranspose_conjTranspose]

omit [Fintype ι] in
theorem barredUnitary_one :
    barredUnitary (1 : Matrix ι ι ℂ) = 1 := by
  simp [barredUnitary, twoSided]

theorem barredUnitary_unitary {U : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) : IsMatrixUnitary (barredUnitary U) := by
  constructor
  · rw [barredUnitary_adjoint, barredUnitary_mul, hU.1, barredUnitary_one]
  · rw [barredUnitary_adjoint, barredUnitary_mul, hU.2, barredUnitary_one]

theorem barredUnitary_scalar (c : ℂ) (hphase : star c * c = 1) :
    barredUnitary (Matrix.scalar ι c) = 1 := by
  have hphase' : c * star c = 1 := by simpa [mul_comm] using hphase
  ext ⟨a, b⟩ ⟨i, j⟩
  by_cases hai : a = i
  · subst i
    by_cases hbj : b = j
    · subst j
      simpa [barredUnitary, twoSided, Matrix.scalar_apply,
        Matrix.kroneckerMap_apply] using hphase'
    · simp [barredUnitary, twoSided, Matrix.scalar_apply,
        Matrix.kroneckerMap_apply, hbj]
  · by_cases hbj : b = j
    · subst j
      simp [barredUnitary, twoSided, Matrix.scalar_apply,
        Matrix.kroneckerMap_apply, hai]
    · simp [barredUnitary, twoSided, Matrix.scalar_apply,
        Matrix.kroneckerMap_apply, hai, hbj]

theorem barredUnitary_eq_one_iff_scalar_phase [Nonempty ι]
    {W : Matrix ι ι ℂ} (hW : IsMatrixUnitary W) :
    barredUnitary W = 1 ↔
      ∃ c : ℂ, W = Matrix.scalar ι c ∧ star c * c = 1 := by
  constructor
  · intro hbar
    have commutes (X : Matrix ι ι ℂ) : Commute W X := by
      have hact := congrArg (fun S : Superoperator ι => act S X) hbar
      have hone : act (1 : Superoperator ι) X = X := by
        ext a b
        simp [act, vec]
      rw [barredUnitary_apply, hone] at hact
      have hmul := congrArg (fun A : Matrix ι ι ℂ => A * W) hact
      change W * X = X * W
      simpa only [adjointAction, mul_assoc, hW.1, mul_one] using hmul
    have hscalar : W ∈ Set.range (Matrix.scalar ι) :=
      Matrix.mem_range_scalar_iff_commute_single'.mpr
        (fun i j => (commutes (Matrix.single i j 1)).symm)
    obtain ⟨c, hc⟩ := hscalar
    refine ⟨c, hc.symm, ?_⟩
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have hdiag := congrArg (fun A : Matrix ι ι ℂ => A i i) hW.1
    rw [← hc] at hdiag
    simpa [Matrix.scalar_apply] using hdiag
  · rintro ⟨c, rfl, hphase⟩
    exact barredUnitary_scalar c hphase

/-- The additive commutator of two matrices.  In II.4 the matrices supplied
here are the barred adjoint-action matrices, not the implementing unitaries. -/
def matrixCommutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- The oriented multiplicative group commutator of two matrices. -/
def matrixPlaquette (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B * Aᴴ * Bᴴ

/-- The finite failure of a matrix plaquette to close to the identity. -/
def matrixPlaquetteResidual (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixPlaquette A B - 1

/-- The implementing `U(4)` plaquette formed from two child-window unitaries. -/
def windowPlaquette (U V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixPlaquette U V

/-- The additive composition commutator of the two barred actions. -/
def actionCurvatureMatrix (U V : Matrix ι ι ℂ) : Superoperator ι :=
  matrixCommutator (barredUnitary U) (barredUnitary V)

/-- The finite plaquette of the two barred actions. -/
def actionPlaquetteMatrix (U V : Matrix ι ι ℂ) : Superoperator ι :=
  matrixPlaquette (barredUnitary U) (barredUnitary V)

/-- The non-closure defect as a linear operator on the complete matrix window. -/
def actionNonclosureMatrix (U V : Matrix ι ι ℂ) : Superoperator ι :=
  actionPlaquetteMatrix U V - 1

omit [DecidableEq ι] in
theorem actionPlaquetteMatrix_eq_barred (U V : Matrix ι ι ℂ) :
    actionPlaquetteMatrix U V = barredUnitary (windowPlaquette U V) := by
  simp only [actionPlaquetteMatrix, matrixPlaquette, windowPlaquette,
    barredUnitary_adjoint, barredUnitary_mul]

theorem matrixPlaquette_unitary {A B : Matrix ι ι ℂ}
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    IsMatrixUnitary (matrixPlaquette A B) := by
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_mul hA hB)
      (isMatrixUnitary_adjoint hA))
    (isMatrixUnitary_adjoint hB)

theorem windowPlaquette_unitary {U V : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    IsMatrixUnitary (windowPlaquette U V) :=
  matrixPlaquette_unitary hU hV

omit [DecidableEq ι] in
theorem matrixPlaquette_reverse (A B : Matrix ι ι ℂ) :
    (matrixPlaquette A B)ᴴ = matrixPlaquette B A := by
  simp only [matrixPlaquette, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

omit [DecidableEq ι] in
theorem windowPlaquette_reverse (U V : Matrix ι ι ℂ) :
    (windowPlaquette U V)ᴴ = windowPlaquette V U :=
  matrixPlaquette_reverse U V

theorem matrixCommutator_zero_iff_plaquette_one {A B : Matrix ι ι ℂ}
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    matrixCommutator A B = 0 ↔ matrixPlaquette A B = 1 := by
  constructor
  · intro hcurv
    have hcomm : A * B = B * A := sub_eq_zero.mp hcurv
    calc
      matrixPlaquette A B = (A * B) * Aᴴ * Bᴴ := rfl
      _ = (B * A) * Aᴴ * Bᴴ := by rw [hcomm]
      _ = B * (A * Aᴴ) * Bᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [hA.2, mul_one, hB.2]
  · intro hclose
    apply sub_eq_zero.mpr
    have h := congrArg (fun X : Matrix ι ι ℂ => X * B * A) hclose
    simpa only [matrixPlaquette, mul_assoc, hB.1, hA.1, one_mul, mul_one] using h

theorem matrixCommutator_zero_iff_residual_zero {A B : Matrix ι ι ℂ}
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    matrixCommutator A B = 0 ↔ matrixPlaquetteResidual A B = 0 := by
  rw [matrixCommutator_zero_iff_plaquette_one hA hB]
  exact sub_eq_zero.symm

theorem actionCurvature_zero_iff_nonclosure_zero {U V : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    actionCurvatureMatrix U V = 0 ↔ actionNonclosureMatrix U V = 0 := by
  exact matrixCommutator_zero_iff_residual_zero
    (barredUnitary_unitary hU) (barredUnitary_unitary hV)

omit [DecidableEq ι] in
theorem trace_matrixCommutator (A B : Matrix ι ι ℂ) :
    Matrix.trace (matrixCommutator A B) = 0 := by
  rw [matrixCommutator, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

omit [DecidableEq ι] in
theorem trace_actionCurvatureMatrix (U V : Matrix ι ι ℂ) :
    Matrix.trace (actionCurvatureMatrix U V) = 0 :=
  trace_matrixCommutator _ _

/-- The degree-one trace curvature of II.4(iii), now stated with the same
finite ordered-pair sum as the challenge. -/
def degreeOneCurvature (U : Fin 4 → Matrix ι ι ℂ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2))
    (fun p => Matrix.trace (actionCurvatureMatrix (U p.1) (U p.2)))

omit [DecidableEq ι] in
theorem degreeOneCurvature_eq_zero (U : Fin 4 → Matrix ι ι ℂ) :
    degreeOneCurvature U = 0 := by
  simp [degreeOneCurvature, trace_actionCurvatureMatrix]

/-- The Hilbert--Schmidt component used in II.4(ii) is exactly the indicated
matrix entry of the superoperator. -/
theorem superoperator_component (S : Superoperator ι) (a b i j : ι) :
    Matrix.trace ((E a b)ᴴ * act S (E i j)) = S (a, b) (i, j) := by
  have hE : (E a b)ᴴ = E b a := by simp [E]
  rw [hE, E, Matrix.trace_single_mul, one_smul]
  change (S *ᵥ vec (Matrix.single i j 1)) (a, b) = S (a, b) (i, j)
  have hvec : vec (Matrix.single i j 1) = Pi.single (i, j) 1 := by
    ext p
    rcases p with ⟨p, q⟩
    by_cases hp : p = i
    · subst p
      by_cases hq : q = j
      · subst q
        simp [vec]
      · have hq' : j ≠ q := Ne.symm hq
        simp [vec, hq, hq']
    · have hp' : i ≠ p := Ne.symm hp
      by_cases hq : q = j
      · subst q
        simp [vec, hp, hp']
      · have hq' : j ≠ q := Ne.symm hq
        simp [vec, hp, hp', hq, hq']
  rw [hvec, Matrix.mulVec_single_one]
  rfl

theorem actionCurvature_components_reconstruct (U V : Matrix ι ι ℂ) :
    actionCurvatureMatrix U V =
      ∑ α : ι × ι, ∑ β : ι × ι,
        Matrix.trace ((E α.1 α.2)ᴴ *
          act (actionCurvatureMatrix U V) (E β.1 β.2)) • T α β := by
  calc
    actionCurvatureMatrix U V =
        ∑ α : ι × ι, ∑ β : ι × ι,
          actionCurvatureMatrix U V α β • T α β :=
      expand_superoperator _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      rw [superoperator_component]

theorem actionCurvature_zero_iff_components_zero (U V : Matrix ι ι ℂ) :
    actionCurvatureMatrix U V = 0 ↔
      ∀ α β : ι × ι,
        Matrix.trace ((E α.1 α.2)ᴴ *
          act (actionCurvatureMatrix U V) (E β.1 β.2)) = 0 := by
  constructor
  · intro hzero α β
    rw [superoperator_component, hzero]
    rfl
  · intro hcomponents
    apply Matrix.ext
    intro α β
    have h := hcomponents α β
    rw [superoperator_component] at h
    simpa using h

/-! The quadratic condition of II.4(iii), stated as the real
Hilbert--Schmidt square. -/

def hilbertSchmidtQuadratic (A : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * A)).re

omit [DecidableEq ι] in
theorem hilbertSchmidtQuadratic_eq_sum_normSq (A : Matrix ι ι ℂ) :
    hilbertSchmidtQuadratic A =
      ∑ p : ι × ι, Complex.normSq (Matrix.vec A p) := by
  rw [hilbertSchmidtQuadratic, ← Matrix.star_vec_dotProduct_vec]
  simp [dotProduct, Complex.normSq_apply]

omit [DecidableEq ι] in
theorem hilbertSchmidtQuadratic_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ hilbertSchmidtQuadratic A := by
  rw [hilbertSchmidtQuadratic_eq_sum_normSq]
  exact Finset.sum_nonneg fun p _ => Complex.normSq_nonneg (Matrix.vec A p)

omit [DecidableEq ι] in
theorem hilbertSchmidtQuadratic_eq_zero_iff (A : Matrix ι ι ℂ) :
    hilbertSchmidtQuadratic A = 0 ↔ A = 0 := by
  rw [hilbertSchmidtQuadratic_eq_sum_normSq]
  constructor
  · intro hsum
    apply Matrix.vec_eq_zero_iff.mp
    funext p
    apply Complex.normSq_eq_zero.mp
    have hall := (Fintype.sum_eq_zero_iff_of_nonneg
      (fun q => Complex.normSq_nonneg (Matrix.vec A q))).mp hsum
    exact congrFun hall p
  · rintro rfl
    simp

theorem hilbertSchmidtQuadratic_adjoint_invariant
    {U A : Matrix ι ι ℂ} (hU : IsMatrixUnitary U) :
    hilbertSchmidtQuadratic (adjointAction U A) =
      hilbertSchmidtQuadratic A := by
  apply congrArg Complex.re
  calc
    Matrix.trace ((adjointAction U A)ᴴ * adjointAction U A) =
        Matrix.trace (adjointAction U (Aᴴ * A)) := by
          congr 1
          simp only [adjointAction, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, mul_assoc]
          rw [← mul_assoc Uᴴ U (A * Uᴴ), hU.1, one_mul]
    _ = Matrix.trace (Aᴴ * A) := trace_adjointAction hU.1

section QuadraticFamily

variable {κ : Type*} [Fintype κ]

def totalQuadratic (R : κ → Matrix ι ι ℂ) : ℝ :=
  ∑ q, hilbertSchmidtQuadratic (R q)

omit [DecidableEq ι] in
theorem totalQuadratic_nonneg (R : κ → Matrix ι ι ℂ) :
    0 ≤ totalQuadratic R := by
  exact Finset.sum_nonneg fun q _ => hilbertSchmidtQuadratic_nonneg (R q)

omit [DecidableEq ι] in
theorem totalQuadratic_eq_zero_iff (R : κ → Matrix ι ι ℂ) :
    totalQuadratic R = 0 ↔ ∀ q, R q = 0 := by
  constructor
  · intro hsum q
    apply (hilbertSchmidtQuadratic_eq_zero_iff (R q)).mp
    have hall := (Fintype.sum_eq_zero_iff_of_nonneg
      (fun r => hilbertSchmidtQuadratic_nonneg (R r))).mp hsum
    exact congrFun hall q
  · intro hall
    rw [totalQuadratic]
    apply Finset.sum_eq_zero
    intro q _
    exact (hilbertSchmidtQuadratic_eq_zero_iff (R q)).mpr (hall q)

end QuadraticFamily

/-- Pointwise application of the action curvature to a specified window
operator.  This is distinct from the trace of the curvature matrix above. -/
def pointwiseActionCurvature (U V X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  adjointAction U (adjointAction V X) -
    adjointAction V (adjointAction U X)

theorem trace_pointwiseActionCurvature {U V X : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    Matrix.trace (pointwiseActionCurvature U V X) = 0 := by
  calc
    Matrix.trace (pointwiseActionCurvature U V X) =
        Matrix.trace (adjointAction U (adjointAction V X)) -
          Matrix.trace (adjointAction V (adjointAction U X)) := by
            rw [pointwiseActionCurvature, Matrix.trace_sub]
    _ = Matrix.trace (adjointAction V X) -
          Matrix.trace (adjointAction U X) := by
            rw [trace_adjointAction (X := adjointAction V X) hU.1,
              trace_adjointAction (X := adjointAction U X) hV.1]
    _ = Matrix.trace X - Matrix.trace X := by
            rw [trace_adjointAction (X := X) hV.1,
              trace_adjointAction (X := X) hU.1]
    _ = 0 := sub_self _

/-- The pointwise non-closure defect on the `U(4)` window. -/
def windowNonclosure (U V X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  adjointAction (windowPlaquette U V) X - X

theorem windowNonclosure_zero_iff_commute {U V X : Matrix ι ι ℂ}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    windowNonclosure U V X = 0 ↔ Commute (windowPlaquette U V) X := by
  let W := windowPlaquette U V
  have hW : IsMatrixUnitary W := windowPlaquette_unitary hU hV
  constructor
  · intro hzero
    have heq : adjointAction W X = X := sub_eq_zero.mp hzero
    have h := congrArg (fun A : Matrix ι ι ℂ => A * W) heq
    change W * X = X * W
    simpa only [adjointAction, mul_assoc, hW.1, mul_one] using h
  · intro hcomm
    apply sub_eq_zero.mpr
    change adjointAction W X = X
    calc
      adjointAction W X = (W * X) * Wᴴ := rfl
      _ = (X * W) * Wᴴ := by rw [hcomm.eq]
      _ = X := by rw [mul_assoc, hW.2, mul_one]

omit [DecidableEq ι] in
theorem plaquette_adjointAction (U V X : Matrix ι ι ℂ) :
    ((adjointAction U) ∘ (adjointAction V) ∘
      (adjointAction Uᴴ) ∘ (adjointAction Vᴴ)) X =
      adjointAction (windowPlaquette U V) X := by
  simp only [Function.comp_apply, adjointAction_comp, windowPlaquette,
    matrixPlaquette, mul_assoc]

theorem actionNonclosure_apply (U V X : Matrix ι ι ℂ) :
    act (actionNonclosureMatrix U V) X = windowNonclosure U V X := by
  rw [actionNonclosureMatrix, actionPlaquetteMatrix_eq_barred, windowNonclosure]
  rw [show act (barredUnitary (windowPlaquette U V) - 1) X =
      act (barredUnitary (windowPlaquette U V)) X - act 1 X by
        ext a b
        simp [act, Matrix.sub_mulVec]]
  rw [barredUnitary_apply]
  congr 1
  ext a b
  simp [act, vec]

theorem actionNonclosure_reverse (U V : Matrix ι ι ℂ) :
    actionNonclosureMatrix V U = (actionNonclosureMatrix U V)ᴴ := by
  simp only [actionNonclosureMatrix, actionPlaquetteMatrix_eq_barred,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, barredUnitary_adjoint,
    windowPlaquette_reverse]

end CurvatureAndPlaquette

/-! ## II.3 and II.5: identity on the inherited factor -/

section BoundaryFactorization

variable {κ ω : Type*}
variable [Fintype κ] [DecidableEq κ] [Fintype ω] [DecidableEq ω]

omit [DecidableEq ω] in
theorem boundaryPrefix_matrixPlaquette (U V : Matrix ω ω ℂ) :
    matrixPlaquette (boundaryPrefix (ι := κ) U) (boundaryPrefix V) =
      boundaryPrefix (matrixPlaquette U V) := by
  simp only [matrixPlaquette, boundaryPrefix_adjoint, boundaryPrefix_mul]

omit [DecidableEq ω] in
theorem boundaryPrefix_matrixCommutator (U V : Matrix ω ω ℂ) :
    matrixCommutator (boundaryPrefix (ι := κ) U) (boundaryPrefix V) =
      boundaryPrefix (matrixCommutator U V) := by
  rw [matrixCommutator, boundaryPrefix_mul, boundaryPrefix_mul]
  ext ⟨a, b⟩ ⟨i, j⟩
  simp [boundaryPrefix, Matrix.kroneckerMap_apply, matrixCommutator,
    Matrix.one_apply]
  split_ifs <;> simp_all

theorem boundaryPrefix_matrixPlaquetteResidual (U V : Matrix ω ω ℂ) :
    matrixPlaquetteResidual (boundaryPrefix (ι := κ) U) (boundaryPrefix V) =
      boundaryPrefix (matrixPlaquetteResidual U V) := by
  rw [matrixPlaquetteResidual, boundaryPrefix_matrixPlaquette,
    matrixPlaquetteResidual]
  ext ⟨a, b⟩ ⟨i, j⟩
  simp [boundaryPrefix, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.ext_iff]
  split_ifs <;> simp_all

end BoundaryFactorization

/-! ## II.4--II.5 instantiated by the recursively derived child windows -/

theorem derivedBoundaryWindow_curvature_nonclosure
    (F : FrameFamily) (hF : ClosedEnsembleFrameFamily F)
    (k : ℕ) (w : Word k) (μ ν : Fin 4) :
    let Uμ := frameWindowAlignment F (k+1) (w,μ)
    let Uν := frameWindowAlignment F (k+1) (w,ν)
    HasWindowRestriction (leafProjection k w)
        (actualBoundaryRelative F k w μ) Uμ ∧
    HasWindowRestriction (leafProjection k w)
        (actualBoundaryRelative F k w ν) Uν ∧
    Matrix.trace (actionCurvatureMatrix Uμ Uν) = 0 ∧
    0 ≤ hilbertSchmidtQuadratic (actionCurvatureMatrix Uμ Uν) ∧
    IsMatrixUnitary (windowPlaquette Uμ Uν) ∧
    (actionCurvatureMatrix Uμ Uν = 0 ↔
      actionNonclosureMatrix Uμ Uν = 0) ∧
    (∀ X : Matrix WindowIndex WindowIndex ℂ,
      windowNonclosure Uμ Uν X = 0 ↔
        Commute (windowPlaquette Uμ Uν) X) ∧
    matrixPlaquette
        (boundaryPrefix (ι := FrameIndex k × FrameIndex k) Uμ)
        (boundaryPrefix Uν) =
      boundaryPrefix (windowPlaquette Uμ Uν) ∧
    matrixPlaquetteResidual
        (boundaryPrefix (ι := FrameIndex k × FrameIndex k) Uμ)
        (boundaryPrefix Uν) =
      boundaryPrefix (matrixPlaquetteResidual Uμ Uν) := by
  dsimp only
  let Uμ := frameWindowAlignment F (k+1) (w,μ)
  let Uν := frameWindowAlignment F (k+1) (w,ν)
  have uμ : IsMatrixUnitary Uμ := frameWindowAlignment_unitary F hF _ _
  have uν : IsMatrixUnitary Uν := frameWindowAlignment_unitary F hF _ _
  refine ⟨actualBoundaryRelative_has_window_restriction F hF k w μ,
    actualBoundaryRelative_has_window_restriction F hF k w ν,
    trace_actionCurvatureMatrix Uμ Uν,
    hilbertSchmidtQuadratic_nonneg (actionCurvatureMatrix Uμ Uν),
    windowPlaquette_unitary uμ uν,
    actionCurvature_zero_iff_nonclosure_zero uμ uν,
    fun X => windowNonclosure_zero_iff_commute uμ uν,
    boundaryPrefix_matrixPlaquette Uμ Uν,
    boundaryPrefix_matrixPlaquetteResidual Uμ Uν⟩

/-- The complete boundary conclusion for the concretely generated stationary
refinement.  Unlike `derivedBoundaryWindow_curvature_nonclosure`, this theorem
has no `ClosedEnsembleFrameFamily` hypothesis: that property was proved by
`stationaryRefinementFrames_closed`. -/
theorem stationaryRefinement_curvature_nonclosure
    (W : WindowUnitaryFamily) (k : ℕ) (w : Word k) (μ ν : Fin 4) :
    let Uμ := derivedChildWindow W k w μ
    let Uν := derivedChildWindow W k w ν
    HasWindowRestriction (leafProjection k w)
        (actualBoundaryRelative (stationaryRefinementFrames W) k w μ) Uμ ∧
    HasWindowRestriction (leafProjection k w)
        (actualBoundaryRelative (stationaryRefinementFrames W) k w ν) Uν ∧
    Matrix.trace (actionCurvatureMatrix Uμ Uν) = 0 ∧
    0 ≤ hilbertSchmidtQuadratic (actionCurvatureMatrix Uμ Uν) ∧
    IsMatrixUnitary (windowPlaquette Uμ Uν) ∧
    (actionCurvatureMatrix Uμ Uν = 0 ↔
      actionNonclosureMatrix Uμ Uν = 0) ∧
    (∀ X : Matrix WindowIndex WindowIndex ℂ,
      windowNonclosure Uμ Uν X = 0 ↔
        Commute (windowPlaquette Uμ Uν) X) ∧
    matrixPlaquette
        (boundaryPrefix ( ι := FrameIndex k × FrameIndex k) Uμ)
        (boundaryPrefix Uν) =
      boundaryPrefix (windowPlaquette Uμ Uν) ∧
    matrixPlaquetteResidual
        (boundaryPrefix ( ι := FrameIndex k × FrameIndex k) Uμ)
        (boundaryPrefix Uν) =
      boundaryPrefix (matrixPlaquetteResidual Uμ Uν) := by
  simpa only [stationaryRefinement_windowAlignment_succ] using
    (derivedBoundaryWindow_curvature_nonclosure
      (stationaryRefinementFrames W) (stationaryRefinementFrames_closed W)
      k w μ ν)

/-! The tensor factor is not an independently chosen completion gauge.  The
support identity proves that the boundary coordinate has four dimensions.  A
`ClosedEnsembleFrameFamily` records the common inherited action of the infinite
copies.  The generalized commutant theorem first derives `I ⊗ V`, and matching
the fixed child frame uniquely identifies that `V` with the recursively solved
`frameWindowAlignment`, denoted `Uwin` in the challenge. -/





























end
end BoundaryV2
