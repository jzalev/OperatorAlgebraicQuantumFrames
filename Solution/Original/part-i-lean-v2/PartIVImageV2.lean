module
public import PartIVMassV2
public import Mathlib.LinearAlgebra.Matrix.StdBasis
@[expose] public section

/-!
# Part IV · the realized one-parent defect image

This file begins the image calculation which is logically missing from the
ambient TRO and neutral-commutant tables.  The first result is a finite
generation lemma: on the four-dimensional boundary carrier, a defect seed
which contains every off-diagonal matrix unit has full ternary hull.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
open scoped BigOperators Matrix

/-- The standard matrix unit on the boundary carrier. -/
def boundaryMatrixUnit (i j : Fin 4) : BoundaryMatrix :=
  Matrix.single i j 1

theorem boundaryMatrixUnit_conjTranspose (i j : Fin 4) :
    (boundaryMatrixUnit i j)ᴴ = boundaryMatrixUnit j i := by
  simp [boundaryMatrixUnit]

/-! ## The exact neutral-complement relation -/

/-- Every image of a unitary adjoint-action defect is Hilbert--Schmidt
orthogonal to every matrix fixed by that adjoint action. -/
theorem hilbertSchmidtPair_adjointDifference_eq_zero_of_commute
    (W X Y : BoundaryMatrix) (hW : IsMatrixUnitary W)
    (hcomm : Commute W Y) :
    hilbertSchmidtPair Y (adjointAction W X - X) = 0 := by
  have hstar : Wᴴ * Yᴴ = Yᴴ * Wᴴ := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa only [Matrix.conjTranspose_mul] using h.symm
  have hcancel : Wᴴ * Yᴴ * W = Yᴴ := by
    calc
      Wᴴ * Yᴴ * W = Yᴴ * Wᴴ * W := by rw [hstar]
      _ = Yᴴ * (Wᴴ * W) := by rw [mul_assoc]
      _ = Yᴴ := by rw [hW.1, mul_one]
  rw [hilbertSchmidtPair, Matrix.mul_sub, Matrix.trace_sub]
  have htrace : Matrix.trace (Yᴴ * adjointAction W X) =
      Matrix.trace (Yᴴ * X) := by
    rw [adjointAction]
    calc
      Matrix.trace (Yᴴ * (W * X * Wᴴ)) =
          Matrix.trace ((Yᴴ * W * X) * Wᴴ) := by
            congr 1
            simp only [mul_assoc]
      _ = Matrix.trace (Wᴴ * (Yᴴ * W * X)) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((Wᴴ * Yᴴ * W) * X) := by
            congr 1
            simp only [mul_assoc]
      _ = Matrix.trace (Yᴴ * X) := by rw [hcancel]
  rw [htrace, sub_self]

/-- The preceding orthogonality criterion is exact: a matrix orthogonal to the
complete image of `Ad_W - I` must commute with `W`. -/
theorem commute_iff_hilbertSchmidtPair_adjointDifference_eq_zero
    (W Y : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    Commute W Y ↔
      ∀ X : BoundaryMatrix,
        hilbertSchmidtPair Y (adjointAction W X - X) = 0 := by
  constructor
  · intro hcomm X
    exact hilbertSchmidtPair_adjointDifference_eq_zero_of_commute
      W X Y hW hcomm
  · intro horth
    have htrace : ∀ X : BoundaryMatrix,
        Matrix.trace ((Wᴴ * Yᴴ * W) * X) = Matrix.trace (Yᴴ * X) := by
      intro X
      have h := horth X
      change Matrix.trace (Yᴴ * (adjointAction W X - X)) = 0 at h
      rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at h
      calc
        Matrix.trace ((Wᴴ * Yᴴ * W) * X) =
            Matrix.trace (Wᴴ * (Yᴴ * W * X)) := by
              congr 1
              simp only [mul_assoc]
        _ = Matrix.trace ((Yᴴ * W * X) * Wᴴ) := by
              rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (Yᴴ * (W * X * Wᴴ)) := by
              congr 1
              simp only [mul_assoc]
        _ = Matrix.trace (Yᴴ * X) := h
    have hfixedStar : Wᴴ * Yᴴ * W = Yᴴ :=
      Matrix.ext_iff_trace_mul_right.mpr htrace
    have hfixed : Wᴴ * Y * W = Y := by
      have h := congrArg Matrix.conjTranspose hfixedStar
      simpa only [Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, mul_assoc] using h
    apply Commute.eq
    calc
      W * Y = W * (Wᴴ * Y * W) := by rw [hfixed]
      _ = (W * Wᴴ) * Y * W := by simp only [mul_assoc]
      _ = Y * W := by rw [hW.2, one_mul]

/-- A common commutant element is orthogonal to the complete linear seed of
the six one-window defects.  This is the direct bridge from the plaquette
algebra to the realized defect space. -/
theorem hilbertSchmidtPair_defectSeed_eq_zero_of_commonCommutant
    (U : OneWindowTuple) (hU : IsUnitaryOneWindowTuple U)
    (Y Z : BoundaryMatrix)
    (hcomm : ∀ p : Fin 4 × Fin 4,
      Commute (matrixPlaquette (U p.1) (U p.2)) Y)
    (hZ : Z ∈ defectSeed (oneWindowDefect U)) :
    hilbertSchmidtPair Y Z = 0 := by
  refine Submodule.span_induction
    (p := fun A _ => hilbertSchmidtPair Y A = 0) ?_ ?_ ?_ ?_ hZ
  · intro A hA
    rcases hA with ⟨p, X, rfl⟩
    rw [oneWindowDefect, actionNonclosure_apply, windowNonclosure,
      windowPlaquette]
    exact hilbertSchmidtPair_adjointDifference_eq_zero_of_commute
      (matrixPlaquette (U p.1) (U p.2)) X Y
      (matrixPlaquette_unitary (hU p.1) (hU p.2)) (hcomm p)
  · simp [hilbertSchmidtPair]
  · intro A B _ _ hA hB
    change Matrix.trace (Yᴴ * (A + B)) = 0
    change Matrix.trace (Yᴴ * A) = 0 at hA
    change Matrix.trace (Yᴴ * B) = 0 at hB
    rw [Matrix.mul_add, Matrix.trace_add, hA, hB, add_zero]
  · intro a A _ hA
    change Matrix.trace (Yᴴ * (a • A)) = 0
    change Matrix.trace (Yᴴ * A) = 0 at hA
    rw [Matrix.mul_smul, Matrix.trace_smul, hA, smul_zero]

/-- Exact one-window form: the Hilbert--Schmidt annihilator of the defect seed
is precisely the common commutant of the six plaquettes. -/
theorem commonPlaquetteCommutant_iff_orthogonal_defectSeed
    (U : OneWindowTuple) (hU : IsUnitaryOneWindowTuple U)
    (Y : BoundaryMatrix) :
    (∀ p : Fin 4 × Fin 4,
        Commute (matrixPlaquette (U p.1) (U p.2)) Y) ↔
      (∀ Z : BoundaryMatrix, Z ∈ defectSeed (oneWindowDefect U) →
        hilbertSchmidtPair Y Z = 0) := by
  constructor
  · intro hcomm Z hZ
    exact hilbertSchmidtPair_defectSeed_eq_zero_of_commonCommutant
      U hU Y Z hcomm hZ
  · intro horth p
    apply (commute_iff_hilbertSchmidtPair_adjointDifference_eq_zero
      (matrixPlaquette (U p.1) (U p.2)) Y
      (matrixPlaquette_unitary (hU p.1) (hU p.2))).2
    intro X
    have hmem : act (oneWindowDefect U p) X ∈
        defectSeed (oneWindowDefect U) := by
      exact Submodule.subset_span ⟨p, X, rfl⟩
    have hz := horth _ hmem
    simpa [oneWindowDefect, actionNonclosure_apply, windowNonclosure,
      windowPlaquette] using hz

theorem adjointAction_diagonal_boundaryMatrixUnit
    (w : Fin 4 → ℂ) (i j : Fin 4) :
    adjointAction (Matrix.diagonal w) (boundaryMatrixUnit i j) =
      (w i * star (w j)) • boundaryMatrixUnit i j := by
  ext a b
  simp only [adjointAction, boundaryMatrixUnit, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.smul_apply]
  by_cases hia : i = a <;> by_cases hjb : j = b <;>
    simp [hia, hjb]

/-! ## A realized vacuum parent -/

/-- At phase `1`, the one-parameter parent is the identity parent. -/
theorem unitPhaseParent_one_eq_one :
    unitPhaseParent 1 = (1 : BoundaryMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitPhaseParent, Matrix.one_apply]

/-- The scalar commutator phase of the four Pauli branches. -/
def identityParentPlaquettePhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1],
    ![1, 1, -1, -1],
    ![1, -1, 1, -1],
    ![1, -1, -1, 1]]

/-- Every ordered plaquette of the identity parent is a scalar matrix.  The
off-diagonal nontrivial Pauli pairs give `-I`; all other pairs give `I`. -/
theorem identityParent_plaquette_eq_scalar (mu nu : Fin 4) :
    matrixPlaquette
        (parentBoundaryBranchFamily (unitPhaseParent 1) mu)
        (parentBoundaryBranchFamily (unitPhaseParent 1) nu) =
      Matrix.scalar (Fin 4) (identityParentPlaquettePhase mu nu) := by
  rw [unitPhaseParent_one_eq_one]
  ext i j
  fin_cases mu <;> fin_cases nu <;> fin_cases i <;> fin_cases j <;>
    norm_num [parentBoundaryBranchFamily,
      boundaryWindowBranch_eq_explicit, boundaryWindowBranchExplicit,
      identityParentPlaquettePhase, matrixPlaquette, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.scalar_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_four, Complex.I_mul_I]

/-- Hence every matrix commutes with every plaquette of the identity parent. -/
theorem identityParent_commonPlaquetteCommutant (Y : BoundaryMatrix) :
    ∀ p : Fin 4 × Fin 4,
      Commute
        (matrixPlaquette
          (parentBoundaryBranchFamily (unitPhaseParent 1) p.1)
          (parentBoundaryBranchFamily (unitPhaseParent 1) p.2)) Y := by
  intro p
  rw [identityParent_plaquette_eq_scalar]
  exact Matrix.scalar_commute _ (Commute.all _) Y

/-- The realized identity-parent defect seed is zero. -/
theorem identityParent_defectSeed_eq_bot :
    defectSeed (parentBoundaryDefect (unitPhaseParent 1)) = ⊥ := by
  apply le_antisymm
  · intro Z hZ
    change Z = 0
    have hentry (i j : Fin 4) : Z i j = 0 := by
      have horth :=
        (commonPlaquetteCommutant_iff_orthogonal_defectSeed
          (parentBoundaryBranchFamily (unitPhaseParent 1))
          (parentBoundaryBranchFamily_unitary
            (unitPhaseParent 1) (unitPhaseParent_unitary 1 (by norm_num)))
          (boundaryMatrixUnit i j)).1
          (identityParent_commonPlaquetteCommutant
            (boundaryMatrixUnit i j)) Z hZ
      fin_cases i <;> fin_cases j <;>
        norm_num [hilbertSchmidtPair, boundaryMatrixUnit, Matrix.trace,
          Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_four] at horth <;>
        exact horth
    ext i j
    simpa using hentry i j
  · exact bot_le

/-- The identity parent therefore realizes the vacuum defect bimodule. -/
theorem identityParent_completeDefectBimodule_eq_bot :
    completeDefectBimodule
        (parentBoundaryDefect (unitPhaseParent 1)) = ⊥ := by
  rw [completeDefectBimodule, identityParent_defectSeed_eq_bot,
    ternaryHull_bot]

/-! ## A realized `2 + 2` defect parent -/

/-- The two coordinate blocks selected by the reflection parent. -/
def reflectionBlock : Fin 4 → Fin 2 :=
  ![0, 1, 0, 1]

/-- The matrices supported only between the two reflection blocks. -/
def reflectionOffBlock : Submodule ℂ BoundaryMatrix where
  carrier := {X | ∀ i j, reflectionBlock i = reflectionBlock j → X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hij
    simp [hX i j hij, hY i j hij]
  smul_mem' := by
    intro a X hX i j hij
    simp [hX i j hij]

/-- The complementary same-block algebra. -/
def reflectionBlockDiagonal : Submodule ℂ BoundaryMatrix where
  carrier := {X | ∀ i j, reflectionBlock i ≠ reflectionBlock j → X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hij
    simp [hX i j hij, hY i j hij]
  smul_mem' := by
    intro a X hX i j hij
    simp [hX i j hij]

theorem boundaryMatrixUnit_mem_reflectionOffBlock
    (i j : Fin 4) (hij : reflectionBlock i ≠ reflectionBlock j) :
    boundaryMatrixUnit i j ∈ reflectionOffBlock := by
  change ∀ a b, reflectionBlock a = reflectionBlock b →
    boundaryMatrixUnit i j a b = 0
  intro a b hab
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [reflectionBlock, boundaryMatrixUnit] at hij hab ⊢

/-- Matrix units between the two blocks span the whole off-block space. -/
theorem reflectionOffBlock_le_of_matrixUnits
    (E : Submodule ℂ BoundaryMatrix)
    (hunits : ∀ i j : Fin 4, reflectionBlock i ≠ reflectionBlock j →
      boundaryMatrixUnit i j ∈ E) :
    reflectionOffBlock ≤ E := by
  intro X hX
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases hij : reflectionBlock i = reflectionBlock j
  · rw [hX i j hij, Matrix.single_zero]
    exact E.zero_mem
  · have hmem := E.smul_mem (X i j) (hunits i j hij)
    simpa [boundaryMatrixUnit] using hmem

/-- Eigenvalues of every ordered plaquette of the reflection parent
`diag(1,-1,1,1)`. -/
def reflectionParentPlaquetteEigenvalue : Fin 4 → Fin 4 → Fin 4 → ℂ :=
  ![
    ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, 1, -1], ![1, 1, 1, 1]],
    ![![1, -1, 1, -1], ![1, 1, 1, 1], ![-1, -1, -1, -1], ![-1, 1, -1, 1]],
    ![![1, -1, 1, -1], ![-1, -1, -1, -1], ![1, 1, 1, 1], ![-1, 1, -1, 1]],
    ![![1, 1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, -1, 1], ![1, 1, 1, 1]]
  ]

set_option maxHeartbeats 3000000 in
/- Direct evaluation of all sixteen ordered plaquettes of the reflection
parent. -/
theorem reflectionParent_plaquette_eq_diagonal (mu nu : Fin 4) :
    matrixPlaquette
        (parentBoundaryBranchFamily (unitPhaseParent (-1)) mu)
        (parentBoundaryBranchFamily (unitPhaseParent (-1)) nu) =
      Matrix.diagonal (reflectionParentPlaquetteEigenvalue mu nu) := by
  ext i j
  fin_cases mu <;> fin_cases nu <;> fin_cases i <;> fin_cases j <;>
    norm_num [parentBoundaryBranchFamily,
      boundaryWindowBranch_eq_explicit, boundaryWindowBranchExplicit,
      unitPhaseParent, reflectionParentPlaquetteEigenvalue,
      matrixPlaquette, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_four,
      Complex.I_mul_I]

theorem reflectionParentPlaquetteEigenvalue_eq_of_sameBlock
    (mu nu i j : Fin 4) (hij : reflectionBlock i = reflectionBlock j) :
    reflectionParentPlaquetteEigenvalue mu nu i =
      reflectionParentPlaquetteEigenvalue mu nu j := by
  fin_cases mu <;> fin_cases nu <;> fin_cases i <;> fin_cases j <;>
    simp [reflectionBlock, reflectionParentPlaquetteEigenvalue] at hij ⊢

/-- The common plaquette commutant of the reflection parent is exactly the
same-block algebra `M₂(ℂ) ⊕ M₂(ℂ)`. -/
theorem reflectionParent_commonCommutant_iff_mem_blockDiagonal
    (Y : BoundaryMatrix) :
    (∀ p : Fin 4 × Fin 4,
        Commute
          (matrixPlaquette
            (parentBoundaryBranchFamily (unitPhaseParent (-1)) p.1)
            (parentBoundaryBranchFamily (unitPhaseParent (-1)) p.2)) Y) ↔
      Y ∈ reflectionBlockDiagonal := by
  constructor
  · intro hcomm
    change ∀ i j, reflectionBlock i ≠ reflectionBlock j → Y i j = 0
    intro i j hij
    have hentry := congrArg (fun M : BoundaryMatrix => M i j) (hcomm (0, 1)).eq
    rw [reflectionParent_plaquette_eq_diagonal] at hentry
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    fin_cases i <;> fin_cases j <;>
      simp [reflectionBlock] at hij
    all_goals
      norm_num [reflectionParentPlaquetteEigenvalue] at hentry
      first
      | simpa using (CharZero.eq_neg_self_iff.mp hentry)
      | simpa using (CharZero.neg_eq_self_iff.mp hentry)
  · intro hdiag p
    rw [reflectionParent_plaquette_eq_diagonal]
    apply Commute.eq
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : reflectionBlock i = reflectionBlock j
    · rw [reflectionParentPlaquetteEigenvalue_eq_of_sameBlock _ _ i j hij]
      exact mul_comm _ _
    · rw [hdiag i j hij]
      simp

theorem commute_diagonal_boundaryMatrixUnit_of_eq
    (w : Fin 4 → ℂ) (i j : Fin 4) (hij : w i = w j) :
    Commute (Matrix.diagonal w) (boundaryMatrixUnit i j) := by
  apply Commute.eq
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, boundaryMatrixUnit]
  by_cases hia : i = a
  · by_cases hjb : j = b
    · subst a
      subst b
      simpa [Matrix.single_apply] using hij
    · simp [hjb]
  · simp [hia]

/-- A same-block matrix unit lies in the common commutant of every reflection
plaquette. -/
theorem reflectionParent_sameBlockMatrixUnit_commutes
    (i j : Fin 4) (hij : reflectionBlock i = reflectionBlock j) :
    ∀ p : Fin 4 × Fin 4,
      Commute
        (matrixPlaquette
          (parentBoundaryBranchFamily (unitPhaseParent (-1)) p.1)
          (parentBoundaryBranchFamily (unitPhaseParent (-1)) p.2))
        (boundaryMatrixUnit i j) := by
  intro p
  rw [reflectionParent_plaquette_eq_diagonal]
  exact commute_diagonal_boundaryMatrixUnit_of_eq _ i j
    (reflectionParentPlaquetteEigenvalue_eq_of_sameBlock _ _ i j hij)

/-- Every realized reflection-parent defect is supported between the two
blocks. -/
theorem reflectionParent_defectSeed_le_offBlock :
    defectSeed (parentBoundaryDefect (unitPhaseParent (-1))) ≤
      reflectionOffBlock := by
  intro Z hZ
  change ∀ i j, reflectionBlock i = reflectionBlock j → Z i j = 0
  intro i j hij
  have horth :=
    (commonPlaquetteCommutant_iff_orthogonal_defectSeed
      (parentBoundaryBranchFamily (unitPhaseParent (-1)))
      (parentBoundaryBranchFamily_unitary
        (unitPhaseParent (-1))
        (unitPhaseParent_unitary (-1) (by norm_num)))
      (boundaryMatrixUnit i j)).1
      (reflectionParent_sameBlockMatrixUnit_commutes i j hij) Z hZ
  fin_cases i <;> fin_cases j <;>
    norm_num [hilbertSchmidtPair, boundaryMatrixUnit, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four] at horth <;>
    exact horth

theorem reflectionParent_offBlockCoefficient_ne_zero
    (i j : Fin 4) (hij : reflectionBlock i ≠ reflectionBlock j) :
    reflectionParentPlaquetteEigenvalue 0 1 i *
        star (reflectionParentPlaquetteEigenvalue 0 1 j) - 1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [reflectionBlock, reflectionParentPlaquetteEigenvalue] at hij ⊢ <;>
    norm_num

/-- Every opposite-block matrix unit is an actual image of the temporal--`x`
plaquette defect of the reflection parent. -/
theorem reflectionParent_offBlockMatrixUnit_mem_seed
    (i j : Fin 4) (hij : reflectionBlock i ≠ reflectionBlock j) :
    boundaryMatrixUnit i j ∈
      defectSeed (parentBoundaryDefect (unitPhaseParent (-1))) := by
  let coefficient :=
    reflectionParentPlaquetteEigenvalue 0 1 i *
      star (reflectionParentPlaquetteEigenvalue 0 1 j) - 1
  have hcoefficient : coefficient ≠ 0 :=
    reflectionParent_offBlockCoefficient_ne_zero i j hij
  have hgenerator :
      act (parentBoundaryDefect (unitPhaseParent (-1)) (0, 1))
          (boundaryMatrixUnit i j) ∈
        defectSeed (parentBoundaryDefect (unitPhaseParent (-1))) := by
    exact Submodule.subset_span ⟨(0, 1), boundaryMatrixUnit i j, rfl⟩
  have hscaled' : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (oneWindowDefect
        (parentBoundaryBranchFamily (unitPhaseParent (-1)))) := by
    change act (oneWindowDefect
      (parentBoundaryBranchFamily (unitPhaseParent (-1))) (0, 1))
        (boundaryMatrixUnit i j) ∈
      defectSeed (oneWindowDefect
        (parentBoundaryBranchFamily (unitPhaseParent (-1)))) at hgenerator
    rw [oneWindowDefect, actionNonclosure_apply,
      windowNonclosure, windowPlaquette,
      reflectionParent_plaquette_eq_diagonal,
      adjointAction_diagonal_boundaryMatrixUnit] at hgenerator
    simpa [coefficient, sub_smul] using hgenerator
  have hscaled : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (parentBoundaryDefect (unitPhaseParent (-1))) := by
    simpa [parentBoundaryDefect] using hscaled'
  have hinv :=
    (defectSeed (parentBoundaryDefect (unitPhaseParent (-1)))).smul_mem
      coefficient⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] using hinv

/-- Exact seed calculation for the reflection parent. -/
theorem reflectionParent_defectSeed_eq_offBlock :
    defectSeed (parentBoundaryDefect (unitPhaseParent (-1))) =
      reflectionOffBlock := by
  apply le_antisymm
  · exact reflectionParent_defectSeed_le_offBlock
  · exact reflectionOffBlock_le_of_matrixUnits _
      reflectionParent_offBlockMatrixUnit_mem_seed

/-- The opposite-block space is closed under the ternary product
`X Yᴴ Z`. -/
theorem reflectionOffBlock_ternaryClosed :
    IsTernaryClosed reflectionOffBlock := by
  intro X Y Z hX hY hZ
  change (∀ i j, reflectionBlock i = reflectionBlock j → X i j = 0) at hX
  change (∀ i j, reflectionBlock i = reflectionBlock j → Y i j = 0) at hY
  change (∀ i j, reflectionBlock i = reflectionBlock j → Z i j = 0) at hZ
  change ∀ i j, reflectionBlock i = reflectionBlock j →
    (X * Yᴴ * Z) i j = 0
  have hx00 := hX 0 0 (by decide)
  have hx02 := hX 0 2 (by decide)
  have hx20 := hX 2 0 (by decide)
  have hx22 := hX 2 2 (by decide)
  have hx11 := hX 1 1 (by decide)
  have hx13 := hX 1 3 (by decide)
  have hx31 := hX 3 1 (by decide)
  have hx33 := hX 3 3 (by decide)
  have hy00 := hY 0 0 (by decide)
  have hy02 := hY 0 2 (by decide)
  have hy20 := hY 2 0 (by decide)
  have hy22 := hY 2 2 (by decide)
  have hy11 := hY 1 1 (by decide)
  have hy13 := hY 1 3 (by decide)
  have hy31 := hY 3 1 (by decide)
  have hy33 := hY 3 3 (by decide)
  have hz00 := hZ 0 0 (by decide)
  have hz02 := hZ 0 2 (by decide)
  have hz20 := hZ 2 0 (by decide)
  have hz22 := hZ 2 2 (by decide)
  have hz11 := hZ 1 1 (by decide)
  have hz13 := hZ 1 3 (by decide)
  have hz31 := hZ 3 1 (by decide)
  have hz33 := hZ 3 3 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [reflectionBlock] at hij
  all_goals
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      hx00, hx02, hx20, hx22, hx11, hx13, hx31, hx33,
      hy00, hy02, hy20, hy22, hy11, hy13, hy31, hy33,
      hz00, hz02, hz20, hz22, hz11, hz13, hz31, hz33]

/-- The reflection parent realizes exactly the conjugate rectangular pair
`M₂,₂(ℂ) ⊕ M₂,₂(ℂ)` inside `M₄(ℂ)`. -/
theorem reflectionParent_completeDefectBimodule_eq_offBlock :
    completeDefectBimodule
        (parentBoundaryDefect (unitPhaseParent (-1))) =
      reflectionOffBlock := by
  rw [completeDefectBimodule, reflectionParent_defectSeed_eq_offBlock,
    ternaryHull_eq_self reflectionOffBlock_ternaryClosed]

/-- In four dimensions, all off-diagonal matrix units already ternarily
generate every diagonal matrix unit.  Consequently they generate the complete
matrix algebra as a ternary space. -/
theorem ternaryHull_eq_top_of_offDiagonalMatrixUnits
    (S : Submodule ℂ BoundaryMatrix)
    (hoff : ∀ i j : Fin 4, i ≠ j → boundaryMatrixUnit i j ∈ S) :
    ternaryHull S = ⊤ := by
  let E := ternaryHull S
  have hclosed : IsTernaryClosed E := ternaryHull_closed S
  have hOff (i j : Fin 4) (hij : i ≠ j) : boundaryMatrixUnit i j ∈ E :=
    le_ternaryHull S (hoff i j hij)
  have hDiag (i : Fin 4) : boundaryMatrixUnit i i ∈ E := by
    fin_cases i
    · have h := hclosed
        (hOff 0 1 (by decide))
        (hOff 2 1 (by decide))
        (hOff 2 0 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 1 0 (by decide))
        (hOff 2 0 (by decide))
        (hOff 2 1 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 2 0 (by decide))
        (hOff 1 0 (by decide))
        (hOff 1 2 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 3 0 (by decide))
        (hOff 1 0 (by decide))
        (hOff 1 3 (by decide))
      simpa [boundaryMatrixUnit] using h
  apply top_unique
  rw [← (Matrix.stdBasis ℂ (Fin 4) (Fin 4)).span_eq, Submodule.span_le]
  rintro X ⟨⟨i, j⟩, rfl⟩
  rw [Matrix.stdBasis_eq_single]
  by_cases hij : i = j
  · subst j
    exact hDiag i
  · exact hOff i j hij

/-- The same criterion stated directly for the complete defect bimodule. -/
theorem completeDefectBimodule_eq_top_of_offDiagonalMatrixUnits
    {κ : Type*} (D : κ → BoundaryDefect)
    (hoff : ∀ i j : Fin 4, i ≠ j →
      boundaryMatrixUnit i j ∈ defectSeed D) :
    completeDefectBimodule D = ⊤ := by
  exact ternaryHull_eq_top_of_offDiagonalMatrixUnits (defectSeed D) hoff

/-! ## A realized full-image parent -/

/-- The three common-eigenvalue blocks of the temporal--`x` plaquette of
`phaseParentI`: coordinates `0` and `2` form one block, while coordinates `1`
and `3` form the other two blocks. -/
def phaseParentBlock : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- Off-block matrix units for three or more blocks ternarily generate the
complete matrix algebra.  The proof displays the two missing internal units
and all four diagonal units as explicit ternary products. -/
theorem ternaryHull_eq_top_of_phaseParentOffBlockMatrixUnits
    (S : Submodule ℂ BoundaryMatrix)
    (hoff : ∀ i j : Fin 4, phaseParentBlock i ≠ phaseParentBlock j →
      boundaryMatrixUnit i j ∈ S) :
    ternaryHull S = ⊤ := by
  let E := ternaryHull S
  have hclosed : IsTernaryClosed E := ternaryHull_closed S
  have hOff (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
      boundaryMatrixUnit i j ∈ E :=
    le_ternaryHull S (hoff i j hij)
  have h02 : boundaryMatrixUnit 0 2 ∈ E := by
    have h := hclosed
      (hOff 0 1 (by decide))
      (hOff 3 1 (by decide))
      (hOff 3 2 (by decide))
    simpa [boundaryMatrixUnit] using h
  have h20 : boundaryMatrixUnit 2 0 ∈ E := by
    have h := hclosed
      (hOff 2 1 (by decide))
      (hOff 3 1 (by decide))
      (hOff 3 0 (by decide))
    simpa [boundaryMatrixUnit] using h
  have hDiag (i : Fin 4) : boundaryMatrixUnit i i ∈ E := by
    fin_cases i
    · have h := hclosed
        (hOff 0 1 (by decide))
        (hOff 3 1 (by decide))
        (hOff 3 0 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 1 0 (by decide))
        (hOff 3 0 (by decide))
        (hOff 3 1 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 2 1 (by decide))
        (hOff 3 1 (by decide))
        (hOff 3 2 (by decide))
      simpa [boundaryMatrixUnit] using h
    · have h := hclosed
        (hOff 3 0 (by decide))
        (hOff 1 0 (by decide))
        (hOff 1 3 (by decide))
      simpa [boundaryMatrixUnit] using h
  have hAll (i j : Fin 4) : boundaryMatrixUnit i j ∈ E := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact hDiag _
      | exact h02
      | exact h20
      | exact hOff _ _ (by decide)
  apply top_unique
  rw [← (Matrix.stdBasis ℂ (Fin 4) (Fin 4)).span_eq, Submodule.span_le]
  rintro X ⟨⟨i, j⟩, rfl⟩
  rw [Matrix.stdBasis_eq_single]
  exact hAll i j

def phaseParentIEigenvalue : Fin 4 → ℂ :=
  ![1, Complex.I, 1, -Complex.I]

theorem phaseParentPlaquette_zero_eq_diagonal :
    phaseParentPlaquetteExplicit 0 =
      Matrix.diagonal phaseParentIEigenvalue := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseParentPlaquetteExplicit, phaseParentIEigenvalue,
      Matrix.diagonal]

theorem phaseParentI_temporalX_plaquette :
    matrixPlaquette
        (parentBoundaryBranchFamily phaseParentI 0)
        (parentBoundaryBranchFamily phaseParentI 1) =
      Matrix.diagonal phaseParentIEigenvalue := by
  calc
    matrixPlaquette
        (parentBoundaryBranchFamily phaseParentI 0)
        (parentBoundaryBranchFamily phaseParentI 1) =
        phaseParentPlaquetteExplicit 0 := by
          simpa [orientedPlaquetteEquiv, orientedPlaquetteOfFin] using
            phaseParentPlaquette_eq_explicit 0
    _ = Matrix.diagonal phaseParentIEigenvalue :=
      phaseParentPlaquette_zero_eq_diagonal

theorem phaseParentI_offBlockCoefficient_ne_zero
    (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
    phaseParentIEigenvalue i * star (phaseParentIEigenvalue j) - 1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [phaseParentBlock, phaseParentIEigenvalue] at hij ⊢ <;>
    norm_num [Complex.I_mul_I, Complex.ext_iff]

theorem phaseParentI_offBlockMatrixUnit_mem_seed
    (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
    boundaryMatrixUnit i j ∈ defectSeed (parentBoundaryDefect phaseParentI) := by
  let coefficient :=
    phaseParentIEigenvalue i * star (phaseParentIEigenvalue j) - 1
  have hcoefficient : coefficient ≠ 0 :=
    phaseParentI_offBlockCoefficient_ne_zero i j hij
  have hgenerator :
      act (parentBoundaryDefect phaseParentI (0, 1))
          (boundaryMatrixUnit i j) ∈
        defectSeed (parentBoundaryDefect phaseParentI) := by
    exact Submodule.subset_span ⟨(0, 1), boundaryMatrixUnit i j, rfl⟩
  have hscaled' : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (oneWindowDefect
        (parentBoundaryBranchFamily phaseParentI)) := by
    change act (oneWindowDefect (parentBoundaryBranchFamily phaseParentI)
      (0, 1)) (boundaryMatrixUnit i j) ∈
        defectSeed (oneWindowDefect
          (parentBoundaryBranchFamily phaseParentI)) at hgenerator
    rw [oneWindowDefect, actionNonclosure_apply,
      windowNonclosure, windowPlaquette,
      phaseParentI_temporalX_plaquette,
      adjointAction_diagonal_boundaryMatrixUnit] at hgenerator
    simpa [coefficient, sub_smul] using hgenerator
  have hscaled : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (parentBoundaryDefect phaseParentI) := by
    simpa [parentBoundaryDefect] using hscaled'
  have hinv := (defectSeed (parentBoundaryDefect phaseParentI)).smul_mem
    coefficient⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] using hinv

/-- The concrete one-parent value `diag(1,i,1,1)` realizes the full
ternary defect bimodule `M₄(ℂ)`.  Thus the full square signature is in the
actual image; this is not an ambient-signature inference. -/
theorem phaseParentI_completeDefectBimodule_eq_top :
    completeDefectBimodule (parentBoundaryDefect phaseParentI) = ⊤ := by
  exact ternaryHull_eq_top_of_phaseParentOffBlockMatrixUnits
    (defectSeed (parentBoundaryDefect phaseParentI))
    phaseParentI_offBlockMatrixUnit_mem_seed

/-! ## The complete one-phase slice -/

def unitPhaseParentEigenvalue (z : ℂ) : Fin 4 → ℂ :=
  ![1, z, 1, star z]

theorem unitPhaseParent_temporalX_plaquette
    (z : ℂ) (hz : star z * z = 1) :
    matrixPlaquette
        (parentBoundaryBranchFamily (unitPhaseParent z) 0)
        (parentBoundaryBranchFamily (unitPhaseParent z) 1) =
      Matrix.diagonal (unitPhaseParentEigenvalue z) := by
  calc
    matrixPlaquette
        (parentBoundaryBranchFamily (unitPhaseParent z) 0)
        (parentBoundaryBranchFamily (unitPhaseParent z) 1) =
        unitPhaseParentPlaquetteExplicit z 0 := by
          simpa [orientedPlaquetteEquiv, orientedPlaquetteOfFin] using
            unitPhaseParentPlaquette_eq_explicit z hz 0
    _ = Matrix.diagonal (unitPhaseParentEigenvalue z) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [unitPhaseParentPlaquetteExplicit,
          unitPhaseParentEigenvalue, Matrix.diagonal]

theorem unitPhaseParent_offBlockCoefficient_ne_zero
    (z : ℂ) (hzOne : z ≠ 1) (hzNegOne : z ≠ -1)
    (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
    unitPhaseParentEigenvalue z i *
        star (unitPhaseParentEigenvalue z j) - 1 ≠ 0 := by
  have hstarOne : star z ≠ 1 := by
    intro h
    apply hzOne
    have h' := congrArg star h
    simpa using h'
  have hstarNegOne : star z ≠ -1 := by
    intro h
    apply hzNegOne
    have h' := congrArg star h
    simpa using h'
  have hzSq : z * z ≠ 1 := by
    intro h
    rcases mul_self_eq_one_iff.mp h with h | h
    · exact hzOne h
    · exact hzNegOne h
  have hstarSq : star z * star z ≠ 1 := by
    intro h
    rcases mul_self_eq_one_iff.mp h with h | h
    · exact hstarOne h
    · exact hstarNegOne h
  fin_cases i <;> fin_cases j <;>
    simp [phaseParentBlock, unitPhaseParentEigenvalue] at hij ⊢
  all_goals
    apply sub_ne_zero.mpr
    first
    | exact hstarOne
    | exact hzOne
    | exact hzSq
    | exact hstarSq

theorem unitPhaseParent_offBlockMatrixUnit_mem_seed
    (z : ℂ) (hz : star z * z = 1) (hzOne : z ≠ 1)
    (hzNegOne : z ≠ -1)
    (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
    boundaryMatrixUnit i j ∈
      defectSeed (parentBoundaryDefect (unitPhaseParent z)) := by
  let coefficient :=
    unitPhaseParentEigenvalue z i *
      star (unitPhaseParentEigenvalue z j) - 1
  have hcoefficient : coefficient ≠ 0 :=
    unitPhaseParent_offBlockCoefficient_ne_zero z hzOne hzNegOne i j hij
  have hgenerator :
      act (parentBoundaryDefect (unitPhaseParent z) (0, 1))
          (boundaryMatrixUnit i j) ∈
        defectSeed (parentBoundaryDefect (unitPhaseParent z)) := by
    exact Submodule.subset_span ⟨(0, 1), boundaryMatrixUnit i j, rfl⟩
  have hscaled' : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (oneWindowDefect
        (parentBoundaryBranchFamily (unitPhaseParent z))) := by
    change act (oneWindowDefect
      (parentBoundaryBranchFamily (unitPhaseParent z)) (0, 1))
        (boundaryMatrixUnit i j) ∈
      defectSeed (oneWindowDefect
        (parentBoundaryBranchFamily (unitPhaseParent z))) at hgenerator
    rw [oneWindowDefect, actionNonclosure_apply,
      windowNonclosure, windowPlaquette,
      unitPhaseParent_temporalX_plaquette z hz,
      adjointAction_diagonal_boundaryMatrixUnit] at hgenerator
    simpa [coefficient, sub_smul] using hgenerator
  have hscaled : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (parentBoundaryDefect (unitPhaseParent z)) := by
    simpa [parentBoundaryDefect] using hscaled'
  have hinv :=
    (defectSeed (parentBoundaryDefect (unitPhaseParent z))).smul_mem
      coefficient⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] using hinv

/-- Every non-endpoint parent in the unit-phase slice realizes the full
matrix TRO.  The endpoints are exactly the vacuum (`z=1`) and reflection
(`z=-1`) values calculated above. -/
theorem unitPhaseParent_completeDefectBimodule_eq_top
    (z : ℂ) (hz : star z * z = 1) (hzOne : z ≠ 1)
    (hzNegOne : z ≠ -1) :
    completeDefectBimodule (parentBoundaryDefect (unitPhaseParent z)) = ⊤ := by
  exact ternaryHull_eq_top_of_phaseParentOffBlockMatrixUnits
    (defectSeed (parentBoundaryDefect (unitPhaseParent z)))
    (unitPhaseParent_offBlockMatrixUnit_mem_seed
      z hz hzOne hzNegOne)

/-- The full-image stratum already carries a continuum of quadratic levels.
For every strict interior value of `[0,64]`, a unit-phase parent has full
ternary image and contains that value in its quadratic spectrum. -/
theorem every_open_interval_level_occurs_in_full_parent
    (level : ℝ) (hlevelLower : 0 < level) (hlevelUpper : level < 64) :
    ∃ c s : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧
      circlePhase c s ≠ 1 ∧ circlePhase c s ≠ -1 ∧
      completeDefectBimodule
          (parentBoundaryDefect (unitPhaseParent (circlePhase c s))) = ⊤ ∧
      (level : ℂ) ∈
        (parentBoundaryQuadratic
          (unitPhaseParent (circlePhase c s))).charpoly.roots := by
  obtain ⟨c, s, _, _, hcircle, hlevel⟩ :=
    exists_circlePhase_with_lowLevel level hlevelLower.le hlevelUpper.le
  have hz := circlePhase_star_mul c s hcircle
  have hnotOne : circlePhase c s ≠ 1 := by
    intro h
    have hc : c = 1 := by
      have hreal := congrArg Complex.re h
      simpa [circlePhase] using hreal
    rw [hc] at hlevel
    norm_num at hlevel
    linarith
  have hnotNegOne : circlePhase c s ≠ -1 := by
    intro h
    have hc : c = -1 := by
      have hreal := congrArg Complex.re h
      simpa [circlePhase] using hreal
    rw [hc] at hlevel
    norm_num at hlevel
    linarith
  have hfull := unitPhaseParent_completeDefectBimodule_eq_top
    (circlePhase c s) hz hnotOne hnotNegOne
  have hroot :
      (level : ℂ) ∈
        (parentBoundaryQuadratic
          (unitPhaseParent (circlePhase c s))).charpoly.roots := by
    rw [parentBoundaryQuadratic_circlePhase_roots c s hcircle]
    simp [hlevel]
  exact ⟨c, s, hcircle, hnotOne, hnotNegOne, hfull, hroot⟩

/-- Parent-window orbit equivalence preserves the lower quadratic level on
the circle slice.  Therefore distinct interior levels supplied by the previous
theorem are also distinct parent-window orbits, even though all have the same
full ternary image. -/
theorem circlePhase_parentOrbit_forces_lowLevel_eq
    (c s d t : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hdt : d ^ 2 + t ^ 2 = 1)
    (hOrbit : ParentWindowOrbitRel
      (unitPhaseParentWindow (circlePhase c s)
        (circlePhase_star_mul c s hcs))
      (unitPhaseParentWindow (circlePhase d t)
        (circlePhase_star_mul d t hdt))) :
    32 * (1 - c) = 32 * (1 - d) := by
  have hcos := unitPhaseParent_orbit_cosine_eq
    (circlePhase c s) (circlePhase d t)
    (circlePhase_star_mul c s hcs) (circlePhase_star_mul d t hdt) hOrbit
  rw [phaseCosineCoordinate_circlePhase,
    phaseCosineCoordinate_circlePhase] at hcos
  have hcd : c = d := by
    exact_mod_cast hcos
  rw [hcd]

theorem identityParent_quadratic_roots :
    (parentBoundaryQuadratic (unitPhaseParent 1)).charpoly.roots =
      2 • {(0 : ℂ)} + 2 • {(0 : ℂ)} := by
  rw [parentBoundaryQuadratic_unitPhaseParent_roots 1 (by norm_num)]
  norm_num [unitPhaseLowLevel, unitPhaseHighLevel,
    phaseCosineCoordinate]

theorem reflectionParent_quadratic_roots :
    (parentBoundaryQuadratic (unitPhaseParent (-1))).charpoly.roots =
      2 • {(64 : ℂ)} + 2 • {(64 : ℂ)} := by
  rw [parentBoundaryQuadratic_unitPhaseParent_roots (-1) (by norm_num)]
  norm_num [unitPhaseLowLevel, unitPhaseHighLevel,
    phaseCosineCoordinate]














end
end BoundaryV2
