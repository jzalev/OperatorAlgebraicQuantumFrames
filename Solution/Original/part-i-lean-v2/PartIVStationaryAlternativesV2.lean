module
public import PartIVStationaryImageV2
@[expose] public section

/-!
# Part IV · realized stationary zero, two-block, and full-square alternatives

The corrected stationary family derives all four windows from one parent by
`K_μ V K_μ†`.  This file proves that its image contains the zero alternative,
the conjugate two-block rectangular pair, and (by the imported full-parent
theorem) the full square.  The two-block parent is identity on one block and
Hadamard on the other; no four independent windows are supplied.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

def stationaryHadamardScale : ℂ := (Real.sqrt 2 : ℝ) / 2

theorem stationaryHadamardScale_star :
    star stationaryHadamardScale = stationaryHadamardScale := by
  simp [stationaryHadamardScale]

theorem stationaryHadamardScale_sq :
    stationaryHadamardScale * stationaryHadamardScale = (1 / 2 : ℂ) := by
  rw [stationaryHadamardScale]
  norm_num [div_mul_div_comm]
  rw [show (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem I_mul_stationaryHadamardScale_mul_I :
    Complex.I * stationaryHadamardScale * Complex.I =
      -stationaryHadamardScale := by
  calc
    Complex.I * stationaryHadamardScale * Complex.I =
        (Complex.I * Complex.I) * stationaryHadamardScale := by ring
    _ = -stationaryHadamardScale := by
      rw [Complex.I_mul_I]
      ring

def stationaryTwoBlockParent : BoundaryMatrix :=
  !![1, 0, 0, 0;
     0, stationaryHadamardScale, 0, stationaryHadamardScale;
     0, 0, 1, 0;
     0, stationaryHadamardScale, 0, -stationaryHadamardScale]

theorem stationaryTwoBlockParent_unitary :
    IsMatrixUnitary stationaryTwoBlockParent := by
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [stationaryTwoBlockParent, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.one_apply]
  all_goals
    norm_num [stationaryHadamardScale_star,
      stationaryHadamardScale_sq]

def stationaryTwoBlockChildExplicit : Fin 4 → BoundaryMatrix :=
  ![
    !![1, 0, 0, 0;
       0, stationaryHadamardScale, 0, stationaryHadamardScale;
       0, 0, 1, 0;
       0, stationaryHadamardScale, 0, -stationaryHadamardScale],
    !![1, 0, 0, 0;
       0, -stationaryHadamardScale, 0, stationaryHadamardScale;
       0, 0, 1, 0;
       0, stationaryHadamardScale, 0, stationaryHadamardScale],
    !![1, 0, 0, 0;
       0, -stationaryHadamardScale, 0, -stationaryHadamardScale;
       0, 0, 1, 0;
       0, -stationaryHadamardScale, 0, stationaryHadamardScale],
    !![1, 0, 0, 0;
       0, stationaryHadamardScale, 0, -stationaryHadamardScale;
       0, 0, 1, 0;
       0, -stationaryHadamardScale, 0, -stationaryHadamardScale]
  ]

theorem stationaryTwoBlockChild_eq_explicit (mu : Fin 4) :
    stationaryBoundaryFourWindow stationaryTwoBlockParent mu =
      stationaryTwoBlockChildExplicit mu := by
  ext i j
  fin_cases mu <;> fin_cases i <;> fin_cases j <;>
    simp only [stationaryBoundaryFourWindow,
      boundaryWindowBranch_eq_explicit, boundaryWindowBranchExplicit,
      stationaryTwoBlockParent, stationaryTwoBlockChildExplicit,
      Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four]
  all_goals
    norm_num [stationaryHadamardScale_star,
      stationaryHadamardScale_sq,
      I_mul_stationaryHadamardScale_mul_I, Complex.I_mul_I]

def stationaryTwoBlockPlaquetteEigenvalue
    (mu nu : Fin 4) : Fin 4 → ℂ :=
  let sign : ℂ :=
    ![![1, -1, 1, -1],
      ![-1, 1, -1, 1],
      ![1, -1, 1, -1],
      ![-1, 1, -1, 1]] mu nu
  ![1, sign, 1, sign]

set_option maxHeartbeats 3000000 in
theorem stationaryTwoBlockParent_plaquette_eq_diagonal
    (mu nu : Fin 4) :
    matrixPlaquette
        (stationaryBoundaryFourWindow stationaryTwoBlockParent mu)
        (stationaryBoundaryFourWindow stationaryTwoBlockParent nu) =
      Matrix.diagonal (stationaryTwoBlockPlaquetteEigenvalue mu nu) := by
  rw [stationaryTwoBlockChild_eq_explicit,
    stationaryTwoBlockChild_eq_explicit]
  ext i j
  fin_cases mu <;> fin_cases nu <;> fin_cases i <;> fin_cases j <;>
    simp only [stationaryTwoBlockChildExplicit,
      stationaryTwoBlockPlaquetteEigenvalue,
      matrixPlaquette, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, Fin.sum_univ_four]
  all_goals
    norm_num [stationaryHadamardScale_star,
      stationaryHadamardScale_sq, Complex.I_mul_I]

theorem stationaryTwoBlockPlaquetteEigenvalue_eq_of_sameBlock
    (mu nu i j : Fin 4) (hij : reflectionBlock i = reflectionBlock j) :
    stationaryTwoBlockPlaquetteEigenvalue mu nu i =
      stationaryTwoBlockPlaquetteEigenvalue mu nu j := by
  fin_cases mu <;> fin_cases nu <;> fin_cases i <;> fin_cases j <;>
    simp [reflectionBlock, stationaryTwoBlockPlaquetteEigenvalue] at hij ⊢

theorem stationaryTwoBlock_commonCommutant_iff_mem_blockDiagonal
    (Y : BoundaryMatrix) :
    (∀ p : Fin 4 × Fin 4,
        Commute
          (matrixPlaquette
            (stationaryBoundaryFourWindow stationaryTwoBlockParent p.1)
            (stationaryBoundaryFourWindow stationaryTwoBlockParent p.2)) Y) ↔
      Y ∈ reflectionBlockDiagonal := by
  constructor
  · intro hcomm
    change ∀ i j, reflectionBlock i ≠ reflectionBlock j → Y i j = 0
    intro i j hij
    have hentry := congrArg (fun M : BoundaryMatrix => M i j) (hcomm (0, 1)).eq
    rw [stationaryTwoBlockParent_plaquette_eq_diagonal] at hentry
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    fin_cases i <;> fin_cases j <;>
      simp [reflectionBlock] at hij
    all_goals
      norm_num [stationaryTwoBlockPlaquetteEigenvalue] at hentry
      first
      | simpa using (CharZero.eq_neg_self_iff.mp hentry)
      | simpa using (CharZero.neg_eq_self_iff.mp hentry)
  · intro hdiag p
    rw [stationaryTwoBlockParent_plaquette_eq_diagonal]
    apply Commute.eq
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : reflectionBlock i = reflectionBlock j
    · rw [stationaryTwoBlockPlaquetteEigenvalue_eq_of_sameBlock
        _ _ i j hij]
      exact mul_comm _ _
    · rw [hdiag i j hij]
      simp

theorem stationaryTwoBlock_sameBlockMatrixUnit_commutes
    (i j : Fin 4) (hij : reflectionBlock i = reflectionBlock j) :
    ∀ p : Fin 4 × Fin 4,
      Commute
        (matrixPlaquette
          (stationaryBoundaryFourWindow stationaryTwoBlockParent p.1)
          (stationaryBoundaryFourWindow stationaryTwoBlockParent p.2))
        (boundaryMatrixUnit i j) := by
  intro p
  rw [stationaryTwoBlockParent_plaquette_eq_diagonal]
  exact commute_diagonal_boundaryMatrixUnit_of_eq _ i j
    (stationaryTwoBlockPlaquetteEigenvalue_eq_of_sameBlock _ _ i j hij)

theorem stationaryTwoBlock_defectSeed_le_offBlock :
    defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent) ≤
      reflectionOffBlock := by
  intro Z hZ
  change ∀ i j, reflectionBlock i = reflectionBlock j → Z i j = 0
  intro i j hij
  have horth :=
    (commonPlaquetteCommutant_iff_orthogonal_defectSeed
      (stationaryBoundaryFourWindow stationaryTwoBlockParent)
      (stationaryBoundaryFourWindow_unitary stationaryTwoBlockParent
        stationaryTwoBlockParent_unitary)
      (boundaryMatrixUnit i j)).1
      (stationaryTwoBlock_sameBlockMatrixUnit_commutes i j hij) Z (by
        simpa [stationaryBoundaryDefect] using hZ)
  fin_cases i <;> fin_cases j <;>
    norm_num [hilbertSchmidtPair, boundaryMatrixUnit, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four] at horth <;>
    exact horth

theorem stationaryTwoBlock_offBlockCoefficient_ne_zero
    (i j : Fin 4) (hij : reflectionBlock i ≠ reflectionBlock j) :
    stationaryTwoBlockPlaquetteEigenvalue 0 1 i *
        star (stationaryTwoBlockPlaquetteEigenvalue 0 1 j) - 1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [reflectionBlock, stationaryTwoBlockPlaquetteEigenvalue] at hij ⊢ <;>
    norm_num

theorem stationaryTwoBlock_offBlockMatrixUnit_mem_seed
    (i j : Fin 4) (hij : reflectionBlock i ≠ reflectionBlock j) :
    boundaryMatrixUnit i j ∈
      defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent) := by
  let coefficient :=
    stationaryTwoBlockPlaquetteEigenvalue 0 1 i *
      star (stationaryTwoBlockPlaquetteEigenvalue 0 1 j) - 1
  have hcoefficient : coefficient ≠ 0 :=
    stationaryTwoBlock_offBlockCoefficient_ne_zero i j hij
  have hgenerator :
      act (stationaryBoundaryDefect stationaryTwoBlockParent (0, 1))
          (boundaryMatrixUnit i j) ∈
        defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent) := by
    exact Submodule.subset_span ⟨(0, 1), boundaryMatrixUnit i j, rfl⟩
  have hscaled : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent) := by
    change act (oneWindowDefect
      (stationaryBoundaryFourWindow stationaryTwoBlockParent) (0, 1))
        (boundaryMatrixUnit i j) ∈
      defectSeed (oneWindowDefect
        (stationaryBoundaryFourWindow stationaryTwoBlockParent)) at hgenerator
    rw [oneWindowDefect, actionNonclosure_apply,
      windowNonclosure, windowPlaquette,
      stationaryTwoBlockParent_plaquette_eq_diagonal,
      adjointAction_diagonal_boundaryMatrixUnit] at hgenerator
    simpa [stationaryBoundaryDefect, coefficient, sub_smul] using hgenerator
  have hinv :=
    (defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent)).smul_mem
      coefficient⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] using hinv

theorem stationaryTwoBlock_defectSeed_eq_offBlock :
    defectSeed (stationaryBoundaryDefect stationaryTwoBlockParent) =
      reflectionOffBlock := by
  apply le_antisymm
  · exact stationaryTwoBlock_defectSeed_le_offBlock
  · exact reflectionOffBlock_le_of_matrixUnits _
      stationaryTwoBlock_offBlockMatrixUnit_mem_seed

theorem stationaryTwoBlock_completeDefectBimodule_eq_offBlock :
    completeDefectBimodule
        (stationaryBoundaryDefect stationaryTwoBlockParent) =
      reflectionOffBlock := by
  rw [completeDefectBimodule, stationaryTwoBlock_defectSeed_eq_offBlock,
    ternaryHull_eq_self reflectionOffBlock_ternaryClosed]

theorem stationaryIdentity_defectSeed_eq_bot :
    defectSeed (stationaryBoundaryDefect (1 : BoundaryMatrix)) = ⊥ := by
  apply le_antisymm
  · rw [defectSeed, Submodule.span_le]
    rintro X ⟨p, Y, rfl⟩
    rw [stationaryBoundaryDefect_one]
    change act (0 : BoundaryDefect) Y = 0
    ext i j
    simp [BoundaryV2.act, Matrix.mulVec]
  · exact bot_le

theorem stationaryIdentity_completeDefectBimodule_eq_bot :
    completeDefectBimodule
        (stationaryBoundaryDefect (1 : BoundaryMatrix)) = ⊥ := by
  rw [completeDefectBimodule, stationaryIdentity_defectSeed_eq_bot,
    ternaryHull_bot]

/-- All three square-bimodule alternatives from IV.1(v) occur inside the
corrected one-parent stationary family. -/
theorem stationary_all_three_square_alternatives_occur :
    completeDefectBimodule
        (stationaryBoundaryDefect (1 : BoundaryMatrix)) = ⊥ ∧
      completeDefectBimodule
          (stationaryBoundaryDefect stationaryTwoBlockParent) =
        reflectionOffBlock ∧
      completeDefectBimodule
          (stationaryBoundaryDefect stationaryFullParent) = ⊤ := by
  exact ⟨stationaryIdentity_completeDefectBimodule_eq_bot,
    stationaryTwoBlock_completeDefectBimodule_eq_offBlock,
    stationaryFullParent_completeDefectBimodule_eq_top⟩








end
end BoundaryV2
