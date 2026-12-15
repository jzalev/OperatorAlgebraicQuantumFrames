module
public import PartIVImageV2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Block
@[expose] public section

/-!
# Part IV · general rectangular defect bimodules

The common commutant does not by itself classify the defect object.  The
object is a finite-dimensional ternary ring of operators, hence a two-sided
bimodule.  A primitive represented block has the form

`M_(r,s)(ℂ) ⊗ I_q`.

This file records the general left/right quadratic operators of an arbitrary
rectangular defect family, the exact matrix-unit formula for a complete block,
and the structural data carried by `(r,s,q)`.  It also separates structural
classification from numerical spectra: equal generated bimodules can have
different positive Gram operators.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
open scoped BigOperators Matrix ComplexOrder

/-! ## General rectangular blocks -/

abbrev RectangularDefect (r s : ℕ) := Matrix (Fin r) (Fin s) ℂ

/-- A standard matrix unit in the rectangular block `M_(r,s)(ℂ)`. -/
def rectangularMatrixUnit {r s : ℕ} (a : Fin r) (b : Fin s) :
    RectangularDefect r s :=
  Matrix.single a b 1

/-- The two-sided action on a rectangular operator corner.  The two matrices
act on different carriers; this is not an adjoint action on one square
matrix algebra. -/
def rectangularTwoSidedAction {r s : ℕ}
    (Gleft : Operator (Fin r)) (Gright : Operator (Fin s))
    (X : RectangularDefect r s) : RectangularDefect r s :=
  Gleft * X * Grightᴴ

theorem rectangularMatrixUnit_conjTranspose {r s : ℕ}
    (a : Fin r) (b : Fin s) :
    (rectangularMatrixUnit a b)ᴴ = rectangularMatrixUnit b a := by
  simp [rectangularMatrixUnit]

/-! ## The exact faithful action on the full rank-`(3,2)` corner -/

theorem rank32_rectangular_complexDimension :
    Module.finrank ℂ (RectangularDefect 3 2) = 6 := by
  simp [RectangularDefect, Module.finrank_matrix]

/-- If left and right matrices intertwine every element of the complete
`M_(3,2)(ℂ)` corner, both matrices are the same scalar.  This is the
matrix-unit calculation which rules out any larger kernel. -/
theorem rank32_intertwiner_kernel
    (Gleft : Operator (Fin 3)) (Gright : Operator (Fin 2))
    (h : ∀ X : RectangularDefect 3 2, Gleft * X = X * Gright) :
    ∃ z : ℂ,
      Gleft = z • (1 : Operator (Fin 3)) ∧
      Gright = z • (1 : Operator (Fin 2)) := by
  let z : ℂ := Gleft 0 0
  have hleftOff (a c : Fin 3) (hca : c ≠ a) : Gleft c a = 0 := by
    have hmatrix := h (rectangularMatrixUnit a 0)
    have hentry := congrFun (congrFun hmatrix c) 0
    simpa [rectangularMatrixUnit, hca] using hentry
  have hrightOff (b d : Fin 2) (hdb : d ≠ b) : Gright b d = 0 := by
    have hmatrix := h (rectangularMatrixUnit 0 b)
    have hentry := congrFun (congrFun hmatrix 0) d
    symm
    simpa [rectangularMatrixUnit, hdb] using hentry
  have hdiagonal (a : Fin 3) (b : Fin 2) :
      Gleft a a = Gright b b := by
    have hmatrix := h (rectangularMatrixUnit a b)
    have hentry := congrFun (congrFun hmatrix a) b
    simpa [rectangularMatrixUnit] using hentry
  have hleftDiag (a : Fin 3) : Gleft a a = z := by
    calc
      Gleft a a = Gright 0 0 := by
        simpa using hdiagonal a 0
      _ = Gleft 0 0 := by
        symm
        simpa using hdiagonal 0 0
      _ = z := rfl
  have hrightDiag (b : Fin 2) : Gright b b = z := by
    calc
      Gright b b = Gleft 0 0 := by
        symm
        simpa using hdiagonal 0 b
      _ = z := rfl
  refine ⟨z, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [hleftDiag]
    · rw [hleftOff j i hij]
      simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [hrightDiag]
    · rw [hrightOff i j (Ne.symm hij)]
      simp [hij]

/-- The kernel of the unitary action on the *entire* rank-`(3,2)` corner is
exactly the diagonal unit-circle phase. -/
theorem rank32_twoSided_action_kernel
    (Gleft : Operator (Fin 3)) (Gright : Operator (Fin 2))
    (hleft : Gleftᴴ * Gleft = 1) (hright : Grightᴴ * Gright = 1)
    (h : ∀ X : RectangularDefect 3 2,
      rectangularTwoSidedAction Gleft Gright X = X) :
    ∃ z : ℂ,
      star z * z = 1 ∧
      Gleft = z • (1 : Operator (Fin 3)) ∧
      Gright = z • (1 : Operator (Fin 2)) := by
  have hintertwine : ∀ X : RectangularDefect 3 2,
      Gleft * X = X * Gright := by
    intro X
    have hX := h X
    rw [rectangularTwoSidedAction] at hX
    calc
      Gleft * X = (Gleft * X) * (Grightᴴ * Gright) := by simp [hright]
      _ = (Gleft * X * Grightᴴ) * Gright := by
        exact (Matrix.mul_assoc (Gleft * X) Grightᴴ Gright).symm
      _ = X * Gright := by rw [hX]
  obtain ⟨z, hzleft, hzright⟩ :=
    rank32_intertwiner_kernel Gleft Gright hintertwine
  refine ⟨z, ?_, hzleft, hzright⟩
  have hleft' := hleft
  rw [hzleft, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul] at hleft'
  have hentry := congrFun (congrFun hleft' 0) 0
  simpa using hentry

theorem rank32_common_phase_action_is_trivial
    (z : ℂ) (hz : star z * z = 1)
    (X : RectangularDefect 3 2) :
    rectangularTwoSidedAction
      (z • (1 : Operator (Fin 3)))
      (z • (1 : Operator (Fin 2))) X = X := by
  simp only [rectangularTwoSidedAction, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  change (star z * z) • X = X
  rw [hz, one_smul]

/-- The faithful rank-`(3,2)` action has `9 + 4 - 1 = 12` infinitesimal
directions: nine on the left carrier, four on the right, and one common
scalar direction removed by the exact kernel above. -/
theorem rank32_faithful_generator_count : 3 ^ 2 + 2 ^ 2 - 1 = 12 := by
  norm_num

/-- The positive operator on the left carrier generated by an arbitrary
finite family of rectangular defects. -/
def rectangularLeftGram {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) : Operator (Fin r) :=
  ∑ a, X a * (X a)ᴴ

/-- The positive operator on the right carrier generated by the same family. -/
def rectangularRightGram {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) : Operator (Fin s) :=
  ∑ a, (X a)ᴴ * X a

theorem rectangularLeftGram_posSemidef {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) :
    (rectangularLeftGram X).PosSemidef := by
  classical
  rw [rectangularLeftGram]
  apply Matrix.posSemidef_sum Finset.univ
  intro a _
  exact Matrix.posSemidef_self_mul_conjTranspose (X a)

theorem rectangularRightGram_posSemidef {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) :
    (rectangularRightGram X).PosSemidef := by
  classical
  rw [rectangularRightGram]
  apply Matrix.posSemidef_sum Finset.univ
  intro a _
  exact Matrix.posSemidef_conjTranspose_mul_self (X a)

/-- The left and right quadratic operators contain the same total
Hilbert--Schmidt weight. -/
theorem rectangularGram_trace_eq {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) :
    Matrix.trace (rectangularLeftGram X) =
      Matrix.trace (rectangularRightGram X) := by
  classical
  rw [rectangularLeftGram, rectangularRightGram,
    Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Matrix.trace_mul_comm (X a) (X a)ᴴ

/-! ## The linking-algebra quadratic -/

/-- Embed a rectangular defect as the upper-right corner of its linking
algebra.  Its adjoint occupies the opposite orientation. -/
def rectangularLinkingGenerator {r s : ℕ}
    (X : RectangularDefect r s) : Operator (Fin r ⊕ Fin s) :=
  Matrix.fromBlocks (0 : Operator (Fin r)) X 0 (0 : Operator (Fin s))

def rectangularLinkingFamily {κ : Type*} {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    κ → Operator (Fin r ⊕ Fin s) :=
  fun a => rectangularLinkingGenerator (X a)

/-- The natural positive quadratic of a bimodule is an operator on the
linking carrier `H_L ⊕ H_R`, not an operator on only one side. -/
def rectangularLinkingQuadratic {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) : Operator (Fin r ⊕ Fin s) :=
  quadraticDefectMatrix (rectangularLinkingFamily X)

theorem rectangularLinkingQuadratic_eq_fromBlocks
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    rectangularLinkingQuadratic X =
      Matrix.fromBlocks (rectangularLeftGram X) 0 0
        (rectangularRightGram X) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rectangularLinkingQuadratic, rectangularLinkingFamily,
      rectangularLinkingGenerator, quadraticDefectMatrix,
      rectangularLeftGram, rectangularRightGram,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem rectangularLinkingQuadratic_posSemidef
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    (rectangularLinkingQuadratic X).PosSemidef := by
  exact quadraticDefectMatrix_posSemidef (rectangularLinkingFamily X)

theorem rectangularLinkingQuadratic_root_count
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    (rectangularLinkingQuadratic X).charpoly.roots.card = r + s := by
  rw [IsAlgClosed.card_roots_eq_natDegree]
  simp [rectangularLinkingQuadratic]

def rectangularAdjointFamily {κ : Type*} {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    κ → RectangularDefect s r :=
  fun a => (X a)ᴴ

theorem rectangularLeftGram_adjoint {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) :
    rectangularLeftGram (rectangularAdjointFamily X) =
      rectangularRightGram X := by
  classical
  simp [rectangularLeftGram, rectangularRightGram,
    rectangularAdjointFamily]

theorem rectangularRightGram_adjoint {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) :
    rectangularRightGram (rectangularAdjointFamily X) =
      rectangularLeftGram X := by
  classical
  simp [rectangularLeftGram, rectangularRightGram,
    rectangularAdjointFamily]

/-- Orientation reversal exchanges the two linking blocks and leaves the
complete characteristic polynomial unchanged. -/
theorem rectangularLinkingQuadratic_adjoint_charpoly
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    (rectangularLinkingQuadratic
      (rectangularAdjointFamily X)).charpoly =
        (rectangularLinkingQuadratic X).charpoly := by
  rw [rectangularLinkingQuadratic_eq_fromBlocks,
    rectangularLinkingQuadratic_eq_fromBlocks,
    rectangularLeftGram_adjoint, rectangularRightGram_adjoint]
  simp only [Matrix.charpoly_fromBlocks_zero₂₁]
  rw [mul_comm]

theorem rectangularLinkingQuadratic_adjoint_roots
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    (rectangularLinkingQuadratic
      (rectangularAdjointFamily X)).charpoly.roots =
        (rectangularLinkingQuadratic X).charpoly.roots := by
  rw [rectangularLinkingQuadratic_adjoint_charpoly]

/-! ## General mass and generalized-Koide input -/

/-- The nonnegative dimensionless quadratic levels of the actual bimodule
defect family.  No canonical integer is substituted for these eigenvalues. -/
def rectangularLinkingLevel {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) (i : Fin r ⊕ Fin s) : ℝ :=
  (rectangularLinkingQuadratic_posSemidef X).isHermitian.eigenvalues i

theorem rectangularLinkingLevel_nonneg
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) (i : Fin r ⊕ Fin s) :
    0 ≤ rectangularLinkingLevel X i := by
  exact (rectangularLinkingQuadratic_posSemidef X).eigenvalues_nonneg i

theorem rectangularLinkingQuadratic_roots_eq_levels
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    (rectangularLinkingQuadratic X).charpoly.roots =
      Multiset.map
        (RCLike.ofReal ∘ rectangularLinkingLevel X)
        Finset.univ.val := by
  exact (rectangularLinkingQuadratic_posSemidef X).isHermitian
    |>.roots_charpoly_eq_eigenvalues

/-- The complete scale-free generalized Koide polynomial belonging to an
arbitrary finite rectangular defect family. -/
def rectangularBimoduleKoidePolynomial
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s) : Polynomial ℂ :=
  generalizedKoidePolynomialOfLevels (rectangularLinkingLevel X)

/-! ## The complete rectangular matrix-unit family -/

def rectangularMatrixUnitFamily {r s : ℕ} :
    Fin r × Fin s → RectangularDefect r s :=
  fun p => rectangularMatrixUnit p.1 p.2

theorem rectangularMatrixUnit_mul_conjTranspose {r s : ℕ}
    (a : Fin r) (b : Fin s) :
    rectangularMatrixUnit a b * (rectangularMatrixUnit a b)ᴴ =
      Matrix.single a a 1 := by
  rw [rectangularMatrixUnit_conjTranspose]
  simp [rectangularMatrixUnit]

theorem rectangularMatrixUnit_conjTranspose_mul {r s : ℕ}
    (a : Fin r) (b : Fin s) :
    (rectangularMatrixUnit a b)ᴴ * rectangularMatrixUnit a b =
      Matrix.single b b 1 := by
  rw [rectangularMatrixUnit_conjTranspose]
  simp [rectangularMatrixUnit]

theorem rectangularMatrixUnit_leftGram (r s : ℕ) :
    rectangularLeftGram
        (rectangularMatrixUnitFamily (r := r) (s := s)) =
      (s : ℂ) • (1 : Operator (Fin r)) := by
  classical
  rw [rectangularLeftGram]
  simp_rw [rectangularMatrixUnitFamily,
    rectangularMatrixUnit_mul_conjTranspose]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  calc
    (∑ a : Fin r, ∑ _b : Fin s, Matrix.single a a (1 : ℂ)) =
        ∑ a : Fin r, (s : ℂ) • Matrix.single a a (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro a _
          simp
    _ = (s : ℂ) • (∑ a : Fin r, Matrix.single a a (1 : ℂ)) := by
          rw [Finset.smul_sum]
    _ = (s : ℂ) • (1 : Operator (Fin r)) := by
          rw [Matrix.sum_single_one]

theorem rectangularMatrixUnit_rightGram (r s : ℕ) :
    rectangularRightGram
        (rectangularMatrixUnitFamily (r := r) (s := s)) =
      (r : ℂ) • (1 : Operator (Fin s)) := by
  classical
  rw [rectangularRightGram]
  simp_rw [rectangularMatrixUnitFamily,
    rectangularMatrixUnit_conjTranspose_mul]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  calc
    (∑ _a : Fin r, ∑ b : Fin s, Matrix.single b b (1 : ℂ)) =
        ∑ b : Fin s, (r : ℂ) • Matrix.single b b (1 : ℂ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          simp
    _ = (r : ℂ) • (∑ b : Fin s, Matrix.single b b (1 : ℂ)) := by
          rw [Finset.smul_sum]
    _ = (r : ℂ) • (1 : Operator (Fin s)) := by
          rw [Matrix.sum_single_one]

theorem rectangularMatrixUnit_linkingQuadratic (r s : ℕ) :
    rectangularLinkingQuadratic
        (rectangularMatrixUnitFamily (r := r) (s := s)) =
      Matrix.fromBlocks
        ((s : ℂ) • (1 : Operator (Fin r))) 0 0
        ((r : ℂ) • (1 : Operator (Fin s))) := by
  rw [rectangularLinkingQuadratic_eq_fromBlocks,
    rectangularMatrixUnit_leftGram,
    rectangularMatrixUnit_rightGram]

/-- For the complete unnormalized `M_(3,2)` matrix-unit family, the left
quadratic level is `2` on three carrier directions and the right level is `3`
on two carrier directions. -/
theorem rank32_matrixUnit_linkingQuadratic :
    rectangularLinkingQuadratic
        (rectangularMatrixUnitFamily (r := 3) (s := 2)) =
      Matrix.fromBlocks
        ((2 : ℂ) • (1 : Operator (Fin 3))) 0 0
        ((3 : ℂ) • (1 : Operator (Fin 2))) := by
  exact rectangularMatrixUnit_linkingQuadratic 3 2

theorem rank32_matrixUnit_linking_charpoly :
    (rectangularLinkingQuadratic
      (rectangularMatrixUnitFamily (r := 3) (s := 2))).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℂ)) ^ 3 *
      (Polynomial.X - Polynomial.C (3 : ℂ)) ^ 2 := by
  rw [rank32_matrixUnit_linkingQuadratic,
    Matrix.charpoly_fromBlocks_zero₂₁]
  rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal,
    Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  simp

/-- The five canonical linking levels of the complete unnormalized rank-
`(3,2)` matrix-unit family, including their exact multiplicities. -/
theorem rank32_matrixUnit_linking_roots :
    (rectangularLinkingQuadratic
      (rectangularMatrixUnitFamily (r := 3) (s := 2))).charpoly.roots =
      Multiset.replicate 3 (2 : ℂ) + Multiset.replicate 2 (3 : ℂ) := by
  rw [rank32_matrixUnit_linking_charpoly]
  rw [Polynomial.roots_mul
      (mul_ne_zero
        (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero (2 : ℂ)))
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (3 : ℂ)))),
    Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

theorem rank32_matrixUnit_linking_root_count :
    (rectangularLinkingQuadratic
      (rectangularMatrixUnitFamily (r := 3) (s := 2))).charpoly.roots.card = 5 := by
  simpa using rectangularLinkingQuadratic_root_count
    (rectangularMatrixUnitFamily (r := 3) (s := 2))

/-- A tight rectangular defect frame has scalar left and right Gram
operators.  Tightness is a property to prove for the actual defect family; it
is not implied merely by knowing the generated bimodule. -/
def IsRectangularTightAt {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s)
    (leftLevel rightLevel : ℂ) : Prop :=
  rectangularLeftGram X = leftLevel • (1 : Operator (Fin r)) ∧
  rectangularRightGram X = rightLevel • (1 : Operator (Fin s))

/-- Equal Hilbert--Schmidt weight forces the dimension-weighted balance
`r * leftLevel = s * rightLevel` for every tight rectangular family. -/
theorem rectangularTightAt_level_balance
    {κ : Type*} [Fintype κ] {r s : ℕ}
    (X : κ → RectangularDefect r s)
    (leftLevel rightLevel : ℂ)
    (h : IsRectangularTightAt X leftLevel rightLevel) :
    (r : ℂ) * leftLevel = (s : ℂ) * rightLevel := by
  have htrace := rectangularGram_trace_eq X
  rw [h.1, h.2, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Matrix.trace_one] at htrace
  simpa [mul_comm] using htrace

/-- The standard units span the complete rectangular block. -/
theorem rectangularMatrixUnits_span_eq_top (r s : ℕ) :
    Submodule.span ℂ
        (Set.range (rectangularMatrixUnitFamily (r := r) (s := s))) = ⊤ := by
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  have hunit : rectangularMatrixUnit i j ∈
      Submodule.span ℂ
        (Set.range (rectangularMatrixUnitFamily (r := r) (s := s))) := by
    apply Submodule.subset_span
    exact ⟨(i, j), rfl⟩
  have hscaled :=
    (Submodule.span ℂ
      (Set.range (rectangularMatrixUnitFamily (r := r) (s := s)))).smul_mem
        (X i j) hunit
  simpa [rectangularMatrixUnit] using hscaled

/-! ## Structure versus numerical quadratic data -/

def rectangularLinearSeed {κ : Type*} {r s : ℕ}
    (X : κ → RectangularDefect r s) :
    Submodule ℂ (RectangularDefect r s) :=
  Submodule.span ℂ (Set.range X)

/-- Multiplication of every generator by one nonzero scalar changes no
generated linear block. -/
theorem rectangularLinearSeed_smul_eq {κ : Type*} {r s : ℕ}
    (X : κ → RectangularDefect r s) (c : ℂ) (hc : c ≠ 0) :
    rectangularLinearSeed (fun a => c • X a) = rectangularLinearSeed X := by
  apply le_antisymm
  · rw [rectangularLinearSeed, Submodule.span_le]
    rintro Y ⟨a, rfl⟩
    exact (rectangularLinearSeed X).smul_mem c
      (Submodule.subset_span ⟨a, rfl⟩)
  · rw [rectangularLinearSeed, Submodule.span_le]
    intro Y hY
    rcases hY with ⟨a, rfl⟩
    have hscaled : c • X a ∈
        rectangularLinearSeed (fun a => c • X a) :=
      Submodule.subset_span ⟨a, rfl⟩
    have hinv :=
      (rectangularLinearSeed (fun a => c • X a)).smul_mem c⁻¹ hscaled
    change X a ∈ rectangularLinearSeed (fun a => c • X a)
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hinv

theorem rectangularLeftGram_smul {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) (c : ℂ) :
    rectangularLeftGram (fun a => c • X a) =
      (c * star c) • rectangularLeftGram X := by
  classical
  simp only [rectangularLeftGram, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.smul_sum]
  simp only [mul_comm]

theorem rectangularRightGram_smul {κ : Type*} [Fintype κ]
    {r s : ℕ} (X : κ → RectangularDefect r s) (c : ℂ) :
    rectangularRightGram (fun a => c • X a) =
      (star c * c) • rectangularRightGram X := by
  classical
  simp only [rectangularRightGram, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.smul_sum]
  simp only [mul_comm]

/-! ## General structural and symmetry data of `(r,s,q)` -/

/-- Complex dimension of the abstract primitive TRO.  The amplification
`I_q` repeats its carrier representation but does not add independent matrix
coordinates. -/
def TROBlock.complexDimension (b : TROBlock) : ℕ :=
  b.leftDim * b.rightDim

/-- Canonical unnormalized linking-quadratic levels of a complete primitive
block.  The left carrier has level `s`, repeated `r q` times; the right carrier
has level `r`, repeated `s q` times. -/
def TROBlock.canonicalLinkingLevels (b : TROBlock) : Multiset ℕ :=
  Multiset.replicate b.leftCost b.rightDim +
    Multiset.replicate b.rightCost b.leftDim

theorem TROBlock.canonicalLinkingLevels_card (b : TROBlock) :
    b.canonicalLinkingLevels.card = b.leftCost + b.rightCost := by
  simp [TROBlock.canonicalLinkingLevels]

theorem TROBlock.canonicalLinkingLevels_sum (b : TROBlock) :
    b.canonicalLinkingLevels.sum =
      2 * b.leftDim * b.rightDim * b.multiplicity := by
  simp [TROBlock.canonicalLinkingLevels, TROBlock.leftCost,
    TROBlock.rightCost]
  ring

/-- Orientation reversal exchanges the two carriers but preserves the
canonical linking spectrum as a multiset. -/
theorem TROBlock.canonicalLinkingLevels_transpose (b : TROBlock) :
    b.transpose.canonicalLinkingLevels = b.canonicalLinkingLevels := by
  simp [TROBlock.canonicalLinkingLevels, TROBlock.transpose,
    TROBlock.leftCost, TROBlock.rightCost, add_comm]

@[simp] theorem TROBlock.transpose_transpose (b : TROBlock) :
    b.transpose.transpose = b := by
  cases b
  rfl

@[simp] theorem TROBlock.leftCost_transpose (b : TROBlock) :
    b.transpose.leftCost = b.rightCost := by
  rfl

@[simp] theorem TROBlock.rightCost_transpose (b : TROBlock) :
    b.transpose.rightCost = b.leftCost := by
  rfl

theorem TROBlock.projectiveGeneratorCount_transpose (b : TROBlock) :
    b.transpose.projectiveGeneratorCount = b.projectiveGeneratorCount := by
  simp [TROBlock.projectiveGeneratorCount, TROBlock.transpose]
  omega

def TROSignature.canonicalLinkingLevels
    (s : List TROBlock) : Multiset ℕ :=
  (s.map TROBlock.canonicalLinkingLevels).sum

def TROSignature.complexDimension (s : List TROBlock) : ℕ :=
  (s.map TROBlock.complexDimension).sum

def TROSignature.projectiveGeneratorCount (s : List TROBlock) : ℕ :=
  (s.map TROBlock.projectiveGeneratorCount).sum

/-- Orientation reversal of a general bimodule signature exchanges every
left and right block.  The reversed module is a separate bimodule; it need not
be inserted into the same four-dimensional carrier. -/
def TROSignature.transpose (s : List TROBlock) : List TROBlock :=
  s.map TROBlock.transpose

theorem TROSignature.transpose_transpose (s : List TROBlock) :
    TROSignature.transpose (TROSignature.transpose s) = s := by
  simp [TROSignature.transpose, List.map_map, Function.comp_def]

theorem TROSignature.leftCost_transpose (s : List TROBlock) :
    TROSignature.leftCost (TROSignature.transpose s) =
      TROSignature.rightCost s := by
  simp [TROSignature.transpose, TROSignature.leftCost,
    TROSignature.rightCost, List.map_map, Function.comp_def]

theorem TROSignature.rightCost_transpose (s : List TROBlock) :
    TROSignature.rightCost (TROSignature.transpose s) =
      TROSignature.leftCost s := by
  simp [TROSignature.transpose, TROSignature.leftCost,
    TROSignature.rightCost, List.map_map, Function.comp_def]

theorem TROSignature.projectiveGeneratorCount_transpose
    (s : List TROBlock) :
    TROSignature.projectiveGeneratorCount (TROSignature.transpose s) =
      TROSignature.projectiveGeneratorCount s := by
  simp [TROSignature.transpose,
    TROSignature.projectiveGeneratorCount,
    TROBlock.projectiveGeneratorCount_transpose,
    List.map_map, Function.comp_def]

theorem TROSignature.canonicalLinkingLevels_transpose
    (s : List TROBlock) :
    TROSignature.canonicalLinkingLevels (TROSignature.transpose s) =
      TROSignature.canonicalLinkingLevels s := by
  simp [TROSignature.transpose,
    TROSignature.canonicalLinkingLevels,
    TROBlock.canonicalLinkingLevels_transpose,
    List.map_map, Function.comp_def]

def TROSignature.FitsFourCarriers (s : List TROBlock) : Prop :=
  TROSignature.leftCost s ≤ 4 ∧ TROSignature.rightCost s ≤ 4

theorem TROSignature.fitsFourCarriers_transpose
    {s : List TROBlock} (hs : TROSignature.FitsFourCarriers s) :
    TROSignature.FitsFourCarriers (TROSignature.transpose s) := by
  rw [TROSignature.FitsFourCarriers,
    TROSignature.leftCost_transpose,
    TROSignature.rightCost_transpose]
  exact hs.symm

theorem TROSignature.canonicalLinkingLevels_card (s : List TROBlock) :
    (TROSignature.canonicalLinkingLevels s).card =
      TROSignature.leftCost s + TROSignature.rightCost s := by
  induction s with
  | nil => simp [TROSignature.canonicalLinkingLevels,
      TROSignature.leftCost, TROSignature.rightCost]
  | cons b s ih =>
      have ih' :
          (List.map TROBlock.canonicalLinkingLevels s).sum.card =
            (List.map TROBlock.leftCost s).sum +
              (List.map TROBlock.rightCost s).sum := by
        simpa [TROSignature.canonicalLinkingLevels,
          TROSignature.leftCost, TROSignature.rightCost] using ih
      simp only [TROSignature.canonicalLinkingLevels,
        TROSignature.leftCost, TROSignature.rightCost,
        List.map_cons, List.sum_cons, Multiset.card_add,
        TROBlock.canonicalLinkingLevels_card]
      rw [ih']
      omega

/-- The proposed `(1,2) ⊕ (3,2)` oriented carrier and its adjoint each fit
between separate four-dimensional left and right carriers.  This does not say
that the two right `U(2)` factors have been identified; a direct-sum TRO
signature carries one two-sided action per simple block. -/
theorem commonRank32MatterSignature_oriented_carrier_costs :
    TROSignature.leftCost commonRank32MatterSignature = 4 ∧
    TROSignature.rightCost commonRank32MatterSignature = 4 ∧
    TROSignature.leftCost
        (TROSignature.transpose commonRank32MatterSignature) = 4 ∧
    TROSignature.rightCost
        (TROSignature.transpose commonRank32MatterSignature) = 4 := by
  decide

theorem commonRank32MatterSignature_projectiveGeneratorCount :
    TROSignature.projectiveGeneratorCount
      commonRank32MatterSignature = 16 := by
  decide

/-- Even inside the realized full-bimodule stratum, the actual quadratic
level is not determined by the structural bimodule.  Every strict interior
level of `[0,64]` occurs for a parent whose complete defect bimodule is `M₄`. -/
theorem fullBimodule_has_every_open_interval_level
    (level : ℝ) (hlevelLower : 0 < level) (hlevelUpper : level < 64) :
    ∃ U : BoundaryMatrix,
      completeDefectBimodule (parentBoundaryDefect U) = ⊤ ∧
      (level : ℂ) ∈ (parentBoundaryQuadratic U).charpoly.roots := by
  obtain ⟨c, s, -, -, -, hfull, hroot⟩ :=
    every_open_interval_level_occurs_in_full_parent
      level hlevelLower hlevelUpper
  exact ⟨unitPhaseParent (circlePhase c s), hfull, hroot⟩












end
end BoundaryV2
