module
public import PartIVRectangularGeneratorsV2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Vec
@[expose] public section

/-!
# Part IV: two-sided exponential derivative

The linking algebra of a complete rectangular sector is square.  This module
proves there, without a commutativity assumption, that the two-sided exponential
path has infinitesimal action `i (H_L X - X H_R)` at the stationary point.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise Topology Kronecker

variable {L : Type*} [Fintype L] [DecidableEq L]

local instance matrixNormedAddCommGroup : NormedAddCommGroup (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAddCommGroup
local instance matrixAddCommGroup : AddCommGroup (Matrix L L ℂ) :=
  matrixNormedAddCommGroup.toAddCommGroup
local instance matrixMetricSpace : MetricSpace (Matrix L L ℂ) :=
  matrixNormedAddCommGroup.toMetricSpace
local instance matrixPseudoMetricSpace : PseudoMetricSpace (Matrix L L ℂ) :=
  matrixMetricSpace.toPseudoMetricSpace
local instance matrixUniformSpace : UniformSpace (Matrix L L ℂ) :=
  matrixPseudoMetricSpace.toUniformSpace
local instance matrixTopologicalSpace : TopologicalSpace (Matrix L L ℂ) :=
  matrixUniformSpace.toTopologicalSpace
local instance matrixNormedSpace : NormedSpace ℂ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedSpace
local instance matrixRealNormedSpace : NormedSpace ℝ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedSpace
local instance matrixModule : Module ℂ (Matrix L L ℂ) :=
  matrixNormedSpace.toModule
local instance matrixNormedRing : NormedRing (Matrix L L ℂ) :=
  Matrix.linftyOpNormedRing
local instance matrixNormedAlgebra : NormedAlgebra ℂ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAlgebra
local instance matrixRatNormedAlgebra : NormedAlgebra ℚ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAlgebra

example (A : Matrix L L ℂ) :
    HasDerivAt (fun ε : ℂ => NormedSpace.exp (ε • A)) A 0 := by
  simpa using hasDerivAt_exp_smul_const A (0 : ℂ)

theorem twoSidedExponential_hasDerivAt
    (H_L H_R X : Matrix L L ℂ) :
    HasDerivAt
      (fun ε : ℂ =>
        NormedSpace.exp (ε • (Complex.I • H_L)) * X *
          NormedSpace.exp (ε • ((-Complex.I) • H_R)))
      (Complex.I • (H_L * X - X * H_R)) 0 := by
  have hLeft :
      HasDerivAt
        (fun ε : ℂ => NormedSpace.exp (ε • (Complex.I • H_L)))
        (Complex.I • H_L) 0 := by
    simpa using
      hasDerivAt_exp_smul_const (Complex.I • H_L) (0 : ℂ)
  have hRight :
      HasDerivAt
        (fun ε : ℂ => NormedSpace.exp (ε • ((-Complex.I) • H_R)))
        ((-Complex.I) • H_R) 0 := by
    simpa using
      hasDerivAt_exp_smul_const ((-Complex.I) • H_R) (0 : ℂ)
  convert (hLeft.mul_const X).mul hRight using 1
  simp [sub_eq_add_neg]

/-- Exponentiating the rectangular tensor generator gives the finite
left and right action in row-first matrix-unit coordinates. -/
theorem rectangularTensorExponential_mulVec
    {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix L L ℂ) (B : Matrix R R ℂ) (X : Matrix L R ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ Bᵀ) *ᵥ
        Matrix.vec Xᵀ =
      Matrix.vec (NormedSpace.exp A * X * NormedSpace.exp B)ᵀ := by
  let left : Matrix L L ℂ →ₐ[ℂ] Matrix (L × R) (L × R) ℂ :=
    { toFun := fun Y => Y ⊗ₖ (1 : Matrix R R ℂ)
      map_one' := Matrix.one_kronecker_one
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun Y Z => Matrix.add_kronecker Y Z _
      map_mul' := by
        intro Y Z
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      commutes' := by
        intro z
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
          Matrix.one_kronecker_one] }
  let right : Matrix R R ℂ →ₐ[ℂ] Matrix (L × R) (L × R) ℂ :=
    { toFun := fun Y => (1 : Matrix L L ℂ) ⊗ₖ Y
      map_one' := Matrix.one_kronecker_one
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun Y Z => Matrix.kronecker_add _ Y Z
      map_mul' := by
        intro Y Z
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      commutes' := by
        intro z
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul,
          Matrix.one_kronecker_one] }
  have hleft : NormedSpace.exp (A ⊗ₖ (1 : Matrix R R ℂ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix R R ℂ) :=
    (NormedSpace.map_exp left left.toLinearMap.toContinuousLinearMap.continuous A).symm
  have hright : NormedSpace.exp ((1 : Matrix L L ℂ) ⊗ₖ Bᵀ) =
      (1 : Matrix L L ℂ) ⊗ₖ NormedSpace.exp Bᵀ :=
    (NormedSpace.map_exp right right.toLinearMap.toContinuousLinearMap.continuous Bᵀ).symm
  have hcomm : Commute (A ⊗ₖ (1 : Matrix R R ℂ)) ((1 : Matrix L L ℂ) ⊗ₖ Bᵀ) := by
    change (A ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ Bᵀ) =
      ((1 : Matrix L L ℂ) ⊗ₖ Bᵀ) * (A ⊗ₖ (1 : Matrix R R ℂ))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have htranspose : NormedSpace.exp Bᵀ = (NormedSpace.exp B)ᵀ := Matrix.exp_transpose B
  rw [NormedSpace.exp_add_of_commute hcomm, hleft, hright, htranspose,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem rectangularEffectiveExponential_mulVec
    {R : Type*} [Fintype R] [DecidableEq R]
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) (X : Matrix L R ℂ) (ε : ℂ) :
    NormedSpace.exp (ε • (Complex.I •
        (HL ⊗ₖ (1 : Matrix R R ℂ) - (1 : Matrix L L ℂ) ⊗ₖ HRᵀ))) *ᵥ Matrix.vec Xᵀ =
      Matrix.vec (NormedSpace.exp (ε • (Complex.I • HL)) * X *
        NormedSpace.exp (ε • ((-Complex.I) • HR)))ᵀ := by
  rw [show ε • (Complex.I • (HL ⊗ₖ (1 : Matrix R R ℂ) - (1 : Matrix L L ℂ) ⊗ₖ HRᵀ)) =
      (ε • (Complex.I • HL)) ⊗ₖ (1 : Matrix R R ℂ) +
        (1 : Matrix L L ℂ) ⊗ₖ (ε • ((-Complex.I) • HR))ᵀ by
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.smul_kronecker,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.kronecker_smul,
      smul_sub, smul_sub, neg_smul, smul_neg, sub_eq_add_neg]]
  exact rectangularTensorExponential_mulVec _ _ X

private theorem realAdjoint_hasDerivAt
    (U : ℝ → Matrix L L ℂ) (dU : Matrix L L ℂ)
    (hU : HasDerivAt U dU 0) :
    HasDerivAt (fun ε => (U ε)ᴴ) dUᴴ 0 := by
  let adjoint : Matrix L L ℂ →ₗ[ℝ] Matrix L L ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intro a X; simp }
  let adjointContinuous := adjoint.toContinuousLinearMap
  exact adjointContinuous.hasFDerivAt.comp_hasDerivAt 0 hU

theorem unitaryPath_generator_isHermitian
    (U : ℝ → Matrix L L ℂ) (dU : Matrix L L ℂ)
    (hU : HasDerivAt U dU 0) (hunitary : ∀ ε, IsMatrixUnitary (U ε)) :
    ((-Complex.I) • (dU * (U 0)ᴴ)).IsHermitian := by
  have hAdjoint := realAdjoint_hasDerivAt U dU hU
  have hconst : HasDerivAt (fun ε : ℝ => U ε * (U ε)ᴴ) 0 0 := by
    rw [show (fun ε : ℝ => U ε * (U ε)ᴴ) = fun _ => 1 from
      funext fun ε => (hunitary ε).2]
    exact hasDerivAt_const (0 : ℝ) (1 : Matrix L L ℂ)
  have hz : U 0 * dUᴴ + dU * (U 0)ᴴ = 0 := by
    simpa only [add_comm] using (hU.mul hAdjoint).unique hconst
  change ((-Complex.I) • (dU * (U 0)ᴴ))ᴴ = (-Complex.I) • (dU * (U 0)ᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, eq_neg_of_add_eq_zero_left hz]
  simp

/-- Differentiating a commuting path gives a commuting generator. -/
theorem neutralUnitaryPath_generator_commutes
    (A dG : Matrix L L ℂ) (G : ℝ → Matrix L L ℂ)
    (hG : HasDerivAt G dG 0)
    (hfixed : ∀ ε, Commute (G ε) A) :
    Commute ((-Complex.I) • dG) A := by
  have heq : (fun ε : ℝ => G ε * A) = (fun ε : ℝ => A * G ε) :=
    funext fun ε => (hfixed ε).eq
  have hleft := hG.mul_const A
  rw [heq] at hleft
  have hderiv : Commute dG A := hleft.unique (hG.const_mul A)
  exact hderiv.smul_left (-Complex.I)

/-- IV.6(i): the generator commutes with all the fixed boundary data if
and only if its full real exponential path commutes with those data. -/
theorem neutralExponential_iff
    (data : Set (Matrix L L ℂ)) (H : Matrix L L ℂ) :
    (∀ (ε : ℝ) A, A ∈ data →
      Commute (NormedSpace.exp (ε • (Complex.I • H))) A) ↔
    ∀ A ∈ data, Commute H A := by
  constructor
  · intro h A hA
    have hderiv : HasDerivAt
        (fun ε : ℝ => NormedSpace.exp (ε • (Complex.I • H))) (Complex.I • H) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (Complex.I • H) (0 : ℝ)
    have hc := neutralUnitaryPath_generator_commutes A _ _ hderiv (fun ε => h ε A hA)
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hc
  · intro h ε A hA
    exact (((h A hA).smul_left Complex.I).smul_left ε).exp_left

private theorem unitaryPath_identity_adjoint_derivative
    (G : ℝ → Matrix L L ℂ) (dG : Matrix L L ℂ)
    (hG : HasDerivAt G dG 0) (h0 : G 0 = 1)
    (hunitary : ∀ ε, IsMatrixUnitary (G ε)) : dGᴴ = -dG := by
  have hAdjoint := realAdjoint_hasDerivAt G dG hG
  have hconst : HasDerivAt (fun ε : ℝ => G ε * (G ε)ᴴ) 0 0 := by
    rw [show (fun ε : ℝ => G ε * (G ε)ᴴ) = fun _ => 1 from
      funext fun ε => (hunitary ε).2]
    exact hasDerivAt_const (0 : ℝ) (1 : Matrix L L ℂ)
  have hsum : dGᴴ + dG = 0 := by
    simpa only [h0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, add_comm]
      using (hG.mul hAdjoint).unique hconst
  exact eq_neg_of_add_eq_zero_left hsum

/-- IV.6(i): derivative of a two-sided path in square linking coordinates. -/
theorem twoSidedUnitaryPath_hasDerivAt
    (Gleft Gright : ℝ → Matrix L L ℂ) (dLeft dRight X : Matrix L L ℂ)
    (hLeft : HasDerivAt Gleft dLeft 0) (hRight : HasDerivAt Gright dRight 0)
    (hLeft0 : Gleft 0 = 1) (hRight0 : Gright 0 = 1)
    (hRightUnitary : ∀ ε, IsMatrixUnitary (Gright ε)) :
    HasDerivAt (fun ε => Gleft ε * X * (Gright ε)ᴴ)
      (Complex.I • (((-Complex.I) • dLeft) * X - X * ((-Complex.I) • dRight))) 0 := by
  have hAdjoint := realAdjoint_hasDerivAt Gright dRight hRight
  have hneg := unitaryPath_identity_adjoint_derivative Gright dRight hRight hRight0 hRightUnitary
  convert (hLeft.mul_const X).mul hAdjoint using 1
  simp [hLeft0, hRight0, hneg, sub_eq_add_neg, smul_smul, add_comm]

/-- IV.6(i) on each coordinate of a genuinely rectangular defect sample.
The left and right paths can have different sizes. -/
theorem twoSidedRectangularUnitaryPath_entry_hasDerivAt
    {R : Type*} [Fintype R] [DecidableEq R]
    (Gleft : ℝ → Matrix L L ℂ) (Gright : ℝ → Matrix R R ℂ)
    (dLeft : Matrix L L ℂ) (dRight : Matrix R R ℂ) (X : Matrix L R ℂ)
    (hLeft : HasDerivAt Gleft dLeft 0) (hRight : HasDerivAt Gright dRight 0)
    (hLeft0 : Gleft 0 = 1) (hRight0 : Gright 0 = 1)
    (hRightUnitary : ∀ ε, IsMatrixUnitary (Gright ε)) (i : L) (n : R) :
    HasDerivAt (fun ε => (Gleft ε * X * (Gright ε)ᴴ) i n)
      ((Complex.I • (((-Complex.I) • dLeft) * X - X * ((-Complex.I) • dRight))) i n) 0 := by
  have hleft (b : R) : HasDerivAt (fun ε => (Gleft ε * X) i b) ((dLeft * X) i b) 0 := by
    simp only [Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro a _
    let entry := (Matrix.entryLinearMap ℝ ℂ i a).toContinuousLinearMap
    exact (entry.hasFDerivAt.comp_hasDerivAt 0 hLeft).mul_const (X a b)
  have hAdjoint := realAdjoint_hasDerivAt Gright dRight hRight
  have hright (b : R) : HasDerivAt (fun ε => (Gright ε)ᴴ b n) (dRightᴴ b n) 0 := by
    let entry := (Matrix.entryLinearMap ℝ ℂ b n).toContinuousLinearMap
    exact entry.hasFDerivAt.comp_hasDerivAt 0 hAdjoint
  have hproduct : HasDerivAt (fun ε => (Gleft ε * X * (Gright ε)ᴴ) i n)
      ((dLeft * X * (Gright 0)ᴴ + Gleft 0 * X * dRightᴴ) i n) 0 := by
    change HasDerivAt (fun ε => ∑ b, (Gleft ε * X) i b * (Gright ε)ᴴ b n)
      ((∑ b, (dLeft * X) i b * (Gright 0)ᴴ b n) +
        ∑ b, (Gleft 0 * X) i b * dRightᴴ b n) 0
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun b _ => (hleft b).mul (hright b)
  have hneg := unitaryPath_identity_adjoint_derivative Gright dRight hRight hRight0 hRightUnitary
  simpa [hLeft0, hRight0, hneg, sub_eq_add_neg, smul_smul, mul_add, ← mul_assoc] using hproduct

/-- Differentiate the finite momentum change for a varying real unitary
comparison and independently varying incoming and outgoing observables. -/
theorem unitaryPath_momentumChange_hasDerivAt
    (U Pminus Pplus : ℝ → Matrix L L ℂ) (dU dminus dplus : Matrix L L ℂ)
    (hU : HasDerivAt U dU 0) (hunitary : ∀ ε, IsMatrixUnitary (U ε))
    (hminus : HasDerivAt Pminus dminus 0) (hplus : HasDerivAt Pplus dplus 0) :
    let H := (-Complex.I) • (dU * (U 0)ᴴ)
    HasDerivAt (fun ε => (U ε)ᴴ * Pplus ε * U ε - Pminus ε)
      ((U 0)ᴴ * (Complex.I • (Pplus 0 * H - H * Pplus 0)) * U 0 +
        (U 0)ᴴ * dplus * U 0 - dminus) 0 := by
  intro H
  have hH : H.IsHermitian := unitaryPath_generator_isHermitian U dU hU hunitary
  have hdU : dU = (Complex.I • H) * U 0 := by
    dsimp only [H]
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, mul_assoc,
      (hunitary 0).1, mul_one]
  have hdAdjoint : dUᴴ = (U 0)ᴴ * ((-Complex.I) • H) := by
    rw [hdU, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq]
    simp
  have hAdjoint := realAdjoint_hasDerivAt U dU hU
  convert (((hAdjoint.mul hplus).mul hU).sub hminus) using 1
  simp only [Pi.mul_apply]
  rw [hdAdjoint, hdU]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, mul_assoc]
  module

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary adjoint agrees with the exponential inverse on the real
symmetry variation of a Hermitian generator. -/
theorem hermitianExponential_adjoint
    (H : Matrix L L ℂ) (hH : H.IsHermitian) (ε : ℝ) :
    (NormedSpace.exp ((ε : ℂ) • (Complex.I • H)))ᴴ =
      NormedSpace.exp ((ε : ℂ) • ((-Complex.I) • H)) := by
  have h := Matrix.exp_conjTranspose ((ε : ℂ) • (Complex.I • H))
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq] at h
  simpa using h.symm

theorem hermitianExponential_unitary
    (H : Matrix L L ℂ) (hH : H.IsHermitian) (ε : ℝ) :
    IsMatrixUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H))) := by
  unfold IsMatrixUnitary
  rw [hermitianExponential_adjoint H hH ε,
    show (ε : ℂ) • ((-Complex.I) • H) = -((ε : ℂ) • (Complex.I • H)) by simp]
  constructor
  · rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]

/-- Applying all branch rotations to the same parent variation rotates
its generator by precisely the same adjoint action. -/
theorem stationaryBoundaryFourWindow_exponential
    (V H : BoundaryMatrix) (mu : Fin 4) (ε : ℂ) :
    stationaryBoundaryFourWindow (NormedSpace.exp (ε • (Complex.I • H)) * V) mu =
      NormedSpace.exp (ε • (Complex.I • adjointAction (boundaryWindowBranch mu) H)) *
        stationaryBoundaryFourWindow V mu := by
  have hW := (boundaryWindowBranch_unitary mu).1
  have h : SemiconjBy (boundaryWindowBranch mu) (ε • (Complex.I • H))
      (ε • (Complex.I • adjointAction (boundaryWindowBranch mu) H)) := by
    change boundaryWindowBranch mu * (ε • (Complex.I • H)) =
      (ε • (Complex.I • adjointAction (boundaryWindowBranch mu) H)) * boundaryWindowBranch mu
    simp only [adjointAction, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hW, mul_one]
  unfold stationaryBoundaryFourWindow
  calc
    _ = (boundaryWindowBranch mu * NormedSpace.exp (ε • (Complex.I • H))) *
        V * (boundaryWindowBranch mu)ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [h.exp_right.eq]; simp only [mul_assoc]

theorem orderedCornerOverlap_hasDerivAt
    (C D H : Matrix L L ℂ) :
    HasDerivAt
      (fun ε : ℂ => 1 - Matrix.trace
        (C * (NormedSpace.exp (ε • (Complex.I • H)) * D *
          NormedSpace.exp (ε • ((-Complex.I) • H)))))
      (Matrix.trace (H * (Complex.I • (C * D - D * C)))) 0 := by
  let tr := (Matrix.traceLinearMap L ℂ ℂ).toContinuousLinearMap
  have hM := (twoSidedExponential_hasDerivAt H H D).const_mul C
  have ht := tr.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hM
  have hs := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ht
  change HasDerivAt (fun ε : ℂ => 1 - Matrix.trace
    (C * (NormedSpace.exp (ε • (Complex.I • H)) * D *
      NormedSpace.exp (ε • ((-Complex.I) • H)))))
    (0 - Matrix.trace (C * (Complex.I • (H * D - D * H)))) 0 at hs
  convert hs using 1
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul, zero_sub]
  rw [Matrix.trace_mul_cycle' H C D, Matrix.trace_mul_cycle' D H C,
    Matrix.trace_mul_cycle' H D C]
  ring

omit [DecidableEq L] in
theorem pureCorner_overlap_eq_quadratic
    (C D : Matrix L L ℂ) (hC : C * C = C) (hD : D * D = D)
    (htC : Matrix.trace C = 1) (htD : Matrix.trace D = 1) :
    1 - Matrix.trace (C * D) =
      (1 / 2 : ℂ) * Matrix.trace ((D - C) * (D - C)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hC, hD]
  simp only [Matrix.trace_sub, htC, htD]
  rw [Matrix.trace_mul_comm D C]
  ring

/-- The quadratic coefficient comes from the overlap itself, using the
exact idempotent identity and the derivative of the transported corner. -/
theorem pureCornerOverlap_quadraticLimit
    (C H : Matrix L L ℂ) (hC : C * C = C) (htrace : Matrix.trace C = 1) :
    let Q := fun ε : ℂ => NormedSpace.exp (ε • (Complex.I • H)) * C *
      NormedSpace.exp (ε • ((-Complex.I) • H))
    let D := Complex.I • (H * C - C * H)
    Filter.Tendsto
      (fun ε : ℂ => (1 - Matrix.trace (C * Q ε)) / ε ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 ((1 / 2 : ℂ) * Matrix.trace (D * D))) := by
  intro Q D
  have hinv (ε : ℂ) : NormedSpace.exp (ε • ((-Complex.I) • H)) *
      NormedSpace.exp (ε • (Complex.I • H)) = 1 := by
    rw [show ε • ((-Complex.I) • H) = -(ε • (Complex.I • H)) by simp,
      ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hQ (ε : ℂ) : Q ε * Q ε = Q ε := by
    dsimp only [Q]
    calc
      _ = NormedSpace.exp (ε • (Complex.I • H)) * C *
          (NormedSpace.exp (ε • ((-Complex.I) • H)) *
            NormedSpace.exp (ε • (Complex.I • H))) * C *
          NormedSpace.exp (ε • ((-Complex.I) • H)) := by simp only [mul_assoc]
      _ = _ := by rw [hinv, mul_one, mul_assoc _ C C, hC]
  have htQ (ε : ℂ) : Matrix.trace (Q ε) = 1 := by
    dsimp only [Q]
    rw [Matrix.trace_mul_cycle, hinv, one_mul, htrace]
  have hQ0 : Q 0 = C := by simp [Q]
  have hD : HasDerivAt Q D 0 := twoSidedExponential_hasDerivAt H H C
  have hscaled : Filter.Tendsto (fun ε : ℂ => ε⁻¹ • (Q ε - C))
      (𝓝[≠] (0 : ℂ)) (𝓝 D) := by
    simpa only [zero_add, hQ0] using hD.tendsto_slope_zero
  let tr := (Matrix.traceLinearMap L ℂ ℂ).toContinuousLinearMap
  have hc : Continuous (fun X : Matrix L L ℂ => (1 / 2 : ℂ) * Matrix.trace X) :=
    continuous_const.mul tr.continuous
  refine ((hc.tendsto (D * D)).comp (hscaled.mul hscaled)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε ≠ 0 := hε
  change (1 / 2 : ℂ) * Matrix.trace ((ε⁻¹ • (Q ε - C)) * (ε⁻¹ • (Q ε - C))) =
    (1 - Matrix.trace (C * Q ε)) / ε ^ 2
  rw [pureCorner_overlap_eq_quadratic C (Q ε) hC (hQ ε) htrace (htQ ε),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  simp only [smul_eq_mul]
  field_simp












end
end BoundaryV2
