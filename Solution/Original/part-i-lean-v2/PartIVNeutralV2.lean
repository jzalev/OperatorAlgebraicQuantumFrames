module
public import PartIVOrbitV2
@[expose] public section

/-!
# Part IV · independently derived neutral-commutant table

The table in this file is not copied from a particle table.  It enumerates all
finite-dimensional unital `C*`-representation signatures whose carrier has
complex dimension four.  For a signature

`⊕ᵢ (M_(nᵢ)(ℂ) ⊗ I_(mᵢ))`,  with  `∑ᵢ nᵢ mᵢ = 4`,

the neutral unitary commutant is `∏ᵢ U(mᵢ)`.  Removing the common scalar phase
gives the projective neutral symmetry.  An element of the represented algebra
has `nᵢ` spectral values on block `i`, each forced to have multiplicity `mᵢ`.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix

/-! ## The exact one-plaquette quadratic -/

theorem matrixUnit_sandwich_sum (A : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (b, a) * A *
        standardBoundaryMatrixUnit (a, b)) =
      Matrix.scalar (Fin 4) (Matrix.trace A) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [standardBoundaryMatrixUnit, Matrix.trace,
      Matrix.scalar_apply, Matrix.single_apply]
  · have hnone (c : Fin 4) : ¬(c = i ∧ c = j) := by
      rintro ⟨rfl, h⟩
      exact hij h
    simp [standardBoundaryMatrixUnit, Matrix.trace,
      Matrix.scalar_apply, hnone, hij]

theorem matrixUnit_sandwich_sum_swapped (A : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (a, b) * A *
        standardBoundaryMatrixUnit (b, a)) =
      Matrix.scalar (Fin 4) (Matrix.trace A) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [standardBoundaryMatrixUnit, Matrix.trace,
      Matrix.scalar_apply, Matrix.single_apply]
  · have hnone (c : Fin 4) : ¬(c = i ∧ c = j) := by
      rintro ⟨rfl, h⟩
      exact hij h
    simp [standardBoundaryMatrixUnit, Matrix.trace,
      Matrix.scalar_apply, hnone, hij]

theorem matrixUnit_resolution :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (b, a) *
        standardBoundaryMatrixUnit (a, b)) =
      (4 : ℂ) • (1 : BoundaryMatrix) := by
  calc
    _ = Matrix.scalar (Fin 4) (Matrix.trace (1 : BoundaryMatrix)) := by
      simpa only [mul_one] using matrixUnit_sandwich_sum (1 : BoundaryMatrix)
    _ = (4 : ℂ) • (1 : BoundaryMatrix) := by
      classical
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

theorem matrixUnit_resolution_swapped :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (a, b) *
        standardBoundaryMatrixUnit (b, a)) =
      (4 : ℂ) • (1 : BoundaryMatrix) := by
  calc
    _ = Matrix.scalar (Fin 4) (Matrix.trace (1 : BoundaryMatrix)) := by
      simpa only [mul_one] using
        matrixUnit_sandwich_sum_swapped (1 : BoundaryMatrix)
    _ = (4 : ℂ) • (1 : BoundaryMatrix) := by
      classical
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

@[simp] theorem standardBoundaryMatrixUnit_adjoint (a b : Fin 4) :
    (standardBoundaryMatrixUnit (a, b))ᴴ =
      standardBoundaryMatrixUnit (b, a) := by
  simp [standardBoundaryMatrixUnit, Matrix.conjTranspose_single]

theorem left_mul_matrixUnit_sandwich_sum (W A : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      W * standardBoundaryMatrixUnit (b, a) * A *
        standardBoundaryMatrixUnit (a, b)) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = W * (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (b, a) * A *
          standardBoundaryMatrixUnit (a, b)) := by
            simp only [Finset.mul_sum, mul_assoc]
    _ = W * Matrix.scalar (Fin 4) (Matrix.trace A) := by
          rw [matrixUnit_sandwich_sum]
    _ = (Matrix.trace A) • W := by
          change W * Matrix.diagonal (fun _ : Fin 4 => Matrix.trace A) = _
          exact (Matrix.smul_eq_mul_diagonal W (Matrix.trace A)).symm

theorem right_mul_matrixUnit_sandwich_sum (A W : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (b, a) * A *
        standardBoundaryMatrixUnit (a, b) * W) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (b, a) * A *
          standardBoundaryMatrixUnit (a, b)) * W := by
            simp only [Finset.sum_mul, mul_assoc]
    _ = Matrix.scalar (Fin 4) (Matrix.trace A) * W := by
          rw [matrixUnit_sandwich_sum]
    _ = (Matrix.trace A) • W := by
          change Matrix.diagonal (fun _ : Fin 4 => Matrix.trace A) * W = _
          exact (Matrix.smul_eq_diagonal_mul W (Matrix.trace A)).symm

theorem left_mul_matrixUnit_sandwich_sum_swapped (W A : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      W * standardBoundaryMatrixUnit (a, b) * A *
        standardBoundaryMatrixUnit (b, a)) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = W * (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (a, b) * A *
          standardBoundaryMatrixUnit (b, a)) := by
            simp only [Finset.mul_sum, mul_assoc]
    _ = W * Matrix.scalar (Fin 4) (Matrix.trace A) := by
          rw [matrixUnit_sandwich_sum_swapped]
    _ = (Matrix.trace A) • W := by
          change W * Matrix.diagonal (fun _ : Fin 4 => Matrix.trace A) = _
          exact (Matrix.smul_eq_mul_diagonal W (Matrix.trace A)).symm

theorem right_mul_matrixUnit_sandwich_sum_swapped (A W : BoundaryMatrix) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      standardBoundaryMatrixUnit (a, b) * A *
        standardBoundaryMatrixUnit (b, a) * W) =
      (Matrix.trace A) • W := by
  classical
  calc
    _ = (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (a, b) * A *
          standardBoundaryMatrixUnit (b, a)) * W := by
            simp only [Finset.sum_mul, mul_assoc]
    _ = Matrix.scalar (Fin 4) (Matrix.trace A) * W := by
          rw [matrixUnit_sandwich_sum_swapped]
    _ = (Matrix.trace A) • W := by
          change Matrix.diagonal (fun _ : Fin 4 => Matrix.trace A) * W = _
          exact (Matrix.smul_eq_diagonal_mul W (Matrix.trace A)).symm

theorem conjugated_matrixUnit_resolution
    (W : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      W * standardBoundaryMatrixUnit (b, a) *
        standardBoundaryMatrixUnit (a, b) * Wᴴ) =
      (4 : ℂ) • (1 : BoundaryMatrix) := by
  classical
  calc
    _ = W * (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (b, a) *
          standardBoundaryMatrixUnit (a, b)) * Wᴴ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = W * ((4 : ℂ) • (1 : BoundaryMatrix)) * Wᴴ := by
          rw [matrixUnit_resolution]
    _ = (4 : ℂ) • (W * Wᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
    _ = (4 : ℂ) • (1 : BoundaryMatrix) := by rw [hW.2]

theorem conjugated_matrixUnit_resolution_swapped
    (W : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      W * standardBoundaryMatrixUnit (a, b) *
        standardBoundaryMatrixUnit (b, a) * Wᴴ) =
      (4 : ℂ) • (1 : BoundaryMatrix) := by
  classical
  calc
    _ = W * (∑ a : Fin 4, ∑ b : Fin 4,
        standardBoundaryMatrixUnit (a, b) *
          standardBoundaryMatrixUnit (b, a)) * Wᴴ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = W * ((4 : ℂ) • (1 : BoundaryMatrix)) * Wᴴ := by
          rw [matrixUnit_resolution_swapped]
    _ = (4 : ℂ) • (W * Wᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
    _ = (4 : ℂ) • (1 : BoundaryMatrix) := by rw [hW.2]

def onePlaquetteDifference (W X : BoundaryMatrix) : BoundaryMatrix :=
  adjointAction W X - X

def onePlaquetteQuadratic (W : BoundaryMatrix) : BoundaryMatrix :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    let D := onePlaquetteDifference W (standardBoundaryMatrixUnit (a, b))
    Dᴴ * D + D * Dᴴ

theorem onePlaquetteQuadratic_term
    (W E : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    let D := onePlaquetteDifference W E
    Dᴴ * D + D * Dᴴ =
      W * Eᴴ * E * Wᴴ - W * Eᴴ * Wᴴ * E -
        Eᴴ * W * E * Wᴴ + Eᴴ * E +
      (W * E * Eᴴ * Wᴴ - W * E * Wᴴ * Eᴴ -
        E * W * Eᴴ * Wᴴ + E * Eᴴ) := by
  simp only [onePlaquetteDifference, adjointAction,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = W * Eᴴ * (Wᴴ * W) * E * Wᴴ - W * Eᴴ * Wᴴ * E -
          Eᴴ * W * E * Wᴴ + Eᴴ * E +
        (W * E * (Wᴴ * W) * Eᴴ * Wᴴ - W * E * Wᴴ * Eᴴ -
          E * W * Eᴴ * Wᴴ + E * Eᴴ) := by
            noncomm_ring
    _ = _ := by rw [hW.1]; simp

theorem onePlaquetteQuadratic_formula
    (W : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    onePlaquetteQuadratic W =
      (16 : ℂ) • (1 : BoundaryMatrix) -
        (2 : ℂ) •
          ((Matrix.trace Wᴴ) • W + (Matrix.trace W) • Wᴴ) := by
  classical
  simp only [onePlaquetteQuadratic]
  simp_rw [onePlaquetteQuadratic_term W _ hW]
  simp only [standardBoundaryMatrixUnit_adjoint,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [conjugated_matrixUnit_resolution W hW,
    left_mul_matrixUnit_sandwich_sum W Wᴴ,
    right_mul_matrixUnit_sandwich_sum W Wᴴ,
    matrixUnit_resolution,
    conjugated_matrixUnit_resolution_swapped W hW,
    left_mul_matrixUnit_sandwich_sum_swapped W Wᴴ,
    right_mul_matrixUnit_sandwich_sum_swapped W Wᴴ,
    matrixUnit_resolution_swapped]
  module

def IsUnitaryOneWindowTuple (U : OneWindowTuple) : Prop :=
  ∀ μ, IsMatrixUnitary (U μ)

theorem oneWindowQuadratic_eq_sum_onePlaquette (U : OneWindowTuple) :
    oneWindowQuadratic U =
      ∑ p : OrientedPlaquetteIndex,
        onePlaquetteQuadratic (matrixPlaquette (U p.1.1) (U p.1.2)) := by
  classical
  simp only [oneWindowQuadratic, oneWindowQuadraticInBasis,
    quadraticDefectMatrix, oneWindowDefectSampleInBasis,
    onePlaquetteQuadratic]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [onePlaquetteDifference, windowNonclosure, windowPlaquette]

theorem oneWindowQuadratic_closedFormula
    (U : OneWindowTuple) (hU : IsUnitaryOneWindowTuple U) :
    oneWindowQuadratic U =
      ∑ p : OrientedPlaquetteIndex,
        let W := matrixPlaquette (U p.1.1) (U p.1.2)
        (16 : ℂ) • (1 : BoundaryMatrix) -
          (2 : ℂ) • ((Matrix.trace Wᴴ) • W + (Matrix.trace W) • Wᴴ) := by
  rw [oneWindowQuadratic_eq_sum_onePlaquette]
  apply Finset.sum_congr rfl
  intro p _
  exact onePlaquetteQuadratic_formula _
    (matrixPlaquette_unitary (hU p.1.1) (hU p.1.2))

structure CStarRepBlock where
  algebraDim : ℕ
  multiplicity : ℕ
  deriving DecidableEq, Repr

abbrev CStarRepSignature := List CStarRepBlock

def CStarRepBlock.carrierCost (b : CStarRepBlock) : ℕ :=
  b.algebraDim * b.multiplicity

def allSmallCStarRepBlocks : List CStarRepBlock :=
  (List.range 4).flatMap fun n =>
    (List.range 4).map fun m =>
      { algebraDim := n + 1, multiplicity := m + 1 : CStarRepBlock }

def admissibleCStarRepBlocks : List CStarRepBlock :=
  allSmallCStarRepBlocks.filter fun b => b.carrierCost ≤ 4

/-- Canonical multiset enumeration of simple represented blocks using exactly
four carrier dimensions.  Repetition is allowed because two isomorphic simple
summands can be distinct central summands. -/
def enumerateCStarRepSignatures : List CStarRepBlock → ℕ → List CStarRepSignature
  | [], remaining => if remaining = 0 then [[]] else []
  | b :: bs, remaining =>
      let maxCopies := remaining / b.carrierCost
      (List.range (maxCopies + 1)).flatMap fun copies =>
        (enumerateCStarRepSignatures bs
          (remaining - copies * b.carrierCost)).map fun tail =>
            List.replicate copies b ++ tail

def cstarRepSignatures : List CStarRepSignature :=
  (enumerateCStarRepSignatures admissibleCStarRepBlocks 4).filter fun s =>
    !s.isEmpty

def CStarRepSignature.carrierCost (s : CStarRepSignature) : ℕ :=
  (s.map CStarRepBlock.carrierCost).sum

def CStarRepSignature.neutralDimension (s : CStarRepSignature) : ℕ :=
  (s.map fun b => b.multiplicity ^ 2).sum

def CStarRepSignature.nonabelianGeneratorCount
    (s : CStarRepSignature) : ℕ :=
  (s.map fun b => b.multiplicity ^ 2 - 1).sum

def CStarRepSignature.relativeCenterRank (s : CStarRepSignature) : ℕ :=
  s.length - 1

def CStarRepSignature.projectiveGeneratorCount
    (s : CStarRepSignature) : ℕ :=
  s.neutralDimension - 1

/-- The number of generically distinct spectral values in the represented
algebra.  Special elements can have additional accidental degeneracies. -/
def CStarRepSignature.genericRootCount (s : CStarRepSignature) : ℕ :=
  (s.map CStarRepBlock.algebraDim).sum

/-- Forced multiplicities of the generic roots: block `i` contributes
`algebraDim` roots, each repeated `multiplicity` times. -/
def CStarRepSignature.forcedRootMultiplicities
    (s : CStarRepSignature) : List ℕ :=
  s.flatMap fun b => List.replicate b.algebraDim b.multiplicity

def CStarRepSignature.carrierWeights (s : CStarRepSignature) : List ℕ :=
  s.map CStarRepBlock.carrierCost

theorem cstarRepSignatures_count : cstarRepSignatures.length = 11 := by
  decide

theorem cstarRepSignatures_full_carrier :
    ∀ s ∈ cstarRepSignatures, s.carrierCost = 4 := by
  decide

/-- Exact independently enumerated representation signatures. -/
theorem cstarRepSignatures_exact :
    cstarRepSignatures =
      [[{ algebraDim := 4, multiplicity := 1 }],
       [{ algebraDim := 2, multiplicity := 2 }],
       [{ algebraDim := 2, multiplicity := 1 },
        { algebraDim := 2, multiplicity := 1 }],
       [{ algebraDim := 1, multiplicity := 4 }],
       [{ algebraDim := 1, multiplicity := 2 },
        { algebraDim := 2, multiplicity := 1 }],
       [{ algebraDim := 1, multiplicity := 2 },
        { algebraDim := 1, multiplicity := 2 }],
       [{ algebraDim := 1, multiplicity := 1 },
        { algebraDim := 3, multiplicity := 1 }],
       [{ algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 3 }],
       [{ algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 1 },
        { algebraDim := 2, multiplicity := 1 }],
       [{ algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 2 }],
       [{ algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 1 },
        { algebraDim := 1, multiplicity := 1 }]] := by
  decide

/-- For each row:
`(neutral dimension, non-Abelian generators, relative U(1) rank,
projective generators, generic distinct roots, forced root multiplicities)`. -/
theorem cstarNeutralInvariantTable :
    (cstarRepSignatures.map fun s =>
      (s.neutralDimension,
       s.nonabelianGeneratorCount,
       s.relativeCenterRank,
       s.projectiveGeneratorCount,
       s.genericRootCount,
       s.forcedRootMultiplicities)) =
    [(1, 0, 0, 0, 4, [1, 1, 1, 1]),
     (4, 3, 0, 3, 2, [2, 2]),
     (2, 0, 1, 1, 4, [1, 1, 1, 1]),
     (16, 15, 0, 15, 1, [4]),
     (5, 3, 1, 4, 3, [2, 1, 1]),
     (8, 6, 1, 7, 2, [2, 2]),
     (2, 0, 1, 1, 4, [1, 1, 1, 1]),
     (10, 8, 1, 9, 2, [1, 3]),
     (3, 0, 2, 2, 4, [1, 1, 1, 1]),
     (6, 3, 2, 5, 3, [1, 1, 2]),
     (4, 0, 3, 3, 4, [1, 1, 1, 1])] := by
  decide

def CStarRepSignature.hasNeutralMultiplicity
    (m : ℕ) (s : CStarRepSignature) : Bool :=
  s.any fun b => decide (b.multiplicity = m)

/-- A four-dimensional neutral commutant cannot contain independent `U(3)`
and `U(2)` factors: their carrier multiplicities alone would cost at least
`3 + 2 = 5` dimensions. -/
theorem no_neutral_U3_times_U2_on_one_C4 :
    ∀ s ∈ cstarRepSignatures,
      !(s.hasNeutralMultiplicity 3 && s.hasNeutralMultiplicity 2) := by
  decide

/-! ## Relative central characters -/

def cstarNeutralRelativeChargeBases : List (List (List ℤ)) :=
  [[],
   [],
   [[1, -1]],
   [],
   [[1, -1]],
   [[1, -1]],
   [[3, -1]],
   [[3, -1]],
   [[1, -1, 0], [2, 0, -1]],
   [[1, -1, 0], [2, 0, -1]],
   [[1, 0, 0, -1], [0, 1, 0, -1], [0, 0, 1, -1]]]

def weightedCentralTrace (weights : List ℕ) (charge : List ℤ) : ℤ :=
  (List.zipWith (fun w y => (w : ℤ) * y) weights charge).sum

theorem cstarNeutralRelativeChargeBasisRanks :
    (List.zipWith (fun s basis =>
      decide (basis.length = s.relativeCenterRank))
      cstarRepSignatures cstarNeutralRelativeChargeBases).all id = true := by
  decide

theorem cstarNeutralRelativeChargeBases_traceless :
    (List.zipWith (fun s basis =>
      basis.all fun charge =>
        decide (weightedCentralTrace s.carrierWeights charge = 0))
      cstarRepSignatures cstarNeutralRelativeChargeBases).all id = true := by
  decide

/-! ## Oriented projective corners -/

def TROBlock.nonabelianGeneratorCount (b : TROBlock) : ℕ :=
  (b.leftDim ^ 2 - 1) + (b.rightDim ^ 2 - 1)

def TROBlock.projectiveGeneratorCount (b : TROBlock) : ℕ :=
  b.leftDim ^ 2 + b.rightDim ^ 2 - 1

/-- Trace-free central weights for the two-sided action.  The corresponding
corner character is their difference, `rightDim - (-leftDim)`. -/
def TROBlock.relativeCentralWeights (b : TROBlock) : List ℤ :=
  [(b.rightDim : ℤ), -(b.leftDim : ℤ)]

theorem admissibleOrientedProjectiveCorners_count :
    admissibleTROBlocks.length = 22 := by
  exact admissibleTROBlocks_count

theorem rank32_oriented_projective_invariants :
    rank32Block.nonabelianGeneratorCount = 11 ∧
    rank32Block.projectiveGeneratorCount = 12 ∧
    rank32Block.relativeCentralWeights = [2, -3] := by
  decide

end
end BoundaryV2











