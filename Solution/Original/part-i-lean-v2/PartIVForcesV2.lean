module
public import PartIVHopZeroV2
public import PartIVBimoduleV2
public import PartIVRectangularDerivativeV2
public import Mathlib.LinearAlgebra.Matrix.Vec
@[expose] public section

/-!
# IV.5(ii), (iv)–(v) · Bimodule generators, momentum response and the Bures pairing

The whole-bimodule action is derived from ternary closure. The tensor
expression represents that action on each complete rectangular corner.
Scalar factorization and total momentum conservation are tested separately.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

section WholeBimodule

/-- The finite two-sided action closes on the entire derived bimodule. -/
theorem stationaryBimodule_twoSided_mem
    (V Gleft Gright X : BoundaryMatrix)
    (hleft : Gleft ∈ leftAlgebraSpace (completeDefectBimodule (stationaryBoundaryDefect V)))
    (hright : Gright ∈ rightAlgebraSpace (completeDefectBimodule (stationaryBoundaryDefect V)))
    (hX : X ∈ completeDefectBimodule (stationaryBoundaryDefect V)) :
    Gleft * X * Grightᴴ ∈ completeDefectBimodule (stationaryBoundaryDefect V) := by
  exact completeDefect_bimodule_relation _ hleft hX (rightAlgebraSpace_star_closed _ hright)

/-- Acting on every element of the actual stationary defect bimodule uses
its derived left and right multiplication algebras. -/
theorem stationaryBimodule_generator_mem
    (V Hleft Hright X : BoundaryMatrix)
    (hleft : Hleft ∈ leftAlgebraSpace (completeDefectBimodule (stationaryBoundaryDefect V)))
    (hright : Hright ∈ rightAlgebraSpace (completeDefectBimodule (stationaryBoundaryDefect V)))
    (hX : X ∈ completeDefectBimodule (stationaryBoundaryDefect V)) :
    Hleft * X - X * Hright ∈ completeDefectBimodule (stationaryBoundaryDefect V) := by
  let M := completeDefectBimodule (stationaryBoundaryDefect V)
  have hM : IsTernaryClosed M := completeDefectBimodule_closed _
  exact M.sub_mem (leftAlgebraSpace_smul_defect M hM hleft hX)
    (defect_smul_rightAlgebraSpace M hM hX hright)

/-- Truncation to a corner commutes with the generator when the left and
right generators preserve its two supporting projectors. -/
theorem twoSidedGenerator_on_corner {ι : Type*} [Fintype ι]
    (L R HL HR X : Operator ι)
    (hL : L * HL = HL * L) (hR : HR * R = R * HR) :
    L * (HL * X - X * HR) * R = HL * (L * X * R) - (L * X * R) * HR := by
  calc
    L * (HL * X - X * HR) * R = (L * HL) * X * R - L * X * (HR * R) := by
      noncomm_ring
    _ = _ := by rw [hL, hR]; noncomm_ring

/-- The sum of the generator actions on the supported corners is exactly the
action on the original element. Empty corners contribute zero. -/
theorem twoSidedGenerator_reassembles
    {L R ι : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (HL HR X : Operator ι)
    (hL : PL.support * X = X) (hR : X * PR.support = X) :
    ∑ i, ∑ j, (HL * (PL.proj i * X * PR.proj j) -
          (PL.proj i * X * PR.proj j) * HR) = HL * X - X * HR := by
  simp only [Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [PL.sum_eq, PR.sum_eq, hL, hR]

theorem rectangularTwoSidedAction_change {r s : ℕ}
    (Gleft : Operator (Fin r)) (Gright : Operator (Fin s))
    (X : RectangularDefect r s) :
    rectangularTwoSidedAction Gleft Gright X - X =
      (Gleft - 1) * X + X * (Grightᴴ - 1) +
        (Gleft - 1) * X * (Grightᴴ - 1) := by
  simp only [rectangularTwoSidedAction, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  abel

end WholeBimodule

section RectangularGenerator

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

def matrixTraceMean {n : Type*} [Fintype n] (A : Operator n) : ℂ :=
  Matrix.trace A / Fintype.card n

def rectangularLeftGenerator (HL : Operator L) : Operator (L × R) :=
  (HL - matrixTraceMean HL • 1) ⊗ₖ (1 : Operator R)

def rectangularRightGenerator (HR : Operator R) : Operator (L × R) :=
  -((1 : Operator L) ⊗ₖ (HR - matrixTraceMean HR • 1)ᵀ)

def rectangularRelativeGenerator (HL : Operator L) (HR : Operator R) : Operator (L × R) :=
  (matrixTraceMean HL - matrixTraceMean HR) • 1

def rectangularEffectiveGenerator (HL : Operator L) (HR : Operator R) : Operator (L × R) :=
  HL ⊗ₖ (1 : Operator R) - (1 : Operator L) ⊗ₖ HRᵀ

theorem rectangularEffectiveGenerator_decomposition (HL : Operator L) (HR : Operator R) :
    rectangularEffectiveGenerator HL HR =
      rectangularLeftGenerator (R := R) HL +
        rectangularRightGenerator (L := L) HR + rectangularRelativeGenerator HL HR := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [rectangularEffectiveGenerator, rectangularLeftGenerator,
    rectangularRightGenerator, rectangularRelativeGenerator, Matrix.add_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [hij, hab, eq_comm (a := b)]
  ring

/-- Transpose before vectorizing so the left index comes first. -/
theorem rectangularEffectiveGenerator_mulVec (HL : Operator L) (HR : Operator R)
    (X : Matrix L R ℂ) :
    rectangularEffectiveGenerator HL HR *ᵥ Matrix.vec Xᵀ =
      Matrix.vec (HL * X - X * HR)ᵀ := by
  rw [rectangularEffectiveGenerator, Matrix.sub_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.vec_sub]

omit [Fintype L] [Fintype R] in
theorem rectangularEffectiveGenerator_add_common_scalar
    (HL : Operator L) (HR : Operator R) (z : ℂ) :
    rectangularEffectiveGenerator (HL + z • 1) (HR + z • 1) =
      rectangularEffectiveGenerator HL HR := by
  simp only [rectangularEffectiveGenerator, Matrix.add_kronecker, Matrix.transpose_add,
    Matrix.kronecker_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  abel

end RectangularGenerator

section Response

variable {ι : Type*} [Fintype ι]

/-- The fixed-observable part of the differential momentum response. -/
def symmetryMomentumVelocity (P H : Operator ι) : Operator ι :=
  Complex.I • (P * H - H * P)

theorem symmetryMomentumVelocity_hermitian
    {P H : Operator ι} (hP : P.IsHermitian) (hH : H.IsHermitian) :
    (symmetryMomentumVelocity P H).IsHermitian := by
  change (Complex.I • (P * H - H * P))ᴴ = Complex.I • (P * H - H * P)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hH.eq]
  simp [smul_sub]
  abel

/-- A linear functional of the actual generator when the density and
momentum observable are fixed in the comparison. -/
def fixedMomentumResponse (rho P : Operator ι) : Operator ι →ₗ[ℂ] ℂ where
  toFun H := Matrix.trace (rho * symmetryMomentumVelocity P H)
  map_add' A B := by
    have split : P * (A + B) - (A + B) * P = (P * A - A * P) + (P * B - B * P) := by
      noncomm_ring
    unfold symmetryMomentumVelocity
    rw [split, smul_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' c H := by
    simp only [symmetryMomentumVelocity, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_sub, RingHom.id_apply]
    rw [smul_comm Complex.I c, Matrix.trace_smul]

theorem fixedMomentumResponse_real
    {rho P H : Operator ι} (hρ : rho.IsHermitian)
    (hP : P.IsHermitian) (hH : H.IsHermitian) :
    star (fixedMomentumResponse rho P H) = fixedMomentumResponse rho P H := by
  change star (Matrix.trace (rho * symmetryMomentumVelocity P H)) =
    Matrix.trace (rho * symmetryMomentumVelocity P H)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
    (symmetryMomentumVelocity_hermitian hP hH).eq, Matrix.trace_mul_comm]

theorem fixedMomentumResponse_add_observable
    (rho A B H : Operator ι) :
    fixedMomentumResponse rho (A + B) H =
      fixedMomentumResponse rho A H + fixedMomentumResponse rho B H := by
  change Matrix.trace (rho * symmetryMomentumVelocity (A + B) H) =
    Matrix.trace (rho * symmetryMomentumVelocity A H) +
      Matrix.trace (rho * symmetryMomentumVelocity B H)
  have split : (A + B) * H - H * (A + B) = (A * H - H * A) + (B * H - H * B) := by
    noncomm_ring
  unfold symmetryMomentumVelocity
  rw [split, smul_add, Matrix.mul_add, Matrix.trace_add]

theorem fixedMomentumResponse_balance_of_commute
    (rho localP incidentP H : Operator ι) (h : Commute (localP + incidentP) H) :
    fixedMomentumResponse rho localP H = -fixedMomentumResponse rho incidentP H := by
  have hzero : fixedMomentumResponse rho (localP + incidentP) H = 0 := by
    change Matrix.trace (rho * symmetryMomentumVelocity (localP + incidentP) H) = 0
    simp [symmetryMomentumVelocity, h.eq]
  rw [fixedMomentumResponse_add_observable] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem fixedMomentumResponse_three_parts {L R : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (rho P : Operator (L × R)) (HL : Operator L) (HR : Operator R) :
    fixedMomentumResponse rho P (rectangularEffectiveGenerator HL HR) =
      fixedMomentumResponse rho P (rectangularLeftGenerator (R := R) HL) +
      fixedMomentumResponse rho P (rectangularRightGenerator (L := L) HR) +
      fixedMomentumResponse rho P (rectangularRelativeGenerator HL HR) := by
  rw [rectangularEffectiveGenerator_decomposition, map_add, map_add]

theorem fixedMomentumResponse_relative_scalar {L R : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (rho P : Operator (L × R)) (HL : Operator L) (HR : Operator R) :
    fixedMomentumResponse rho P (rectangularRelativeGenerator HL HR) = 0 := by
  change Matrix.trace (rho * symmetryMomentumVelocity P
    (rectangularRelativeGenerator HL HR)) = 0
  simp [symmetryMomentumVelocity, rectangularRelativeGenerator]

/-- With several sectors, differences of their scalar generators can enter
through off-diagonal entries of the momentum operator. -/
theorem symmetryMomentumVelocity_diagonal_apply [DecidableEq ι]
    (P : Operator ι) (h : ι → ℂ) (i j : ι) :
    symmetryMomentumVelocity P (Matrix.diagonal h) i j =
      Complex.I * (h j - h i) * P i j := by
  classical
  simp only [symmetryMomentumVelocity, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- If the three scalar factorizations have been derived independently, the
response contracts with precisely those scalars. -/
theorem fixedMomentumResponse_scalar_contraction
    (rho P Hleft Hright Hrelative H3 H2 H1 : Operator ι) (g3 g2 g1 : ℝ)
    (h3 : Hleft = (g3 : ℂ) • H3) (h2 : Hright = (g2 : ℂ) • H2)
    (h1 : Hrelative = (g1 : ℂ) • H1) :
    fixedMomentumResponse rho P (Hleft + Hright + Hrelative) =
      (g3 : ℂ) * fixedMomentumResponse rho P H3 +
      (g2 : ℂ) * fixedMomentumResponse rho P H2 +
      (g1 : ℂ) * fixedMomentumResponse rho P H1 := by
  simp [h3, h2, h1]

end Response

section PureCorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pureCornerTangent_supported
    (H C : Operator ι) (hC : C * C = C) :
    C * symmetryMomentumVelocity H C + symmetryMomentumVelocity H C * C =
      symmetryMomentumVelocity H C := by
  rw [symmetryMomentumVelocity, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1
  calc
    C * (H * C - C * H) + (H * C - C * H) * C =
        H * (C * C) - (C * C) * H := by noncomm_ring
    _ = H * C - C * H := by rw [hC]

theorem pureCorner_symmetricLogarithmicDerivative
    (H C : Operator ι) (hC : C * C = C) :
    (1 / 2 : ℂ) •
      (C * ((2 : ℂ) • symmetryMomentumVelocity H C) +
        ((2 : ℂ) • symmetryMomentumVelocity H C) * C) =
      symmetryMomentumVelocity H C := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    pureCornerTangent_supported H C hC, smul_smul]
  norm_num

omit [DecidableEq ι] in
private theorem trace_tangentPair (C D E : Operator ι) (hD : C * D + D * C = D) :
    Matrix.trace (C * (D * E + E * D)) = Matrix.trace (D * E) := by
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_cycle' C E D,
    ← mul_assoc, ← mul_assoc, ← Matrix.trace_add, ← Matrix.add_mul, hD]

/-- The symmetric-logarithmic-derivative pairing is four times the quadratic
overlap pairing on the pure corner. -/
theorem pureCorner_quantumFisher_eq_four_bures
    (H K C : Operator ι) (hC : C * C = C) :
    let D := symmetryMomentumVelocity H C
    let E := symmetryMomentumVelocity K C
    let L := (2 : ℂ) • D
    let N := (2 : ℂ) • E
    (1 / 2 : ℂ) * Matrix.trace (C * (L * N + N * L)) =
      4 * ((1 / 2 : ℂ) * Matrix.trace (D * E)) := by
  intro D E L N
  have hD : C * D + D * C = D := pureCornerTangent_supported H C hC
  dsimp only [L, N]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, Matrix.trace_smul,
    smul_eq_mul]
  rw [trace_tangentPair C D E hD]
  ring

end PureCorner













end
end BoundaryV2
