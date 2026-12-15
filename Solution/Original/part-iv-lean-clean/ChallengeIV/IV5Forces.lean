module
public import ChallengeIV.IV2Generators
public import ChallengeIV.IV3Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix BigOperators Kronecker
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


end
end ChallengeIV
