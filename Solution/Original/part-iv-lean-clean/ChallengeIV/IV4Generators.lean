module
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix BigOperators
abbrev FusionWord (C : Type*) (n : ℕ) := Fin n → C

theorem fusionWord_card (C : Type*) [Fintype C] (n : ℕ) :
    Fintype.card (FusionWord C n) = Fintype.card C ^ n := by
  simp [FusionWord]

theorem fusionWord_finite (C : Type*) [Fintype C] (n : ℕ) :
    Finite (FusionWord C n) := by
  infer_instance

/-- Orientation reversal reverses the order of the fusion word and applies
the simple-sector adjoint to every factor. -/
def reverseFusionWord {C : Type*} {n : ℕ}
    (dagger : C → C) (w : FusionWord C n) : FusionWord C n :=
  fun r => dagger (w r.rev)

theorem reverseFusionWord_involutive {C : Type*} {n : ℕ}
    (dagger : C → C) (hdagger : Function.Involutive dagger)
    (w : FusionWord C n) :
    reverseFusionWord dagger (reverseFusionWord dagger w) = w := by
  funext r
  simp only [reverseFusionWord, Fin.rev_rev]
  exact hdagger (w r)

/-! ## IV.4(iii) · Generator response -/

/-- Infinitesimal two-sided response of one rectangular defect matrix. -/
def generatorDifference {L R : Type*} [Fintype L] [Fintype R]
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) (X : Matrix L R ℂ) :
    Matrix L R ℂ :=
  HL * X - X * HR

/-- The squared Hilbert--Schmidt norm, written entrywise so no matrix norm
convention is imported. -/
def hilbertSchmidtNormSq {L R : Type*} [Fintype L] [Fintype R]
    (A : Matrix L R ℂ) : ℝ :=
  ∑ i, ∑ n, Complex.normSq (A i n)

theorem hilbertSchmidtNormSq_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (A : Matrix L R ℂ) : 0 ≤ hilbertSchmidtNormSq A := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hilbertSchmidtNormSq_eq_zero_iff {L R : Type*}
    [Fintype L] [Fintype R]
    (A : Matrix L R ℂ) : hilbertSchmidtNormSq A = 0 ↔ A = 0 := by
  classical
  rw [hilbertSchmidtNormSq, Finset.sum_eq_zero_iff_of_nonneg]
  constructor
  · intro h
    ext i n
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hi
    have hin := hi n (Finset.mem_univ n)
    exact Complex.normSq_eq_zero.mp hin
    · intro q _
      exact Complex.normSq_nonneg _
  · intro h i _
    subst A
    simp
  · intro i _
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The nonnegative quadratic response of a finite defect family. -/
def generatorResponse {κ L R : Type*}
    [Fintype κ] [Fintype L] [Fintype R]
    (X : κ → Matrix L R ℂ)
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) : ℝ :=
  ∑ s, hilbertSchmidtNormSq (generatorDifference HL HR (X s))

theorem generatorDifference_common_scalar {L R : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ)
    (X : Matrix L R ℂ) (a : ℂ) :
    generatorDifference (HL + a • 1) (HR + a • 1) X =
      generatorDifference HL HR X := by
  simp [generatorDifference, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul]

theorem generatorResponse_common_scalar {κ L R : Type*}
    [Fintype κ] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (X : κ → Matrix L R ℂ)
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) (a : ℂ) :
    generatorResponse X (HL + a • 1) (HR + a • 1) =
      generatorResponse X HL HR := by
  simp only [generatorResponse, generatorDifference_common_scalar]

theorem generatorResponse_nonneg {κ L R : Type*}
    [Fintype κ] [Fintype L] [Fintype R]
    (X : κ → Matrix L R ℂ)
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) :
    0 ≤ generatorResponse X HL HR := by
  exact Finset.sum_nonneg fun _ _ => hilbertSchmidtNormSq_nonneg _

theorem generatorResponse_eq_zero_iff {κ L R : Type*}
    [Fintype κ] [Fintype L] [Fintype R]
    (X : κ → Matrix L R ℂ)
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) :
    generatorResponse X HL HR = 0 ↔
      ∀ s, HL * X s = X s * HR := by
  classical
  rw [generatorResponse, Finset.sum_eq_zero_iff_of_nonneg]
  constructor
  · intro h s
    have hs := h s (Finset.mem_univ s)
    rw [hilbertSchmidtNormSq_eq_zero_iff] at hs
    simpa [generatorDifference, sub_eq_zero] using hs
  · intro h s _
    simp [generatorDifference, h s, hilbertSchmidtNormSq]
  · intro s _
    exact hilbertSchmidtNormSq_nonneg _


end
end ChallengeIV
