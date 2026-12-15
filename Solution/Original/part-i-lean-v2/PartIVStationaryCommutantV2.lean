module
public import PartIVBosonicSpinV2
public import PartIVRectangularGeneratorsV2
public import Mathlib.Algebra.Central.Matrix
@[expose] public section

/-!
# Neutral adjoint directions on one stationary window

For the simultaneous signature and plaquette tests of IV.2(i), the
infinitesimal adjoint action is determined by an ordinary matrix commutant.
The theorem concerns the finite window. A lift through a larger represented
stationary symmetry group is a separate condition.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

def windowAdjointGenerator (H : BoundaryMatrix) : BoundaryDefect :=
  twoSided H 1 - twoSided 1 H

theorem windowAdjointGenerator_apply (H X : BoundaryMatrix) :
    act (windowAdjointGenerator H) X = H * X - X * H := by
  have h (A B : BoundaryDefect) : act (A - B) X = act A X - act B X := by
    ext i j
    simp [act, Matrix.sub_mulVec]
  rw [windowAdjointGenerator, h, act_twoSided, act_twoSided, Matrix.mul_one,
    Matrix.one_mul]

private theorem boundaryAct_ext {S T : BoundaryDefect}
    (h : ∀ X, act S X = act T X) : S = T := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simpa only [act_boundaryMatrixUnit_entry] using congrArg
    (fun X : BoundaryMatrix => X a b) (h (E c d))

section Corners

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Commutation with a complete pair of two-sided signature resolutions
is equivalent to commutation with both sets of ordinary projectors. -/
theorem windowAdjointGenerator_commutes_corners_iff
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (hL : PL.support = 1) (hR : PR.support = 1) (H : BoundaryMatrix) :
    (∀ i n, Commute (windowAdjointGenerator H) (cornerProjection PL PR i n)) ↔
      (∀ i, Commute H (PL.proj i)) ∧ (∀ n, Commute H (PR.proj n)) := by
  constructor
  · intro h
    have hproduct (i : L) (n : R) : H * (PL.proj i * PR.proj n) =
        (PL.proj i * PR.proj n) * H := by
      have hentry := congrArg (fun S : BoundaryDefect => act S (1 : BoundaryMatrix)) (h i n).eq
      simp only [act_superoperator_mul, cornerProjection_apply, windowAdjointGenerator_apply,
        Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul] at hentry
      exact sub_eq_zero.mp hentry
    constructor
    · intro i
      have hsum : H * (∑ n, PL.proj i * PR.proj n) =
          (∑ n, PL.proj i * PR.proj n) * H := by
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun n _ => hproduct i n
      rw [← Matrix.mul_sum, PR.sum_eq, hR, Matrix.mul_one] at hsum
      exact hsum
    · intro n
      have hsum : H * (∑ i, PL.proj i * PR.proj n) =
          (∑ i, PL.proj i * PR.proj n) * H := by
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun i _ => hproduct i n
      rw [← Matrix.sum_mul, PL.sum_eq, hL, Matrix.one_mul] at hsum
      exact hsum
  · rintro ⟨hl, hr⟩ i n
    apply boundaryAct_ext
    intro X
    simp only [act_superoperator_mul, cornerProjection_apply, windowAdjointGenerator_apply,
      Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
    rw [← mul_assoc H (PL.proj i), (hl i).eq, mul_assoc, ← (hr n).eq]

end Corners

private theorem adjointAction_sub_window (W X Y : BoundaryMatrix) :
    adjointAction W (X - Y) = adjointAction W X - adjointAction W Y := by
  simp [adjointAction, Matrix.mul_sub, Matrix.sub_mul]

private theorem adjointAction_trace_window (W H : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    Matrix.trace (adjointAction W H) = Matrix.trace H := by
  rw [adjointAction, Matrix.trace_mul_comm, ← mul_assoc, hW.1, one_mul]

/-- Taking an adjoint action removes scalar generators, and the trace
rules out a nonzero scalar discrepancy under conjugation by a plaquette. -/
theorem windowAdjointGenerator_commutes_plaquette_iff
    (H W : BoundaryMatrix) (hW : IsMatrixUnitary W) :
    Commute (windowAdjointGenerator H) (barredUnitary W) ↔ Commute H W := by
  constructor
  · intro h
    have hd (Y : BoundaryMatrix) : Commute (H - adjointAction W H) Y := by
      let X := adjointAction Wᴴ Y
      have hXY : adjointAction W X = Y :=
        congrFun (adjointAction_adjoint_inverse hW).2 Y
      have he := congrArg (fun S : BoundaryDefect => act S X) h.eq
      rw [act_superoperator_mul, act_superoperator_mul, barredUnitary_apply,
        windowAdjointGenerator_apply, windowAdjointGenerator_apply, barredUnitary_apply,
        adjointAction_sub_window, adjointAction_mul_of_unitary W H X hW,
        adjointAction_mul_of_unitary W X H hW, hXY] at he
      change (H - adjointAction W H) * Y = Y * (H - adjointAction W H)
      calc
        _ = (H * Y - Y * H) - (adjointAction W H * Y - Y * adjointAction W H) +
            Y * (H - adjointAction W H) := by noncomm_ring
        _ = _ := by rw [he, sub_self, zero_add]
    have hcenter : H - adjointAction W H ∈ Subalgebra.center ℂ BoundaryMatrix :=
      Subalgebra.mem_center_iff.mpr fun Y => (hd Y).eq.symm
    obtain ⟨z, hz⟩ := (Algebra.IsCentral.mem_center_iff (K := ℂ)).mp hcenter
    have hscalar : H - adjointAction W H = z • 1 := by
      simpa [Algebra.algebraMap_eq_smul_one] using hz
    have htrace := congrArg Matrix.trace hscalar
    rw [Matrix.trace_sub, adjointAction_trace_window W H hW, sub_self, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrace
    have hz0 : z = 0 := by
      exact (mul_eq_zero.mp htrace.symm).resolve_right (by norm_num)
    have hH : H = adjointAction W H := by simpa [hz0, sub_eq_zero] using hscalar
    change H * W = W * H
    calc
      H * W = adjointAction W H * W := congrArg (· * W) hH
      _ = W * H := by rw [adjointAction, mul_assoc, hW.1, mul_one]
  · intro h
    have hH : adjointAction W H = H := by
      rw [adjointAction, ← h.eq, mul_assoc, hW.2, mul_one]
    apply boundaryAct_ext
    intro X
    rw [act_superoperator_mul, act_superoperator_mul, barredUnitary_apply,
      windowAdjointGenerator_apply, windowAdjointGenerator_apply, barredUnitary_apply,
      adjointAction_sub_window, adjointAction_mul_of_unitary W H X hW,
      adjointAction_mul_of_unitary W X H hW, hH]

section Neutral

attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

variable {L R ResolutionPair Plaquette : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The complete fixed-signature and fixed-plaquette test on a boundary
adjoint path reduces to ordinary commutation on the four-dimensional
carrier. Each resolution and each plaquette in the test comes from the
same window. -/
theorem neutralWindowAdjointPath_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → BoundaryMatrix) (hW : ∀ p, IsMatrixUnitary (W p))
    (r : ResolutionPair) (hL : ∀ q, (PL q).support = 1) (hR : ∀ q, (PR q).support = 1)
    (H : BoundaryMatrix) (hH : H.IsHermitian) :
    (∀ (ε : ℝ) A,
      A ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) →
      Commute (barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • H)))) A) ↔
      (∀ q i, Commute H ((PL q).proj i)) ∧
      (∀ q n, Commute H ((PR q).proj n)) ∧ (∀ p, Commute H (W p)) := by
  have htests :
      (∀ A ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)),
        Commute (twoSided H 1 - twoSided 1 H) A) ↔
        (∀ q i n, Commute (twoSided H 1 - twoSided 1 H)
          (cornerProjection (PL q) (PR q) i n)) ∧
        (∀ p, Commute (twoSided H 1 - twoSided 1 H) (barredUnitary (W p))) :=
    signatureNeutralAdjointGenerator_iff_tests PL PR _ r (hL r) (hR r) H hH
  rw [signatureNeutralAdjointExponential_iff PL PR _ H hH, htests]
  constructor
  · rintro ⟨hc, hw⟩
    have hcorners q := (windowAdjointGenerator_commutes_corners_iff
      (PL q) (PR q) (hL q) (hR q) H).mp (hc q)
    exact ⟨fun q => (hcorners q).1, fun q => (hcorners q).2,
      fun p => (windowAdjointGenerator_commutes_plaquette_iff H (W p) (hW p)).mp (hw p)⟩
  · rintro ⟨hleft, hright, hplaquette⟩
    exact ⟨fun q => (windowAdjointGenerator_commutes_corners_iff
      (PL q) (PR q) (hL q) (hR q) H).mpr ⟨hleft q, hright q⟩,
      fun p => (windowAdjointGenerator_commutes_plaquette_iff H (W p) (hW p)).mpr (hplaquette p)⟩

end Neutral

section Dimension

variable {κ : Type*}

/-- All the ordinary tests can be imposed at once on the real space of
Hermitian matrices. -/
def windowCommutationEquations (A : κ → BoundaryMatrix) :
    selfAdjoint BoundaryMatrix →ₗ[ℝ] (κ → BoundaryMatrix) where
  toFun H p := (H : BoundaryMatrix) * A p - A p * (H : BoundaryMatrix)
  map_add' H K := by
    funext p
    change ((H : BoundaryMatrix) + (K : BoundaryMatrix)) * A p -
      A p * ((H : BoundaryMatrix) + (K : BoundaryMatrix)) = _
    rw [Matrix.add_mul, Matrix.mul_add]
    change _ = ((H : BoundaryMatrix) * A p - A p * (H : BoundaryMatrix)) +
      ((K : BoundaryMatrix) * A p - A p * (K : BoundaryMatrix))
    abel
  map_smul' a H := by
    funext p
    change (a • (H : BoundaryMatrix)) * A p - A p * (a • (H : BoundaryMatrix)) =
      a • ((H : BoundaryMatrix) * A p - A p * (H : BoundaryMatrix))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem windowCommutationEquations_mem_ker_iff (A : κ → BoundaryMatrix)
    (H : selfAdjoint BoundaryMatrix) : H ∈ (windowCommutationEquations A).ker ↔
    ∀ p, Commute (H : BoundaryMatrix) (A p) := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun p => sub_eq_zero

def windowAdjointGeneratorLinear : selfAdjoint BoundaryMatrix →ₗ[ℝ] BoundaryDefect where
  toFun H := windowAdjointGenerator H
  map_add' H K := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [windowAdjointGenerator, twoSided, Matrix.sub_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.transpose_apply, AddSubgroup.coe_add]
    ring
  map_smul' a H := by
    have hcoe : ((a • H : selfAdjoint BoundaryMatrix) : BoundaryMatrix) =
        a • (H : BoundaryMatrix) := rfl
    ext ⟨i,j⟩ ⟨u,v⟩
    simp only [windowAdjointGenerator, hcoe, twoSided, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.transpose_apply,
      Complex.real_smul, RingHom.id_apply]
    ring

private def scalarHermitian : ℝ →ₗ[ℝ] selfAdjoint BoundaryMatrix where
  toFun a := ⟨a • (1 : BoundaryMatrix), by simp [selfAdjoint.mem_iff]⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' a b := Subtype.ext (mul_smul a b _)

private theorem scalarHermitian_injective : Function.Injective scalarHermitian := by
  intro a b he
  have h := congrArg (fun H : selfAdjoint BoundaryMatrix => ((H : BoundaryMatrix) 0 0).re) he
  simpa [scalarHermitian, Matrix.smul_apply, Complex.real_smul] using h

private def neutralScalarHermitian (A : κ → BoundaryMatrix) :
    ℝ →ₗ[ℝ] (windowCommutationEquations A).ker :=
  scalarHermitian.codRestrict _ fun a =>
    (windowCommutationEquations_mem_ker_iff A _).mpr fun p => by
      change Commute (a • (1 : BoundaryMatrix)) (A p)
      exact (Commute.one_left _).smul_left a

private theorem windowAdjointGeneratorLinear_eq_zero_iff (H : selfAdjoint BoundaryMatrix) :
    windowAdjointGeneratorLinear H = 0 ↔ ∃ a, scalarHermitian a = H := by
  constructor
  · intro hg
    have hcenter : (H : BoundaryMatrix) ∈ Subalgebra.center ℂ BoundaryMatrix := by
      apply Subalgebra.mem_center_iff.mpr
      intro X
      have he := congrArg (fun S : BoundaryDefect => act S X) hg
      change act (windowAdjointGenerator H) X = act (0 : BoundaryDefect) X at he
      rw [windowAdjointGenerator_apply] at he
      have hzero : act (0 : BoundaryDefect) X = 0 := by
        ext i j
        simp [act]
      rw [hzero] at he
      exact (sub_eq_zero.mp he).symm
    obtain ⟨z, hz⟩ := (Algebra.IsCentral.mem_center_iff (K := ℂ)).mp hcenter
    have hscalar : (H : BoundaryMatrix) = z • 1 := by
      simpa [Algebra.algebraMap_eq_smul_one] using hz
    have hentry : (H : BoundaryMatrix) 0 0 = z := by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        congrArg (fun M : BoundaryMatrix => M 0 0) hscalar
    have hreal : z.im = 0 := by
      have he := congrArg (fun M : BoundaryMatrix => (M 0 0).im)
        (selfAdjoint.mem_iff.mp H.property)
      change (star ((H : BoundaryMatrix) 0 0)).im = ((H : BoundaryMatrix) 0 0).im at he
      rw [hentry, Complex.star_def, Complex.conj_im] at he
      linarith
    refine ⟨z.re, Subtype.ext ?_⟩
    have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simp [hreal])
    rw [hscalar]
    change z.re • (1 : BoundaryMatrix) = z • 1
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, hzreal]
  · rintro ⟨a, rfl⟩
    apply boundaryAct_ext
    intro X
    change act (windowAdjointGenerator (a • 1)) X = act (0 : BoundaryDefect) X
    rw [windowAdjointGenerator_apply, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      sub_self]
    ext i j
    simp [act]

/-- The represented adjoint generators that pass the ordinary commutation
tests, with the common scalar removed by taking the image of the action. -/
def neutralWindowGenerators (A : κ → BoundaryMatrix) :
    Submodule ℝ BoundaryDefect :=
  LinearMap.range (windowAdjointGeneratorLinear.comp (windowCommutationEquations A).ker.subtype)

/-- A four-dimensional window has sixteen real Hermitian coordinates.
The equations cost their rank and the adjoint action loses one scalar. -/
theorem neutralWindowGenerators_finrank (A : κ → BoundaryMatrix) :
    Module.finrank ℝ (neutralWindowGenerators A) +
      Module.finrank ℝ (windowCommutationEquations A).range = 15 := by
  let F := windowAdjointGeneratorLinear.comp (windowCommutationEquations A).ker.subtype
  have hker : F.ker = (neutralScalarHermitian A).range := by
    ext H
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change windowAdjointGeneratorLinear H.val = 0 ↔ ∃ a, neutralScalarHermitian A a = H
    rw [windowAdjointGeneratorLinear_eq_zero_iff]
    exact exists_congr fun _ => ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
  have hinj : Function.Injective (neutralScalarHermitian A) := by
    intro a b h
    exact scalarHermitian_injective (congrArg Subtype.val h)
  have hdim := F.finrank_range_add_finrank_ker
  change Module.finrank ℝ (neutralWindowGenerators A) + Module.finrank ℝ F.ker = _ at hdim
  rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_self] at hdim
  have hA := (windowCommutationEquations A).finrank_range_add_finrank_ker
  rw [finrank_selfAdjoint_matrix, Fintype.card_fin] at hA
  omega

private def hermitianDiagonal : (Fin 4 → ℝ) →ₗ[ℝ] selfAdjoint BoundaryMatrix where
  toFun d := ⟨Matrix.diagonal fun i => (d i : ℂ), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal (d i)⟩
  map_add' d e := by
    apply Subtype.ext
    change Matrix.diagonal (fun i => ((d i + e i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) + Matrix.diagonal (fun i => (e i : ℂ))
    simp only [Complex.ofReal_add, Matrix.diagonal_add]
  map_smul' a d := by
    apply Subtype.ext
    change Matrix.diagonal (fun i => ((a * d i : ℝ) : ℂ)) =
      a • Matrix.diagonal (fun i => (d i : ℂ))
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [Complex.real_smul]

/-- A separating diagonal collection leaves four independent ordinary
diagonal directions, of which the common scalar disappears under adjunction. -/
theorem neutralWindowGenerators_finrank_of_separating_diagonal
    (A : κ → BoundaryMatrix)
    (hdiag : ∀ p, A p = Matrix.diagonal (fun a => A p a a))
    (hsep : ∀ i j : Fin 4, i ≠ j → ∃ p, A p i i ≠ A p j j) :
    Module.finrank ℝ (neutralWindowGenerators A) = 3 := by
  have hker : (windowCommutationEquations A).ker = hermitianDiagonal.range := by
    ext H
    rw [windowCommutationEquations_mem_ker_iff, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨fun i => ((H : BoundaryMatrix) i i).re, Subtype.ext ?_⟩
      change Matrix.diagonal (fun i => (((H : BoundaryMatrix) i i).re : ℂ)) = H.val
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        have he := congrArg (fun M : BoundaryMatrix => (M i i).im)
          (selfAdjoint.mem_iff.mp H.prop)
        change (star ((H : BoundaryMatrix) i i)).im = ((H : BoundaryMatrix) i i).im at he
        rw [Complex.star_def, Complex.conj_im] at he
        apply Complex.ext
        · rfl
        · simp only [Complex.ofReal_im]
          linarith
      · rw [Matrix.diagonal_apply_ne _ hij]
        obtain ⟨p, hp⟩ := hsep i j hij
        have he := congrArg (fun M : BoundaryMatrix => M i j) (h p).eq
        rw [hdiag p] at he
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
        by_contra hn
        exact hp (mul_right_cancel₀ (Ne.symm hn) (he.symm.trans (mul_comm _ _)))
    · rintro ⟨d, rfl⟩ p
      change Commute (Matrix.diagonal (fun i => (d i : ℂ))) (A p)
      rw [hdiag p]
      change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
      exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  have hinj : Function.Injective hermitianDiagonal := by
    intro d e h
    funext i
    have he := congrArg (fun M : selfAdjoint BoundaryMatrix => ((M : BoundaryMatrix) i i).re) h
    simpa [hermitianDiagonal] using he
  have hk : Module.finrank ℝ (windowCommutationEquations A).ker = 4 := by
    rw [hker, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hA := (windowCommutationEquations A).finrank_range_add_finrank_ker
  rw [hk, finrank_selfAdjoint_matrix, Fintype.card_fin] at hA
  have h := neutralWindowGenerators_finrank A
  omega

end Dimension

section SignatureDimension

attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

variable {L R ResolutionPair Plaquette : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

def windowSignatureTests
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → BoundaryMatrix) :
    ((ResolutionPair × L) ⊕ ((ResolutionPair × R) ⊕ Plaquette)) → BoundaryMatrix
  | .inl (q, i) => (PL q).proj i
  | .inr (.inl (q, n)) => (PR q).proj n
  | .inr (.inr p) => W p

/-- The image used in the dimension formula consists exactly of the
generators of window adjoint paths that pass the complete neutral test. -/
theorem neutralWindowGenerators_mem_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → BoundaryMatrix) (hW : ∀ p, IsMatrixUnitary (W p))
    (r : ResolutionPair) (hL : ∀ q, (PL q).support = 1) (hR : ∀ q, (PR q).support = 1)
    (D : BoundaryDefect) :
    D ∈ neutralWindowGenerators (windowSignatureTests PL PR W) ↔
      ∃ H : selfAdjoint BoundaryMatrix, windowAdjointGenerator H = D ∧
        ∀ (ε : ℝ) A,
          A ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) →
          Commute (barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • (H : BoundaryMatrix))))) A := by
  have hiff (H : selfAdjoint BoundaryMatrix) :
      H ∈ (windowCommutationEquations (windowSignatureTests PL PR W)).ker ↔
        ∀ (ε : ℝ) A,
          A ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) →
          Commute (barredUnitary (NormedSpace.exp ((ε : ℂ) • (Complex.I • (H : BoundaryMatrix))))) A := by
    rw [windowCommutationEquations_mem_ker_iff,
      neutralWindowAdjointPath_iff PL PR W hW r hL hR H (selfAdjoint.mem_iff.mp H.prop)]
    constructor
    · intro h
      exact ⟨fun q i => h (.inl (q, i)), fun q n => h (.inr (.inl (q, n))),
        fun p => h (.inr (.inr p))⟩
    · rintro ⟨hl, hr, hw⟩ (⟨q, i⟩ | ⟨q, n⟩ | p)
      · exact hl q i
      · exact hr q n
      · exact hw p
  rw [neutralWindowGenerators, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨H, hH⟩, hD⟩
    exact ⟨H, hD, (hiff H).mp hH⟩
  · rintro ⟨H, hD, hpath⟩
    exact ⟨⟨H, (hiff H).mpr hpath⟩, hD⟩

end SignatureDimension

/-- A stationary boundary action that preserves the rooted spatial
projector cannot rotate its temporal line into a spatial one. In
particular it has no such mixing on a marked right plane that includes
both of those lines. -/
theorem rootedSpatial_commute_no_temporal_mixing
    (G : BoundaryMatrix) (hG : Commute G rootedSpatialProjector) (i : Fin 4) (hi : i ≠ 0) :
    G 0 i = 0 ∧ G i 0 = 0 := by
  have h₁ := congrArg (fun M : BoundaryMatrix => M 0 i) hG.eq
  have h₂ := congrArg (fun M : BoundaryMatrix => M i 0) hG.eq
  constructor
  · simpa [rootedSpatialProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hi] using h₁
  · simpa [rootedSpatialProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hi] using h₂.symm









end
end BoundaryV2
