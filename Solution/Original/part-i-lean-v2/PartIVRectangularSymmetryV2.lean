module
public import PartIVMiddleBicommutantV2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
@[expose] public section

/-!
# Part IV: complete rectangular-sector symmetry

This module proves the intrinsic symmetry statement for a complete rectangular
sector.  The two-sided unitary action preserves the Hilbert--Schmidt pairing,
its full kernel is the common diagonal scalar unitary, and quotienting by that
kernel gives the faithful action on the sector.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise

variable {L R : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

def rectangularAction
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ)
    (X : Matrix L R ℂ) : Matrix L R ℂ :=
  (G_L : Matrix L L ℂ) * X * (G_R : Matrix R R ℂ)ᴴ

def rectangularHilbertSchmidtPair
    (X Y : Matrix L R ℂ) : ℂ :=
  Matrix.trace (Xᴴ * Y)

theorem rectangularAction_single_apply
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ)
    (i a : L) (j b : R) :
    rectangularAction G_L G_R (Matrix.single i j 1) a b =
      G_L a i * star (G_R b j) := by
  rw [rectangularAction, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
    simp [Matrix.conjTranspose_apply]
  · intro k hkj
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j a k hkj
      (G_L : Matrix L L ℂ)]
    simp

theorem rectangularAction_hilbertSchmidt
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ)
    (X Y : Matrix L R ℂ) :
    rectangularHilbertSchmidtPair
        (rectangularAction G_L G_R X)
        (rectangularAction G_L G_R Y) =
      rectangularHilbertSchmidtPair X Y := by
  have hLeft :
      (G_L : Matrix L L ℂ)ᴴ * (G_L : Matrix L L ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self G_L
  have hRight :
      (G_R : Matrix R R ℂ)ᴴ * (G_R : Matrix R R ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self G_R
  calc
    rectangularHilbertSchmidtPair
        (rectangularAction G_L G_R X)
        (rectangularAction G_L G_R Y) =
        Matrix.trace
          ((G_R : Matrix R R ℂ) *
            (Xᴴ * ((G_L : Matrix L L ℂ)ᴴ *
              (G_L : Matrix L L ℂ)) * Y) *
            (G_R : Matrix R R ℂ)ᴴ) := by
              simp only [rectangularHilbertSchmidtPair, rectangularAction,
                Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Matrix.trace
        ((G_R : Matrix R R ℂ) * (Xᴴ * Y) *
          (G_R : Matrix R R ℂ)ᴴ) := by
            rw [hLeft]
            simp only [Matrix.mul_one]
    _ =
        Matrix.trace
          (((Xᴴ * Y) * (G_R : Matrix R R ℂ)ᴴ) *
            (G_R : Matrix R R ℂ)) := by
              rw [Matrix.mul_assoc]
              exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Xᴴ * Y) := by
      rw [Matrix.mul_assoc, hRight, Matrix.mul_one]

theorem rectangularAction_one (X : Matrix L R ℂ) :
    rectangularAction (1 : Matrix.unitaryGroup L ℂ)
      (1 : Matrix.unitaryGroup R ℂ) X = X := by
  simp [rectangularAction, Matrix.one_mul, Matrix.mul_one]

theorem rectangularAction_mul
    (G_L H_L : Matrix.unitaryGroup L ℂ)
    (G_R H_R : Matrix.unitaryGroup R ℂ)
    (X : Matrix L R ℂ) :
    rectangularAction (G_L * H_L) (G_R * H_R) X =
      rectangularAction G_L G_R (rectangularAction H_L H_R X) := by
  simp only [rectangularAction, Matrix.UnitaryGroup.mul_val,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

def rectangularActionLinearMap
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ) :
    Matrix L R ℂ →ₗ[ℂ] Matrix L R ℂ where
  toFun := rectangularAction G_L G_R
  map_add' := by
    intro X Y
    simp [rectangularAction, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro a X
    simp [rectangularAction, Matrix.mul_smul, Matrix.smul_mul]

def rectangularActionLinearEquiv
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ) :
    Matrix L R ℂ ≃ₗ[ℂ] Matrix L R ℂ :=
  { rectangularActionLinearMap G_L G_R with
    invFun := rectangularAction G_L⁻¹ G_R⁻¹
    left_inv := by
      intro X
      calc
        rectangularAction G_L⁻¹ G_R⁻¹ (rectangularAction G_L G_R X) =
            rectangularAction (G_L⁻¹ * G_L) (G_R⁻¹ * G_R) X :=
          (rectangularAction_mul G_L⁻¹ G_L G_R⁻¹ G_R X).symm
        _ = X := by simp [rectangularAction_one]
    right_inv := by
      intro X
      calc
        rectangularAction G_L G_R (rectangularAction G_L⁻¹ G_R⁻¹ X) =
            rectangularAction (G_L * G_L⁻¹) (G_R * G_R⁻¹) X :=
          (rectangularAction_mul G_L G_L⁻¹ G_R G_R⁻¹ X).symm
        _ = X := by simp [rectangularAction_one] }

def rectangularRepresentation :
    (Matrix.unitaryGroup L ℂ × Matrix.unitaryGroup R ℂ) →*
      (Matrix L R ℂ ≃ₗ[ℂ] Matrix L R ℂ) where
  toFun G := rectangularActionLinearEquiv G.1 G.2
  map_one' := by
    apply LinearEquiv.ext
    intro X
    exact rectangularAction_one X
  map_mul' := by
    intro G H
    apply LinearEquiv.ext
    intro X
    exact rectangularAction_mul G.1 H.1 G.2 H.2 X

theorem rectangularRepresentation_eq_one_iff
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ) :
    rectangularRepresentation (G_L, G_R) = 1 ↔
      ∀ X : Matrix L R ℂ, rectangularAction G_L G_R X = X := by
  constructor
  · intro h X
    have hX := DFunLike.congr_fun h X
    exact hX
  · intro h
    apply LinearEquiv.ext
    exact h

theorem rectangularAction_fixed_iff_diagonalScalar
    [Nonempty L] [Nonempty R]
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ) :
    (∀ X : Matrix L R ℂ, rectangularAction G_L G_R X = X) ↔
      ∃ z : ℂ,
        star z * z = 1 ∧
        (G_L : Matrix L L ℂ) = z • (1 : Matrix L L ℂ) ∧
        (G_R : Matrix R R ℂ) = z • (1 : Matrix R R ℂ) := by
  constructor
  · intro hfixed
    let i₀ : L := Classical.choice (inferInstance : Nonempty L)
    let j₀ : R := Classical.choice (inferInstance : Nonempty R)
    have hdiagonal (i : L) (j : R) :
        G_L i i * star (G_R j j) = 1 := by
      have h := congrArg (fun X : Matrix L R ℂ => X i j)
        (hfixed (Matrix.single i j 1))
      rw [rectangularAction_single_apply] at h
      simpa [Matrix.single] using h
    have hRightDiagonalNe (i : L) (j : R) : star (G_R j j) ≠ 0 := by
      intro hz
      have := hdiagonal i j
      rw [hz, mul_zero] at this
      exact zero_ne_one this
    have hLeftDiagonalNe (i : L) (j : R) : G_L i i ≠ 0 := by
      intro hz
      have := hdiagonal i j
      rw [hz, zero_mul] at this
      exact zero_ne_one this
    have hLeftOffDiagonal (a i : L) (hai : a ≠ i) : G_L a i = 0 := by
      have h := congrArg (fun X : Matrix L R ℂ => X a j₀)
        (hfixed (Matrix.single i j₀ 1))
      rw [rectangularAction_single_apply] at h
      have hproduct : G_L a i * star (G_R j₀ j₀) = 0 := by
        calc
          G_L a i * star (G_R j₀ j₀) =
              Matrix.single i j₀ 1 a j₀ := h
          _ = 0 := by simp [Matrix.single, Ne.symm hai]
      exact (mul_eq_zero.mp hproduct).resolve_right
        (hRightDiagonalNe i j₀)
    have hRightOffDiagonal (b j : R) (hbj : b ≠ j) : G_R b j = 0 := by
      have h := congrArg (fun X : Matrix L R ℂ => X i₀ b)
        (hfixed (Matrix.single i₀ j 1))
      rw [rectangularAction_single_apply] at h
      have hproduct : G_L i₀ i₀ * star (G_R b j) = 0 := by
        calc
          G_L i₀ i₀ * star (G_R b j) =
              Matrix.single i₀ j 1 i₀ b := h
          _ = 0 := by simp [Matrix.single, Ne.symm hbj]
      have hstar : star (G_R b j) = 0 :=
        (mul_eq_zero.mp hproduct).resolve_left
          (hLeftDiagonalNe i₀ j)
      apply star_injective
      simpa using hstar
    let z : ℂ := G_L i₀ i₀
    have hLeftDiagonal (i : L) : G_L i i = z := by
      apply mul_right_cancel₀ (hRightDiagonalNe i₀ j₀)
      exact (hdiagonal i j₀).trans (hdiagonal i₀ j₀).symm
    have hUnitEntry := congrArg
      (fun M : Matrix L L ℂ => M i₀ i₀)
      (Matrix.UnitaryGroup.star_mul_self G_L)
    rw [Matrix.mul_apply] at hUnitEntry
    have hUnit : star z * z = 1 := by
      rw [Fintype.sum_eq_single i₀] at hUnitEntry
      · simpa [z, Matrix.conjTranspose_apply] using hUnitEntry
      · intro i hi
        rw [hLeftOffDiagonal i i₀ hi]
        simp
    have hStarZNe : star z ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hUnit
      exact zero_ne_one hUnit
    have hRightDiagonal (j : R) : G_R j j = z := by
      have hstar := congrArg star (hdiagonal i₀ j)
      have hleft : star z * G_R j j = 1 := by
        simpa [z] using hstar
      apply mul_left_cancel₀ hStarZNe
      exact hleft.trans hUnit.symm
    have hGL : (G_L : Matrix L L ℂ) = z • (1 : Matrix L L ℂ) := by
      ext a i
      by_cases hai : a = i
      · subst a
        simp [hLeftDiagonal]
      · rw [hLeftOffDiagonal a i hai]
        simp [hai]
    have hGR : (G_R : Matrix R R ℂ) = z • (1 : Matrix R R ℂ) := by
      ext b j
      by_cases hbj : b = j
      · subst b
        simp [hRightDiagonal]
      · rw [hRightOffDiagonal b j hbj]
        simp [hbj]
    exact ⟨z, hUnit, hGL, hGR⟩
  · rintro ⟨z, hUnit, hGL, hGR⟩ X
    rw [rectangularAction, hGL, hGR, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, hUnit, one_smul]

theorem mem_ker_rectangularRepresentation_iff
    [Nonempty L] [Nonempty R]
    (G_L : Matrix.unitaryGroup L ℂ)
    (G_R : Matrix.unitaryGroup R ℂ) :
    (G_L, G_R) ∈ MonoidHom.ker rectangularRepresentation ↔
      ∃ z : ℂ,
        star z * z = 1 ∧
        (G_L : Matrix L L ℂ) = z • (1 : Matrix L L ℂ) ∧
        (G_R : Matrix R R ℂ) = z • (1 : Matrix R R ℂ) := by
  change rectangularRepresentation (G_L, G_R) = 1 ↔ _
  rw [rectangularRepresentation_eq_one_iff,
    rectangularAction_fixed_iff_diagonalScalar]

theorem coe_ker_rectangularRepresentation_eq_diagonalScalar
    [Nonempty L] [Nonempty R] :
    (↑(MonoidHom.ker (rectangularRepresentation (L := L) (R := R))) :
        Set (Matrix.unitaryGroup L ℂ × Matrix.unitaryGroup R ℂ)) =
      {G | ∃ z : ℂ,
        star z * z = 1 ∧
        (G.1 : Matrix L L ℂ) = z • (1 : Matrix L L ℂ) ∧
        (G.2 : Matrix R R ℂ) = z • (1 : Matrix R R ℂ)} := by
  ext G
  exact mem_ker_rectangularRepresentation_iff G.1 G.2

noncomputable def rectangularFaithfulQuotientEquivRange :
    ((Matrix.unitaryGroup L ℂ × Matrix.unitaryGroup R ℂ) ⧸
        MonoidHom.ker (rectangularRepresentation (L := L) (R := R))) ≃*
      MonoidHom.range (rectangularRepresentation (L := L) (R := R)) :=
  QuotientGroup.quotientKerEquivRange
    (rectangularRepresentation (L := L) (R := R))

theorem rectangularIntertwiner_all_iff_commonScalar
    [Nonempty L] [Nonempty R]
    (H_L : Matrix L L ℂ)
    (H_R : Matrix R R ℂ) :
    (∀ X : Matrix L R ℂ, H_L * X = X * H_R) ↔
      ∃ θ : ℂ,
        H_L = θ • (1 : Matrix L L ℂ) ∧
        H_R = θ • (1 : Matrix R R ℂ) := by
  constructor
  · intro hintertwines
    let i₀ : L := Classical.choice (inferInstance : Nonempty L)
    let j₀ : R := Classical.choice (inferInstance : Nonempty R)
    have hLeftOffDiagonal (a i : L) (hai : a ≠ i) : H_L a i = 0 := by
      have h := congrArg (fun X : Matrix L R ℂ => X a j₀)
        (hintertwines (Matrix.single i j₀ (1 : ℂ)))
      simpa [Matrix.mul_apply, Matrix.single, hai, Ne.symm hai] using h
    have hRightOffDiagonal (j b : R) (hjb : j ≠ b) : H_R j b = 0 := by
      have h := congrArg (fun X : Matrix L R ℂ => X i₀ b)
        (hintertwines (Matrix.single i₀ j (1 : ℂ)))
      symm
      simpa [Matrix.mul_apply, Matrix.single, hjb, Ne.symm hjb] using h
    have hDiagonal (i : L) (j : R) : H_L i i = H_R j j := by
      have h := congrArg (fun X : Matrix L R ℂ => X i j)
        (hintertwines (Matrix.single i j (1 : ℂ)))
      simpa [Matrix.mul_apply, Matrix.single] using h
    let θ : ℂ := H_L i₀ i₀
    have hLeftDiagonal (i : L) : H_L i i = θ := by
      exact (hDiagonal i j₀).trans (hDiagonal i₀ j₀).symm
    have hRightDiagonal (j : R) : H_R j j = θ := by
      exact (hDiagonal i₀ j).symm
    refine ⟨θ, ?_, ?_⟩
    · ext a i
      by_cases hai : a = i
      · subst a
        simp [hLeftDiagonal]
      · rw [hLeftOffDiagonal a i hai]
        simp [hai]
    · ext j b
      by_cases hjb : j = b
      · subst j
        simp [hRightDiagonal]
      · rw [hRightOffDiagonal j b hjb]
        simp [hjb]
  · rintro ⟨θ, rfl, rfl⟩ X
    simp [Matrix.smul_mul, Matrix.mul_smul]

def rectangularInfinitesimalAction
    (H_L : Matrix L L ℂ)
    (H_R : Matrix R R ℂ)
    (X : Matrix L R ℂ) : Matrix L R ℂ :=
  Complex.I • (H_L * X - X * H_R)

theorem rectangularInfinitesimalAction_eq_zero_iff
    [Nonempty L] [Nonempty R]
    (H_L : Matrix L L ℂ)
    (H_R : Matrix R R ℂ) :
    (∀ X : Matrix L R ℂ,
        rectangularInfinitesimalAction H_L H_R X = 0) ↔
      ∃ θ : ℂ,
        H_L = θ • (1 : Matrix L L ℂ) ∧
        H_R = θ • (1 : Matrix R R ℂ) := by
  rw [← rectangularIntertwiner_all_iff_commonScalar H_L H_R]
  constructor
  · intro h X
    have hzero := h X
    rw [rectangularInfinitesimalAction, smul_eq_zero] at hzero
    exact sub_eq_zero.mp (hzero.resolve_left Complex.I_ne_zero)
  · intro h X
    simp [rectangularInfinitesimalAction, h X]








end
end BoundaryV2
