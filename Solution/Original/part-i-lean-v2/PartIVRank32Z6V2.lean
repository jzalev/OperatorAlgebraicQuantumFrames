module
public import PartIVRank32SymmetryV2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
@[expose] public section

/-!
# Part IV: exact rank-(3,2) faithful quotient

This module derives the finite kernel and the faithful group identification for
the complete rank-(3,2) rectangular corner.  The covering homomorphism from
`SU(3) × SU(2) × U(1)` is proved surjective onto
`(U(3) × U(2)) / U(1)_diag`.  Its kernel is exactly
`(ζ^2 I₃, ζ^3 I₂, ζ)` with `ζ^6 = 1`, hence is cyclic of cardinality six and
is multiplicatively equivalent to `ZMod 6`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix ComplexOrder Pointwise

theorem unitaryComplex_norm (x : unitary ℂ) : ‖(x : ℂ)‖ = 1 := by
  have h := congrArg norm x.property.1
  simp only [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg (x : ℂ)]

theorem exists_unitaryComplex_sq_eq (x : unitary ℂ) :
    ∃ z : unitary ℂ, z ^ 2 = x := by
  obtain ⟨z, hz⟩ :=
    IsAlgClosed.exists_pow_nat_eq (x : ℂ) (n := 2) (by norm_num)
  have hnormpow : ‖z‖ ^ 2 = 1 := by
    calc
      ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
      _ = ‖(x : ℂ)‖ := congrArg norm hz
      _ = 1 := unitaryComplex_norm x
  have hnorm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z]
  have hunit : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self]
    simpa [hnorm] using (Complex.conj_mul' z)
  refine ⟨⟨z, hunit⟩, ?_⟩
  apply Subtype.ext
  simpa using hz

theorem exists_unitaryComplex_cube_eq (x : unitary ℂ) :
    ∃ z : unitary ℂ, z ^ 3 = x := by
  obtain ⟨z, hz⟩ :=
    IsAlgClosed.exists_pow_nat_eq (x : ℂ) (n := 3) (by norm_num)
  have hnormpow : ‖z‖ ^ 3 = 1 := by
    calc
      ‖z‖ ^ 3 = ‖z ^ 3‖ := (norm_pow z 3).symm
      _ = ‖(x : ℂ)‖ := congrArg norm hz
      _ = 1 := unitaryComplex_norm x
  have hnorm : ‖z‖ = 1 := by
    apply (show Odd 3 by decide).strictMono_pow.injective
    simpa using hnormpow
  have hunit : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self]
    simpa [hnorm] using (Complex.conj_mul' z)
  refine ⟨⟨z, hunit⟩, ?_⟩
  apply Subtype.ext
  simpa using hz

def specialUnitaryInclusion (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.specialUnitaryGroup n ℂ →* Matrix.unitaryGroup n ℂ where
  toFun A := ⟨A.1, A.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def scalarUnitaryMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    unitary ℂ →* Matrix.unitaryGroup n ℂ where
  toFun z := ⟨(z : ℂ) • (1 : Matrix n n ℂ), by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mem_unitary]
    rw [Pi.mem_unitary_iff]
    intro i
    exact z.property⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' z w := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j <;>
      simp [hij, mul_comm]

abbrev Rank32CoverGroup :=
  (Matrix.specialUnitaryGroup (Fin 3) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) × unitary ℂ

def rank32CoverPair :
    Rank32CoverGroup →*
      (Matrix.unitaryGroup (Fin 3) ℂ ×
        Matrix.unitaryGroup (Fin 2) ℂ) where
  toFun g :=
    (scalarUnitaryMatrix (Fin 3) g.2 * specialUnitaryInclusion (Fin 3) g.1.1,
      specialUnitaryInclusion (Fin 2) g.1.2)
  map_one' := by simp
  map_mul' g h := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [Submonoid.coe_mul]
      change
        (((g.2 : ℂ) * (h.2 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          ((g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) *
            (h.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (((g.2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (((h.2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (h.1.1 : Matrix (Fin 3) (Fin 3) ℂ))
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        mul_smul]
      rw [smul_smul, smul_smul, mul_comm (g.2 : ℂ) (h.2 : ℂ)]
    · rfl

abbrev Rank32GaugeKernel :
    Subgroup (Matrix.unitaryGroup (Fin 3) ℂ ×
      Matrix.unitaryGroup (Fin 2) ℂ) :=
  MonoidHom.ker
    (rectangularRepresentation (L := Fin 3) (R := Fin 2))

abbrev Rank32FaithfulGroup :=
  (Matrix.unitaryGroup (Fin 3) ℂ ×
      Matrix.unitaryGroup (Fin 2) ℂ) ⧸ Rank32GaugeKernel

def rank32CoverToFaithful : Rank32CoverGroup →* Rank32FaithfulGroup :=
  (QuotientGroup.mk' Rank32GaugeKernel).comp rank32CoverPair

def unitaryDeterminant (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.unitaryGroup n ℂ →* unitary ℂ where
  toFun G := ⟨Matrix.det (G : Matrix n n ℂ),
    Matrix.det_of_mem_unitary G.property⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.det_one
  map_mul' G H := by
    apply Subtype.ext
    exact Matrix.det_mul (G : Matrix n n ℂ) (H : Matrix n n ℂ)

def phaseRemovedSpecialUnitary
    (n : Type*) [Fintype n] [DecidableEq n]
    (G : Matrix.unitaryGroup n ℂ)
    (z : unitary ℂ)
    (hz : z ^ Fintype.card n = unitaryDeterminant n G) :
    Matrix.specialUnitaryGroup n ℂ := by
  let A : Matrix.unitaryGroup n ℂ := scalarUnitaryMatrix n z⁻¹ * G
  refine ⟨(A : Matrix n n ℂ), A.property, ?_⟩
  change Matrix.det
      (((z⁻¹ : unitary ℂ) : ℂ) • (1 : Matrix n n ℂ) *
        (G : Matrix n n ℂ)) = 1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one]
  have hzval := congrArg Subtype.val hz
  change (z : ℂ) ^ Fintype.card n =
    Matrix.det (G : Matrix n n ℂ) at hzval
  rw [← hzval]
  rw [Unitary.coe_inv, inv_pow]
  have hz0 : (z : ℂ) ≠ 0 := by
    intro hzero
    have hunit := z.property.1
    simp [hzero] at hunit
  exact inv_mul_cancel₀ (pow_ne_zero _ hz0)

@[simp]
theorem phaseRemovedSpecialUnitary_val
    (n : Type*) [Fintype n] [DecidableEq n]
    (G : Matrix.unitaryGroup n ℂ)
    (z : unitary ℂ)
    (hz : z ^ Fintype.card n = unitaryDeterminant n G) :
    (phaseRemovedSpecialUnitary n G z hz : Matrix n n ℂ) =
      ((z⁻¹ : unitary ℂ) : ℂ) • (1 : Matrix n n ℂ) *
        (G : Matrix n n ℂ) := by
  unfold phaseRemovedSpecialUnitary
  rfl

theorem rank32CoverToFaithful_surjective :
    Function.Surjective rank32CoverToFaithful := by
  intro q
  obtain ⟨G, rfl⟩ := QuotientGroup.mk'_surjective Rank32GaugeKernel q
  obtain ⟨w, hw⟩ :=
    exists_unitaryComplex_sq_eq (unitaryDeterminant (Fin 2) G.2)
  obtain ⟨z, hz⟩ := exists_unitaryComplex_cube_eq
    (unitaryDeterminant (Fin 3) G.1 / w ^ 3)
  have hwz :
      (w * z) ^ Fintype.card (Fin 3) = unitaryDeterminant (Fin 3) G.1 := by
    change (w * z) ^ 3 = unitaryDeterminant (Fin 3) G.1
    rw [mul_pow, hz]
    rw [div_eq_mul_inv]
    rw [show w ^ 3 *
          (unitaryDeterminant (Fin 3) G.1 * (w ^ 3)⁻¹) =
        unitaryDeterminant (Fin 3) G.1 * (w ^ 3 * (w ^ 3)⁻¹) by ac_rfl]
    simp
  have hw2 :
      w ^ Fintype.card (Fin 2) = unitaryDeterminant (Fin 2) G.2 := by
    simpa using hw
  let A := phaseRemovedSpecialUnitary (Fin 3) G.1 (w * z) hwz
  let B := phaseRemovedSpecialUnitary (Fin 2) G.2 w hw2
  refine ⟨((A, B), z), ?_⟩
  change QuotientGroup.mk' Rank32GaugeKernel
      (rank32CoverPair ((A, B), z)) =
    QuotientGroup.mk' Rank32GaugeKernel G
  rw [QuotientGroup.mk'_eq_mk']
  let D : Matrix.unitaryGroup (Fin 3) ℂ ×
      Matrix.unitaryGroup (Fin 2) ℂ :=
    (scalarUnitaryMatrix (Fin 3) w, scalarUnitaryMatrix (Fin 2) w)
  refine ⟨D, ?_, ?_⟩
  · apply (mem_ker_rectangularRepresentation_iff D.1 D.2).2
    exact ⟨(w : ℂ), w.property.1, rfl, rfl⟩
  · apply Prod.ext
    · apply Subtype.ext
      change
        (((z : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (A : Matrix (Fin 3) (Fin 3) ℂ)) *
          ((w : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (G.1 : Matrix (Fin 3) (Fin 3) ℂ)
      rw [show (A : Matrix (Fin 3) (Fin 3) ℂ) =
          ((((w * z)⁻¹ : unitary ℂ) : ℂ) •
              (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (G.1 : Matrix (Fin 3) (Fin 3) ℂ) by
        exact phaseRemovedSpecialUnitary_val (Fin 3) G.1 (w * z) hwz]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
      rw [Unitary.coe_inv]
      simp only [Submonoid.coe_mul]
      have hw0 : (w : ℂ) ≠ 0 := by
        intro hzero
        have hunit := w.property.1
        simp [hzero] at hunit
      have hz0 : (z : ℂ) ≠ 0 := by
        intro hzero
        have hunit := z.property.1
        simp [hzero] at hunit
      field_simp
      simp
    · apply Subtype.ext
      change
        (B : Matrix (Fin 2) (Fin 2) ℂ) *
            ((w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (G.2 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [show (B : Matrix (Fin 2) (Fin 2) ℂ) =
          (((w⁻¹ : unitary ℂ) : ℂ) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (G.2 : Matrix (Fin 2) (Fin 2) ℂ) by
        exact phaseRemovedSpecialUnitary_val (Fin 2) G.2 w hw2]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
      rw [Unitary.coe_inv, mul_inv_cancel₀]
      · simp
      · intro hzero
        have hunit := w.property.1
        simp [hzero] at hunit

noncomputable def rank32CoverQuotientEquivFaithful :
    (Rank32CoverGroup ⧸ MonoidHom.ker rank32CoverToFaithful) ≃*
      Rank32FaithfulGroup :=
  (QuotientGroup.quotientKerEquivRange rank32CoverToFaithful).trans
    ((MulEquiv.subgroupCongr
      (MonoidHom.range_eq_top.mpr rank32CoverToFaithful_surjective)).trans
        Subgroup.topEquiv)

theorem mem_ker_rank32CoverToFaithful_iff (g : Rank32CoverGroup) :
    g ∈ MonoidHom.ker rank32CoverToFaithful ↔
      g.2 ^ 6 = 1 ∧
      (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) =
        (((g.2 ^ 2 : unitary ℂ) : ℂ) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (g.1.2 : Matrix (Fin 2) (Fin 2) ℂ) =
        (((g.2 ^ 3 : unitary ℂ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  constructor
  · intro hg
    change rank32CoverToFaithful g = 1 at hg
    change QuotientGroup.mk' Rank32GaugeKernel (rank32CoverPair g) = 1 at hg
    have hpair : rank32CoverPair g ∈ Rank32GaugeKernel :=
      (QuotientGroup.eq_one_iff (rank32CoverPair g)).mp hg
    obtain ⟨w, hwunit, hLeft, hRight⟩ :=
      (mem_ker_rectangularRepresentation_iff
        (rank32CoverPair g).1 (rank32CoverPair g).2).mp hpair
    let wU : unitary ℂ :=
      ⟨w, (Unitary.mem_iff_star_mul_self).2 hwunit⟩
    change
      ((g.2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) =
        w • (1 : Matrix (Fin 3) (Fin 3) ℂ) at hLeft
    rw [Matrix.smul_mul, Matrix.one_mul] at hLeft
    change
      (g.1.2 : Matrix (Fin 2) (Fin 2) ℂ) =
        w • (1 : Matrix (Fin 2) (Fin 2) ℂ) at hRight
    have hdetLeft := congrArg Matrix.det hLeft
    have hdetRight := congrArg Matrix.det hRight
    simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one] at hdetLeft hdetRight
    have hdetA : Matrix.det (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      g.1.1.property.2
    have hdetB : Matrix.det (g.1.2 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      g.1.2.property.2
    rw [hdetA, mul_one] at hdetLeft
    rw [hdetB] at hdetRight
    have hz3w3 : g.2 ^ 3 = wU ^ 3 := by
      apply Subtype.ext
      exact hdetLeft
    have hw2 : wU ^ 2 = 1 := by
      apply Subtype.ext
      exact hdetRight.symm
    have hw_eq : wU = g.2 ^ 3 := by
      calc
        wU = wU ^ 3 := by
          rw [show wU ^ 3 = wU ^ 2 * wU by group, hw2, one_mul]
        _ = g.2 ^ 3 := hz3w3.symm
    have hz6 : g.2 ^ 6 = 1 := by
      calc
        g.2 ^ 6 = (g.2 ^ 3) ^ 2 := by group
        _ = wU ^ 2 := by rw [← hw_eq]
        _ = 1 := hw2
    have hwval : w = ((g.2 ^ 3 : unitary ℂ) : ℂ) := by
      exact congrArg Subtype.val hw_eq
    have hz0 : (g.2 : ℂ) ≠ 0 := by
      intro hzero
      have hunit := g.2.property.1
      simp [hzero] at hunit
    refine ⟨hz6, ?_, ?_⟩
    · ext i j
      have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hLeft
      simp only [Matrix.smul_apply] at hentry ⊢
      rw [hwval] at hentry
      apply mul_left_cancel₀ hz0
      calc
        (g.2 : ℂ) * (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) i j =
            ((g.2 ^ 3 : unitary ℂ) : ℂ) *
              (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := hentry
        _ = (g.2 : ℂ) *
            (((g.2 ^ 2 : unitary ℂ) : ℂ) *
              (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) := by
                change (g.2 : ℂ) ^ 3 *
                    (1 : Matrix (Fin 3) (Fin 3) ℂ) i j =
                  (g.2 : ℂ) * ((g.2 : ℂ) ^ 2 *
                    (1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
                ring
    · rw [hwval] at hRight
      exact hRight
  · rintro ⟨_, hLeft, hRight⟩
    change rank32CoverToFaithful g = 1
    change QuotientGroup.mk' Rank32GaugeKernel (rank32CoverPair g) = 1
    apply (QuotientGroup.eq_one_iff (rank32CoverPair g)).2
    apply (mem_ker_rectangularRepresentation_iff
      (rank32CoverPair g).1 (rank32CoverPair g).2).2
    refine ⟨((g.2 ^ 3 : unitary ℂ) : ℂ),
      (g.2 ^ 3 : unitary ℂ).property.1, ?_, ?_⟩
    · change
        ((g.2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) =
          ((g.2 ^ 3 : unitary ℂ) : ℂ) •
            (1 : Matrix (Fin 3) (Fin 3) ℂ)
      rw [hLeft]
      simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]
      have hscalar :
          (g.2 : ℂ) * ((g.2 ^ 2 : unitary ℂ) : ℂ) =
            ((g.2 ^ 3 : unitary ℂ) : ℂ) := by
        change (g.2 : ℂ) * (g.2 : ℂ) ^ 2 = (g.2 : ℂ) ^ 3
        ring
      rw [hscalar]
    · exact hRight

abbrev UnitarySixthRoots : Subgroup (unitary ℂ) :=
  MonoidHom.ker (powMonoidHom 6 : unitary ℂ →* unitary ℂ)

theorem unitarySixthRoot_pow_six (z : UnitarySixthRoots) :
    z.1 ^ 6 = 1 :=
  z.property

def unitarySixthRootSU3 (z : UnitarySixthRoots) :
    Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let U : Matrix.unitaryGroup (Fin 3) ℂ :=
    scalarUnitaryMatrix (Fin 3) (z.1 ^ 2)
  refine ⟨(U : Matrix (Fin 3) (Fin 3) ℂ), U.property, ?_⟩
  change Matrix.det
      ((((z.1 ^ 2 : unitary ℂ) : ℂ) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ))) = 1
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hz := congrArg Subtype.val (unitarySixthRoot_pow_six z)
  change (z.1 : ℂ) ^ 6 = 1 at hz
  change ((z.1 : ℂ) ^ 2) ^ 3 = 1
  calc
    ((z.1 : ℂ) ^ 2) ^ 3 = (z.1 : ℂ) ^ 6 := by ring
    _ = 1 := hz

def unitarySixthRootSU2 (z : UnitarySixthRoots) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    scalarUnitaryMatrix (Fin 2) (z.1 ^ 3)
  refine ⟨(U : Matrix (Fin 2) (Fin 2) ℂ), U.property, ?_⟩
  change Matrix.det
      ((((z.1 ^ 3 : unitary ℂ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hz := congrArg Subtype.val (unitarySixthRoot_pow_six z)
  change (z.1 : ℂ) ^ 6 = 1 at hz
  change ((z.1 : ℂ) ^ 3) ^ 2 = 1
  calc
    ((z.1 : ℂ) ^ 3) ^ 2 = (z.1 : ℂ) ^ 6 := by ring
    _ = 1 := hz

@[simp]
theorem unitarySixthRootSU3_val (z : UnitarySixthRoots) :
    (unitarySixthRootSU3 z : Matrix (Fin 3) (Fin 3) ℂ) =
      (((z.1 ^ 2 : unitary ℂ) : ℂ) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  unfold unitarySixthRootSU3
  rfl

@[simp]
theorem unitarySixthRootSU2_val (z : UnitarySixthRoots) :
    (unitarySixthRootSU2 z : Matrix (Fin 2) (Fin 2) ℂ) =
      (((z.1 ^ 3 : unitary ℂ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold unitarySixthRootSU2
  rfl

def unitarySixthRootCover (z : UnitarySixthRoots) : Rank32CoverGroup :=
  ((unitarySixthRootSU3 z, unitarySixthRootSU2 z), z.1)

theorem unitarySixthRootCover_mem_kernel (z : UnitarySixthRoots) :
    unitarySixthRootCover z ∈ MonoidHom.ker rank32CoverToFaithful := by
  apply (mem_ker_rank32CoverToFaithful_iff (unitarySixthRootCover z)).2
  exact ⟨unitarySixthRoot_pow_six z,
    unitarySixthRootSU3_val z, unitarySixthRootSU2_val z⟩

theorem rank32CoverKernel_ext
    (g h : MonoidHom.ker rank32CoverToFaithful)
    (hphase : g.1.2 = h.1.2) : g = h := by
  apply Subtype.ext
  have hg := (mem_ker_rank32CoverToFaithful_iff g.1).mp g.property
  have hh := (mem_ker_rank32CoverToFaithful_iff h.1).mp h.property
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      rw [hg.2.1, hh.2.1, hphase]
    · apply Subtype.ext
      rw [hg.2.2, hh.2.2, hphase]
  · exact hphase

noncomputable def unitarySixthRootsEquivCoverKernel :
    UnitarySixthRoots ≃*
      MonoidHom.ker rank32CoverToFaithful where
  toFun z := ⟨unitarySixthRootCover z,
    unitarySixthRootCover_mem_kernel z⟩
  invFun g := ⟨g.1.2,
    (mem_ker_rank32CoverToFaithful_iff g.1).mp g.property |>.1⟩
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv g := by
    apply rank32CoverKernel_ext
    rfl
  map_mul' z w := by
    apply rank32CoverKernel_ext
    rfl

def complexSixthRootUnitary (z : rootsOfUnity 6 ℂ) : unitary ℂ :=
  ⟨(z.1 : ℂ), by
    rw [Unitary.mem_iff_star_mul_self]
    have hnorm : ‖(z.1 : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity z.property
    simpa [hnorm] using (Complex.conj_mul' (z.1 : ℂ))⟩

@[simp]
theorem complexSixthRootUnitary_val (z : rootsOfUnity 6 ℂ) :
    (complexSixthRootUnitary z : ℂ) = (z.1 : ℂ) :=
  rfl

theorem complexSixthRootUnitary_pow_six (z : rootsOfUnity 6 ℂ) :
    complexSixthRootUnitary z ^ 6 = 1 := by
  apply Subtype.ext
  have hz : z.1 ^ 6 = 1 := (mem_rootsOfUnity 6 z.1).mp z.property
  exact congrArg Units.val hz

noncomputable def unitarySixthRootsEquivComplexRoots :
    UnitarySixthRoots ≃* rootsOfUnity 6 ℂ where
  toFun z := ⟨Unitary.toUnits z.1, by
    rw [mem_rootsOfUnity]
    rw [← map_pow, unitarySixthRoot_pow_six z, map_one]⟩
  invFun z := ⟨complexSixthRootUnitary z,
    complexSixthRootUnitary_pow_six z⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    apply Units.ext
    rfl
  map_mul' z w := by
    apply Subtype.ext
    apply Units.ext
    rfl

theorem unitarySixthRoots_card : Nat.card UnitarySixthRoots = 6 := by
  calc
    Nat.card UnitarySixthRoots = Nat.card (rootsOfUnity 6 ℂ) :=
      Nat.card_congr unitarySixthRootsEquivComplexRoots.toEquiv
    _ = 6 := Complex.card_rootsOfUnity 6

theorem rank32CoverKernel_card :
    Nat.card (MonoidHom.ker rank32CoverToFaithful) = 6 := by
  calc
    Nat.card (MonoidHom.ker rank32CoverToFaithful) =
        Nat.card UnitarySixthRoots :=
      Nat.card_congr unitarySixthRootsEquivCoverKernel.symm.toEquiv
    _ = 6 := unitarySixthRoots_card

theorem rank32CoverKernel_isCyclic :
    IsCyclic (MonoidHom.ker rank32CoverToFaithful) := by
  have hroots : IsCyclic (rootsOfUnity 6 ℂ) := inferInstance
  have hunitary : IsCyclic UnitarySixthRoots :=
    unitarySixthRootsEquivComplexRoots.isCyclic.mpr hroots
  exact unitarySixthRootsEquivCoverKernel.isCyclic.mp hunitary

noncomputable def rank32Z6EquivCoverKernel :
    Multiplicative (ZMod 6) ≃*
      MonoidHom.ker rank32CoverToFaithful := by
  let e := zmodCyclicMulEquiv rank32CoverKernel_isCyclic
  rw [rank32CoverKernel_card] at e
  exact e









end
end BoundaryV2
