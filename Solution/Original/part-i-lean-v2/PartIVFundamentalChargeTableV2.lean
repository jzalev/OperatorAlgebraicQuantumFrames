module
public import PartIVPhasePairTableV2
public import PartIVTemporalCharacterV2
@[expose] public section

/-! The individual phase sectors and the charge constraint from the
rectangular group's actual covering kernel. These are independent of a
physical identification of either representation. -/

namespace BoundaryV2

set_option autoImplicit false
open scoped BigOperators Matrix

def phaseFundamentalWeight (a : SwapTableCell) : ℤ × ℤ × ℤ :=
  (phaseCellCharge a 1, phaseCellCharge a 2, phaseCellCharge a 3)

/-- One row per retained matrix-unit line in the generic phase family.
The three exponents are relative to the temporal phase. -/
def phaseFundamentalRows : List (SwapTableCell × (ℤ × ℤ × ℤ)) :=
  (swapPhaseIndexedCells.filter fun a => a.1 ≠ a.2).map fun a =>
    (a, phaseFundamentalWeight a)

theorem phaseFundamentalRows_exact :
    phaseFundamentalRows =
      [((0, 1), (-1, 0, 0)), ((0, 2), (0, -1, 0)), ((0, 3), (0, 0, -1)),
       ((1, 0), (1, 0, 0)), ((1, 2), (1, -1, 0)), ((1, 3), (1, 0, -1)),
       ((2, 0), (0, 1, 0)), ((2, 1), (-1, 1, 0)), ((2, 3), (0, 1, -1)),
       ((3, 0), (0, 0, 1)), ((3, 1), (-1, 0, 1)), ((3, 2), (0, -1, 1))] := by
  decide

private theorem phaseFundamentalWeight_injective :
    ∀ a b : SwapTableCell, a.1 ≠ a.2 → b.1 ≠ b.2 →
      phaseFundamentalWeight a = phaseFundamentalWeight b → a = b := by
  decide

private theorem phaseCell_zero_charge (i : Fin 4) : phaseCellCharge (0, 0) i = 0 := by
  simp [phaseCellCharge]

/-- The exponents in each row are the character of the actual window
adjoint action, after the common phase has been set by the temporal line. -/
theorem phaseFundamentalWeight_action (g : Fin 4 → unitary ℂ) (ht : g 0 = 1)
    (a : SwapTableCell) :
    adjointAction (Matrix.diagonal fun i => (g i : ℂ)) (E a.1 a.2) =
      ((g 1 ^ (phaseFundamentalWeight a).1 *
        g 2 ^ (phaseFundamentalWeight a).2.1 *
        g 3 ^ (phaseFundamentalWeight a).2.2 : unitary ℂ) : ℂ) • E a.1 a.2 := by
  have hp := phasePairCharacter_product g (a, (0, 0))
  have hc : phasePairCharacter g (a, (0, 0)) = g a.1 * (g a.2)⁻¹ := by
    simpa only [mul_inv_cancel, mul_one] using hp
  simp only [phasePairCharacter, phasePairCharge, phaseCell_zero_charge, add_zero,
    Fin.prod_univ_four, ht, one_zpow, one_mul] at hc
  rw [swapPhaseDiagonalCharacter]
  change _ = ((g 1 ^ phaseCellCharge a 1 * g 2 ^ phaseCellCharge a 2 *
    g 3 ^ phaseCellCharge a 3 : unitary ℂ) : ℂ) • _
  rw [hc]
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

theorem phaseFundamentalCharacters_eq_iff (a b : SwapTableCell)
    (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) :
    (∀ g : Fin 4 → unitary ℂ, g a.1 * (g a.2)⁻¹ = g b.1 * (g b.2)⁻¹) ↔ a = b := by
  constructor
  · intro h
    have hc (g : Fin 4 → unitary ℂ) :
        phasePairCharacter g (a, (0, 0)) = phasePairCharacter g (b, (0, 0)) := by
      rw [phasePairCharacter_product, phasePairCharacter_product]
      exact congrArg (fun z : unitary ℂ => z * (g 0 * (g 0)⁻¹)) (h g)
    have hk := (phasePairKey_eq_iff_characters (a, (0, 0)) (b, (0, 0))).mpr hc
    have hw := (phasePairKey_eq_iff (a, (0, 0)) (b, (0, 0))).mp hk
    have he (i : Fin 4) : phaseCellCharge a i = phaseCellCharge b i := by
      simpa only [phasePairCharge, phaseCell_zero_charge, add_zero] using hw i
    exact phaseFundamentalWeight_injective a b ha hb (by
      simp only [phaseFundamentalWeight, he 1, he 2, he 3])
  · rintro rfl g
    rfl

theorem rootedTemporalSpatialCorner_rank (i n : Fin 2) :
    (cornerProjection rootedLeftResolution rootedLeftResolution i n).rank =
      (if i = 0 then 1 else 3) * (if n = 0 then 1 else 3) := by
  rw [signatureCorner_rank, rootedLeftMultiplicity, rootedLeftMultiplicity]

theorem stationaryFull_temporalSpatialCorner_occurs (i n : Fin 2)
    (X : BoundaryMatrix) :
    ∃ Y ∈ completeDefectBimodule (stationaryPauliDefect stationaryFullParent),
      act (cornerProjection rootedLeftResolution rootedLeftResolution i n) Y =
      act (cornerProjection rootedLeftResolution rootedLeftResolution i n) X := by
  refine ⟨X, ?_, rfl⟩
  rw [stationaryPauliDefect_complete_eq_top _ stationaryFullParent_completeDefectBimodule_eq_top]
  exact Submodule.mem_top

/-- Fixing the temporal line leaves one relative phase between the temporal
and spatial blocks of the neutral record. Only the cross blocks see it. -/
theorem rootedTemporalSpatialCenter_action (z : unitary ℂ) (a b : Fin 4) :
    let g : Fin 4 → unitary ℂ := fun u => if u = 0 then 1 else z
    adjointAction (Matrix.diagonal fun u => (g u : ℂ)) (E a b) =
      ((z ^ ((if a = 0 then (0 : ℤ) else 1) - (if b = 0 then 0 else 1)) :
        unitary ℂ) : ℂ) • E a b := by
  intro g
  have hg (u : Fin 4) : g u = z ^ (if u = 0 then (0 : ℤ) else 1) := by
    by_cases h : u = 0 <;> simp [g, h]
  rw [swapPhaseDiagonalCharacter, zpow_sub, ← hg a, ← hg b]
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

private noncomputable def primitiveSixthRootUnitary : unitary ℂ :=
  ⟨Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 6), by
    rw [Unitary.mem_iff_star_mul_self]
    have hnorm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 6)‖ = 1 := by
      have hx : 2 * (Real.pi : ℂ) * Complex.I / 6 =
          (((2 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hx, Complex.norm_exp_ofReal_mul_I]
    simpa [hnorm] using Complex.conj_mul' (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 6))⟩

private theorem primitiveSixthRootUnitary_isPrimitive :
    IsPrimitiveRoot (primitiveSixthRootUnitary : ℂ) 6 :=
  Complex.isPrimitiveRoot_exp 6 (by decide)

/-- A central weight descends through the derived six-element kernel
exactly when its combined exponent vanishes modulo six. Here color and
weak are the exponents of the respective primitive center characters. -/
theorem rank32CentralExponent_descends_iff (color weak charge : ℤ) :
    (∀ g ∈ MonoidHom.ker rank32CoverToFaithful,
        g.2 ^ (2 * color + 3 * weak + charge) = 1) ↔
      (6 : ℤ) ∣ 2 * color + 3 * weak + charge := by
  constructor
  · intro h
    have h6 : primitiveSixthRootUnitary ^ (6 : ℕ) = 1 :=
      Subtype.ext primitiveSixthRootUnitary_isPrimitive.pow_eq_one
    let z : UnitarySixthRoots := ⟨primitiveSixthRootUnitary, h6⟩
    have hz : primitiveSixthRootUnitary ^ (2 * color + 3 * weak + charge) = 1 :=
      h (unitarySixthRootCover z) (unitarySixthRootCover_mem_kernel z)
    have hcomplex : (primitiveSixthRootUnitary : ℂ) ^ (2 * color + 3 * weak + charge) = 1 := by
      simpa only [Unitary.coe_zpow, Submonoid.coe_one] using
        congrArg (fun u : unitary ℂ => (u : ℂ)) hz
    exact (primitiveSixthRootUnitary_isPrimitive.zpow_eq_one_iff_dvd _).mp hcomplex
  · rintro ⟨m, hm⟩ g hg
    have h6 := ((mem_ker_rank32CoverToFaithful_iff g).mp hg).1
    have h6' : g.2 ^ (6 : ℤ) = 1 := h6
    rw [hm, zpow_mul, h6', one_zpow]

/-- The sixth power of the central phase is itself a character of the
derived quotient and is trivial on the two special unitary factors. -/
def rank32QuotientPhaseSixthPower :
    (Rank32CoverGroup ⧸ MonoidHom.ker rank32CoverToFaithful) →* unitary ℂ :=
  QuotientGroup.lift _ ((powMonoidHom 6).comp (MonoidHom.snd _ _))
    (fun g hg => ((mem_ker_rank32CoverToFaithful_iff g).mp hg).1)

theorem rank32QuotientPhaseSixthPower_apply (g : Rank32CoverGroup) :
    rank32QuotientPhaseSixthPower (QuotientGroup.mk' _ g) = g.2 ^ 6 := rfl

def rank32CentralResidues : List ((ℕ × ℕ) × ℤ) :=
  (List.range 3).flatMap fun a =>
    (List.range 2).map fun b => ((a, b), (-(2 * (a : ℤ) + 3 * (b : ℤ))) % 6)

theorem rank32CentralResidues_exact :
    rank32CentralResidues =
      [((0, 0), 0), ((0, 1), 3), ((1, 0), 4), ((1, 1), 1),
       ((2, 0), 2), ((2, 1), 5)] := by
  decide











end BoundaryV2
