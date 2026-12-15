module
public import PartIVStationaryAlternativesV2
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
@[expose] public section

/-!
# Part IV · exhaustive stationary defect alternatives

This file supplies the finite-dimensional algebraic classification needed to
upgrade the three realized stationary examples to an exhaustive theorem for
every unitary stationary parent.  The first step, proved below without an
extra axiom, is semisimplicity of every finite-dimensional complex
C-star-algebra.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder
open scoped Matrix.Norms.L2Operator

theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      simpa [Nat.mul_two] using
        Nat.add_le_add ih (Nat.one_le_two_pow)

/-- A self-adjoint nilpotent element of a C-star-ring is zero.  The proof uses
only the C-star norm identity at powers of two. -/
theorem isNilpotent_eq_zero_of_isSelfAdjoint
    {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    {x : A} (hx : IsSelfAdjoint x) (hnil : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hn⟩ := hnil
  have hpow : x ^ (2 ^ n) = 0 :=
    pow_eq_zero_of_le (nat_le_two_pow n) hn
  have hnormPow : ‖x‖ ^ (2 ^ n) = 0 := by
    rw [← hx.norm_pow_two_pow n, hpow, norm_zero]
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnormPow)

/-- Every finite-dimensional complex C-star-algebra is semisimple. -/
theorem finiteDimensionalCStar_isSemisimpleRing
    (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] :
    IsSemisimpleRing A := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hstarMulMem : star x * x ∈ Ring.jacobson A :=
    Ideal.mul_mem_left (Ring.jacobson A) (star x) hx
  have hpowMem : (star x * x) ^ n ∈ (Ring.jacobson A) ^ n :=
    Ideal.pow_mem_pow hstarMulMem n
  have hpowZero : (star x * x) ^ n = 0 := by
    have : (star x * x) ^ n ∈ (0 : Ideal A) := by
      simpa [hn] using hpowMem
    simpa using this
  have hstarMulZero : star x * x = 0 :=
    isNilpotent_eq_zero_of_isSelfAdjoint
      (IsSelfAdjoint.star_mul_self x) ⟨n, hpowZero⟩
  exact (star_mul_self_eq_zero.mp hstarMulZero)

/-! ## The plaquette-generated C-star-algebra -/

def stationaryPlaquetteMatrix
    (V : BoundaryMatrix) (p : Fin 4 × Fin 4) : BoundaryMatrix :=
  matrixPlaquette
    (stationaryBoundaryFourWindow V p.1)
    (stationaryBoundaryFourWindow V p.2)

def stationaryPlaquetteAlgebra (V : BoundaryMatrix) :
    StarSubalgebra ℂ BoundaryMatrix :=
  StarAlgebra.adjoin ℂ (Set.range (stationaryPlaquetteMatrix V))

theorem stationaryPlaquetteMatrix_mem_algebra
    (V : BoundaryMatrix) (p : Fin 4 × Fin 4) :
    stationaryPlaquetteMatrix V p ∈ stationaryPlaquetteAlgebra V := by
  exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self p)

noncomputable instance stationaryPlaquetteAlgebra_finiteDimensional
    (V : BoundaryMatrix) :
    FiniteDimensional ℂ (stationaryPlaquetteAlgebra V) :=
  FiniteDimensional.of_injective
    (stationaryPlaquetteAlgebra V).subtype.toLinearMap
    (fun _ _ h => Subtype.ext h)

noncomputable instance stationaryPlaquetteAlgebra_isClosed
    (V : BoundaryMatrix) :
    IsClosed (stationaryPlaquetteAlgebra V : Set BoundaryMatrix) :=
  (stationaryPlaquetteAlgebra V).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

noncomputable instance stationaryPlaquetteAlgebra_cstar
    (V : BoundaryMatrix) : CStarAlgebra (stationaryPlaquetteAlgebra V) :=
  StarSubalgebra.cstarAlgebra (stationaryPlaquetteAlgebra V)

noncomputable instance stationaryPlaquetteAlgebra_semisimple
    (V : BoundaryMatrix) : IsSemisimpleRing (stationaryPlaquetteAlgebra V) :=
  finiteDimensionalCStar_isSemisimpleRing (stationaryPlaquetteAlgebra V)

theorem stationaryPlaquetteAlgebra_wedderburn (V : BoundaryMatrix) :
    ∃ (n : ℕ) (d : Fin n → ℕ),
      (∀ i, NeZero (d i)) ∧
      Nonempty
        (stationaryPlaquetteAlgebra V ≃ₐ[ℂ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    ℂ (stationaryPlaquetteAlgebra V)

/-! ## The concrete four-dimensional carrier -/

abbrev BoundaryCarrier := Fin 4 → ℂ

/-- Scalar multiplication through the represented plaquette algebra agrees
with ordinary complex scalar multiplication on the boundary carrier. -/
instance stationaryCarrierScalarTower (V : BoundaryMatrix) :
    IsScalarTower ℂ (stationaryPlaquetteAlgebra V) BoundaryCarrier where
  smul_assoc c a x := by
    change Matrix.mulVec (c • (a : BoundaryMatrix)) x =
      c • Matrix.mulVec (a : BoundaryMatrix) x
    exact Matrix.smul_mulVec c (a : BoundaryMatrix) x

/-- The four standard coordinate vectors generate the boundary carrier as a
module over every unital stationary plaquette algebra. -/
instance stationaryCarrierFinite (V : BoundaryMatrix) :
    Module.Finite (stationaryPlaquetteAlgebra V) BoundaryCarrier :=
  Module.Finite.of_restrictScalars_finite
    ℂ (stationaryPlaquetteAlgebra V) BoundaryCarrier

/-- The actual action of the stationary plaquette algebra on `ℂ⁴` is a finite
direct sum of simple invariant modules, and their complex carrier dimensions
sum to four.  This is the representation-theoretic source of the finite block
case split; no block dimensions are postulated. -/
theorem stationaryCarrier_simple_decomposition (V : BoundaryMatrix) :
    ∃ (n : ℕ)
      (S : Fin n → Submodule (stationaryPlaquetteAlgebra V) BoundaryCarrier),
      (∀ i, IsSimpleModule (stationaryPlaquetteAlgebra V) (S i)) ∧
      (∑ i, Module.finrank ℂ ((S i).restrictScalars ℂ)) = 4 := by
  let A := stationaryPlaquetteAlgebra V
  obtain ⟨n, S, e, hsimple⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A BoundaryCarrier
  let eRestrict :
      (Π₀ i : Fin n, S i) ≃+
        (Π₀ i : Fin n, (S i).restrictScalars ℂ) :=
    DFinsupp.mapRange.addEquiv fun i =>
      (Submodule.restrictScalarsEquiv ℂ A BoundaryCarrier (S i)).symm.toAddEquiv
  let eC : BoundaryCarrier ≃ₗ[ℂ]
      (Π₀ i : Fin n, (S i).restrictScalars ℂ) :=
    { e.toAddEquiv.trans eRestrict with
      map_smul' := by
        intro c x
        change eRestrict (e (c • x)) = c • eRestrict (e x)
        apply DFinsupp.ext
        intro i
        simp only [eRestrict, DFinsupp.mapRange.addEquiv]
        apply Subtype.ext
        change ((e (c • x)) i : BoundaryCarrier) =
          c • ((e x) i : BoundaryCarrier)
        rw [← IsScalarTower.algebraMap_smul A c x]
        rw [e.map_smul]
        simp only [DFinsupp.smul_apply, Submodule.coe_smul_of_tower]
        exact IsScalarTower.algebraMap_smul A c ((e x i : S i) : BoundaryCarrier) }
  refine ⟨n, S, hsimple, ?_⟩
  have hdim := eC.finrank_eq
  change Module.finrank ℂ BoundaryCarrier =
    Module.finrank ℂ
      (DirectSum (Fin n) fun i => (S i).restrictScalars ℂ) at hdim
  rw [Module.finrank_directSum] at hdim
  have hcarrier : Module.finrank ℂ BoundaryCarrier = 4 := by
    simp [BoundaryCarrier]
  omega







end
end BoundaryV2
