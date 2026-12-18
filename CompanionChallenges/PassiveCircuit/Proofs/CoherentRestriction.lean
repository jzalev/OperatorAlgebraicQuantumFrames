module
public import NetworkTail
@[expose] public section

/-!
# S.V.0(iv) · The passive restriction to the complete record algebra

The window factor is the same temporal line after every recentering.
The state on all word pairs is determined by its entire record pairing.
At a positive prefix it is exactly the normalized record used by D062.
-/
namespace PalomarChallenge.CoherentRestriction
open Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem t_trace : Matrix.trace (pauliLine 0) = 1 := by
  norm_num [pauliLine, rawOuter, Matrix.trace, Matrix.diag, Matrix.vecMulVec,
    vec, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, pauli, Matrix.one_apply]

def rho (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) : Operator (Word n) :=
  fun η ξ => Matrix.trace (omegaBlock V k j n η ξ)

theorem rho_outer (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :
    rho V k j n = Matrix.vecMulVec (amplitude V k j n) (star (amplitude V k j n)) := by
  ext η ξ
  rw [rho, omega_overlap, Matrix.trace_smul, t_trace, smul_eq_mul, mul_one]
  rfl

theorem root_record (V : ParentDirections) (n : ℕ) :
    rho V 0 () n = historyMatrix V n := rfl

theorem block (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) :
    omegaBlock V k j n η ξ = rho V k j n η ξ • pauliLine 0 := by
  rw [omega_overlap, rho_outer]
  rfl

theorem split (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :
    Omega V k j n = rho V k j n ⊗ₖ pauliLine 0 := by
  ext ⟨η,a⟩ ⟨ξ,b⟩ : 1
  simpa only [Omega, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun M : WindowOperator => M a b) (block V k j n η ξ)

theorem positive (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :
    (rho V k j n).PosSemidef := by
  rw [rho_outer]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem trace_one (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : Matrix.trace (rho V k j n) = 1 := by
  have h := Omega_trace V hV k j n
  rwa [split, Matrix.trace_kronecker, t_trace, mul_one] at h

theorem rank_one (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : (rho V k j n).rank = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr ?_)
  · rw [rho_outer]
    exact Matrix.rank_vecMulVec_le _ _
  · intro hz
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
    have hA : rho V k j n = 0 := Matrix.toLin'.injective (hz.trans Matrix.mulVecLin_zero.symm)
    have ht := trace_one V hV k j n
    rw [hA, Matrix.trace_zero] at ht
    exact zero_ne_one ht

theorem expectation (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ)
    (D : Operator (Word n)) :
    Matrix.trace (rho V k j n * D) =
      Matrix.trace (Omega V k j n * (D ⊗ₖ (1 : WindowOperator))) := by
  rw [split, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    t_trace, mul_one]

theorem unique (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ)
    (Y : Operator (Word n)) :
    Y = rho V k j n ↔ ∀ D : Operator (Word n), Matrix.trace (Y * D) =
      Matrix.trace (Omega V k j n * (D ⊗ₖ (1 : WindowOperator))) := by
  simp_rw [← expectation V k j n]
  exact Matrix.ext_iff_trace_mul_right

/-- D055 fixes a prefix in the full root state. No diagonalization is used. -/
theorem prefix_eq (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :
    prefixMatrix V k j n = (historyWeight V 0 () k j : ℂ) • rho V k j n := by
  ext η ξ
  unfold prefixMatrix historyMatrix
  erw [NetworkTail.prefix_factor V k j n η ξ, Matrix.trace_smul]
  rfl

theorem prefix_mass (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) :
    Matrix.trace (prefixMatrix V k j n) = (historyWeight V 0 () k j : ℂ) := by
  rw [prefix_eq, Matrix.trace_smul, trace_one V hV k j n, smul_eq_mul, mul_one]

theorem future_record (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (hj : 0 < historyWeight V 0 () k j) :
    futureRecord V k j n = rho V k j n := by
  have hn : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [futureRecord, prefix_mass V hV, prefix_eq, inv_smul_smul₀ hn]

/-- The coherent record uniquely determines the expectation of any operator
on the actual D062 assembly, before any future labels are traced out. -/
theorem passive_assembly (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (hj : 0 < historyWeight V 0 () k j)
    (A : Operator (FutureIndex k n)) :
    let J := futureInclusion k j n
    Matrix.trace (futureState V k j n * A) =
      Matrix.trace (Omega V k j n * ((Jᴴ * A * J) ⊗ₖ (1 : WindowOperator))) := by
  dsimp only
  rw [← expectation, futureState, future_record V hV k j n hj, futureAssembly]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

#print axioms split
#print axioms unique
#print axioms rank_one
#print axioms future_record
#print axioms passive_assembly
end
end PalomarChallenge.CoherentRestriction
