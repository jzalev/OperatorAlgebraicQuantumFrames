module
public import PassiveConditioning
@[expose] public section
/-!
# A finite path from the present D062 operator

The inclusion is the one already used by futureState. Its adjoint recovers
the record. The same prefix is selected on both sides of the record matrix.
Every subsequent calculation uses the supplied index maps alone.
-/
namespace PalomarChallenge.CoherentReadout
open Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

def decode (k : ℕ) (j : Word k) (L : ℕ) (Y : Operator (FutureIndex k L)) :=
  (futureInclusion k j L)ᴴ * Y * futureInclusion k j L

theorem left_inverse (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    decode k j L (futureAssembly k j L R) = R := by
  rw [decode,futureAssembly,Matrix.mul_assoc,Matrix.mul_assoc _ (futureInclusion k j L)ᴴ,
    futureInclusion_isometry,Matrix.mul_one,← Matrix.mul_assoc,
    futureInclusion_isometry,Matrix.one_mul]

variable (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L : ℕ)

theorem prefix_cut :
    (prefixMatrix V k j (n+L)).submatrix (appendWord ζ L) (appendWord ζ L) =
      prefixMatrix V (k+n) (appendWord j n ζ) L := by
  ext η ξ : 1
  simp only [Matrix.submatrix_apply,prefixMatrix]
  apply historyMatrix_word_congr V (by omega)
  · simp only [wordList_append,List.append_assoc]
  · simp only [wordList_append,List.append_assoc]

include hV
theorem incoming (_hp : 0 < historyWeight V 0 () k j) :
    (futureRecord V k j (n+L)).submatrix (appendWord ζ L) (appendWord ζ L) =
      (historyWeight V 0 () k j : ℂ)⁻¹ • prefixMatrix V (k+n) (appendWord j n ζ) L := by
  rw [futureRecord,RecordBridge.prefix_mass V k j (n+L) hV,
    ← prefix_cut V k j n ζ L]
  rfl

theorem record_trace (hp : 0 < historyWeight V 0 () k j) :
    ((futureRecord V k j (n+L)).submatrix (appendWord ζ L) (appendWord ζ L)).trace =
      (historyWeight V k j n ζ : ℂ) := by
  have hw : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [incoming V hV k j n ζ L hp,Matrix.trace_smul,smul_eq_mul,
    RecordBridge.prefix_mass V _ _ _ hV,NetworkTail.weight_factor V,Complex.ofReal_mul,
    inv_mul_cancel_left₀ hw]

theorem record_block (hp : 0 < historyWeight V 0 () k j) :
    (futureRecord V k j (n+L)).submatrix (appendWord ζ L) (appendWord ζ L) =
    (historyWeight V k j n ζ : ℂ) • futureRecord V (k+n) (appendWord j n ζ) L := by
  rw [← record_trace V hV k j n ζ L hp,incoming V hV k j n ζ L hp,
    Matrix.trace_smul,smul_eq_mul,mul_smul]
  exact congrArg (_ • ·) (PartVMeasurementPOVM.weighted_normalize _
    (prefixMatrix_positive V hV (k+n) (appendWord j n ζ) L))

/-- No parent window family is an argument of this operation. -/
def contribution (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L : ℕ)
    (Y : Operator (FutureIndex k (n+L))) :=
  futureAssembly (k+n) (appendWord j n ζ) L
    ((decode k j (n+L) Y).submatrix (appendWord ζ L) (appendWord ζ L))

theorem contribution_eq (hp : 0 < historyWeight V 0 () k j) :
    contribution k j n ζ L (futureState V k j (n+L)) =
      (historyWeight V k j n ζ : ℂ) • futureState V (k+n) (appendWord j n ζ) L := by
  unfold contribution futureState
  rw [left_inverse,record_block V hV k j n ζ L hp]
  simp only [futureAssembly,Matrix.mul_smul,Matrix.smul_mul]

theorem probability (hp : 0 < historyWeight V 0 () k j) :
    (contribution k j n ζ L (futureState V k j (n+L))).trace =
      (historyWeight V k j n ζ : ℂ) := by
  unfold contribution futureState
  rw [left_inverse,(future_rank _ _ _ _).2.2,record_trace V hV k j n ζ L hp]

theorem successor (hp : 0 < historyWeight V 0 () k j) (hq : 0 < historyWeight V k j n ζ) :
    PartVMeasurementPOVM.normalize (contribution k j n ζ L (futureState V k j (n+L))) =
      futureState V (k+n) (appendWord j n ζ) L := by
  have hw : (historyWeight V k j n ζ : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [PartVMeasurementPOVM.normalize,probability V hV k j n ζ L hp,
    contribution_eq V hV k j n ζ L hp,inv_smul_smul₀ hw]

theorem equal_predictions (W : ParentDirections) (hW : UnitaryDirections W)
    (hp : 0 < historyWeight V 0 () k j) (hp' : 0 < historyWeight W 0 () k j)
    (hs : futureState V k j (n+L) = futureState W k j (n+L)) :
    historyWeight V k j n ζ = historyWeight W k j n ζ ∧
      (0 < historyWeight V k j n ζ →
        futureState V (k+n) (appendWord j n ζ) L =
        futureState W (k+n) (appendWord j n ζ) L) := by
  have he : historyWeight V k j n ζ = historyWeight W k j n ζ := by
    apply Complex.ofReal_injective
    rw [← probability V hV k j n ζ L hp,hs,probability W hW k j n ζ L hp']
  refine ⟨he,fun hq => ?_⟩
  rw [← successor V hV k j n ζ L hp hq,hs,successor W hW k j n ζ L hp' (he ▸ hq)]
end
end PalomarChallenge.CoherentReadout
