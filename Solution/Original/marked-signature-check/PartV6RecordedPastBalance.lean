module
public import PartV6ConditionalEventBalance
public import PartV6ActualMatchedInclusions
@[expose] public section

/-!
V.6(iii)(i): comparisons along the ACTUAL recursive frames, and exact
transport of an independently evaluated momentum residual.

The zero-iff theorem exposes the original local balance as EXACTLY the
remaining condition: representation change does not prove it or remove it.
The explicitly conditional final lemma is not an unconditional proof of
V.6(iii)(g). No supplied balance field is hidden in a construction.
-/
namespace PartV6RecordedPastBalance
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVPropagation
open PartVRecursiveInteraction PartV6ActualMatchedInclusions
open PartV6ConditionalEventBalance
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def residual (U : Matrix.unitaryGroup ι ℂ) (p0 p1 : Operator ι) : Operator ι :=
  adjointAction (U:Operator ι)ᴴ p1-p0

/-- No zero premise: the later difference is the transported original
residual, for arbitrary independently supplied endpoint observables. -/
theorem transported_residual (U V : Matrix.unitaryGroup ι ℂ) (p0 p1 : Operator ι) :
    adjointAction (V:Operator ι) p1-adjointAction ((V*U):Operator ι) p0=
      adjointAction ((V*U):Operator ι) (residual U p0 p1) := by
  have hi : adjointAction ((V*U):Operator ι)
      (adjointAction (U:Operator ι)ᴴ p1)=adjointAction (V:Operator ι) p1 := by
    rw [← adjointAction_comp,conjugate_inverse]
  rw [residual,conjugate_sub,hi]

theorem conjugate_zero_iff (U : Matrix.unitaryGroup ι ℂ) (A : Operator ι) :
    adjointAction (U:Operator ι) A=0 ↔ A=0 := by
  constructor
  · intro h
    have hi := congrArg (adjointAction (U:Operator ι)ᴴ) h
    rw [inverse_conjugate] at hi
    simpa only [adjointAction,Matrix.mul_zero,Matrix.zero_mul] using hi
  · intro h
    simp only [h,adjointAction,Matrix.mul_zero,Matrix.zero_mul]

theorem transported_equality_iff (U V : Matrix.unitaryGroup ι ℂ)
    (p0 p1 : Operator ι) :
    adjointAction (V:Operator ι) p1=adjointAction ((V*U):Operator ι) p0 ↔
      residual U p0 p1=0 := by
  rw [← sub_eq_zero,transported_residual]
  exact conjugate_zero_iff (V*U) _

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n
local instance recordCopyEq (n : ℕ) : DecidableEq (Copies FullRecord n) := copiesDecidableEq _ n

/-- Comparison of the already constructed frames. No independent
comparison family is supplied. -/
def comparison (W : WindowUnitaryFamily) (k0 : ℕ) (j0 : Word k0)
    (k1 : ℕ) (j1 : Word k1) (n : ℕ) :
    Matrix.unitaryGroup (Copies FullRecord n) ℂ :=
  frame W k1 j1 n*(frame W k0 j0 n)⁻¹

theorem comparison_matrix (W : WindowUnitaryFamily) (k0 : ℕ) (j0 : Word k0)
    (k1 : ℕ) (j1 : Word k1) (n : ℕ) :
    (comparison W k0 j0 k1 j1 n : Operator (Copies FullRecord n))=
      (frame W k1 j1 n : Operator (Copies FullRecord n))*
        (frame W k0 j0 n : Operator (Copies FullRecord n))ᴴ := rfl

theorem comparison_composes (W : WindowUnitaryFamily)
    (k0 k1 k2 n : ℕ) (j0 : Word k0) (j1 : Word k1) (j2 : Word k2) :
    comparison W k1 j1 k2 j2 n*comparison W k0 j0 k1 j1 n=
      comparison W k0 j0 k2 j2 n := by
  simp [comparison,mul_assoc]

/-- The recorded-step comparison is the actual recursive child action. -/
theorem comparison_is_actual_step (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (nu : Fin 4) (n : ℕ) :
    (comparison W k j (k+1) (j,nu) n : Operator (Copies FullRecord n))=
      actualStep W k j nu n := by
  rw [comparison_matrix]
  exact actual_comparison W k j nu n

theorem recorded_composition (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (nu : Fin 4) (m n : ℕ) (zeta : Word m) :
    comparison W (k+1) (j,nu) ((k+1)+m) (futureLeaf (k+1) m (j,nu) zeta) n*
      comparison W k j (k+1) (j,nu) n=
        comparison W k j ((k+1)+m) (futureLeaf (k+1) m (j,nu) zeta) n :=
  comparison_composes W _ _ _ _ _ _ _

/-- All comparisons act on the same existing retained occurrence. -/
theorem comparison_transports_column (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k0 : ℕ) (j0 : Word k0)
    (k1 : ℕ) (j1 : Word k1) (n : ℕ) :
    (comparison W k0 j0 k1 j1 n : Operator (Copies FullRecord n))*
      occurrenceColumn W h ell k0 j0 n=occurrenceColumn W h ell k1 j1 n := by
  have hu : IsMatrixUnitary (frame W k0 j0 n : Operator (Copies FullRecord n)) :=
    Unitary.mem_iff.mp (frame W k0 j0 n).property
  rw [comparison_matrix]
  simp only [occurrenceColumn,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (frame W k0 j0 n : Operator (Copies FullRecord n))ᴴ
    (frame W k0 j0 n : Operator (Copies FullRecord n)),hu.1,Matrix.one_mul]

theorem actual_recorded_residual (W : WindowUnitaryFamily)
    (k0 k1 k2 n : ℕ) (j0 : Word k0) (j1 : Word k1) (j2 : Word k2)
    (p0 p1 : Operator (Copies FullRecord n)) :
    adjointAction (comparison W k1 j1 k2 j2 n : Operator _) p1-
      adjointAction (comparison W k0 j0 k2 j2 n : Operator _) p0=
      adjointAction (comparison W k0 j0 k2 j2 n : Operator _)
        (residual (comparison W k0 j0 k1 j1 n) p0 p1) := by
  rw [← comparison_composes W k0 k1 k2 n j0 j1 j2]
  exact transported_residual _ _ p0 p1

/-- Later balance is equivalent to the original balance, not forced by
the coordinate or representation change alone. -/
theorem actual_recorded_balance_iff (W : WindowUnitaryFamily)
    (k0 k1 k2 n : ℕ) (j0 : Word k0) (j1 : Word k1) (j2 : Word k2)
    (p0 p1 : Operator (Copies FullRecord n)) :
    adjointAction (comparison W k1 j1 k2 j2 n : Operator _) p1=
      adjointAction (comparison W k0 j0 k2 j2 n : Operator _) p0 ↔
        residual (comparison W k0 j0 k1 j1 n) p0 p1=0 := by
  rw [← sub_eq_zero,actual_recorded_residual,conjugate_zero_iff]

/-- Full density-operator comparison, also valid after any actual later
event selection or branch restriction, with the original residual kept. -/
theorem actual_recorded_trace_residual (W : WindowUnitaryFamily)
    (k0 k1 k2 n : ℕ) (j0 : Word k0) (j1 : Word k1) (j2 : Word k2)
    (p0 p1 sigma : Operator (Copies FullRecord n)) :
    (sigma*adjointAction (comparison W k1 j1 k2 j2 n : Operator _) p1).trace-
      (sigma*adjointAction (comparison W k0 j0 k2 j2 n : Operator _) p0).trace=
      (sigma*adjointAction (comparison W k0 j0 k2 j2 n : Operator _)
        (residual (comparison W k0 j0 k1 j1 n) p0 p1)).trace := by
  rw [← Matrix.trace_sub,← Matrix.mul_sub,actual_recorded_residual]

/-- Conditional exactly on the independently evaluated balance in (g).
This premise is explicit and is NOT discharged by this module. -/
theorem actual_recorded_pairing_of_balance (W : WindowUnitaryFamily)
    (k0 k1 k2 n : ℕ) (j0 : Word k0) (j1 : Word k1) (j2 : Word k2)
    (p0 p1 sigma : Operator (Copies FullRecord n))
    (hbalance : residual (comparison W k0 j0 k1 j1 n) p0 p1=0) :
    (sigma*adjointAction (comparison W k1 j1 k2 j2 n : Operator _) p1).trace=
      (sigma*adjointAction (comparison W k0 j0 k2 j2 n : Operator _) p0).trace := by
  rw [(actual_recorded_balance_iff W k0 k1 k2 n j0 j1 j2 p0 p1).mpr hbalance]















end
end PartV6RecordedPastBalance
