module
public import PartVRecursiveInteraction
public import PartV6TransportedJointMomentum
@[expose] public section

/-!
Use the EXISTING recursively generated full-record frames and the actual
nonzero-defect support. The occurrence column below is a factorization of
the existing currentSupport; it is not selected to make a momentum total
conserved. No finite source variation replaces recordAction.

For one fixed intrinsic source, the two receiving descriptions give the
same raw retained-source coordinates. The paired matrix is the derived
source-support projector, not a second application of the frame unitary.
The local/incident observable differences must still be evaluated.
-/
namespace PartV6ActualMatchedInclusions
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartVParticleSupport PartVRecursiveInteraction
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n
local instance recordCopyEq (n : ℕ) : DecidableEq (Copies FullRecord n) := copiesDecidableEq _ n

def occurrenceColumn (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) :
    Matrix (Copies FullRecord n) (Copies Source n) ℂ :=
  (frame W k j n : Operator (Copies FullRecord n))*
    (frame W h ell n : Operator (Copies FullRecord n))ᴴ*
      PartVParticleSupport.inclusion (parent W h ell) n

def actualStep (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) :
    Operator (Copies FullRecord n) := recordAction (derivedChildWindow W k j mu) n

theorem actual_step_unitary (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (n : ℕ) : IsMatrixUnitary (actualStep W k j mu n) :=
  recordAction_unitary _ (derivedChildWindow_unitary W k j mu) n

theorem column_gram (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) :
    (occurrenceColumn W h ell k j n)ᴴ*occurrenceColumn W h ell k j n=
      copiedSupport (parent W h ell) n := by
  have hg : (frame W k j n : Operator (Copies FullRecord n))ᴴ*
      (frame W k j n : Operator (Copies FullRecord n))=1 := Unitary.coe_star_mul_self _
  have hf : (frame W h ell n : Operator (Copies FullRecord n))*
      (frame W h ell n : Operator (Copies FullRecord n))ᴴ=1 := Unitary.coe_mul_star_self _
  simp only [occurrenceColumn,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (frame W k j n : Operator (Copies FullRecord n))ᴴ
      (frame W k j n : Operator (Copies FullRecord n)),hg,Matrix.one_mul,
    ← Matrix.mul_assoc (frame W h ell n : Operator (Copies FullRecord n))
      (frame W h ell n : Operator (Copies FullRecord n))ᴴ,hf,
    PartVParticleSupport.inclusion_gram]

theorem column_supported (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) :
    occurrenceColumn W h ell k j n*copiedSupport (parent W h ell) n=
      occurrenceColumn W h ell k j n := by
  simp only [occurrenceColumn,Matrix.mul_assoc,PartVParticleSupport.inclusion_supported]

theorem column_range_is_existing_support (W : WindowUnitaryFamily) (h : ℕ)
    (ell : Word h) (k : ℕ) (j : Word k) (n : ℕ) :
    occurrenceColumn W h ell k j n*(occurrenceColumn W h ell k j n)ᴴ=
      currentSupport (parent W h ell) n (frame W h ell n) (frame W k j n) := by
  simp only [occurrenceColumn,currentSupport,sourceSupport,adjointAction,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem actual_step_column (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) :
    actualStep W k j mu n*occurrenceColumn W h ell k j n=
      occurrenceColumn W h ell (k+1) (j,mu) n := by
  simp only [occurrenceColumn,actualStep,frame_successor,Matrix.mul_assoc]

theorem actual_step_inverse_column (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) :
    (actualStep W k j mu n)ᴴ*occurrenceColumn W h ell (k+1) (j,mu) n=
      occurrenceColumn W h ell k j n := by
  rw [← actual_step_column W h ell k j mu n,← Matrix.mul_assoc,
    (actual_step_unitary W k j mu n).1,Matrix.one_mul]

/-- The paired comparison on the retained source domain is its unit.
There is no supplied range-matching or conservation hypothesis. -/
theorem paired_comparison (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) :
    (occurrenceColumn W h ell (k+1) (j,mu) n)ᴴ*actualStep W k j mu n*
      occurrenceColumn W h ell k j n=copiedSupport (parent W h ell) n := by
  rw [Matrix.mul_assoc,actual_step_column,column_gram]

theorem paired_comparison_gram (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) :
    let C := (occurrenceColumn W h ell (k+1) (j,mu) n)ᴴ*actualStep W k j mu n*
      occurrenceColumn W h ell k j n
    Cᴴ*C=copiedSupport (parent W h ell) n ∧
      C*Cᴴ=copiedSupport (parent W h ell) n := by
  dsimp only
  rw [paired_comparison,copiedSupport_star,copiedSupport_idem]
  exact ⟨rfl,rfl⟩

def representedAt (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (A : Operator (Copies Source n)) :=
  occurrenceColumn W h ell k j n*A*(occurrenceColumn W h ell k j n)ᴴ

/-- Actual frame comparison with BOTH actual occurrence columns. It is
the intrinsic observable difference that remains, not another copy of the
already accounted-for frame conjugation. -/
theorem actual_represented_difference (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ)
    (A B : Operator (Copies Source n)) :
    adjointAction (actualStep W k j mu n)ᴴ
        (representedAt W h ell (k+1) (j,mu) n B)-representedAt W h ell k j n A=
      representedAt W h ell k j n (B-A) := by
  have ht := congrArg Matrix.conjTranspose
    (actual_step_inverse_column W h ell k j mu n)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at ht
  simp only [representedAt,adjointAction,Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((actualStep W k j mu n)ᴴ*occurrenceColumn W h ell (k+1) (j,mu) n)*B*
          ((occurrenceColumn W h ell (k+1) (j,mu) n)ᴴ*actualStep W k j mu n)-
        occurrenceColumn W h ell k j n*A*(occurrenceColumn W h ell k j n)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [actual_step_inverse_column,ht]
      simp only [Matrix.mul_sub,Matrix.sub_mul]

theorem actual_fixed_observable_transport (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) (A : Operator (Copies Source n)) :
    adjointAction (actualStep W k j mu n)ᴴ
      (representedAt W h ell (k+1) (j,mu) n A)=representedAt W h ell k j n A := by
  have he := actual_represented_difference W h ell k j mu n A A
  have hz : representedAt W h ell k j n (0 : Operator (Copies Source n))=0 := by
    simp only [representedAt,Matrix.mul_zero,Matrix.zero_mul]
  rw [sub_self,hz] at he
  exact sub_eq_zero.mp he











end
end PartV6ActualMatchedInclusions
