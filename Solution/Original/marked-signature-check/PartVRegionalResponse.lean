module
public import PartVRegionalCount
public import PartVActualCarrierAdvance
public import PartVGeneratedCornerMatch
@[expose] public section

/-! V.4(iii),(iv): observable differences on the selected branch, including
the actual closed-history source restriction and the existing child window.
The event maps below are the observables being evaluated, not an assumed
flow, force law or new state. -/
namespace PartVRegionalResponse
open BoundaryV2 ChallengeIV PartVRegionalCount PartVOccurrenceProducts
open PartVActualSourceState PartVRepresentedSource
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem observable_change (R U A B : Operator κ) :
    (adjointAction U R*B).trace-(R*A).trace =
      (R*(adjointAction Uᴴ B-A)).trace := by
  have ht : (adjointAction U R*B).trace=(R*adjointAction Uᴴ B).trace := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U*(R*Uᴴ*B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R*Uᴴ*B)*U).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [ht,Matrix.mul_sub,Matrix.trace_sub]

def changeValue (R U : Operator (ι × κ)) (xMinus xPlus : ι → EventPoint)
    (A B : ι → Operator κ) (M : Set EventPoint) : ℂ :=
  value (adjointAction U R) xPlus B M-value R xMinus A M

theorem change_as_incoming_pairing (R U : Operator (ι × κ))
    (xMinus xPlus : ι → EventPoint) (A B : ι → Operator κ) (M : Set EventPoint) :
    changeValue R U xMinus xPlus A B M =
      (R*(adjointAction Uᴴ (regional xPlus B M)-regional xMinus A M)).trace :=
  observable_change R U _ _

theorem change_smul (z : ℂ) (R U : Operator (ι × κ))
    (xMinus xPlus : ι → EventPoint) (A B : ι → Operator κ) (M : Set EventPoint) :
    changeValue (z • R) U xMinus xPlus A B M=
      z*changeValue R U xMinus xPlus A B M := by
  simp only [changeValue,value,adjointAction,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,mul_sub]

theorem change_additive (R U : Operator (ι × κ))
    (xMinus xPlus : ι → EventPoint) (A B : ι → Operator κ)
    (M N : Set EventPoint) (h : Disjoint M N) :
    changeValue R U xMinus xPlus A B (M∪N) =
      changeValue R U xMinus xPlus A B M+changeValue R U xMinus xPlus A B N := by
  simp only [changeValue,value_additive _ _ _ M N h]
  ring

theorem value_zero_off_spectrum (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (p : EventPoint) (hp : p∉BoundaryV2.eventSupport x) :
    value R x A {p}=0 := by
  classical
  rw [value_leaf_sum]
  apply Finset.sum_eq_zero
  intro η _
  have hn : x η≠p := by
    intro he
    apply hp
    exact Finset.mem_image.mpr ⟨η,Finset.mem_univ _,he⟩
  simp [eventIndicator,hn]

theorem value_atomic_on (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) (S : Finset EventPoint)
    (hS : BoundaryV2.eventSupport x⊆S) :
    value R x A M = ∑ p∈S,eventIndicator M p*value R x A {p} := by
  classical
  rw [value_atomic R x A M]
  exact Finset.sum_subset hS (by
    intro p _ hp
    rw [value_zero_off_spectrum R x A p hp,mul_zero])

theorem change_atomic (R U : Operator (ι × κ))
    (xMinus xPlus : ι → EventPoint) (A B : ι → Operator κ) (M : Set EventPoint) :
    changeValue R U xMinus xPlus A B M =
      ∑ p∈(BoundaryV2.eventSupport xMinus∪BoundaryV2.eventSupport xPlus),
        eventIndicator M p*changeValue R U xMinus xPlus A B {p} := by
  classical
  let S := BoundaryV2.eventSupport xMinus∪BoundaryV2.eventSupport xPlus
  have hm : BoundaryV2.eventSupport xMinus⊆S := Finset.subset_union_left
  have hp : BoundaryV2.eventSupport xPlus⊆S := Finset.subset_union_right
  change value (adjointAction U R) xPlus B M-value R xMinus A M=_
  rw [value_atomic_on _ xPlus B M S hp,value_atomic_on R xMinus A M S hm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [changeValue,mul_sub]

theorem branch_weight_preserved (R : Operator κ) (U : Matrix.unitaryGroup κ ℂ) :
    (adjointAction (U:Operator κ) R).trace=R.trace :=
  trace_adjointAction ((Unitary.mem_iff.mp U.property).1)

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m
local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m

def incomingSource (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) : Operator (Word L × Copies Source m) :=
  restriction
    ((1:Operator (Word L)) ⊗ₖ
      PartVSourcePauliFrame.pauliOccurrenceInclusion (PartVPropagation.parent W k j) m)
    (diagonalBlock (firstJointRecord W k j L m) μ)

theorem incomingSource_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) : (incomingSource W k j L m μ).PosSemidef :=
  restriction_positive _ _ ((firstJointRecord_positive W k j L m).submatrix _)

theorem copy_unitary (U : Matrix.unitaryGroup Source ℂ) (m : ℕ) :
    IsMatrixUnitary (copyMap (U:Operator Source) m) := by
  have hU : IsMatrixUnitary (U:Operator Source) := Unitary.mem_iff.mp U.property
  induction m with
  | zero => constructor <;> simp [copyMap]
  | succ m ih =>
    constructor
    · change ((U:Operator Source) ⊗ₖ copyMap (U:Operator Source) m)ᴴ *
        ((U:Operator Source) ⊗ₖ copyMap (U:Operator Source) m)=1
      rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hU.1,ih.1,
        Matrix.one_kronecker_one]
    · change ((U:Operator Source) ⊗ₖ copyMap (U:Operator Source) m) *
        ((U:Operator Source) ⊗ₖ copyMap (U:Operator Source) m)ᴴ=1
      rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hU.2,ih.2,
        Matrix.one_kronecker_one]

def childComparison (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) : Matrix.unitaryGroup (Word L × Copies Source m) ℂ :=
  let U := PartVActualCarrierAdvance.nextComparison W k 0 j () μ
  let C := copyMap (U:Operator Source) m
  ⟨(1:Operator (Word L)) ⊗ₖ C,by
    have hC : IsMatrixUnitary C := copy_unitary U m
    constructor <;>
      simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,hC.1,hC.2,Matrix.one_mul,Matrix.one_kronecker_one]⟩

/-- All input states and comparison matrices in this application are
computed from the same closed history family W and selected prefix j. -/
theorem generated_branch_response (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (xMinus xPlus : Word L → EventPoint)
    (A B : Word L → Operator (Copies Source m)) (M : Set EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    changeValue R U xMinus xPlus A B M =
      (R*(adjointAction Uᴴ (regional xPlus B M)-regional xMinus A M)).trace :=
  change_as_incoming_pairing _ _ _ _ _ _ _

theorem generated_branch_weight (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4) :
    (adjointAction (childComparison W k j L m μ : Operator (Word L × Copies Source m))
      (incomingSource W k j L m μ)).trace=(incomingSource W k j L m μ).trace :=
  branch_weight_preserved _ _

/-- Apply the response to the existing V.2 childDescription, with the
actual retained source contribution. The incoming matrix is its original
selected block, not a state chosen to fit an outgoing count. -/
theorem actual_v2_count_response (A₀ : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (μ : Fin 4) (xMinus xPlus : Word L → EventPoint)
    (A B : Word L → Operator (Copies FullRecord m)) (M : Set EventPoint) :
    let S := retainedContribution A₀ W h ell k j L m F G
    let R := PartVCarrierHistory.recordBlock S μ μ
    let U : Operator (Word L × Copies FullRecord m) :=
      PartVCarrierHistory.liftCarrier (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    value (PartVCarrierHistory.childDescription S 1 (H μ*star G) μ) xPlus B M-
      value R xMinus A M=
      (R*(adjointAction Uᴴ (regional xPlus B M)-regional xMinus A M)).trace := by
  dsimp only
  rw [PartVCarrierHistory.childDescription_eq_ordered]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  exact observable_change _ _ _ _

def closedOccurrenceBlock (A₀ : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4) :
    Operator (Fin 4 × (Word L × Copies FullRecord m)) :=
  let S := retainedContribution A₀ W h ell k j L m F G
  let U := fun a => (PartVForcedIncomingRestriction.childComparisons m L G H a :
    Operator (Word L × Copies FullRecord m))
  let V := PartVPropagation.parent W k j
  (PartV3ClosedEntanglement.closedWithRetained V *
    Matrix.single (0:Fin 4) 0
      (PartVForcedIncomingRestriction.incoming V
        (adjointAction (PartVCarrierDilationMatch.control U) S)) *
    (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × (Word L × Copies FullRecord m)))) μ μ

theorem closed_block_eq_existing_child (A₀ : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4) :
    closedOccurrenceBlock A₀ W h ell k j L m F G H μ =
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        PartVCarrierHistory.childDescription
          (retainedContribution A₀ W h ell k j L m F G) 1 (H μ*star G) μ :=
  PartVForcedIncomingRestriction.actual_v2_v3_match A₀ W h ell k j L m F G H μ

/-- The count is evaluated on the literal closed-dilation block, including
its temporal corner; the equality with the V.2 count is then proved. -/
theorem closed_block_count (A₀ : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (xPlus : Word L → EventPoint) (B : Word L → Operator (Copies FullRecord m))
    (M : Set EventPoint) :
    (closedOccurrenceBlock A₀ W h ell k j L m F G H μ *
      ((1:Operator (Fin 4)) ⊗ₖ regional xPlus B M)).trace =
      value (PartVCarrierHistory.childDescription
        (retainedContribution A₀ W h ell k j L m F G) 1 (H μ*star G) μ) xPlus B M := by
  rw [closed_block_eq_existing_child,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.trace_kronecker]
  simp [value]












end
end PartVRegionalResponse
