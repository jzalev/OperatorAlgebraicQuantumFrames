module
public import PartVGeneratedState
public import PartVPureSource
@[expose] public section

/-! The two-record source is extracted from the SAME closed refinement.
No source pairing, positive input, or source rank is supplied as a premise.
The full coherence is retained before either record is selected. -/
namespace PartVGeneratedEntanglement
open BoundaryV2 ChallengeIV MarkedSignatures PartVPropagation PartVReceivingFrame
open PartVGeneratedState PartVEntangledCarriers PartVConditionalCarriers PartVPureSource
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def twoRecordEquiv : Word 2 ≃ Label × Label where
  toFun p := (p.1.2,p.2)
  invFun p := (((),p.1),p.2)
  left_inv := by rintro ⟨⟨u,i⟩,j⟩; cases u; rfl
  right_inv := by rintro ⟨i,j⟩; rfl

def sourceCoefficient (W : WindowUnitaryFamily) : Operator Label :=
  fun μ ν => PartVGeneratedState.coefficient W 2 (((),μ),ν)

def source (W : WindowUnitaryFamily) : Operator (Label × Label) :=
  (historyDensity W 2 (pauliLine 0)).submatrix twoRecordEquiv.symm twoRecordEquiv.symm

theorem source_outer (W : WindowUnitaryFamily) :
    source W=rawOuter (sourceCoefficient W) (sourceCoefficient W) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [source,Matrix.submatrix_apply,history_coefficients,sourceCoefficient,
    rawOuter,Matrix.vecMulVec_apply,vec,Pi.star_apply]
  rfl

theorem source_positive (W : WindowUnitaryFamily) : (source W).PosSemidef :=
  (generated_history_positive W 2).submatrix _

theorem source_trace (W : WindowUnitaryFamily) : (source W).trace=1 := by
  have ht := history_trace W 1 (pauliLine 0)
  rw [trace_line] at ht
  change (∑ p : Label × Label,
    historyDensity W 2 (pauliLine 0) (twoRecordEquiv.symm p) (twoRecordEquiv.symm p))=1
  exact (twoRecordEquiv.symm.sum_comp
    (fun p : Word 2 => historyDensity W 2 (pauliLine 0) p p)).trans ht

theorem source_rank (W : WindowUnitaryFamily) : (source W).rank=1 := by
  have hle := Matrix.rank_vecMulVec_le (vec (sourceCoefficient W))
    (star (vec (sourceCoefficient W)))
  change (rawOuter (sourceCoefficient W) (sourceCoefficient W)).rank≤1 at hle
  rw [← source_outer] at hle
  have hn : (source W).rank≠0 := by
    intro hz
    have h0 := Module.finrank_zero_iff.mp hz
    have hm : (source W).mulVecLin=0 :=
      LinearMap.range_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h0)
    have he : source W=0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero,Matrix.toLin'_apply'] using hm
    have ht := source_trace W
    rw [he,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  omega

theorem source_separable_iff (W : WindowUnitaryFamily) :
    PartVPositiveTensor.Separable (source W) ↔ (sourceCoefficient W).rank≤1 := by
  rw [source_outer,pure_separable_iff]

theorem source_marginal_rank (W : WindowUnitaryFamily) :
    (leftMarginal (source W)).rank=(sourceCoefficient W).rank := by
  rw [source_outer,marginal_rank]

theorem actual_conditional_partner (W : WindowUnitaryFamily)
    (F : Matrix.unitaryGroup Label ℂ) (μ : Label) :
    PartVPauliCarrierDilation.closedPauliBoundaryBlock
      (adjointAction ((F:Operator Label) ⊗ₖ (1:Operator Label)) (source W)) μ μ =
        Matrix.single μ μ (1:ℂ) ⊗ₖ partner ((F:Operator Label)*sourceCoefficient W) μ := by
  rw [source_outer]
  exact arbitrary_direction _ _ _

theorem actual_unselected_partner (W : WindowUnitaryFamily)
    (F : Matrix.unitaryGroup Label ℂ) :
    (∑ μ : Label, partner ((F:Operator Label)*sourceCoefficient W) μ)=
      ∑ μ : Label, partner (sourceCoefficient W) μ := unselected_partner F _

theorem updated_source (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    adjointAction (U:Operator (Label × Label)) (source W)=
      rawOuter (act (U:Operator (Label × Label)) (sourceCoefficient W))
        (act (U:Operator (Label × Label)) (sourceCoefficient W)) := by
  rw [source_outer,adjointAction,outer_left,outer_right]

theorem updated_positive (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    (adjointAction (U:Operator (Label × Label)) (source W)).PosSemidef := by
  simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
    (source_positive W).conjTranspose_mul_mul_same ((U:Operator (Label × Label))ᴴ)

theorem updated_trace (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    (adjointAction (U:Operator (Label × Label)) (source W)).trace=1 := by
  have hU : (U:Operator (Label × Label))ᴴ*(U:Operator (Label × Label))=1 :=
    (Unitary.mem_iff.mp U.property).1
  rw [adjointAction,Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,one_mul,source_trace]

theorem updated_rank (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    (adjointAction (U:Operator (Label × Label)) (source W)).rank=1 := by
  have hU : (U:Operator (Label × Label))ᴴ*(U:Operator (Label × Label))=1 :=
    (Unitary.mem_iff.mp U.property).1
  have hi : (U:Operator (Label × Label))ᴴ *
      adjointAction (U:Operator (Label × Label)) (source W) * (U:Operator (Label × Label))=
        source W := by
    unfold adjointAction
    calc
      _ = ((U:Operator (Label × Label))ᴴ*(U:Operator (Label × Label)))*source W*
        ((U:Operator (Label × Label))ᴴ*(U:Operator (Label × Label))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,one_mul,mul_one]
  have hle : (adjointAction (U:Operator (Label × Label)) (source W)).rank≤(source W).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge : ((U:Operator (Label × Label))ᴴ *
      adjointAction (U:Operator (Label × Label)) (source W) * (U:Operator (Label × Label))).rank≤
        (adjointAction (U:Operator (Label × Label)) (source W)).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [hi] at hge
  exact (le_antisymm hle hge).trans (source_rank W)

theorem updated_separable_iff (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    PartVPositiveTensor.Separable (adjointAction (U:Operator (Label × Label)) (source W)) ↔
      (act (U:Operator (Label × Label)) (sourceCoefficient W)).rank≤1 := by
  rw [updated_source,pure_separable_iff]

theorem updated_marginal_rank (W : WindowUnitaryFamily)
    (U : Matrix.unitaryGroup (Label × Label) ℂ) :
    (leftMarginal (adjointAction (U:Operator (Label × Label)) (source W))).rank=
      (act (U:Operator (Label × Label)) (sourceCoefficient W)).rank := by
  rw [updated_source,marginal_rank]















end
end PartVGeneratedEntanglement
