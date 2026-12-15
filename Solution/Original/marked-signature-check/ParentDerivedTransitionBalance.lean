module
public import ParentDerivedRecordedProfiles
@[expose] public section

/-! Diagonal entries of each ordered defect on the four complete Pauli lines.
These are consequences of one parent, without selecting a second parent
or assuming an independent transition or conservation law. -/
namespace ParentDerivedTransitionBalance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open ChallengeIV BoundaryV2 ActualJointSpectrum MarkedSignatures ParentDerivedAlgebra
open scoped Matrix BigOperators Kronecker ComplexOrder

def weight (V : U4) (a b i j : Fin 4) : ℂ :=
  Matrix.trace (pauliLine i * adjointAction (plaquette V a b) (pauliLine j))

def changeEntry (V : U4) (a b i j : Fin 4) : ℂ :=
  Matrix.trace (pauliLine i * act (defect V a b) (pauliLine j))

theorem temporal (V : U4) (a b i : Fin 4) :
    weight V a b i 0 = lineWeight (plaquette V a b) i := rfl

theorem difference (V : U4) (a b i j : Fin 4) :
    changeEntry V a b i j = weight V a b i j - if i = j then 1 else 0 := by
  rw [changeEntry,defect_apply,Matrix.mul_sub,Matrix.trace_sub,pauliLine_product,weight]
  split_ifs <;> simp [trace_line]

theorem positive_entry (V : U4) (a b i j : Fin 4) : 0 ≤ weight V a b i j := by
  let T := pauliLine i * plaquette V a b * pauliLine j
  have ht : (T*Tᴴ).trace = weight V a b i j := by
    have hm : T*Tᴴ = pauliLine i * adjointAction (plaquette V a b) (pauliLine j) *
        pauliLine i := by
      simp only [T,adjointAction,Matrix.conjTranspose_mul,pauliLine_selfadjoint]
      rw [← Matrix.mul_assoc _ (pauliLine j),Matrix.mul_assoc _ (pauliLine j) (pauliLine j),
        pauliLine_product,ite_eq_left rfl]
      simp only [Matrix.mul_assoc]
    rw [hm,line_compression,Matrix.trace_smul,trace_line,smul_eq_mul,mul_one,weight]
  rw [← ht]
  exact (Matrix.posSemidef_self_mul_conjTranspose T).trace_nonneg

theorem reverse_entry (V : U4) (a b i j : Fin 4) :
    weight V b a i j = weight V a b j i := by
  rw [weight,weight,plaquette_reverse V a b,adjointAction,adjointAction,
    Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (plaquette V a b),← Matrix.mul_assoc (plaquette V a b),
    Matrix.trace_mul_comm _ (pauliLine j)]
  simp only [Matrix.mul_assoc]

theorem row_total (V : U4) (a b i : Fin 4) :
    ∑ j, weight V a b i j = 1 := by
  simp only [weight,adjointAction,← Matrix.trace_sum,← Matrix.mul_sum,
    ← Matrix.sum_mul,pauliLine_sum,mul_one,(plaquette_unitary V a b).2,trace_line]

theorem col_total (V : U4) (a b j : Fin 4) :
    ∑ i, weight V a b i j = 1 := by
  simp only [weight,← Matrix.trace_sum,← Matrix.sum_mul,pauliLine_sum,one_mul]
  exact (trace_conj _ (plaquette_unitary V a b) _).trans (trace_line j)

theorem entry_bounds (V : U4) (a b i j : Fin 4) :
    0 ≤ weight V a b i j ∧ weight V a b i j ≤ 1 := by
  refine ⟨positive_entry _ _ _ _ _,?_⟩
  rw [← row_total V a b i]
  exact Finset.single_le_sum (fun x _ => positive_entry V a b i x) (Finset.mem_univ j)

theorem zero_sums (V : U4) (a b : Fin 4) :
    (∀ i, ∑ j, changeEntry V a b i j = 0) ∧
    (∀ j, ∑ i, changeEntry V a b i j = 0) := by
  constructor <;> intro k <;>
    simp [difference,Finset.sum_sub_distrib,row_total,col_total]

theorem translate (V : U4) (c a b i j : Fin 4) :
    weight V (pauliProductLabel c a) (pauliProductLabel c b)
      (pauliProductLabel c i) (pauliProductLabel c j) = weight V a b i j := by
  rw [weight,← plaquette_receiving,← line_receiving,← line_receiving]
  exact common_coordinates_trace ⟨windowBranch c,windowBranch_unitary c⟩ _ _ _

theorem from_temporal (V : U4) (a b i j : Fin 4) :
    weight V a b i j =
      lineWeight (plaquette V (pauliProductLabel j a) (pauliProductLabel j b))
        (pauliProductLabel j i) := by
  rw [← translate V j a b i j,receiving_label_self,temporal]

theorem temporal_pairing (V : U4) (a b i : Fin 4) :
    lineWeight (plaquette V a b) i =
      lineWeight (plaquette V (pauliProductLabel i b) (pauliProductLabel i a)) i := by
  have ht : ∀ j, pauliProductLabel j 0 = j := by decide
  rw [← temporal,reverse_entry V b a i 0,from_temporal,ht]

theorem recovered_entry (V : U4) (p q r : Face) (a b : Fin 4) :
    pauliLine a * act (∑ i : labels V p, ∑ n : labels V q,
      ∑ i' : labels V p, ∑ n' : labels V q,
        connection V p q r i.val n.val i'.val n'.val) (pauliLine b) * pauliLine a =
      changeEntry V r.val.1 r.val.2 a b • pauliLine a := by
  rw [recover_actual_defect,line_compression,changeEntry]







end
end ParentDerivedTransitionBalance
