module
public import PartV6FramePairCheck
public import PartV6RangeCheck
@[expose] public section

/-! Reconstruct the one-hop event-conditioned response without discarding
coherences or replacing event selection by the weights of a separate model.
The positive Gram identity is kept distinct from a spatial radial impulse. -/
namespace PartV6RelativeMotionReconstruction
open BoundaryV2 ChallengeIV PartVRegionalResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def selectedWeight (ρ P : Operator ι) : ℂ := (P*ρ*P).trace

def selectedValue (ρ P O : Operator ι) : ℂ := (P*ρ*P*O).trace

omit [DecidableEq ι] in
theorem selectedValue_pull (ρ P O : Operator ι) :
    selectedValue ρ P O = (ρ*(P*O*P)).trace := by
  unfold selectedValue
  calc
    _ = (P*(ρ*P*O)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem selectedWeight_pull (ρ P : Operator ι) :
    selectedWeight ρ P = (ρ*(P*P)).trace := by
  unfold selectedWeight
  rw [Matrix.trace_mul_comm (P*ρ) P, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P*P)]

theorem conditioned_change (ρ U Pminus Pplus Ominus Oplus : Operator ι)
    (hminus : selectedWeight ρ Pminus ≠ 0) (hplus : selectedWeight (adjointAction U ρ) Pplus ≠ 0) :
    let wminus := selectedWeight ρ Pminus
    let wplus := selectedWeight (adjointAction U ρ) Pplus
    let old := selectedValue ρ Pminus Ominus / wminus
    let new := selectedValue (adjointAction U ρ) Pplus Oplus / wplus
    wplus*(new-old) =
      (ρ*(adjointAction Uᴴ (Pplus*Oplus*Pplus)-Pminus*Ominus*Pminus)).trace -
      (wplus-wminus)*old := by
  dsimp only
  rw [← observable_change, ← selectedValue_pull, ← selectedValue_pull]
  field_simp
  ring

private theorem adjoint_product (U A B : Operator ι) (hU : IsMatrixUnitary U) :
    adjointAction Uᴴ (A*B) = adjointAction Uᴴ A * adjointAction Uᴴ B := by
  simp only [adjointAction, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hU.2, Matrix.one_mul]

/-- One contribution changes the conditional temporal or distance observable.
The other changes which contributions are incident. Neither is discarded. -/
theorem full_event_numerator (ρ U Pminus Pplus Ominus Oplus : Operator ι)
    (hU : IsMatrixUnitary U) :
    let P := adjointAction Uᴴ Pplus
    let δO := adjointAction Uᴴ Oplus-Ominus
    (ρ*(adjointAction Uᴴ (Pplus*Oplus*Pplus)-Pminus*Ominus*Pminus)).trace =
      (ρ*(P*δO*P)).trace +
      (ρ*(P*Ominus*P-Pminus*Ominus*Pminus)).trace := by
  dsimp only
  rw [adjoint_product U _ _ hU, adjoint_product U _ _ hU]
  rw [← Matrix.trace_add, ← Matrix.mul_add]
  congr 2
  noncomm_ring

local instance sourceCopyEq (m : ℕ) :
    DecidableEq (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

/-- Application to the same generated selected density and child comparison
used in the current V.4 theorem. The event and occurrence observables must
be those representing the selected pair in the two snapshots. -/
theorem generated_event_numerator (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4)
    (Pminus Pplus Ominus Oplus : Operator (Word L ×
      PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m)) :
    let ρ := incomingSource W k j L m μ
    let U := (childComparison W k j L m μ).val
    let P := adjointAction Uᴴ Pplus
    let δO := adjointAction Uᴴ Oplus-Ominus
    selectedValue (adjointAction U ρ) Pplus Oplus-selectedValue ρ Pminus Ominus =
      (ρ*(P*δO*P)).trace +
      (ρ*(P*Ominus*P-Pminus*Ominus*Pminus)).trace := by
  dsimp only
  rw [selectedValue_pull, selectedValue_pull, observable_change]
  exact full_event_numerator _ _ _ _ _ _ (Unitary.mem_iff.mp
    (childComparison W k j L m μ).property)

theorem order_difference_gram (A B : Operator ι)
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    (A-B)ᴴ*(A-B) = 2 • (1 : Operator ι) - Aᴴ*B-Bᴴ*A := by
  rw [Matrix.conjTranspose_sub]
  noncomm_ring [hA.1,hB.1]

/-- A positive quadratic loss is already fixed by the symmetric reciprocal
comparison. This identity supplies no identification with a radial impulse. -/
theorem reciprocal_loss (ρ A B : Operator ι)
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    (ρ*(2 • (1 : Operator ι)-Aᴴ*B-Bᴴ*A)).trace =
      (ρ*((A-B)ᴴ*(A-B))).trace := by rw [order_difference_gram A B hA hB]

theorem reciprocal_loss_nonnegative {ρ : Operator ι} (positive : ρ.PosSemidef)
    (A B : Operator ι) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    0 ≤ (ρ*(2 • (1 : Operator ι)-Aᴴ*B-Bᴴ*A)).trace := by
  rw [reciprocal_loss ρ A B hA hB]
  have ht : (ρ*((A-B)ᴴ*(A-B))).trace = ((A-B)*ρ*(A-B)ᴴ).trace := by
    calc
      _ = (((A-B)ᴴ*(A-B))*ρ).trace := Matrix.trace_mul_comm ρ ((A-B)ᴴ*(A-B))
      _ = ((A-B)ᴴ*((A-B)*ρ)).trace := by rw [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [ht]
  exact (positive.mul_mul_conjTranspose_same (A-B)).trace_nonneg

omit [DecidableEq ι] in
theorem reciprocal_orders (A B : Operator ι) :
    (B-A)ᴴ*(B-A) = (A-B)ᴴ*(A-B) ∧
      (Bᴴ*A-Aᴴ*B) = -(Aᴴ*B-Bᴴ*A) := by
  constructor
  · rw [show B-A = -(A-B) by abel, Matrix.conjTranspose_neg, neg_mul_neg]
  · abel








end
end PartV6RelativeMotionReconstruction
