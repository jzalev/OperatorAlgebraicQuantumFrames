module
public import PartVPropagation
@[expose] public section

/-! The zero-event selection is evaluated on the propagated operator.
Geometric incidence alone is not substituted for nonzero source weight.
The complete source cross terms are retained. -/
namespace PartVArrivalWeights
open BoundaryV2 ChallengeIV MarkedSignatures PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem arrival_entry (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (ρ : M) (η ξ : Word n) (i j : Index) :
    arrival W n a ρ (η,i) (ξ,j) =
      eventIndicator {0} (pauliFourierEventPosition n a η) *
      eventIndicator {0} (pauliFourierEventPosition n a ξ) *
        (path W n η * ρ * (path W n ξ)ᴴ) i j := by
  simp only [arrival,PartVPropagation.eventSupport,BoundaryV2.eventProjector,Matrix.diagonal_mul,
    Matrix.mul_diagonal,coherent]
  ring

theorem arrival_weight (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (ρ : M) :
    (arrival W n a ρ).trace = ∑ η : Word n,
      eventIndicator {0} (pauliFourierEventPosition n a η) *
        (path W n η * ρ * (path W n η)ᴴ).trace := by
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,arrival_entry,
    eventIndicator_mul_self,Finset.mul_sum]

theorem arrival_nonzero (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (ρ : M) (h : ρ.PosSemidef) :
    arrival W n a ρ≠0 ↔ (arrival W n a ρ).trace≠0 := by
  exact not_congr (arrival_positive W n a ρ h).trace_eq_zero_iff.symm

theorem coherent_sum (W : WindowUnitaryFamily) (n : ℕ) (F : Fin 4 → M) :
    coherent W n (∑ μ, F μ) = ∑ μ, coherent W n (F μ) := by
  ext p q
  simp [coherent,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]

theorem arrival_sum (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (F : Fin 4 → M) :
    arrival W n a (∑ μ, F μ) = ∑ μ, arrival W n a (F μ) := by
  simp only [arrival,coherent_sum,Matrix.mul_sum,Matrix.sum_mul]

/-- Off-diagonal source terms are included before event restriction.
This does not replace the source by a diagonal statistical mixture. -/
theorem source_cross_terms (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (ρ : M) :
    arrival W n a ρ = ∑ μ : Fin 4, ∑ ν : Fin 4,
      arrival W n a (pauliLine μ * ρ * pauliLine ν) := by
  have he : (∑ μ : Fin 4, ∑ ν : Fin 4, pauliLine μ * ρ * pauliLine ν)=ρ := by
    simp only [← Matrix.mul_sum,pauliLine_sum,mul_one,← Matrix.sum_mul,one_mul]
  have h := congrArg (arrival W n a) he
  simpa only [arrival_sum] using h.symm




end
end PartVArrivalWeights
