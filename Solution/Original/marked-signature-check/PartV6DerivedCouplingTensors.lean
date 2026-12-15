module
public import PartV6MassResolvedScattering
@[expose] public section

/-!
In the trace expansion the coupling tensors
are obtained by summing the unaffected matrix index in the ACTUAL response.
They are not a new interaction Hamiltonian. On a represented rectangular
sector, the two partial traces below are forced by the left/right actions.
No proportionality to a single common scalar for each factor is assumed
or claimed by these identities.
-/
namespace PartV6DerivedCouplingTensors
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6CoupledCurrentResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def leftTensor (K : Operator (α × β)) : Operator α :=
  fun a b => ∑ n : β,K (a,n) (b,n)

def rightTensor (K : Operator (α × β)) : Operator β :=
  fun m n => ∑ a : α,K (a,n) (a,m)

def rectangularGenerator (HL : Operator α) (HR : Operator β) : Operator (α × β) :=
  HL ⊗ₖ (1:Operator β) - (1:Operator α) ⊗ₖ HRᵀ

omit [DecidableEq α] in
theorem left_trace (HL : Operator α) (K : Operator (α × β)) :
    ((HL ⊗ₖ (1:Operator β))*K).trace=(HL*leftTensor K).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,leftTensor]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

omit [DecidableEq β] in
theorem right_trace (HR : Operator β) (K : Operator (α × β)) :
    (((1:Operator α) ⊗ₖ HRᵀ)*K).trace=(HR*rightTensor K).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.transpose_apply,rightTensor]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.mul_sum]
  calc
    _ = ∑ a : α, ∑ m : β, ∑ n : β, HR m n*K (a,m) (a,n) := by
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ m : β, ∑ a : α, ∑ n : β, HR m n*K (a,m) (a,n) := Finset.sum_comm
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro m _
  exact Finset.sum_comm

theorem rectangular_trace (HL : Operator α) (HR : Operator β)
    (K : Operator (α × β)) :
    (rectangularGenerator HL HR*K).trace=
      (HL*leftTensor K).trace-(HR*rightTensor K).trace := by
  rw [rectangularGenerator,Matrix.sub_mul,Matrix.trace_sub,left_trace,right_trace]

def responseTensor (R O : Operator FullRecord) : Operator FullRecord :=
  Complex.I • (R*O-O*R)

theorem response_tensor_pairing (R O G : Operator FullRecord) :
    response R O G=(G*responseTensor R O).trace := by
  have h1 : (R*(O*G)).trace=(G*(R*O)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R*O) G
  have h2 : (R*(G*O)).trace=(G*(O*R)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm R (G*O)
  simp only [response,responseTensor,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.mul_sub,Matrix.trace_sub,smul_eq_mul,h1,h2]

/-- The sector's two coupling tensors are restrictions of the same event
response. J is its matrix-unit representation, not an independent state. -/
theorem represented_rectangular_response (R O : Operator FullRecord)
    (J : Matrix FullRecord (α × β) ℂ) (HL : Operator α) (HR : Operator β) :
    response R O (J*rectangularGenerator HL HR*Jᴴ)=
      (HL*leftTensor (Jᴴ*responseTensor R O*J)).trace-
        (HR*rightTensor (Jᴴ*responseTensor R O*J)).trace := by
  rw [response_tensor_pairing]
  have ht : ((J*rectangularGenerator HL HR*Jᴴ)*responseTensor R O).trace=
      (rectangularGenerator HL HR*(Jᴴ*responseTensor R O*J)).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm J (rectangularGenerator HL HR*Jᴴ*responseTensor R O)
  rw [ht,rectangular_trace]

/-- Actual source, mass-root momentum, and Pauli-Fourier event selection.
The tensor expression has no supplied numerical coupling coefficient. -/
theorem generated_coupling_tensors (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (J : Matrix FullRecord (α × β) ℂ)
    (HL : Operator α) (HR : Operator β) :
    let Q := eventProjection a Mregion
    let O := Q*representedCurrent (parent W k j) P v*Q
    let K := Jᴴ*responseTensor (fullSource W k j) O*J
    response (fullSource W k j) O (J*rectangularGenerator HL HR*Jᴴ)=
      (HL*leftTensor K).trace-(HR*rightTensor K).trace :=
  represented_rectangular_response _ _ _ _ _







end
end PartV6DerivedCouplingTensors
