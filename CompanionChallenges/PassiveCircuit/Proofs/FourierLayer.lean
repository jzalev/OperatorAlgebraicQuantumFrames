module
public import BranchNetwork
public import Solution.WindowGeometry
@[expose] public section
/-! The existing D057 Pauli characters applied entry by entry to the actual
S.V.0(ii) direct sum of gates. No choice of input or policy occurs here. -/
namespace PalomarChallenge.FourierLayer
open Part8Draft Part9Draft BranchNetwork
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def sign (n : ℕ) (s η : Word n) : ℂ := (fourierKernel n s η : ℂ)

theorem orthogonal (n : ℕ) (η ξ : Word n) :
    ∑ s : Word n, sign n s η * sign n s ξ = if η = ξ then (4:ℂ)^n else 0 := by
  have hr : ∑ s : Word n, fourierKernel n s η * fourierKernel n s ξ =
      if η = ξ then (4:ℝ)^n else 0 := by
    simp only [fourierKernel_source]
    rw [(wordSourceEquiv n).sum_comp (fun s => BoundaryV2.pauliFourierKernel n s
      (wordSourceEquiv n η) * BoundaryV2.pauliFourierKernel n s (wordSourceEquiv n ξ)),
      BoundaryV2.pauliFourierKernel_dual_orthogonality]
    simp only [Equiv.apply_eq_iff_eq]
  simpa [sign,apply_ite Complex.ofReal] using congrArg Complex.ofReal hr

def fourier (n : ℕ) : Operator (Word n) :=
  fun s η => ((2:ℂ)^n)⁻¹ * sign n s η

theorem unitary (n : ℕ) : IsMatrixUnitary (fourier n) := by
  have h : (fourier n)ᴴ * fourier n = 1 := by
    ext η ξ
    rw [Matrix.mul_apply]
    calc
      _ = ((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹ * ∑ s : Word n, sign n s η * sign n s ξ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        simp [Matrix.conjTranspose_apply, fourier, sign]
        ring
      _ = _ := by
        rw [orthogonal, Matrix.one_apply]
        by_cases e : η = ξ
        · rw [ite_eq_left e, ite_eq_left e, ← mul_inv, ← mul_pow]
          norm_num
        · simp [e]
  exact ⟨h, mul_eq_one_comm.mp h⟩

def coefficient (n : ℕ) (G : Word n → Gate) (s : Word n) : Gate :=
  ((4:ℂ)^n)⁻¹ • ∑ ξ : Word n, sign n s ξ • G ξ

theorem resolve (n : ℕ) (G : Word n → Gate) (η : Word n) :
    ∑ s : Word n, sign n s η • coefficient n G s = G η := by
  unfold coefficient
  simp_rw [smul_comm (sign n _ η) (((4:ℂ)^n)⁻¹),Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ ξ : Word n, (((4:ℂ)^n)⁻¹ * (∑ s : Word n, sign n s η * sign n s ξ)) • G ξ := by
      apply Finset.sum_congr rfl
      intro ξ _
      rw [Finset.mul_sum, Finset.sum_smul]
    _ = _ := by simp [orthogonal, mul_ite, ite_smul]

def mode (n : ℕ) (s : Word n) : Operator (Word n) := Matrix.diagonal (sign n s)

/-- In the ordering of the actual recursion, the entire controlled layer
is the sum of its character components. -/
theorem full_layer (n : ℕ) (G : Word n → Gate) :
    controlled n G =
      ∑ s : Word n, (coefficient n G s ⊗ₖ mode n s).submatrix (prefixOrder n) (prefixOrder n) := by
  ext ⟨⟨η,μ⟩,a⟩ ⟨⟨ξ,ν⟩,b⟩ : 1
  change (if η = ξ then G η (μ,a) (ν,b) else 0) = _
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, prefixOrder,
    Equiv.coe_fn_mk, mode, Matrix.diagonal_apply]
  by_cases e : η = ξ
  · subst ξ
    have h := congrArg (fun M : Gate => M (μ,a) (ν,b)) (resolve n G η)
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ite_true,mul_comm] using h.symm
  · simp [e]

theorem on_network (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :
    network V k j (n+1) =
      (∑ s : Word n, (coefficient n (gates V k j n) s ⊗ₖ mode n s).submatrix
        (prefixOrder n) (prefixOrder n)) * padded n (network V k j n) := by
  rw [network, full_layer]

theorem zero_sign (n : ℕ) (s : Word n) : sign n s (blank n) = 1 := by
  induction n with
  | zero => simp [sign,fourierKernel]
  | succ n ih =>
    rcases s with ⟨s,μ⟩
    simpa [sign, fourierKernel, blank, pauliCharacter] using ih s

theorem constant_layer (p : ArcFamily.Arc) (k : ℕ) (j : Word k) (n : ℕ) (s : Word n) :
    coefficient n (gates (ArcFamily.parent p) k j n) s =
    if s = blank n then closedDilation (ArcFamily.parent p 0 ()) else 0 := by
  have h : (∑ η : Word n, sign n s η) = if s = blank n then (4:ℂ)^n else 0 := by
    have hs (η : Word n) : sign n s η = sign n η s := by
      unfold sign
      rw [fourierKernel_source,fourierKernel_source]
      exact congrArg Complex.ofReal (BoundaryV2.pauliFourierKernel_symm _ _ _)
    simpa only [zero_sign,mul_one,hs] using orthogonal n s (blank n)
  change ((4:ℂ)^n)⁻¹ • (∑ η : Word n, sign n s η • closedDilation (ArcFamily.parent p 0 ())) = _
  rw [← Finset.sum_smul,h]
  split <;> simp

#print axioms on_network
#print axioms unitary
#print axioms constant_layer
end
end PalomarChallenge.FourierLayer
