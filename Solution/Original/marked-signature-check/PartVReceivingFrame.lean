module
public import PartVPropagation
@[expose] public section

/-! The branchwise receiving comparison in the actual recursion forces
the current window into its unit corner.  Coherence remains in the history
factor.  This is derived from the blocks, not imposed as a purity premise. -/
namespace PartVReceivingFrame
open BoundaryV2 ChallengeIV MarkedSignatures PartVPropagation
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem temporal_comparison (μ : Fin 4) :
    pauliLine 0 * (windowBranch μ)ᴴ = (windowBranch μ)ᴴ * pauliLine μ := by
  have hl := line_receiving μ 0
  have hlabel : pauliProductLabel μ 0=μ := by fin_cases μ <;> rfl
  rw [hlabel,adjointAction] at hl
  have he := congrArg (fun A : M => (windowBranch μ)ᴴ*A) hl
  simpa only [← Matrix.mul_assoc,(windowBranch_unitary μ).1,one_mul] using he

theorem receiving_step (V : U4) (μ : Fin 4) :
    pauliLine 0 * branchStep V μ=branchStep V μ := by
  unfold branchStep WindowPauliDilation.effect
  rw [← Matrix.mul_assoc,temporal_comparison]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (pauliLine μ) (pauliLine μ),
    pauliLine_product,ite_true]

theorem receiving_path (W : WindowUnitaryFamily) (n : ℕ) (η : Word (n+1)) :
    pauliLine 0 * path W (n+1) η=path W (n+1) η := by
  change pauliLine 0 * (branchStep (parent W n η.1) η.2 * path W n η.1) = _
  rw [← Matrix.mul_assoc,receiving_step]
  cases η
  rfl

def historyBlock (W : WindowUnitaryFamily) (n : ℕ) (ρ : M)
    (η ξ : Word n) : M := path W n η * ρ * (path W n ξ)ᴴ

def historyDensity (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) : Operator (Word n) :=
  fun η ξ => (historyBlock W n ρ η ξ).trace

theorem historyBlock_scalar (W : WindowUnitaryFamily) (n : ℕ) (ρ : M)
    (η ξ : Word (n+1)) :
    historyBlock W (n+1) ρ η ξ = historyDensity W (n+1) ρ η ξ • pauliLine 0 := by
  have hl : pauliLine 0 * historyBlock W (n+1) ρ η ξ =
      historyBlock W (n+1) ρ η ξ := by
    simp only [historyBlock,← Matrix.mul_assoc,receiving_path]
  have hs := congrArg Matrix.conjTranspose (receiving_path W n ξ)
  simp only [Matrix.conjTranspose_mul,pauliLine_selfadjoint] at hs
  have hr : historyBlock W (n+1) ρ η ξ * pauliLine 0 =
      historyBlock W (n+1) ρ η ξ := by
    unfold historyBlock
    rw [Matrix.mul_assoc,hs]
  have hc := line_compression 0 (historyBlock W (n+1) ρ η ξ)
  rw [hl,hr] at hc
  exact hc

theorem current_corner_factor (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    coherent W (n+1) ρ = historyDensity W (n+1) ρ ⊗ₖ pauliLine 0 := by
  ext ⟨η,i⟩ ⟨ξ,j⟩
  change historyBlock W (n+1) ρ η ξ i j = _
  rw [historyBlock_scalar]
  rfl

theorem history_trace (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    (historyDensity W (n+1) ρ).trace=ρ.trace := by
  have h := coherent_trace W (n+1) ρ
  rw [current_corner_factor,Matrix.trace_kronecker,trace_line,mul_one] at h
  exact h

/-- The nonlocal history density is the unique marginal on the history
factor of this same coherent operator. This is not a new source ensemble. -/
theorem history_as_marginal (W : WindowUnitaryFamily) (n : ℕ) (ρ : M) :
    historyDensity W n ρ = PartVLocalRecord.marginal
      ((coherent W n ρ).submatrix Prod.swap Prod.swap) := by
  ext η ξ
  simp only [historyDensity,historyBlock,PartVLocalRecord.marginal,
    PartVLocalRecord.suffix,Matrix.sum_apply,Matrix.submatrix_apply,
    Prod.swap_prod_mk,coherent,Matrix.trace,Matrix.diag]

theorem history_positive (W : WindowUnitaryFamily) (n : ℕ) (ρ : M)
    (hρ : ρ.PosSemidef) : (historyDensity W n ρ).PosSemidef := by
  rw [history_as_marginal]
  exact PartVLocalRecord.marginal_positive _ ((coherent_positive W n ρ hρ).submatrix _)





end
end PartVReceivingFrame
