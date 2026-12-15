module
public import PartV6DerivedCouplingTensors
public import PartV6ConditionalMomentumStep
public import PartVSupportedOccurrenceAlgebra
@[expose] public section

/-!
Use the Setup's actual elementary relations T_{alpha beta}, including
off-diagonal transitions. The complete parent dilation represents the
entire matrix algebra on its range. All momentum and generator responses
are expanded there before event evaluation; no diagonal mixture is used.

This does not assign absolute event coordinates to histories. The actual
conditional Fourier family remains the explicit upstream data of the
existing conditional-step calculation. Algebraic closure is not used as
an assumption that a particular momentum observable is conserved.
-/
namespace PartV6TransitionAlgebra
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartVSourcePauliFrame PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open PartV6ConditionalMomentumStep
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def representedTransition (V : U4) (alpha beta : Source) : Operator FullRecord :=
  pauliInclusion V*T alpha beta*(pauliInclusion V)ᴴ

theorem transition_adjoint (V : U4) (alpha beta : Source) :
    (representedTransition V alpha beta)ᴴ=representedTransition V beta alpha := by
  simp only [representedTransition,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,T_adjoint,Matrix.mul_assoc]

theorem transition_product (V : U4) (alpha beta gamma delta : Source) :
    representedTransition V alpha beta*representedTransition V gamma delta=
      if beta=gamma then representedTransition V alpha delta else 0 := by
  simp only [representedTransition,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliInclusion V)ᴴ (pauliInclusion V),pauliInclusion_gram,
    Matrix.one_mul,← Matrix.mul_assoc (T alpha beta) (T gamma delta),T_mul]
  split_ifs <;> simp only [Matrix.mul_zero,Matrix.zero_mul]

theorem transition_unit (V : U4) :
    (∑ alpha : Source,representedTransition V alpha alpha)=
      pauliInclusion V*(pauliInclusion V)ᴴ := by
  simp only [representedTransition,← Matrix.mul_sum,← Matrix.sum_mul,
    T_sum_diagonal,Matrix.mul_one]

theorem represented_expansion (V : U4) (X : EndM) :
    pauliInclusion V*X*(pauliInclusion V)ᴴ=
      ∑ alpha : Source,∑ beta : Source,
        X alpha beta • representedTransition V alpha beta := by
  conv_lhs => rw [expand_superoperator X]
  simp only [representedTransition,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

/-- The coefficients are entries of the actual mass-root momentum.
They are not a new table of independently selected transition values. -/
theorem current_all_transitions (V : U4) (P : EndM) (v : ℝ) :
    representedCurrent V P v=
      ∑ alpha : Source,∑ beta : Source,
        currentBlock V P v alpha beta • representedTransition V alpha beta :=
  represented_expansion V _

theorem response_observable_sum {κ : Type*} [Fintype κ]
    (R G : Operator FullRecord) (O : κ → Operator FullRecord) :
    response R (∑ a : κ,O a) G=∑ a : κ,response R (O a) G := by
  simp only [response,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,
    Finset.smul_sum,Matrix.trace_sum]

theorem response_observable_smul (R O G : Operator FullRecord) (z : ℂ) :
    response R (z • O) G=z*response R O G := by
  simp only [response,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_smul,
    Matrix.trace_smul,smul_eq_mul]
  ring

/-- Every elementary relation contributes through the same event
selection. In particular, alpha != beta is retained. -/
theorem generated_force_all_transitions (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    let V := parent W k j
    let Q := eventProjection a Mregion
    generatedResponse W k j P v a Mregion H=
      ∑ alpha : Source,∑ beta : Source,
        currentBlock V P v alpha beta *
          response (fullSource W k j)
            (Q*representedTransition V alpha beta*Q) (pauliGenerator H) := by
  dsimp only [generatedResponse]
  rw [current_all_transitions]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    response_observable_sum,response_observable_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A derivation on the full transition algebra. No momentum eigenbasis
or discarded off-diagonal entries are required. -/
theorem momentum_on_transition (P : Superoperator ι) (alpha beta : ι × ι) :
    P*T alpha beta-T alpha beta*P=
      (∑ gamma : ι × ι,P gamma alpha • T gamma beta)-
        ∑ gamma : ι × ι,P beta gamma • T alpha gamma := by
  ext i j
  by_cases hi : alpha=i <;> by_cases hj : beta=j <;>
    simp [T,Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,hi,hj]

/-- The finite actual conditional residual is an element of the same
full algebra. Testing its coefficients is exact, not a diagonal test. -/
theorem residual_reconstructed (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) (Mm Mp : Set EventPoint) :
    let D := fullResidual W a k L j mu Pm Pp alpha Mm Mp
    D=∑ b,∑ c,D b c • Matrix.single b c (1:ℂ) := by
  dsimp only
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using
    Matrix.matrix_eq_sum_single (fullResidual W a k L j mu Pm Pp alpha Mm Mp)









end
end PartV6TransitionAlgebra
