module
public import PartV6TransitionAlgebra
@[expose] public section

/-!
The rank-one Bures transport of the ACTUAL parent corner to each Pauli
child line. The unnormalized transition is Pi_mu C, not an independent
temporal-direction input. Its two Gram operators determine the polar
normalization wherever that child has nonzero weight. Zero-weight outputs
remain in the four-line resolution and require no invented polar phase.

This constructs a window-operator transport. Its identification with the
four real event-displacement components of III.3(vi) is a separate equality,
not a consequence obtained by naming this matrix an event tetrad.
-/
namespace PartV6BuresFromTransitions
open BoundaryV2 ChallengeIV MarkedSignatures PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def incomingCorner (V : U4) : M := adjointAction (V:M) (pauliLine 0)
def cornerTransition (V : U4) (mu : Fin 4) : M := pauliLine mu*incomingCorner V
def childWeight (V : U4) (mu : Fin 4) : ℂ := (pauliLine mu*incomingCorner V).trace

theorem incoming_positive (V : U4) : (incomingCorner V).PosSemidef :=
  PartVGeneratedState.reference_positive.mul_mul_conjTranspose_same (V:M)

theorem incoming_idempotent (V : U4) : incomingCorner V*incomingCorner V=incomingCorner V := by
  simp only [incomingCorner,adjointAction,Matrix.mul_assoc,
    ← Matrix.mul_assoc (V:M)ᴴ (V:M),(unitary_eqs V).1,Matrix.one_mul,
    ← Matrix.mul_assoc (pauliLine 0) (pauliLine 0),pauliLine_product,ite_true]

theorem incoming_trace (V : U4) : (incomingCorner V).trace=1 := by
  calc
    _ = (pauliLine 0*((V:M)ᴴ*(V:M))).trace := by
      simpa only [incomingCorner,adjointAction,Matrix.mul_assoc] using
        Matrix.trace_mul_comm (V:M) (pauliLine 0*(V:M)ᴴ)
    _ = 1 := by rw [(unitary_eqs V).1,Matrix.mul_one,trace_line]

theorem incoming_compression (V : U4) (X : M) :
    incomingCorner V*X*incomingCorner V=(incomingCorner V*X).trace • incomingCorner V := by
  have hc := line_compression 0 ((V:M)ᴴ*X*(V:M))
  have ht : (pauliLine 0*((V:M)ᴴ*X*(V:M))).trace=(incomingCorner V*X).trace := by
    simpa only [incomingCorner,adjointAction,Matrix.mul_assoc] using
      Matrix.trace_mul_comm (pauliLine 0*(V:M)ᴴ*X) (V:M)
  calc
    _ = (V:M)*(pauliLine 0*((V:M)ᴴ*X*(V:M))*pauliLine 0)*(V:M)ᴴ := by
      simp only [incomingCorner,adjointAction,Matrix.mul_assoc]
    _ = _ := by
      rw [hc,ht]
      simp only [incomingCorner,adjointAction,Matrix.mul_smul,Matrix.smul_mul]

theorem transition_initial_gram (V : U4) (mu : Fin 4) :
    (cornerTransition V mu)ᴴ*cornerTransition V mu=childWeight V mu • incomingCorner V := by
  simp only [cornerTransition,Matrix.conjTranspose_mul,
    (incoming_positive V).isHermitian.eq,pauliLine_selfadjoint,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliLine mu) (pauliLine mu),pauliLine_product,ite_true]
  rw [← Matrix.mul_assoc,incoming_compression,Matrix.trace_mul_comm]
  rfl

theorem transition_final_gram (V : U4) (mu : Fin 4) :
    cornerTransition V mu*(cornerTransition V mu)ᴴ=childWeight V mu • pauliLine mu := by
  simp only [cornerTransition,Matrix.conjTranspose_mul,
    (incoming_positive V).isHermitian.eq,pauliLine_selfadjoint,Matrix.mul_assoc,
    ← Matrix.mul_assoc (incomingCorner V) (incomingCorner V),incoming_idempotent]
  simpa only [childWeight,Matrix.mul_assoc] using line_compression mu (incomingCorner V)

theorem childWeight_nonnegative (V : U4) (mu : Fin 4) : 0 ≤ childWeight V mu := by
  have hp := (incoming_positive V).mul_mul_conjTranspose_same (pauliLine mu)
  have ht : (pauliLine mu*incomingCorner V*pauliLine mu).trace=childWeight V mu := by
    rw [line_compression,Matrix.trace_smul,trace_line,smul_eq_mul,mul_one]
    rfl
  simpa only [pauliLine_selfadjoint,ht] using hp.trace_nonneg

theorem childWeight_is_real (V : U4) (mu : Fin 4) :
    childWeight V mu=((childWeight V mu).re:ℂ) :=
  Complex.eq_re_of_ofReal_le (childWeight_nonnegative V mu)

def buresTransport (V : U4) (mu : Fin 4) : M :=
  ((Real.sqrt (childWeight V mu).re)⁻¹:ℂ) • cornerTransition V mu

theorem normalization_scalar (w : ℝ) (hw : 0 < w) :
    (((Real.sqrt w)⁻¹:ℂ)*((Real.sqrt w)⁻¹:ℂ))*(w:ℂ)=1 := by
  have hs : (Real.sqrt w)^2=w := Real.sq_sqrt (le_of_lt hw)
  have hn : Real.sqrt w≠0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  have he : (Real.sqrt w)⁻¹*(Real.sqrt w)⁻¹*w=1 := by
    field_simp
    nlinarith
  exact_mod_cast he

/-- Nonzero weight is a property of this selected child; it is not an
assumption that every structurally present child has positive weight. -/
theorem bures_initial_support (V : U4) (mu : Fin 4)
    (hmu : 0 < (childWeight V mu).re) :
    (buresTransport V mu)ᴴ*buresTransport V mu=incomingCorner V := by
  let z : ℂ := (Real.sqrt (childWeight V mu).re)⁻¹
  have hz : star z=z := by simp [z]
  have hn : (z*z)*childWeight V mu=1 := by
    calc
      _ = (z*z)*((childWeight V mu).re:ℂ) :=
        congrArg (fun c : ℂ => (z*z)*c) (childWeight_is_real V mu)
      _ = 1 := normalization_scalar _ hmu
  change (z • cornerTransition V mu)ᴴ*(z • cornerTransition V mu)=_
  rw [Matrix.conjTranspose_smul,hz,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,transition_initial_gram,smul_smul,hn,one_smul]

theorem bures_final_support (V : U4) (mu : Fin 4)
    (hmu : 0 < (childWeight V mu).re) :
    buresTransport V mu*(buresTransport V mu)ᴴ=pauliLine mu := by
  let z : ℂ := (Real.sqrt (childWeight V mu).re)⁻¹
  have hz : star z=z := by simp [z]
  have hn : (z*z)*childWeight V mu=1 := by
    calc
      _ = (z*z)*((childWeight V mu).re:ℂ) :=
        congrArg (fun c : ℂ => (z*z)*c) (childWeight_is_real V mu)
      _ = 1 := normalization_scalar _ hmu
  change (z • cornerTransition V mu)*(z • cornerTransition V mu)ᴴ=_
  rw [Matrix.conjTranspose_smul,hz,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,transition_final_gram,smul_smul,hn,one_smul]

theorem bures_carries_corner (V : U4) (mu : Fin 4)
    (hmu : 0 < (childWeight V mu).re) :
    buresTransport V mu*incomingCorner V*(buresTransport V mu)ᴴ=pauliLine mu := by
  have hs : buresTransport V mu*incomingCorner V=buresTransport V mu := by
    simp only [buresTransport,cornerTransition,Matrix.smul_mul,Matrix.mul_assoc,
      incoming_idempotent]
  rw [hs,bures_final_support V mu hmu]

theorem four_transition_sum (V : U4) :
    (∑ mu : Fin 4,cornerTransition V mu)=incomingCorner V := by
  simp only [cornerTransition,← Matrix.sum_mul,pauliLine_sum,Matrix.one_mul]

theorem four_weight_sum (V : U4) : (∑ mu : Fin 4,childWeight V mu)=1 := by
  simp only [childWeight,← Matrix.trace_sum,← Matrix.sum_mul,pauliLine_sum,
    Matrix.one_mul,incoming_trace]

theorem actual_parent_bures (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (hmu : 0 < (childWeight (parent W k j) mu).re) :
    let B := buresTransport (parent W k j) mu
    Bᴴ*B=incomingCorner (parent W k j) ∧ B*Bᴴ=pauliLine mu ∧
      B*incomingCorner (parent W k j)*Bᴴ=pauliLine mu :=
  ⟨bures_initial_support _ _ hmu,bures_final_support _ _ hmu,bures_carries_corner _ _ hmu⟩

theorem zero_weight_transition (V : U4) (mu : Fin 4)
    (hmu : (childWeight V mu).re=0) : cornerTransition V mu=0 := by
  have hw : childWeight V mu=0 := by
    calc
      _ = ((childWeight V mu).re:ℂ) := childWeight_is_real V mu
      _ = 0 := by rw [hmu]; rfl
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [transition_initial_gram,hw,zero_smul]

/-- An unconditional application, including every zero-weight child. -/
theorem actual_parent_bures_all (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) :
    let V := parent W k j
    let B := buresTransport V mu
    Bᴴ*B=(if (childWeight V mu).re=0 then 0 else incomingCorner V) ∧
      B*Bᴴ=(if (childWeight V mu).re=0 then 0 else pauliLine mu) := by
  dsimp only
  by_cases h : (childWeight (parent W k j) mu).re=0
  · simp only [h,ite_true,buresTransport,Real.sqrt_zero,Complex.ofReal_zero,
      inv_zero,zero_smul,Matrix.conjTranspose_zero,Matrix.zero_mul]
    exact ⟨True.intro,True.intro⟩
  · have hp : 0 < (childWeight (parent W k j) mu).re :=
      lt_of_le_of_ne (Complex.nonneg_iff.mp (childWeight_nonnegative _ _)).1 (Ne.symm h)
    simp only [h,ite_false,bures_initial_support _ _ hp,bures_final_support _ _ hp]
    exact ⟨True.intro,True.intro⟩

theorem transition_polar_factorization (V : U4) (mu : Fin 4) :
    cornerTransition V mu=buresTransport V mu*
      ((Real.sqrt (childWeight V mu).re:ℂ) • incomingCorner V) := by
  by_cases h : (childWeight V mu).re=0
  · rw [zero_weight_transition V mu h]
    simp only [h,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,Matrix.mul_zero]
  · have hp : 0 < (childWeight V mu).re :=
      lt_of_le_of_ne (Complex.nonneg_iff.mp (childWeight_nonnegative V mu)).1 (Ne.symm h)
    have hn : (Real.sqrt (childWeight V mu).re:ℂ)≠0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hp)
    simp only [buresTransport,cornerTransition,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_inv_cancel₀ hn,one_smul,Matrix.mul_assoc,incoming_idempotent]

def positivePart (V : U4) (mu : Fin 4) : M :=
  (Real.sqrt (childWeight V mu).re:ℂ) • incomingCorner V

theorem positivePart_positive (V : U4) (mu : Fin 4) : (positivePart V mu).PosSemidef := by
  apply (incoming_positive V).smul
  exact_mod_cast Real.sqrt_nonneg (childWeight V mu).re

theorem positivePart_square (V : U4) (mu : Fin 4) :
    positivePart V mu*positivePart V mu=(cornerTransition V mu)ᴴ*cornerTransition V mu := by
  have hw : 0 ≤ (childWeight V mu).re :=
    (Complex.nonneg_iff.mp (childWeight_nonnegative V mu)).1
  have hs : (Real.sqrt (childWeight V mu).re:ℂ)*
      (Real.sqrt (childWeight V mu).re:ℂ)=childWeight V mu := by
    calc
      _ = ((childWeight V mu).re:ℂ) := by
        exact_mod_cast (show Real.sqrt (childWeight V mu).re*
          Real.sqrt (childWeight V mu).re=(childWeight V mu).re from
            by nlinarith [Real.sq_sqrt hw])
      _ = _ := (childWeight_is_real V mu).symm
  simp only [positivePart,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    incoming_idempotent,transition_initial_gram,hs]

/-- The four arrows retain their actual phases through B_mu. The weights
are derived from this parent, not four independently prescribed values. -/
theorem four_bures_arrows (V : U4) :
    (∑ mu : Fin 4,(Real.sqrt (childWeight V mu).re:ℂ) • buresTransport V mu)=
      incomingCorner V := by
  have he (mu : Fin 4) :
      (Real.sqrt (childWeight V mu).re:ℂ) • buresTransport V mu=cornerTransition V mu := by
    have hc : buresTransport V mu*incomingCorner V=buresTransport V mu := by
      simp only [buresTransport,cornerTransition,Matrix.smul_mul,Matrix.mul_assoc,
        incoming_idempotent]
    have hf := transition_polar_factorization V mu
    rw [Matrix.mul_smul,hc] at hf
    exact hf.symm
  simp only [he,four_transition_sum]

/-- The numerator of the Bures polar is the same actual dilation block,
with the receiving alignment already used by branchStep. -/
theorem receiving_transition_from_dilation (V : U4) (mu : Fin 4) :
    (windowBranch mu)ᴴ*cornerTransition V mu=
      branchStep V mu*pauliLine 0*(V:M)ᴴ := by
  simp only [cornerTransition,incomingCorner,adjointAction,branchStep,
    WindowPauliDilation.effect,Matrix.mul_assoc]

theorem receiving_temporal_line (mu : Fin 4) :
    (windowBranch mu)ᴴ*pauliLine mu*windowBranch mu=pauliLine 0 := by
  have hm : pauliProductLabel mu 0=mu := by fin_cases mu <;> rfl
  have hl : windowBranch mu*pauliLine 0*(windowBranch mu)ᴴ=pauliLine mu := by
    simpa only [adjointAction,hm] using line_receiving mu 0
  rw [← hl]
  simp only [Matrix.mul_assoc,
    ← Matrix.mul_assoc (windowBranch mu)ᴴ (windowBranch mu),(windowBranch_unitary mu).1,
    Matrix.one_mul,Matrix.mul_one]

/-- Every selected child has its own temporal line t after the actual
receiving change of frame, regardless of whether its label was t,x,y,z. -/
theorem receiving_bures_final_support (V : U4) (mu : Fin 4)
    (hmu : 0 < (childWeight V mu).re) :
    ((windowBranch mu)ᴴ*buresTransport V mu)*
      ((windowBranch mu)ᴴ*buresTransport V mu)ᴴ=pauliLine 0 := by
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (buresTransport V mu) (buresTransport V mu)ᴴ,
    bures_final_support V mu hmu]
  simpa only [Matrix.mul_assoc] using receiving_temporal_line mu




















end
end PartV6BuresFromTransitions
