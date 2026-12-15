module
public import PartV6WindowIdentityBalance
public import PartV6MomentumEvaluationCases
@[expose] public section

/-!
The mass-root current and every algebra element are carried by the ACTUAL
Pauli dilation inclusion. The outgoing current below is the recorded-sample
expression already identified by recorded_sector_current; its intertwining
is derived, not a conservation assumption.

Unequal momentum levels have zero transition block for this one intrinsic
current under its actual recorded representation. This does not replace
the independently specified IV.5 local-plus-incident total by that current,
or identify two different conditional event-coordinate arrays.
-/
namespace PartV6TokenMassIntertwining
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVSourcePauliFrame
open PartV6RecordedMomentum PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open PartVMomentumSpectralApplication PartVInteractionBalance
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def outgoing (V : U4) (P : EndM) (v : ℝ) : Operator FullRecord :=
  (representedSector V P)ᴴ*((v : ℂ) • leftAction (rest V P))*representedSector V P

theorem outgoing_actual (V : U4) (P : EndM) (v : ℝ) :
    outgoing V P v=representedCurrent V P v := recorded_sector_current V P v

theorem outgoing_hermitian (V : U4) (P : EndM) (v : ℝ) :
    (outgoing V P v).IsHermitian := by
  rw [outgoing_actual]
  exact representedCurrent_hermitian V P v

theorem actual_mass_current_intertwines (V : U4) (P : EndM) (v : ℝ) :
    outgoing V P v*pauliInclusion V=pauliInclusion V*currentBlock V P v := by
  rw [outgoing_actual]
  simp only [representedCurrent,Matrix.mul_assoc,pauliInclusion_gram,Matrix.mul_one]

theorem actual_mass_current_inverse (V : U4) (P : EndM) (v : ℝ) :
    (pauliInclusion V)ᴴ*outgoing V P v=currentBlock V P v*(pauliInclusion V)ᴴ := by
  simpa only [Matrix.conjTranspose_mul,(outgoing_hermitian V P v).eq,
    (currentBlock_hermitian V P v).eq] using
    congrArg Matrix.conjTranspose (actual_mass_current_intertwines V P v)

def represent (V : U4) (X : EndM) : Operator FullRecord :=
  pauliInclusion V*X*(pauliInclusion V)ᴴ

theorem actual_product (V : U4) (X Y : EndM) :
    represent V (X*Y)=represent V X*represent V Y := by
  simp only [represent,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliInclusion V)ᴴ (pauliInclusion V),pauliInclusion_gram,
    Matrix.one_mul]

/-- This applies to transition elements as well as states and projectors.
The mass values are already inside currentBlock. -/
theorem actual_algebra_momentum_action (V : U4) (P X : EndM) (v : ℝ) :
    outgoing V P v*represent V X-represent V X*outgoing V P v=
      represent V (currentBlock V P v*X-X*currentBlock V P v) := by
  calc
    _ = (outgoing V P v*pauliInclusion V)*X*(pauliInclusion V)ᴴ-
        pauliInclusion V*X*((pauliInclusion V)ᴴ*outgoing V P v) := by
      simp only [represent,Matrix.mul_assoc]
    _ = _ := by
      rw [actual_mass_current_intertwines,actual_mass_current_inverse]
      simp only [represent,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

section SpectralBlocks
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Rectangular spectral identity; its intertwining premise is discharged
by actual_mass_current_intertwines in the actual theorem below. -/
theorem rectangular_level_block (A : Operator a) (B : Operator b)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : Matrix b a ℂ)
    (u : Level hA) (w : Level hB) :
    (resolution hB).proj w*(B*C-C*A)*(resolution hA).proj u=
      ((w.val : ℂ)-(u.val : ℂ)) •
        ((resolution hB).proj w*C*(resolution hA).proj u) := by
  have hBlevel : (resolution hB).proj w*B=(w.val : ℂ) • (resolution hB).proj w := by
    simpa only [actual_spectral_weights] using
      projection_weighted (resolution hB) (fun z => (z.val : ℂ)) w
  have hAlevel : A*(resolution hA).proj u=(u.val : ℂ) • (resolution hA).proj u := by
    simpa only [actual_spectral_weights] using
      weighted_projection (resolution hA) (fun z => (z.val : ℂ)) u
  calc
    _ = ((resolution hB).proj w*B)*C*(resolution hA).proj u-
        (resolution hB).proj w*C*(A*(resolution hA).proj u) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hBlevel,hAlevel]
      simp only [Matrix.smul_mul,Matrix.mul_smul,← sub_smul]

end SpectralBlocks

/-- No unequal-level selection hypothesis is supplied. The levels are
those of the actual existing incoming and recorded momentum operators. -/
theorem actual_unequal_levels_zero (V : U4) (P : EndM) (v : ℝ)
    (u : Level (currentBlock_hermitian V P v))
    (w : Level (outgoing_hermitian V P v)) (hne : w.val≠u.val) :
    (resolution (outgoing_hermitian V P v)).proj w*pauliInclusion V*
      (resolution (currentBlock_hermitian V P v)).proj u=0 := by
  have he := rectangular_level_block (currentBlock V P v) (outgoing V P v)
    (currentBlock_hermitian V P v) (outgoing_hermitian V P v)
    (pauliInclusion V) u w
  rw [actual_mass_current_intertwines,sub_self,Matrix.mul_zero,Matrix.zero_mul] at he
  have hn : (w.val : ℂ)-(u.val : ℂ)≠0 := by
    intro hz
    exact hne (Complex.ofReal_injective (sub_eq_zero.mp hz))
  exact (smul_eq_zero.mp he.symm).resolve_left hn

theorem actual_current_commutator_unit (V : U4) (P : EndM) (v : ℝ) :
    outgoing V P v*represent V 1-represent V 1*outgoing V P v=0 := by
  rw [actual_algebra_momentum_action]
  simp only [Matrix.mul_one,Matrix.one_mul,sub_self,represent,Matrix.mul_zero,
    Matrix.zero_mul]










end
end PartV6TokenMassIntertwining
