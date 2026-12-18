module
public import GaugeShell
public import ContinuousShell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section

/-!
# The continuous norm shell, resolved records and the Bures temporal step

OAQF · S.I.1(v–vi), S.I.2(ii,v–vi), S.III.3(i) · fb366933

A point X on the grade-k Hilbert–Schmidt shell is a radial vector in the
operator space. Its length is √(2^k). Dividing by this length gives its
unit direction. The corner is the projector onto that direction.

There are two comparisons in this file.

* At one grade the ordered Pauli resolution applies to every shell point.
  A nonzero resolved component has a unique word, its leaf coordinate for
  this example. Its normalized support forgets its magnitude and phase.
  The count 4^k is the number of gauge-distinct resolved supports. One
  incoming vector can contribute to several supports.
* Across one step the stationary lift first places the predecessor at
  grade k+1. The two square roots in the Bures comparison therefore act
  in one space. The selected vector carries the phase supplied by the
  projection. Choosing an unrelated representative of its line would
  lose the positive-overlap identity.

The only probability used below is the submitted D033 historyWeight.
The four C028 effects and G024(b) spectral polar use the same V.

The final section uses Ut for a full temporal step and Uw for the
spatial comparison. In that section V(d) denotes the direct comparison.
Theorem direct_route compares all three using the same conjugation
convention. Theorem temporal_and_spatial links the first step to the
original polar and distinguishes the three orthogonal sibling lines.
-/
namespace PalomarChallenge.RadialShell
open Part8Draft Part9Draft Part9Draft.FutureMarginal ObserverInduction
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem length_smul {ι : Type} [Fintype ι] (z : ℂ) (X : Operator ι) :
    hsLength (z • X) = ‖z‖ * hsLength X := by
  simp only [hsLength, pairing, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Polar coordinates of a point on the full continuous shell. The norm
fixes the grade and the unit vector gives the direction. -/
theorem radial_vector (k : ℕ) (x : ContinuousShell.sphere k) :
    let r := Real.sqrt ((2 : ℝ)^k)
    let u := normalizedQ x.val
    x.val = (r : ℂ) • u ∧ hsLength u = 1 ∧
      normalizedCorner x.val = rawOuter u u := by
  dsimp only
  have hr : 0 < Real.sqrt ((2 : ℝ)^k) := by positivity
  have hc : (Real.sqrt ((2 : ℝ)^k) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨?_,?_,rfl⟩
  · rw [normalizedQ,x.property,smul_inv_smul₀ hc]
  · rw [normalizedQ,length_smul,x.property,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,inv_mul_cancel₀ hr.ne']

/-- The shell is continuous. The first clause gives coverage, the second
identifies the address of each resolved component, and the third counts
the actual quotient. The last clause keeps separate the rank-one corner,
the retained history and the dimension still available after fixing a
prefix j at the common comparison grade k+L. -/
theorem shell (k : ℕ) :
    Function.Surjective (ContinuousShell.input k) ∧
    (∀ p : ContinuousShell.resolved k, ∃! j : Word k,
      ContinuousShell.corner k p = frameCorner k j) ∧
    Nat.card (Quotient (Setoid.ker (ContinuousShell.corner k))) = 4^k ∧
    ∀ (j : Word k) (L : ℕ), (frameCorner k j).rank = 1 ∧
      (piHistory k j).rank = k+1 ∧
      (prefixTest k L j).rank = 4^L ∧
      Fintype.card (Word k) * (prefixTest k L j).rank = 4^(k+L) := by
  obtain ⟨cover,image,count⟩ := ContinuousShell.resolution_of_sphere k
  refine ⟨cover,?_,count,?_⟩
  · intro p
    obtain ⟨j,hj⟩ := image ▸ (Set.mem_range_self p :
      ContinuousShell.corner k p ∈ Set.range (ContinuousShell.corner k))
    exact ⟨j,hj.symm,fun i hi => MaskAudit.address_injective k (hi.symm.trans hj.symm)⟩
  · intro j L
    have hr : (prefixTest k L j).rank = 4^L := by
      have hi : IsIdempotentElem (prefixTest k L j).toLin' := by
        change (prefixTest k L j).toLin' ∘ₗ (prefixTest k L j).toLin' = (prefixTest k L j).toLin'
        rw [← Matrix.toLin'_mul,(prefix_projection k L j).2]
      have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
      rw [Matrix.trace_toLin'_eq,prefix_size] at ht
      change Module.finrank ℂ (LinearMap.range (prefixTest k L j).toLin') = 4^L
      exact_mod_cast ht.symm
    exact ⟨corner_rank k j,piHistory_rank k j,hr,by rw [addresses,hr,pow_add]⟩

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4)

include hV in
/-- The stationary lift already places the predecessor on the new shell. -/
theorem predecessor_length :
    hsLength (predecessorQ V k j) = Real.sqrt (2^(k+1)) := by
  rw [← (PauliShell.lengths (k+1) (j,0)).1]
  change hsLength (Q k j ⊗ₖ act (V k j) 1) =
    hsLength (Q k j ⊗ₖ (1 : Operator (Fin 2)))
  rw [hsLength, hsLength, pairing_kronecker, pairing_kronecker, pairing_act_unitary _ (hV k j)]

/-- The complex coefficient includes the phase of the selected radial vector. -/
theorem selected_amplitude :
    selectedQ V k j μ = overlap (V k j) μ • Q (k+1) (j,μ) := by
  have hc : act (pauliLine μ) (act (V k j) 1) =
      overlap (V k j) μ • pauli μ := by
    have he : pairing (pauli μ) (act (V k j) 1) =
        star (vec (pauli μ)) ⬝ᵥ V k j *ᵥ vec (pauli 0) := by
      rw [pairing, ← BoundaryV2.trace_pair]
      rfl
    exact (show act (pauliLine μ) (act (V k j) 1) =
        ((2 : ℂ)⁻¹ * pairing (pauli μ) (act (V k j) 1)) • pauli μ from
      BoundaryV2.pauli_measurement μ _).trans (by rw [he]; rfl)
  rw [selectedQ, hc, Matrix.kronecker_smul]
  rfl

include hV in
/-- The D033 one-step weight is the squared fraction of the lifted radius
retained by the component, including when that component vanishes. -/
theorem history_ratio :
    historyWeight V k j 1 ((),μ) =
      (hsLength (selectedQ V k j μ) / hsLength (predecessorQ V k j))^2 := by
  rw [weight_overlap, selected_amplitude, length_smul,
    (PauliShell.lengths (k+1) (j,μ)).1, predecessor_length V hV,
    mul_div_cancel_right₀ _ (show Real.sqrt ((2 : ℝ)^(k+1)) ≠ 0 by positivity)]
  simp [amplitude,appendWord]

/-- Born's trace rule for exactly the same one-step record. The temporal
input is the D033 corner. No independent preparation is introduced. -/
theorem born_trace :
    historyWeight V k j 1 ((),μ) =
      (Matrix.trace (measurementEffect (V k j) μ * pauliLine 0)).re := by
  simp only [historyWeight,omegaBlock,continuation,appendWord,Matrix.mul_one,
    measurementEffect]
  rw [Matrix.trace_mul_cycle]
  rfl

include hV in
/-- All four effects exhaust the weight of the same unit temporal input. -/
theorem born_sum : (∑ ν : Fin 4, historyWeight V k j 1 ((),ν)) = 1 := by
  have h := Omega_trace V hV k j 1
  have hi : (∑ ν : Fin 4, Matrix.trace (omegaBlock V k j 1 ((),ν) ((),ν))) = 1 := by
    rw [← h]
    simp only [Matrix.trace,Matrix.diag]
    rw [Fintype.sum_prod_type (fun p : Word 1 × WindowIndex => Omega V k j 1 p p)]
    change _ = ∑ x : Unit × Fin 4, ∑ a : WindowIndex, omegaBlock V k j 1 x x a a
    simp only [Fintype.sum_prod_type,Fintype.sum_unique]
  simpa only [historyWeight,Complex.re_sum,Complex.one_re] using congrArg Complex.re hi

/-- The pure-state Bures angle is defined by the modulus of the overlap
of unit directions. The angle is used below only on nonzero inputs. -/
def buresAngle {ι : Type} [Fintype ι] (X Y : Operator ι) :=
  Real.arccos ‖pairing (normalizedQ Y) (normalizedQ X)‖

private theorem unit_pair {ι : Type} [Fintype ι] (X : Operator ι) (hx : X ≠ 0) :
    pairing (normalizedQ X) (normalizedQ X) = 1 := by
  rw [pairing_self_eq_hsLength_sq,normalizedQ,length_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (hsLength_pos _ hx),inv_mul_cancel₀ (hsLength_pos _ hx).ne']
  norm_num

private theorem unit_overlap {ι : Type} [Fintype ι] (X Y : Operator ι)
    (hy : Y ≠ 0) (ho : pairing Y X = pairing Y Y) :
    pairing (normalizedQ Y) (normalizedQ X) = ((hsLength Y / hsLength X : ℝ) : ℂ) := by
  have hn : (hsLength Y : ℂ) ≠ 0 := by exact_mod_cast (hsLength_pos _ hy).ne'
  rw [normalizedQ,normalizedQ]
  simp only [pairing,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  change (hsLength X : ℂ)⁻¹ * ((hsLength Y : ℂ)⁻¹ * pairing Y X) = _
  rw [ho,pairing_self_eq_hsLength_sq,Complex.ofReal_pow,Complex.ofReal_div]
  rw [pow_two,
    inv_mul_cancel_left₀ hn,div_eq_inv_mul]


include hV in
/-- The selected vector belongs to the resolution of the *same* continuous
shell used above. The word is recovered from the support, which is also
the final support of the polar. In the receiving coordinates μ becomes t. -/
theorem shell_step (hy : selectedQ V k j μ ≠ 0) :
    let X := predecessorQ V k j
    let Y := selectedQ V k j μ
    let T := polarStep V k j μ
    ∃ s : ContinuousShell.resolved (k+1),
      (ContinuousShell.input (k+1) s).val = X ∧ s.val.2 = Y ∧
      ContinuousShell.corner (k+1) s = frameCorner (k+1) (j,μ) ∧
      Tᴴ * T = normalizedCorner X ∧ T * Tᴴ = ContinuousShell.corner (k+1) s ∧
      adjointAction (liftWindow k (windowLeft μ))ᴴ (T * Tᴴ) = frameCorner (k+1) (j,0) := by
  let X := predecessorQ V k j
  let Y := selectedQ V k j μ
  have hn : pairing Y Y ≠ 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hy
  obtain ⟨ho,_,_,ht,hf,_⟩ := bures_temporal_ray V hV k j μ hy
  obtain ⟨hc,hr,_⟩ := receiving_temporal_line V hV k j μ hy
  have he : act (frameCorner (k+1) (j,μ)) X = Y := by
    rw [← hc,normalizedCorner_eq_line,act_smul,act_rawOuter]
    change (pairing Y Y)⁻¹ • (pairing Y X • Y) = Y
    rw [show pairing Y X = pairing Y Y from ho,inv_smul_smul₀ hn]
  let x : ContinuousShell.sphere (k+1) := ⟨X,predecessor_length V hV k j⟩
  let s : ContinuousShell.resolved (k+1) := ⟨(x,Y),hy,(j,μ),he⟩
  refine ⟨s,rfl,rfl,hc,ht,hf,?_⟩
  rw [hf]
  exact hr

include hV in
/-- One weight in three forms. The first is C028 evaluated on the temporal
input, the second is radial, and the last uses the pure-state Bures angle.
Positive overlap fixes the phase in the inner product. The scalar √p is
the fraction of the lifted radius carried by the selected component. -/
theorem born_angle (hy : selectedQ V k j μ ≠ 0) :
    let X := predecessorQ V k j
    let Y := selectedQ V k j μ
    let p := historyWeight V k j 1 ((),μ)
    0 < p ∧ p ≤ 1 ∧
    p = (Matrix.trace (measurementEffect (V k j) μ * pauliLine 0)).re ∧
    p = (hsLength Y / hsLength X)^2 ∧
    pairing (normalizedQ Y) (normalizedQ X) = (Real.sqrt p : ℂ) ∧
    p = ‖pairing (normalizedQ Y) (normalizedQ X)‖^2 ∧
    p = Real.cos (buresAngle X Y)^2 := by
  let p := historyWeight V k j 1 ((),μ)
  have hratio := history_ratio V hV k j μ
  have hp : 0 < p := by
    rw [show p = _ from hratio]
    exact sq_pos_of_pos (div_pos (hsLength_pos _ hy)
      (hsLength_pos _ (predecessorQ_ne_zero_of_selected V k j μ hy)))
  have hle : p ≤ 1 := by
    rw [← born_sum V hV k j]
    apply Finset.single_le_sum (f := fun ν : Fin 4 => historyWeight V k j 1 ((),ν))
      _ (Finset.mem_univ μ)
    intro ν _
    rw [history_ratio V hV]
    exact sq_nonneg _
  have he : pairing (normalizedQ (selectedQ V k j μ)) (normalizedQ (predecessorQ V k j)) =
      (Real.sqrt p : ℂ) := by
    rw [unit_overlap _ _ hy (selectedQ_overlap V k j μ),show p = _ from hratio,
      Real.sqrt_sq (div_pos (hsLength_pos _ hy)
        (hsLength_pos _ (predecessorQ_ne_zero_of_selected V k j μ hy))).le]
  refine ⟨hp,hle,born_trace V k j μ,hratio,he,?_,?_⟩
  · rw [he,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hp.le]
  · have hroot : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hle
    rw [buresAngle,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) hroot,Real.sq_sqrt hp.le]

include hV in
/-- The ordered square-root product has a positive scalar part and a
directed part. T carries the normalized incoming radial vector u to v.
The singular value of T is 1. Its trace still records the radial overlap. -/
theorem radial_polar (hy : selectedQ V k j μ ≠ 0) :
    let X := predecessorQ V k j
    let Y := selectedQ V k j μ
    let u := normalizedQ X
    let v := normalizedQ Y
    let T := polarStep V k j μ
    let p := historyWeight V k j 1 ((),μ)
    T = rawOuter v u ∧ act T u = v ∧
    positiveSqrt (normalizedCorner Y) * positiveSqrt (normalizedCorner X) =
      (Real.sqrt p : ℂ) • T := by
  let X := predecessorQ V k j
  let Y := selectedQ V k j μ
  have hx := predecessorQ_ne_zero_of_selected V k j μ hy
  have ht : polarStep V k j μ = rawOuter (normalizedQ Y) (normalizedQ X) := by
    rw [(bures_temporal_ray V hV k j μ hy).2.2.1, normalizedQ,normalizedQ,rawOuter_smul]
    simp only [Complex.ofReal_mul,mul_inv,Complex.star_def,map_inv₀,Complex.conj_ofReal,X,Y]
  obtain ⟨_,_,_,_,ho,_,_⟩ := born_angle V hV k j μ hy
  refine ⟨ht,?_,?_⟩
  · rw [ht,act_rawOuter]
    change pairing (normalizedQ X) (normalizedQ X) • normalizedQ Y = normalizedQ Y
    rw [unit_pair X hx,one_smul]
  · rw [positiveSqrt_projection _ (normalizedCorner_projection _),
        positiveSqrt_projection _ (normalizedCorner_projection _),ht]
    unfold normalizedCorner
    rw [rawOuter_mul]
    exact congrArg (fun c : ℂ => c • rawOuter (normalizedQ Y) (normalizedQ X)) ho

include hV in
/-- On the original scale the polar lands on the same comparison shell.
Y is the measured component. T[X] is the full-radius representative
of its direction. This statement retains the phase fixed by the actual
projection, including when the selected symbol is t. -/
theorem on_shell (hy : selectedQ V k j μ ≠ 0) :
    let X := predecessorQ V k j
    let Y := selectedQ V k j μ
    let T := polarStep V k j μ
    let p := historyWeight V k j 1 ((),μ)
    hsLength X = Real.sqrt (2^(k+1)) ∧
    hsLength (act T X) = Real.sqrt (2^(k+1)) ∧
    Y = (Real.sqrt p : ℂ) • act T X ∧
    normalizedCorner (act T X) = frameCorner (k+1) (j,μ) := by
  let X := predecessorQ V k j
  let Y := selectedQ V k j μ
  let T := polarStep V k j μ
  let p := historyWeight V k j 1 ((),μ)
  have hx : X ≠ 0 := predecessorQ_ne_zero_of_selected V k j μ hy
  have hx' := hsLength_pos _ hx
  have hy' := hsLength_pos _ hy
  have hxc : (hsLength X : ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  have hyc : (hsLength Y : ℂ) ≠ 0 := by exact_mod_cast hy'.ne'
  have ht : act T X = (hsLength X : ℂ) • normalizedQ Y := by
    have e := (radial_polar V hV k j μ hy).2.1
    have ha : act T (normalizedQ X) = (hsLength X : ℂ)⁻¹ • act T X := by
      ext a b
      simp [normalizedQ,act,vec,Matrix.mulVec,dotProduct,Finset.mul_sum,
        mul_left_comm]
    rw [← show act T (normalizedQ X) = normalizedQ Y from e,ha,smul_inv_smul₀ hxc]
  have hr : hsLength (act T X) = hsLength X := by
    rw [ht,length_smul,normalizedQ,length_smul,norm_inv,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx',
      abs_of_pos hy',inv_mul_cancel₀ hy'.ne',mul_one]
  have hw : Real.sqrt p = hsLength Y / hsLength X := by
    rw [show p = _ from history_ratio V hV k j μ]
    exact Real.sqrt_sq (div_pos hy' hx').le
  have piece : Y = (Real.sqrt p : ℂ) • act T X := by
    rw [ht,hw,Complex.ofReal_div,smul_smul,div_mul_cancel₀ _ hxc,
      normalizedQ,smul_inv_smul₀ hyc]
  refine ⟨predecessor_length V hV k j,hr.trans (predecessor_length V hV k j),piece,?_⟩
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by rw [hw,Complex.ofReal_div]; exact div_ne_zero hyc hxc
  exact (normalizedCorner_smul _ hs (act T X)).symm.trans
    ((congrArg normalizedCorner piece.symm).trans (selectedQ_normalizedCorner V k j μ hy))

include hV in
/-- Before conditioning on one outcome, all four directed components
reassemble the incoming radial vector. The coefficients are √p. The
polar factors carry the relative phases. A zero-weight term vanishes
without selecting a direction for it. This is a coherent vector sum. -/
theorem reassemble :
    let X := predecessorQ V k j
    (∑ ν : Fin 4, (Real.sqrt (historyWeight V k j 1 ((),ν)) : ℂ) •
      act (polarStep V k j ν) X) = X := by
  have part (ν : Fin 4) :
      (Real.sqrt (historyWeight V k j 1 ((),ν)) : ℂ) •
        act (polarStep V k j ν) (predecessorQ V k j) = selectedQ V k j ν := by
    by_cases hz : selectedQ V k j ν = 0
    · rw [history_ratio V hV,hz]
      simp [hsLength,pairing]
    exact (on_shell V hV k j ν hz).2.2.1.symm
  dsimp only
  simp_rw [part]
  let W := act (V k j) (1 : Operator (Fin 2))
  have hw : (∑ ν : Fin 4, act (pauliLine ν) W) = W := by
    rw [← act_sum,pauliLine_sum,act_one]
  change (∑ ν : Fin 4, Q k j ⊗ₖ act (pauliLine ν) W) = Q k j ⊗ₖ W
  conv => rhs; rw [← hw]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

include hV in
/-- The Born weight can be read directly from the temporal polar in the
common grade. For a nonzero component, tr |v)(u| = (u|v) = √p, since
the projected vector fixes a positive overlap. At zero weight the spectral
polar is zero. The formula compares both supports in the same coordinates.
An independent change of basis on the output alone can change this trace. -/
theorem born_from_polar :
    let p := historyWeight V k j 1 ((),μ)
    let T := polarStep V k j μ
    T.trace = (Real.sqrt p : ℂ) ∧ p = ‖T.trace‖^2 := by
  let p := historyWeight V k j 1 ((),μ)
  let T := polarStep V k j μ
  have hp : 0 ≤ p := by rw [show p = _ from history_ratio V hV k j μ]; exact sq_nonneg _
  have ht : T.trace = (Real.sqrt p : ℂ) := by
    by_cases hz : selectedQ V k j μ = 0
    · have hw : p = 0 := by
        rw [show p = _ from history_ratio V hV k j μ,hz]
        simp [hsLength,pairing]
      have hzero : normalizedCorner (selectedQ V k j μ) = 0 := by
        rw [hz,normalizedCorner_eq_line]
        simp [pairing]
      unfold T polarStep
      rw [hw,
        positiveSqrt_projection _ (normalizedCorner_projection _),hzero,Matrix.zero_mul]
      simp [Pol]
    have ho := (born_angle V hV k j μ hz).2.2.2.2.1
    have he : Tᴴ.trace = (Real.sqrt p : ℂ) := by
      rw [show T = _ from (radial_polar V hV k j μ hz).1,
        show (rawOuter (normalizedQ (selectedQ V k j μ)) (normalizedQ (predecessorQ V k j)))ᴴ =
          rawOuter (normalizedQ (predecessorQ V k j)) (normalizedQ (selectedQ V k j μ)) from
          BoundaryV2.outer_adjoint _ _, rawOuter, Matrix.trace_vecMulVec,dotProduct_comm]
      rw [pairing,← BoundaryV2.trace_pair] at ho
      exact ho
    rw [Matrix.trace_conjTranspose] at he
    simpa using congrArg star he
  refine ⟨ht,?_⟩
  rw [ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp]

end
end PalomarChallenge.RadialShell

namespace PalomarChallenge.HopExtension
open Part9Draft
open scoped Matrix InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem unit_direction {ι : Type} [Fintype ι] (X : Operator ι) (hx : X ≠ 0) :
    ‖WithLp.toLp 2 (vec (normalizedQ X))‖ = 1 := by
  let u : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (vec (normalizedQ X))
  have hi : ⟪u,u⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (vec (normalizedQ X)) ⬝ᵥ vec (normalizedQ X) = 1
    erw [BoundaryV2.trace_pair (normalizedQ X) (normalizedQ X)]
    exact RadialShell.unit_pair _ hx
  rw [inner_self_eq_norm_sq_to_K] at hi
  have h2 : ‖u‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact hi
  change ‖u‖ = 1
  nlinarith [norm_nonneg u]

/-- A nonzero polar step has a complete unitary extension fixing its phase
on the incoming line. This gives existence, without fixing the action on
the other lines. -/
theorem completion (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) :
    ∃ U : Superoperator (FrameIndex (k+1)), IsMatrixUnitary U ∧
      U * normalizedCorner (predecessorQ V k j) = polarStep V k j μ := by
  let u := vec (normalizedQ (predecessorQ V k j))
  let v := vec (normalizedQ (selectedQ V k j μ))
  obtain ⟨F,hF⟩ := BoundaryV2.exists_aligned_frame (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    (unit_direction _ (predecessorQ_ne_zero_of_selected V k j μ hμ)) (unit_direction _ hμ)
  refine ⟨unitaryMatrix F,unitaryMatrix_unitary F,?_⟩
  have hh : Matrix.toEuclideanLin (unitaryMatrix F) = F.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have he : (unitaryMatrix F) *ᵥ u = v := by
    have e : Matrix.toEuclideanLin (unitaryMatrix F) (WithLp.toLp 2 u) = WithLp.toLp 2 v := by
      rw [hh]; exact hF
    exact congrArg WithLp.ofLp e
  rw [(RadialShell.radial_polar V hV k j μ hμ).1]
  change unitaryMatrix F * Matrix.vecMulVec u (star u) = Matrix.vecMulVec v (star u)
  rw [Matrix.mul_vecMulVec,he]
end
end PalomarChallenge.HopExtension

namespace PalomarChallenge.DirectFlow
open Complex selfAdjoint
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- Every finite complex unitary has a continuous one-parameter interpolation
through the identity. The nonzero parameter d sets the scale of the flow.
The argument is continuous on the finite spectrum, even at the branch cut.
The functional-calculus calculation follows Mathlib’s proof of
Unitary.expUnitary_argSelfAdjoint with finite-spectrum continuity. -/
theorem interpolate (M : Operator ι) (hM : IsMatrixUnitary M) (d : ℝ) (hd : d ≠ 0) :
    ∃ V : ℝ → Operator ι, Continuous V ∧ V 0 = 1 ∧ (∀ s t, V (s+t) = V s * V t) ∧
      (∀ t, IsMatrixUnitary (V t)) ∧ V d = M := by
  let u : unitary (Operator ι) := ⟨M,hM⟩
  have harg : ContinuousOn arg (spectrum ℂ (u : Operator ι)) :=
    (u : Operator ι).finite_spectrum.continuousOn arg
  let X : selfAdjoint (Operator ι) := ⟨cfc (ofReal ∘ arg : ℂ → ℂ) (u : Operator ι), by
    change IsSelfAdjoint (cfc (ofReal ∘ arg : ℂ → ℂ) (u : Operator ι))
    simp [isSelfAdjoint_iff, ← cfc_star]⟩
  have hu : expUnitary X = u := by
    apply Subtype.ext
    rw [expUnitary_coe]
    change NormedSpace.exp (I • cfc (ofReal ∘ arg : ℂ → ℂ) (u : Operator ι)) = _
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Operator ι)]
    congr! 1 with y hy
    have hn : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
    have : I * y.arg = log y :=
      Complex.ext (by simp [log_re, hn]) (by simp [log_im])
    simpa [← exp_eq_exp_ℂ, this] using exp_log (by aesop)
  refine ⟨fun t => (expUnitary ((t / d) • X) : Operator ι), ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (continuous_expUnitary.comp (by fun_prop))
  · simp
  · intro s t
    dsimp only
    rw [add_div,add_smul,Commute.expUnitary_add]
    · rfl
    · exact ((Commute.refl (X : Operator ι)).smul_left (s/d)).smul_right (t/d)
  · exact fun t => (expUnitary ((t / d) • X)).2
  · dsimp only
    rw [div_self hd, one_smul, hu]
end
end PalomarChallenge.DirectFlow

namespace PalomarChallenge.RadialShell
open Part8Draft Part9Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-!
## Integer steps and direct displacement on the same comparison grade

Use passive conjugation ρ ↦ U† ρ U. In this convention the active
completion of the Bures arrow is Ut†. The symbols Ut and Uw below
denote full unitary steps. The natural numbers nt and nw count repetitions
of those fixed steps. When the local windows vary, their ordered product
takes the place of a power.

The direct comparison is called V(d). The real parameter d is distinct
from either integer count. Endpoint agreement alone supplies no metric
formula for d and does not require the two step operators to commute.
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def passive (U ρ : Operator ι) := Uᴴ * ρ * U

private theorem step_power {U : Operator ι} (hu : IsMatrixUnitary U) (n : ℕ) :
    IsMatrixUnitary (U^n) := by
  induction n with
  | zero => rw [pow_zero]; exact matrixUnitary_one
  | succ n ih => rw [pow_succ]; exact matrixUnitary_mul ih hu

/-- First nt temporal steps, then nw spatial steps. The inverse on the
left has the reverse order. A dagger on a unitary power means its
negative power, including the identity for zero hops. -/
theorem discrete_steps (Ut Uw ρ : Operator ι) (nt nw : ℕ) :
    passive (Uw^nw) (passive (Ut^nt) ρ) =
      passive (Ut^nt * Uw^nw) ρ ∧
    passive (Ut^nt * Uw^nw) ρ =
      (Uw^nw)ᴴ * (Ut^nt)ᴴ * ρ * Ut^nt * Uw^nw := by
  simp only [passive,Matrix.conjTranspose_mul,Matrix.mul_assoc,and_self]

/-- Same-order spelling ρ₂ = Ut^(-nt) Uw^(-nw) ρ₁ Ut^nt Uw^nw
when the two accumulated steps commute. Orthogonal spatial and temporal
directions by themselves do not assert this operator equality. -/
theorem commuting_steps (Ut Uw ρ : Operator ι) (nt nw : ℕ)
    (h : Commute (Ut^nt) (Uw^nw)) :
    passive (Uw^nw) (passive (Ut^nt) ρ) =
      (Ut^nt)ᴴ * (Uw^nw)ᴴ * ρ * Ut^nt * Uw^nw := by
  have e := congrArg Matrix.conjTranspose h.eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at e
  rw [(discrete_steps Ut Uw ρ nt nw).1,(discrete_steps Ut Uw ρ nt nw).2,e]

/-- A specified direct step D and the accumulated step A can differ as
operators and still carry ρ to exactly the same endpoint. The residual
comparison must stabilize ρ. This is a necessary and sufficient test. -/
theorem same_endpoint (A D ρ : Operator ι) (ha : IsMatrixUnitary A)
    (hd : IsMatrixUnitary D) :
    passive A ρ = passive D ρ ↔ Commute ρ (A * Dᴴ) := by
  constructor
  · intro h
    have e := congrArg (fun Z => A * Z * Dᴴ) h
    simp only [passive,Matrix.mul_assoc,← Matrix.mul_assoc A Aᴴ,ha.2,
      Matrix.one_mul,hd.2,Matrix.mul_one] at e
    change ρ * (A * Dᴴ) = A * Dᴴ * ρ
    rw [Matrix.mul_assoc A Dᴴ]
    exact e
  · intro h
    have e := congrArg (fun Z => Aᴴ * Z * D) h.eq
    simp only [Matrix.mul_assoc,hd.1, Matrix.mul_one,← Matrix.mul_assoc Aᴴ A,
      ha.1,Matrix.one_mul] at e
    simpa only [passive,Matrix.mul_assoc] using e

/-- At a fixed grade any two definite Pauli corners are unitarily
equivalent. The spatial factor here is free after fixing the temporal
power. A restriction to a prescribed spatial family is a further test. -/
theorem reach_corner (k : ℕ) (i j : Word k) (Ut : Superoperator (FrameIndex k))
    (ht : IsMatrixUnitary Ut) (nt : ℕ) :
    ∃ Uw : Superoperator (FrameIndex k), IsMatrixUnitary Uw ∧
      passive Uw (passive (Ut^nt) (frameCorner k i)) = frameCorner k j := by
  obtain ⟨A,ha,he⟩ := PauliShell.transitive k i j
  have hu := step_power ht nt
  refine ⟨(Ut^nt)ᴴ * Aᴴ, matrixUnitary_mul (matrixUnitary_adjoint hu)
    (matrixUnitary_adjoint ha), ?_⟩
  have e := (discrete_steps Ut ((Ut^nt)ᴴ * Aᴴ) (frameCorner k i) nt 1).1
  rw [pow_one,← Matrix.mul_assoc,hu.2,Matrix.one_mul] at e
  rw [e,passive,Matrix.conjTranspose_conjTranspose]
  exact he


/-- One direct one-parameter unitary comparison for the same ordered
integer steps. The same V works for every ρ on this grade. Its parameter
d can be any supplied positive real length. The logarithm used here
constructs an interpolation, with no assertion of a unique generator. -/
theorem direct_route (Ut Uw : Operator ι) (ht : IsMatrixUnitary Ut)
    (hw : IsMatrixUnitary Uw) (nt nw : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ V : ℝ → Operator ι, Continuous V ∧ V 0 = 1 ∧
      (∀ s t, V (s+t) = V s * V t) ∧ (∀ t, IsMatrixUnitary (V t)) ∧
      V d = Ut^nt * Uw^nw ∧
      ∀ ρ : Operator ι, passive (V d) ρ = passive (Uw^nw) (passive (Ut^nt) ρ) := by
  obtain ⟨V,hc,h0,hadd,hu,he⟩ := DirectFlow.interpolate _ (matrixUnitary_mul
    (step_power ht nt) (step_power hw nw)) d hd.ne'
  refine ⟨V,hc,h0,hadd,hu,he,fun ρ => ?_⟩
  rw [he,(discrete_steps Ut Uw ρ nt nw).1]

/-- In this form an orthogonal direction is specified by its support Q.
An orthogonal pair of supports remains orthogonal along the direct
unitary. For a whole complementary space take Q = 1 - ρ with ρ a projector. -/
theorem along_direct (D ρ Q : Operator ι) (hd : IsMatrixUnitary D)
    (hQ : ρ * Q = 0) : passive D ρ * passive D Q = 0 := by
  simp only [passive,Matrix.mul_assoc,← Matrix.mul_assoc D Dᴴ,hd.2,Matrix.one_mul]
  rw [← Matrix.mul_assoc ρ Q,hQ,Matrix.zero_mul,Matrix.mul_zero]

/-- At a nonzero temporal step a full passive Ut exists. Its adjoint
restricts to the ordered polar Tt on the lifted predecessor. Each of the
other three branches of this parent has support orthogonal to the temporal
support, and is reached from it by a unitary comparison Uw. -/
theorem temporal_and_spatial (F : ParentDirections) (hF : UnitaryDirections F)
    (k : ℕ) (j : Word k) (μ : Fin 4) (hμ : selectedQ F k j μ ≠ 0) :
    let ρ := normalizedCorner (predecessorQ F k j)
    let C := frameCorner (k+1) (j,μ)
    ∃ Ut : Superoperator (FrameIndex (k+1)), IsMatrixUnitary Ut ∧
      Utᴴ * ρ = polarStep F k j μ ∧ passive Ut ρ = C ∧
      ∀ ν : Fin 4, ν ≠ μ → ∃ Uw : Superoperator (FrameIndex (k+1)),
        IsMatrixUnitary Uw ∧ passive Uw C = frameCorner (k+1) (j,ν) ∧
        C * passive Uw C = 0 := by
  obtain ⟨U,hu,he⟩ := HopExtension.completion F hF k j μ hμ
  refine ⟨Uᴴ,matrixUnitary_adjoint hu,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_conjTranspose,he]
  · have hs := (bures_temporal_ray F hF k j μ hμ).2.2.2.2.1
    rw [← he,Matrix.conjTranspose_mul,(normalizedCorner_projection _).1,
      ← Matrix.mul_assoc,Matrix.mul_assoc U _ (normalizedCorner _),
      (normalizedCorner_projection _).2,selectedQ_normalizedCorner F k j μ hμ] at hs
    rw [passive,Matrix.conjTranspose_conjTranspose]
    exact hs
  · intro ν hν
    obtain ⟨U',hu',he'⟩ := PauliShell.transitive (k+1) (j,μ) (j,ν)
    have hs : passive U'ᴴ (frameCorner (k+1) (j,μ)) = frameCorner (k+1) (j,ν) := by
      rw [passive,Matrix.conjTranspose_conjTranspose]
      exact he'
    refine ⟨U'ᴴ,matrixUnitary_adjoint hu',hs,?_⟩
    rw [hs]
    exact (frameCorner_product (k+1) (j,μ) (j,ν)).trans
      (ite_eq_right ((word_child_eq k j μ ν).not.mpr (Ne.symm hν)))
end
end PalomarChallenge.RadialShell
