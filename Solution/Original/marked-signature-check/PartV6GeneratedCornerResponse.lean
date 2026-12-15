module
public import PartV6ForceFisherPairing
public import PartV6MomentumResponseDerivative
@[expose] public section

/-!
Apply V.6(iv)(f) to the actual coherent sourceRecord and the actual
event-selected positive-root current. The source's outer-product form is
derived from the closed-history coefficients, not assumed to be pure.
Its trace is its existing conditional weight, not a mass scale. No
purity is asserted after partial trace to a mixed density operator.
-/
namespace PartV6GeneratedCornerResponse
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartVGeneratedState PartVActualSourceState PartVHistoryConsistency
open PartVReceivingFrame
open PartV6CoupledCurrentResponse PartV6ForceFisherPairing
open PartV6OrientedSectorForces
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem outer_square (u : κ → ℂ) :
    (Matrix.vecMulVec u (star u))*(Matrix.vecMulVec u (star u))=
      (Matrix.vecMulVec u (star u)).trace • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => by ring)

def amplitude (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (s : FullRecord) : ℂ :=
  coefficient W (k+4*1) (append k (4*1) j (orderedWord 1 (s,())))

theorem actual_source_outer (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    fullSource W k j=Matrix.vecMulVec (amplitude W k j) (star (amplitude W k j)) := by
  ext s t
  change historyDensity W (k+4*1) (pauliLine 0)
    (append k (4*1) j (orderedWord 1 (s,())))
    (append k (4*1) j (orderedWord 1 (t,())))=_
  rw [history_coefficients]
  rfl

theorem actual_source_weighted_projector (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) :
    fullSource W k j*fullSource W k j=(fullSource W k j).trace • fullSource W k j := by
  rw [actual_source_outer]
  exact outer_square _

def normalized (R : Operator κ) : Operator κ := R.trace⁻¹ • R

omit [DecidableEq κ] in
theorem normalized_projector (R : Operator κ) (hR : R*R=R.trace • R) :
    normalized R*normalized R=normalized R := by
  by_cases hw : R.trace=0
  · simp only [normalized,hw,inv_zero,zero_smul,Matrix.zero_mul]
  · simp only [normalized,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hR]
    rw [inv_mul_cancel₀ hw,mul_one]

omit [DecidableEq κ] in
theorem weighted_normalized (R : Operator κ) (hR : R.PosSemidef) :
    R=R.trace • normalized R := by
  by_cases hw : R.trace=0
  · have hz : R=0 := hR.trace_eq_zero_iff.mp hw
    simp only [hz,Matrix.trace_zero,normalized,inv_zero,zero_smul]
  · simp only [normalized,smul_smul,mul_inv_cancel₀ hw,one_smul]

theorem actual_source_corner (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    normalized (fullSource W k j)*normalized (fullSource W k j)=
      normalized (fullSource W k j) :=
  normalized_projector _ (actual_source_weighted_projector W k j)

theorem actual_source_weight_nonnegative (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) : 0≤(fullSource W k j).trace :=
  (fullSource_positive W k j).trace_nonneg

omit [DecidableEq κ] in
theorem normalized_hermitian (R : Operator κ) (hR : R.IsHermitian) :
    (normalized R).IsHermitian := by
  have hw : star R.trace=R.trace := by
    rw [← Matrix.trace_conjTranspose,hR.eq]
  change (normalized R)ᴴ=normalized R
  simp only [normalized,Matrix.conjTranspose_smul,hR.eq,star_inv₀,hw]

theorem actual_source_orthogonal (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    (normalized (fullSource W k j)).IsHermitian ∧
      normalized (fullSource W k j)*normalized (fullSource W k j)=
        normalized (fullSource W k j) :=
  ⟨normalized_hermitian _ (fullSource_positive W k j).isHermitian,
    actual_source_corner W k j⟩

theorem actual_source_corner_rank (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    (normalized (fullSource W k j)).rank=
      if (fullSource W k j).trace=0 then 0 else 1 := by
  by_cases hw : (fullSource W k j).trace=0
  · simp only [hw,ite_true,normalized,inv_zero,zero_smul,Matrix.rank_zero]
  · rw [ite_eq_right hw]
    have ht : (normalized (fullSource W k j)).trace=1 := by
      rw [normalized,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ hw]
    have hr := idempotent_trace_rank (actual_source_corner W k j)
    rw [ht] at hr
    exact_mod_cast hr.symm

theorem actual_source_fisher_response (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    let R := fullSource W k j
    let C := normalized R
    let Q := eventProjection a Mregion
    let O := Q*representedCurrent (parent W k j) P v*Q
    let G := pauliGenerator H
    generatedResponse W k j P v a Mregion H=
      (R.trace/2)*fisherPair C G (momentumDirection C O) := by
  dsimp only
  have hc := force_equals_fisher_pair (normalized (fullSource W k j))
    (pauliGenerator H) (eventProjection a Mregion*
      representedCurrent (parent W k j) P v*eventProjection a Mregion)
    (actual_source_corner W k j)
  change (normalized (fullSource W k j)*
    (Complex.I • (_*_ - _*_))).trace=_ at hc
  unfold generatedResponse response
  dsimp only
  conv_lhs => rw [weighted_normalized _ (fullSource_positive W k j)]
  rw [Matrix.smul_mul,Matrix.trace_smul,hc]
  ring

theorem actual_source_fisher_derivative (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (hT : T.IsHermitian) :
    let V := parent W k j
    let R := fullSource W k j
    let C := normalized R
    let Q := eventProjection a Mregion
    let O := Q*representedCurrent V P v*Q
    let G := pauliGenerator (orientedDirection V T)
    HasDerivAt (fun e : ℝ =>
      (adjointAction (NormedSpace.exp ((e:ℂ) • (Complex.I • G))) R*O).trace)
      ((R.trace/2)*fisherPair C G (momentumDirection C O)) 0 := by
  dsimp only
  have hd := PartV6MomentumResponseDerivative.generated_response_derivative
    W k j P v a Mregion T hT
  dsimp only at hd
  rw [actual_source_fisher_response] at hd
  exact hd













end
end PartV6GeneratedCornerResponse
