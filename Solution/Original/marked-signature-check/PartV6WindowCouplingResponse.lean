module
public import PartV6SameWindowResponse
public import PartV6DerivedCouplingTensors
@[expose] public section

/-!
Evaluate the actual same-window response using the two partial-index sums
that were derived from its left/right actions. The two actions come from
ONE parent direction T. No independent left/right parent, numerical
coupling, or assumed conserved total is supplied.
-/
namespace PartV6WindowCouplingResponse
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open PartV6SameWindowResponse PartV6OrientedSectorForces
open PartV6DerivedCouplingTensors
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceTensor (S O : EndM) : EndM := Complex.I • (S*O-O*S)

theorem source_response_pairing (S O G : EndM) :
    (S*(Complex.I • (O*G-G*O))).trace=(G*sourceTensor S O).trace := by
  have h1 : (S*(O*G)).trace=(G*(S*O)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (S*O) G
  have h2 : (S*(G*O)).trace=(G*(O*S)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm S (G*O)
  simp only [sourceTensor,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.mul_sub,Matrix.trace_sub,smul_eq_mul,h1,h2]

theorem source_generator_coupling (S O : EndM) (T : M) :
    (S*(Complex.I • (O*sourceGenerator T-sourceGenerator T*O))).trace=
      (T*(leftTensor (sourceTensor S O)-rightTensor (sourceTensor S O))).trace := by
  rw [source_response_pairing]
  have hg : sourceGenerator T=rectangularGenerator T T := by
    unfold sourceGenerator rectangularGenerator leftAction twoSided
    rw [Matrix.transpose_one]
  rw [hg,rectangular_trace,Matrix.mul_sub,Matrix.trace_sub]

/-- All tensors and the event-selector terms refer to the same parent,
same canonical positive-root current and same actual joint source. -/
theorem generated_window_coupling (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (hT : T.IsHermitian) :
    let V := parent W k j
    let Q := eventProjection a Mregion
    let R := fullSource W k j
    let O := representedCurrent V P v
    let G := pauliGenerator (orientedDirection V T)
    let K := sourceTensor (restrictedSource W k j a Mregion) (currentBlock V P v)
    generatedResponse W k j P v a Mregion (orientedDirection V T)=
      (T*(leftTensor K-rightTensor K)).trace+
      (R*(Complex.I • ((Q*G-G*Q)*O*Q+Q*O*(Q*G-G*Q)))).trace := by
  dsimp only
  rw [generated_window_response _ _ _ _ _ _ _ T hT,source_generator_coupling]

/-- At the full represented support, this is already the entire
same-window response, with no independently selected event factor. -/
theorem unselected_window_coupling (V : U4) (T : M) (hT : T.IsHermitian)
    (R : Operator FullRecord) (P : EndM) (v : ℝ) :
    response R (representedCurrent V P v) (pauliGenerator (orientedDirection V T))=
      (T*(leftTensor (sourceTensor ((PartVSourcePauliFrame.pauliInclusion V)ᴴ*
        R*PartVSourcePauliFrame.pauliInclusion V) (currentBlock V P v))-
        rightTensor (sourceTensor ((PartVSourcePauliFrame.pauliInclusion V)ᴴ*
        R*PartVSourcePauliFrame.pauliInclusion V) (currentBlock V P v)))).trace := by
  rw [same_window_response _ T hT,source_generator_coupling]





end
end PartV6WindowCouplingResponse
