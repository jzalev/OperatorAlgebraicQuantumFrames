module
public import PartV6WindowExponential
public import PartV6WindowCouplingResponse
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section

/-!
The response in the approved V.6(iv)(d) is the actual derivative of the
exponential adjoint action. Its event-selected, generated application uses
the existing current and source. This is a symmetry variation of a hop,
not an additional time evolution or a zero-total-momentum hypothesis.
-/
namespace PartV6MomentumResponseDerivative
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open PartV6SameWindowResponse PartV6OrientedSectorForces
open PartV6WindowCouplingResponse
open scoped Matrix BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

theorem exponential_response_derivative (H R O : Operator ι) :
    HasDerivAt (fun z : ℂ =>
      ((NormedSpace.exp (z • (Complex.I • H))*R*
        NormedSpace.exp (z • ((-Complex.I) • H)))*O).trace)
      (R*(Complex.I • (O*H-H*O))).trace 0 := by
  let tr := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have hd := tr.hasFDerivAt.comp_hasDerivAt (0:ℂ)
    ((twoSidedExponential_hasDerivAt H H R).mul_const O)
  change HasDerivAt _ ((Complex.I • (H*R-R*H))*O).trace 0 at hd
  have he : ((Complex.I • (H*R-R*H))*O).trace=
      (R*(Complex.I • (O*H-H*O))).trace := by
    have hc : (H*R*O).trace=(R*(O*H)).trace := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm H (R*O),Matrix.mul_assoc]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_smul]
    rw [hc]
    simp only [Matrix.mul_assoc]
  rw [he] at hd
  exact hd

theorem adjoint_response_derivative (H R O : Operator ι) (hH : H.IsHermitian) :
    HasDerivAt (fun e : ℝ =>
      (adjointAction (NormedSpace.exp ((e:ℂ) • (Complex.I • H))) R*O).trace)
      (R*(Complex.I • (O*H-H*O))).trace 0 := by
  have hd := (exponential_response_derivative H R O).comp_ofReal
  simpa only [adjointAction,hermitianExponential_adjoint H hH] using hd

theorem generated_response_derivative (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (hT : T.IsHermitian) :
    let V := parent W k j
    let Q := eventProjection a Mregion
    let R := fullSource W k j
    let O := Q*representedCurrent V P v*Q
    let G := pauliGenerator (orientedDirection V T)
    HasDerivAt (fun e : ℝ =>
      (adjointAction (NormedSpace.exp ((e:ℂ) • (Complex.I • G))) R*O).trace)
      (generatedResponse W k j P v a Mregion (orientedDirection V T)) 0 := by
  dsimp only
  exact adjoint_response_derivative _ _ _
    (pauliGenerator_hermitian _ (orientedDirection_hermitian (parent W k j) T hT))




end
end PartV6MomentumResponseDerivative
