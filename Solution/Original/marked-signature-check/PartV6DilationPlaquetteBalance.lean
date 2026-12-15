module
public import PartV6WindowIdentityBalance
public import PartV6CompletedLocalMomentum
public import PartV6DerivedCouplingTensors
@[expose] public section

/-!
Use the actual four dilation components and the actual plaquette of the
same parent. This separates three meanings of zero: differentiated
completeness, the response of a neutral density operator, and the common
scalar part killed by a two-sided generator.

The plaquette comparison retains the whole defect, including its quadratic
term. The current is the already computed mass-root current, not an
independently postulated conserved quantity. These identities do not label
the inverse-factor contribution as a physical incident momentum without
the IV.5 occurrence identification.
-/
namespace PartV6DilationPlaquetteBalance
open BoundaryV2 ChallengeIV PartVPropagation PartV6SpectralEventCurrent
open PartV6CompletedLocalMomentum PartV6DerivedCouplingTensors
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The two endpoint actions on each ACTUAL D_nu. Both endpoint terms
are retained; no balance condition is supplied as a hypothesis. -/
theorem dilation_endpoint_balance (V : U4) (A : M) (B : Fin 4 → M) :
    (∑ nu : Fin 4,
      ((A*(branchStep V nu)ᴴ-(branchStep V nu)ᴴ*B nu)*branchStep V nu+
        (branchStep V nu)ᴴ*(B nu*branchStep V nu-branchStep V nu*A)))=0 := by
  have he (nu : Fin 4) :
      (A*(branchStep V nu)ᴴ-(branchStep V nu)ᴴ*B nu)*branchStep V nu+
        (branchStep V nu)ᴴ*(B nu*branchStep V nu-branchStep V nu*A)=
      A*((branchStep V nu)ᴴ*branchStep V nu)-
        ((branchStep V nu)ᴴ*branchStep V nu)*A := by noncomm_ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Matrix.mul_sum,← Matrix.sum_mul,
    one_step_complete,Matrix.mul_one,Matrix.one_mul,sub_self]

/-- An actual-root instance of the endpoint identity. It is still an
identity of the two actions on D_nu, not yet the four independent
local/incident spectral momentum sums. -/
theorem actual_root_endpoint_balance (V : U4) (P : EndM) :
    (∑ nu : Fin 4,
      ((parentRoot V P 0*(branchStep V nu)ᴴ-
        (branchStep V nu)ᴴ*parentRoot V P nu)*branchStep V nu+
      (branchStep V nu)ᴴ*(parentRoot V P nu*branchStep V nu-
        branchStep V nu*parentRoot V P 0)))=0 :=
  dilation_endpoint_balance V (parentRoot V P 0) (parentRoot V P)

def route (V : U4) (mu nu : Fin 4) : EndM :=
  barredUnitary (child V mu)*barredUnitary (child V nu)

theorem route_unitary (V : U4) (mu nu : Fin 4) : IsMatrixUnitary (route V mu nu) :=
  isMatrixUnitary_mul (barredUnitary_unitary (child_unitary V mu))
    (barredUnitary_unitary (child_unitary V nu))

/-- W_mu_nu compares the TWO orders of the SAME parent's child actions. -/
theorem actual_route_factor (V : U4) (mu nu : Fin 4) :
    route V mu nu=barredUnitary (plaquette V mu nu)*route V nu mu := by
  have hA := (child_unitary V mu).1
  have hB := (child_unitary V nu).1
  have he : child V mu*child V nu=plaquette V mu nu*(child V nu*child V mu) := by
    simp only [plaquette,matrixPlaquette,Matrix.mul_assoc,
      ← Matrix.mul_assoc (child V nu)ᴴ (child V nu),hB,Matrix.one_mul,
      hA,Matrix.mul_one]
  calc
    _ = barredUnitary (child V mu*child V nu) := barredUnitary_mul _ _
    _ = barredUnitary (plaquette V mu nu*(child V nu*child V mu)) :=
      congrArg barredUnitary he
    _ = _ := by rw [← barredUnitary_mul,← barredUnitary_mul]; rfl

def plaquetteResponse (V : U4) (mu nu : Fin 4) (O : EndM) : EndM :=
  (barredUnitary (plaquette V mu nu))ᴴ*O*barredUnitary (plaquette V mu nu)-O

theorem actual_order_difference (V : U4) (mu nu : Fin 4) (O : EndM) :
    (route V mu nu)ᴴ*O*route V mu nu-(route V nu mu)ᴴ*O*route V nu mu=
      (route V nu mu)ᴴ*plaquetteResponse V mu nu O*route V nu mu := by
  rw [actual_route_factor V mu nu]
  simp only [plaquetteResponse,Matrix.conjTranspose_mul]
  noncomm_ring

/-- All terms of the full bimodule defect occur; dropping the final
quadratic term would change the exact finite response. -/
theorem full_defect_response (V : U4) (mu nu : Fin 4) (O : EndM) :
    plaquetteResponse V mu nu O=
      (defect V mu nu)ᴴ*O+O*defect V mu nu+
        (defect V mu nu)ᴴ*O*defect V mu nu := by
  simp only [plaquetteResponse,defect,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one]
  noncomm_ring

theorem actual_mass_current_order_difference (V : U4) (P : EndM)
    (mu nu : Fin 4) (v : ℝ) :
    (route V mu nu)ᴴ*currentBlock V P v*route V mu nu-
        (route V nu mu)ᴴ*currentBlock V P v*route V nu mu=
      (route V nu mu)ᴴ*
        ((defect V mu nu)ᴴ*currentBlock V P v+
          currentBlock V P v*defect V mu nu+
          (defect V mu nu)ᴴ*currentBlock V P v*defect V mu nu)*
        route V nu mu := by
  rw [actual_order_difference,full_defect_response]

/-- Returning around the inverse plaquette cancels the complete response,
after expression in the same frame. An individual response need not be zero. -/
theorem inverse_plaquette_balance (V : U4) (mu nu : Fin 4) (O : EndM) :
    plaquetteResponse V mu nu O+
      (barredUnitary (plaquette V mu nu))ᴴ*plaquetteResponse V nu mu O*
        barredUnitary (plaquette V mu nu)=0 := by
  have hU := barredUnitary_unitary (plaquette_unitary V mu nu)
  unfold plaquetteResponse
  rw [plaquette_reverse V mu nu,← barredUnitary_adjoint]
  simp only [
    Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (barredUnitary (plaquette V mu nu))ᴴ
      (barredUnitary (plaquette V mu nu)),hU.1,Matrix.one_mul]
  rw [Matrix.mul_one]
  abel

theorem route_trace_difference (V : U4) (mu nu : Fin 4) (R O : EndM) :
    ((route V mu nu*R*(route V mu nu)ᴴ)*O).trace-
      ((route V nu mu*R*(route V nu mu)ᴴ)*O).trace=
      (R*((route V nu mu)ᴴ*plaquetteResponse V mu nu O*route V nu mu)).trace := by
  have he (A : EndM) : ((A*R*Aᴴ)*O).trace=(R*(Aᴴ*O*A)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm A (R*Aᴴ*O)
  rw [he,he,← Matrix.trace_sub,← Matrix.mul_sub,actual_order_difference]

/- The following distinguish zero adjoint action from zero Hamiltonian.
The rectangular formula is the SAME left/right tensor generator already
used for the coupling contraction. -/
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [Fintype a] [Fintype b] in
theorem common_scalar_generator_zero (h : ℂ) :
    rectangularGenerator (h • (1 : Operator a)) (h • (1 : Operator b))=0 := by
  simp only [rectangularGenerator,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_kronecker,Matrix.kronecker_smul,sub_self]

omit [Fintype a] [Fintype b] in
theorem common_scalar_shift (HL : Operator a) (HR : Operator b) (h : ℂ) :
    rectangularGenerator (HL+h • 1) (HR+h • 1)=rectangularGenerator HL HR := by
  simp only [rectangularGenerator,Matrix.add_kronecker,Matrix.kronecker_add,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_kronecker,Matrix.kronecker_smul]
  abel

omit [DecidableEq a] in
/-- Infinitesimal neutrality of a density OPERATOR is a zero commutator,
not a statement that its generator is the zero operator. -/
theorem neutral_density_pairing (H R O : Operator a) (h : H*R=R*H) :
    (R*(O*H-H*O)).trace=0 := by
  have hc : (R*(O*H)).trace=(H*R*O).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R*O) H
  rw [Matrix.mul_sub,Matrix.trace_sub,hc,h,Matrix.mul_assoc,sub_self]













end
end PartV6DilationPlaquetteBalance
