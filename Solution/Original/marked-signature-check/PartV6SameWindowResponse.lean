module
public import PartV6OrientedSectorForces
public import PartV6RecordedMomentum
public import PartVStationaryMomentumDerivation
@[expose] public section

/-!
The momentum current and its symmetry response are on the SAME window.
The earlier recorded_sector_current already identifies the actual recorded
mass-root expression. Here the actual oriented parent generator is pulled
back through that same inclusion. No further window/current identification,
independent interaction Hamiltonian, or event coordinate law is supplied.

The event selector need not commute with this generator. Its two exact
commutator terms are retained. None of these identities assumes a zero
local-plus-incident momentum residual.
-/
namespace PartV6SameWindowResponse
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVPropagation
open PartVSourceInclusion PartVSourcePauliFrame PartVClosedWindowGenerator
open PartV6OrientedSectorForces PartV6CoupledCurrentResponse
open PartV6SpectralEventCurrent
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def blankColumn : Matrix (Fin 4 × Index) Index ℂ :=
  fun p q => if p.1=0 then (1:M) p.2 q else 0

theorem blank_column_intertwines (T : M) :
    ((1:Operator (Fin 4)) ⊗ₖ T)*blankColumn=blankColumn*T := by
  ext ⟨a,i⟩ j
  simp [blankColumn,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Finset.sum_ite_irrel]

theorem actual_column_from_closed (V : U4) : closedColumn V=closed V*blankColumn := by
  ext ⟨a,i⟩ j
  rcases j with ⟨j1,j2⟩
  let j : Index := (j1,j2)
  have hb : closed V (a,i) (0,j)=closedColumn V (a,i) j := by
    rw [actual_closed]
    exact congrArg (fun X : M => X i j) (PartVClosedStep.blank_step V a)
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,blankColumn,
    mul_ite,mul_zero]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Prod.mk.injEq]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact hb.symm

/-- The body direction T acts on the actual blank-input column as T on
the source window. This is calculated from the closed parent itself. -/
theorem effective_column (V : U4) (T : M) :
    effective (orientedDirection V T)*closedColumn V=closedColumn V*T := by
  rw [effective_from_oriented_step,actual_column_from_closed]
  have hu := (PartVStationaryMomentumDerivation.actual_closed_unitary V).1
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (closed V)ᴴ (closed V),hu,
    Matrix.one_mul,blank_column_intertwines]

def sourceGenerator (T : M) : EndM := leftAction T-twoSided 1 T

theorem sourceGenerator_hermitian (T : M) (hT : T.IsHermitian) :
    (sourceGenerator T).IsHermitian := by
  change (sourceGenerator T)ᴴ=sourceGenerator T
  simp only [sourceGenerator,Matrix.conjTranspose_sub,leftAction,twoSided_adjoint,
    Matrix.conjTranspose_one,hT.eq]

theorem left_lift_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix κ ι ℂ)
    (A : Operator κ) (T : Operator ι) (h : A*C=C*T) :
    leftAction A*operatorLift C=operatorLift C*leftAction T := by
  simp only [leftAction,twoSided,operatorLift,Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h]

theorem right_lift_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix κ ι ℂ)
    (A : Operator κ) (T : Operator ι) (h : Cᴴ*A=T*Cᴴ) :
    twoSided 1 A*operatorLift C=operatorLift C*twoSided 1 T := by
  have ht : Aᵀ*C.map (starRingEnd ℂ)=C.map (starRingEnd ℂ)*Tᵀ := by
    have he := congrArg Matrix.transpose h
    have hc : Cᴴᵀ=C.map (starRingEnd ℂ) := by ext i j; rfl
    simpa only [Matrix.transpose_mul,hc] using he
  simp only [twoSided,operatorLift,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,ht]

theorem raw_generator_intertwines (V : U4) (T : M) (hT : T.IsHermitian) :
    onOperators (orientedDirection V T)*sourceInclusion V=
      sourceInclusion V*sourceGenerator T := by
  have hA := effective_hermitian _ (orientedDirection_hermitian V T hT)
  have hl := effective_column V T
  have hr : (closedColumn V)ᴴ*effective (orientedDirection V T)=T*(closedColumn V)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,hA.eq,hT.eq] using
      congrArg Matrix.conjTranspose hl
  simp only [onOperators,sourceInclusion,sourceGenerator,Matrix.sub_mul,Matrix.mul_sub]
  rw [show twoSided (effective (orientedDirection V T)) 1=
      leftAction (effective (orientedDirection V T)) from rfl,
    left_lift_intertwines _ _ _ hl,right_lift_intertwines _ _ _ hr]

theorem pauli_generator_intertwines (V : U4) (T : M) (hT : T.IsHermitian) :
    pauliGenerator (orientedDirection V T)*pauliInclusion V=
      pauliInclusion V*sourceGenerator T := by
  simp only [pauliGenerator,pauliInclusion,Matrix.mul_assoc,
    ← Matrix.mul_assoc (operatorLift recordBasis)ᴴ (operatorLift recordBasis),
    operatorLift_gram _ recordBasis_unitary.1,Matrix.one_mul,
    raw_generator_intertwines V T hT]

theorem pauli_generator_pullback (V : U4) (T : M) (hT : T.IsHermitian) :
    (pauliInclusion V)ᴴ*pauliGenerator (orientedDirection V T)*pauliInclusion V=
      sourceGenerator T := by
  rw [Matrix.mul_assoc,pauli_generator_intertwines V T hT,← Matrix.mul_assoc,
    pauliInclusion_gram,Matrix.one_mul]

theorem generator_left_restriction (V : U4) (T : M) (hT : T.IsHermitian) :
    (pauliInclusion V)ᴴ*pauliGenerator (orientedDirection V T)=
      sourceGenerator T*(pauliInclusion V)ᴴ := by
  have hG := pauliGenerator_hermitian _ (orientedDirection_hermitian V T hT)
  simpa only [Matrix.conjTranspose_mul,hG.eq,(sourceGenerator_hermitian T hT).eq] using
    congrArg Matrix.conjTranspose (pauli_generator_intertwines V T hT)

/-- The actual recorded momentum response is evaluated on this same
source window; this is an equality, not an extra representation premise. -/
theorem same_window_response (V : U4) (T : M) (hT : T.IsHermitian)
    (R : Operator FullRecord) (P : EndM) (v : ℝ) :
    response R (representedCurrent V P v) (pauliGenerator (orientedDirection V T))=
      (((pauliInclusion V)ᴴ*R*pauliInclusion V)*
        (Complex.I • (currentBlock V P v*sourceGenerator T-
          sourceGenerator T*currentBlock V P v))).trace := by
  have he : representedCurrent V P v*pauliGenerator (orientedDirection V T)-
      pauliGenerator (orientedDirection V T)*representedCurrent V P v=
        pauliInclusion V*(currentBlock V P v*sourceGenerator T-
          sourceGenerator T*currentBlock V P v)*(pauliInclusion V)ᴴ := by
    simp only [representedCurrent,Matrix.mul_assoc,
      generator_left_restriction V T hT]
    rw [← Matrix.mul_assoc (pauliGenerator (orientedDirection V T)) (pauliInclusion V),
      pauli_generator_intertwines V T hT]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [response,he]
  have hs : Complex.I • (pauliInclusion V*
      (currentBlock V P v*sourceGenerator T-sourceGenerator T*currentBlock V P v)*
        (pauliInclusion V)ᴴ)=
      pauliInclusion V*(Complex.I •
        (currentBlock V P v*sourceGenerator T-sourceGenerator T*currentBlock V P v))*
          (pauliInclusion V)ᴴ := by simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [hs]
  exact (PartVRepresentedSource.restriction_trace _ _ _).symm

theorem selected_response_split (R Q O G : Operator FullRecord) :
    response R (Q*O*Q) G=response (Q*R*Q) O G+
      (R*(Complex.I • ((Q*G-G*Q)*O*Q+Q*O*(Q*G-G*Q)))).trace := by
  have hp : Q*O*Q*G-G*(Q*O*Q)=
      Q*(O*G-G*O)*Q+(Q*G-G*Q)*O*Q+Q*O*(Q*G-G*Q) := by noncomm_ring
  have hc : (R*(Q*(Complex.I • (O*G-G*O))*Q)).trace=
      (Q*R*Q*(Complex.I • (O*G-G*O))).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
      (R*Q*(Complex.I • (O*G-G*O))) Q
  simp only [response]
  rw [hp]
  simp only [smul_add,Matrix.mul_add,Matrix.trace_add,Matrix.mul_smul,
    Matrix.smul_mul] at hc ⊢
  rw [hc]
  ring

/-- Apply both equalities to the actual source and its actual event
selection. The restricted density and the two selector terms all arise
from this same window; they are not independently supplied participants. -/
theorem generated_window_response (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (hT : T.IsHermitian) :
    let V := parent W k j
    let Q := eventProjection a Mregion
    let R := fullSource W k j
    let O := representedCurrent V P v
    let G := pauliGenerator (orientedDirection V T)
    generatedResponse W k j P v a Mregion (orientedDirection V T)=
      (restrictedSource W k j a Mregion*
        (Complex.I • (currentBlock V P v*sourceGenerator T-
          sourceGenerator T*currentBlock V P v))).trace+
      (R*(Complex.I • ((Q*G-G*Q)*O*Q+Q*O*(Q*G-G*Q)))).trace := by
  dsimp only
  rw [generatedResponse,selected_response_split,
    same_window_response _ T hT]
  rfl

/-- The operator on the left is precisely the already established
recorded positive-root momentum, before applying the event selector. -/
theorem actual_recorded_window_response (V : U4) (T : M) (hT : T.IsHermitian)
    (R : Operator FullRecord) (P : EndM) (v : ℝ) :
    response R
      ((PartV6RecordedMomentum.representedSector V P)ᴴ*
        ((v:ℂ) • leftAction (PartV6RecordedMomentum.rest V P))*
          PartV6RecordedMomentum.representedSector V P)
      (pauliGenerator (orientedDirection V T))=
      (((pauliInclusion V)ᴴ*R*pauliInclusion V)*
        (Complex.I • (currentBlock V P v*sourceGenerator T-
          sourceGenerator T*currentBlock V P v))).trace := by
  rw [PartV6RecordedMomentum.recorded_sector_current]
  exact same_window_response V T hT R P v











end
end PartV6SameWindowResponse
