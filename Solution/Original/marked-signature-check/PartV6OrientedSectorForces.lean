module
public import PartV6ForceFisherPairing
public import PartV6CoupledCurrentResponse
public import PartVCompleteTypeResolution
public import PartVRepresentedResolution
@[expose] public section

/-!
The one parent supplies the effective generator and every sector coupling
block. No independent interaction Hamiltonian or coupling constant is an
input. T specifies a symmetry direction of that same parent. Transporting
it by V exposes its orientation dependence.

The complete orthogonal source-sector resolution is represented on the
full record. Its range complement is retained as a complement, NOT called
a new fermion or boson. Cross terms in the actual density are retained.
The application is the fixed-observable contribution to the event force;
the full conditional variation remains the one checked separately.
-/
namespace PartV6OrientedSectorForces
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVPropagation
open PartVClosedWindowGenerator PartVSourcePauliFrame PartVSourceInclusion
open PartVCompleteTypeResolution PartV6CoupledCurrentResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def orientedDirection (V : U4) (T : M) : M := (V:M)*T*(V:M)ᴴ

theorem orientedDirection_hermitian (V : U4) (T : M) (hT : T.IsHermitian) :
    (orientedDirection V T).IsHermitian := by
  change (orientedDirection V T)ᴴ=orientedDirection V T
  simp only [orientedDirection,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hT.eq,Matrix.mul_assoc]

/-- Right variation V exp(i eps T), written in the same closed coordinates.
The expression is obtained from the actual closed step, not a fitted tensor. -/
theorem effective_from_oriented_step (V : U4) (T : M) :
    effective (orientedDirection V T) =
      closed V*((1:Operator (Fin 4)) ⊗ₖ T)*(closed V)ᴴ := by
  symm
  simp only [closed,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  calc
    _ = fixedFrame * (((1:Operator (Fin 4)) ⊗ₖ (V:M)) *
        ((1:Operator (Fin 4)) ⊗ₖ T) *
        ((1:Operator (Fin 4)) ⊗ₖ (V:M)ᴴ)) * fixedFrameᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul,effective,orientedDirection]

abbrev SectorIndex (V : U4) := Option (CompleteSector (actualSectorAlgebra V))

def resolution (V : U4) : ProjectionResolution (SectorIndex V) FullRecord :=
  PartVRepresentedResolution.complete (sourceResolution (actualSectorAlgebra V)) rfl
    (pauliInclusion V) (pauliInclusion_gram V)

def couplingBlock (V : U4) (T : M) (c d : SectorIndex V) : Operator FullRecord :=
  (resolution V).proj c*pauliGenerator (orientedDirection V T)*(resolution V).proj d

theorem resolution_blocks {α : Type*} [Fintype α] [DecidableEq α]
    (Q : ProjectionResolution α FullRecord) (hQ : Q.support=1)
    (G : Operator FullRecord) : (∑ c : α,∑ d : α,Q.proj c*G*Q.proj d)=G := by
  simp only [← Matrix.mul_sum,Q.sum_eq,hQ,Matrix.mul_one,
    ← Matrix.sum_mul,Matrix.one_mul]

theorem coupling_blocks_reconstruct (V : U4) (T : M) :
    (∑ c : SectorIndex V,∑ d : SectorIndex V,couplingBlock V T c d) =
      pauliGenerator (orientedDirection V T) := by
  exact resolution_blocks (resolution V) rfl _

theorem coupling_block_adjoint (V : U4) (T : M) (hT : T.IsHermitian)
    (c d : SectorIndex V) :
    (couplingBlock V T c d)ᴴ=couplingBlock V T d c := by
  simp only [couplingBlock,Matrix.conjTranspose_mul,(resolution V).selfadjoint,
    (pauliGenerator_hermitian _ (orientedDirection_hermitian V T hT)).eq,
    Matrix.mul_assoc]

def sectorForce (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (c d : SectorIndex (parent W k j)) : ℂ :=
  let V := parent W k j
  let Q := eventProjection a Mregion
  response (fullSource W k j) (Q*representedCurrent V P v*Q)
    (couplingBlock V T c d)

/-- The exact force is the sum of the derived sector coupling responses,
including coherences. There are no freely supplied coefficients. -/
theorem generated_force_sector_sum (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) :
    generatedResponse W k j P v a Mregion (orientedDirection (parent W k j) T) =
      ∑ c : SectorIndex (parent W k j),∑ d : SectorIndex (parent W k j),
        sectorForce W k j P v a Mregion T c d := by
  dsimp only [generatedResponse,sectorForce]
  rw [← coupling_blocks_reconstruct]
  simp only [response,Matrix.mul_sum,Matrix.sum_mul,
    ← Finset.sum_sub_distrib,Finset.smul_sum,Matrix.trace_sum]

theorem source_response_adjoint
    (R O B : Operator FullRecord) (hR : R.IsHermitian) (hO : O.IsHermitian) :
    star (response R O B)=response R O Bᴴ := by
  simp only [response,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hR.eq,hO.eq,
    Complex.star_def,Complex.conj_I]
  rw [Matrix.trace_mul_comm]
  have he : (-Complex.I) • (Bᴴ*O-O*Bᴴ)=Complex.I • (O*Bᴴ-Bᴴ*O) := by
    module
  rw [he]

theorem sector_force_conjugate (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) (hT : T.IsHermitian)
    (c d : SectorIndex (parent W k j)) :
    star (sectorForce W k j P v a Mregion T c d) =
      sectorForce W k j P v a Mregion T d c := by
  dsimp only [sectorForce]
  rw [source_response_adjoint _ _ _ (fullSource_positive W k j).isHermitian
    (eventObservable_hermitian _ _ _ _ _),coupling_block_adjoint _ _ hT]








end
end PartV6OrientedSectorForces
