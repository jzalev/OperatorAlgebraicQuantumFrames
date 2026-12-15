module
public import PartV6LocalInertiaBranches
public import PartV6MomentumEvaluationCases
public import PartV6SameWindowResponse
@[expose] public section

/-!
The local endpoint uses the completed parent's four windows. Its incoming
temporal direction is fixed by the predecessor, but its outgoing quadratic
is not obtained from a freely selected next parent. Here the two spatial
compressions, positive roots and receiving-sector representation are
evaluated from the SAME completed samples.

These are actual endpoint/representation identities. Neither a temporal
event-component law nor local-plus-incident cancellation is assumed.
-/
namespace PartV6CompletedLocalMomentum
open BoundaryV2 ChallengeIV PartVPropagation PartVSourceInclusion
open PartV6LocalInertiaBranches PartVMomentumSourceMatch
open PartV6SpectralEventCurrent PartV6SameWindowResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem completed_quadratic_commutator (V : U4) (P : EndM) (mu : Fin 4) :
    branchQuadratic V P mu-spatialQuadratic V P=
      spatialPauliEmbeddingᴴ*(windowBranch mu)ᴴ*
        (quadraticDefectMatrix (selectedSamples V P)*windowBranch mu-
          windowBranch mu*quadraticDefectMatrix (selectedSamples V P))*
            spatialPauliEmbedding := by
  have hk : (windowBranch mu)ᴴ*windowBranch mu=1 := (windowBranch_unitary mu).1
  simp only [branchQuadratic,branchSpatial,spatialQuadratic,Matrix.conjTranspose_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (windowBranch mu)ᴴ (windowBranch mu),hk,Matrix.one_mul]

theorem completed_root_commutator (V : U4) (P : EndM) (mu : Fin 4) :
    branchRest V P mu*(branchRest V P mu-actualRest V P)+
      (branchRest V P mu-actualRest V P)*actualRest V P=
      spatialPauliEmbeddingᴴ*(windowBranch mu)ᴴ*
        (quadraticDefectMatrix (selectedSamples V P)*windowBranch mu-
          windowBranch mu*quadraticDefectMatrix (selectedSamples V P))*
            spatialPauliEmbedding := by
  rw [branchRest_finite_equation,completed_quadratic_commutator]

def parentRoot (V : U4) (P : EndM) (mu : Fin 4) : M :=
  branchSpatial mu*branchRest V P mu*(branchSpatial mu)ᴴ

def parentCurrent (V : U4) (P : EndM) (mu : Fin 4) (v : ℝ) : EndM :=
  (v:ℂ) • (Pᴴ*leftAction (parentRoot V P mu)*P)

def receivingChange (mu : Fin 4) : EndM := operatorLift (windowBranch mu)ᴴ

def receivingSector (P : EndM) (mu : Fin 4) : EndM :=
  receivingChange mu*P*(receivingChange mu)ᴴ

def receivingRoot (V : U4) (P : EndM) (mu : Fin 4) : M :=
  spatialPauliEmbedding*branchRest V P mu*spatialPauliEmbeddingᴴ

def receivingCurrent (V : U4) (P : EndM) (mu : Fin 4) (v : ℝ) : EndM :=
  (v:ℂ) • ((receivingSector P mu)ᴴ*leftAction (receivingRoot V P mu)*
    receivingSector P mu)

theorem temporal_parent_current (V : U4) (P : EndM) (v : ℝ) :
    parentCurrent V P 0 v=currentBlock V P v := by
  have hz : windowBranch 0=(1:M) := by simp [windowBranch,leftAction,twoSided,pauli]
  simp only [parentCurrent,parentRoot,branchSpatial,hz,Matrix.one_mul,temporal_branch_rest]
  rfl

theorem parentRoot_hermitian (V : U4) (P : EndM) (mu : Fin 4) :
    (parentRoot V P mu).IsHermitian := by
  have hh := (spectralRestMomentum_selfadjoint
    (branchQuadratic V P mu) (branchQuadratic_positive V P mu)).eq
  change (parentRoot V P mu)ᴴ=parentRoot V P mu
  simp only [parentRoot,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    show (branchRest V P mu)ᴴ=branchRest V P mu from hh,Matrix.mul_assoc]

theorem parentCurrent_hermitian (V : U4) (P : EndM) (mu : Fin 4) (v : ℝ) :
    (parentCurrent V P mu v).IsHermitian := by
  change (parentCurrent V P mu v)ᴴ=parentCurrent V P mu v
  simp only [parentCurrent,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,leftAction,twoSided_adjoint,
    Matrix.conjTranspose_one,(parentRoot_hermitian V P mu).eq,
    Complex.star_def,Complex.conj_ofReal,Matrix.mul_assoc]

theorem receiving_root_identity (V : U4) (P : EndM) (mu : Fin 4) :
    (windowBranch mu)ᴴ*parentRoot V P mu*windowBranch mu=receivingRoot V P mu := by
  have hk : (windowBranch mu)ᴴ*windowBranch mu=1 := (windowBranch_unitary mu).1
  simp only [parentRoot,branchSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (windowBranch mu)ᴴ (windowBranch mu),hk,Matrix.one_mul,
    Matrix.mul_one,receivingRoot]

theorem left_covariance (U A : M) (hU : IsMatrixUnitary U) :
    operatorLift U*leftAction A*(operatorLift U)ᴴ=leftAction (U*A*Uᴴ) := by
  have hleft : (U*A*Uᴴ)*U=U*A := by
    simp only [Matrix.mul_assoc,hU.1,Matrix.mul_one]
  have he := left_lift_intertwines U (U*A*Uᴴ) A hleft
  have hr : operatorLift U*(operatorLift U)ᴴ=1 := by
    rw [← operatorLift_star,← operatorLift_mul,hU.2,operatorLift_one]
  calc
    _ = (leftAction (U*A*Uᴴ)*operatorLift U)*(operatorLift U)ᴴ := by rw [he]
    _ = _ := by rw [Matrix.mul_assoc,hr,Matrix.mul_one]

/-- The outgoing local sector and root are the actual receiving-basis
versions of the completed parent operator, with both sides represented. -/
theorem receiving_current_identity (V : U4) (P : EndM) (mu : Fin 4) (v : ℝ) :
    receivingChange mu*parentCurrent V P mu v*(receivingChange mu)ᴴ=
      receivingCurrent V P mu v := by
  have hu : IsMatrixUnitary (windowBranch mu)ᴴ :=
    isMatrixUnitary_adjoint (windowBranch_unitary mu)
  have hc : (receivingChange mu)ᴴ*receivingChange mu=1 :=
    operatorLift_gram _ hu.1
  have ha : receivingChange mu*leftAction (parentRoot V P mu)*(receivingChange mu)ᴴ=
      leftAction (receivingRoot V P mu) := by
    rw [receivingChange,left_covariance _ _ hu]
    simp only [Matrix.conjTranspose_conjTranspose,receiving_root_identity]
  rw [receivingCurrent,← ha]
  simp only [parentCurrent,receivingSector,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (receivingChange mu)ᴴ (receivingChange mu),
    hc,Matrix.one_mul]

/-- The complete mass-root response, with both temporal components
evaluated in a common event basis. Zero mass levels cause no division. -/
theorem local_component_change (V : U4) (P : EndM) (mu : Fin 4) (vm vp : ℝ) :
    (vp:ℂ) • branchRest V P mu-(vm:ℂ) • actualRest V P=
      (vp:ℂ) • (branchRest V P mu-actualRest V P)+
        ((vp-vm:ℝ):ℂ) • actualRest V P := by
  simp only [Complex.ofReal_sub,smul_sub,sub_smul]
  abel








end
end PartV6CompletedLocalMomentum
