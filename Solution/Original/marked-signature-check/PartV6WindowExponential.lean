module
public import PartV6SameWindowResponse
public import PartVMatchedGeneratorVariation
@[expose] public section

/-! Approved V.6(iv)(b): the exponential variation is obtained by
conjugating the same parent direction. No additional time evolution,
Hamiltonian, or conservation condition is introduced. -/
namespace PartV6WindowExponential
open BoundaryV2 ChallengeIV PartVClosedWindowGenerator PartV6OrientedSectorForces
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

theorem unitary_exp_conjugate (V : Matrix.unitaryGroup ι ℂ)
    (H : Operator ι) (z : ℂ) :
    NormedSpace.exp (z • ((V:Operator ι)*H*(V:Operator ι)ᴴ))=
      (V:Operator ι)*NormedSpace.exp (z • H)*(V:Operator ι)ᴴ := by
  have he := Matrix.exp_units_conj (Unitary.toUnits V) (z • H)
  change NormedSpace.exp ((V:Operator ι)*(z • H)*(V:Operator ι)ᴴ)=
    (V:Operator ι)*NormedSpace.exp (z • H)*(V:Operator ι)ᴴ at he
  simpa only [Matrix.mul_smul,Matrix.smul_mul] using he

theorem parent_variation (V : U4) (H : M) (z : ℂ) :
    (V:M)*NormedSpace.exp (z • H)=
      NormedSpace.exp (z • orientedDirection V H)*(V:M) := by
  rw [orientedDirection,unitary_exp_conjugate]
  simp only [Matrix.mul_assoc,(unitary_eqs V).1,Matrix.mul_one]

theorem exponential_kronecker (A : M) :
    NormedSpace.exp ((1:Operator (Fin 4)) ⊗ₖ A)=
      (1:Operator (Fin 4)) ⊗ₖ NormedSpace.exp A := by
  let f : M →ₐ[ℂ] Operator (Fin 4 × Index) := {
    toFun := fun X => (1:Operator (Fin 4)) ⊗ₖ X
    map_one' := Matrix.one_kronecker_one
    map_zero' := Matrix.kronecker_zero _
    map_add' := fun X Y => Matrix.kronecker_add _ X Y
    map_mul' := by
      intro X Y
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    commutes' := by
      intro z
      simp only [Algebra.algebraMap_eq_smul_one,Matrix.kronecker_smul,
        Matrix.one_kronecker_one] }
  exact (NormedSpace.map_exp f f.toLinearMap.toContinuousLinearMap.continuous A).symm

theorem closed_exponential_variation (V : U4) (H : M) (z : ℂ) :
    closed V*((1:Operator (Fin 4)) ⊗ₖ NormedSpace.exp (z • H))=
      NormedSpace.exp (z • effective (orientedDirection V H))*closed V := by
  let U : Matrix.unitaryGroup (Fin 4 × Index) ℂ :=
    ⟨closed V,PartVStationaryMomentumDerivation.actual_closed_unitary V⟩
  have he := unitary_exp_conjugate U ((1:Operator (Fin 4)) ⊗ₖ H) z
  have hg : effective (orientedDirection V H)=
      (U:Operator (Fin 4 × Index))*((1:Operator (Fin 4)) ⊗ₖ H)*
        (U:Operator (Fin 4 × Index))ᴴ := effective_from_oriented_step V H
  rw [hg,he]
  have hs : z • ((1:Operator (Fin 4)) ⊗ₖ H)=
      (1:Operator (Fin 4)) ⊗ₖ (z • H) := (Matrix.kronecker_smul _ _ _).symm
  rw [hs,exponential_kronecker]
  change closed V*_ = closed V*_*(closed V)ᴴ*closed V
  simp only [Matrix.mul_assoc,
    (PartVStationaryMomentumDerivation.actual_closed_unitary V).1,Matrix.mul_one]





end
end PartV6WindowExponential
