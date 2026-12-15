module
public import PartVStationaryMomentumDerivation
public import ChallengeIV.IV5Derivative
@[expose] public section

/-! Product-rule bridge for the actual paired-comparison definition.
The calculus lemmas make both moving inclusions and the changing source
density explicit. They do not assume the desired momentum balance.
-/
namespace PartVMatchedGeneratorVariation
open BoundaryV2 ChallengeIV PartVClosedWindowGenerator
open scoped Matrix BigOperators Kronecker Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def HasEntryDeriv {a b : Type*} (F : ℝ → Matrix a b ℂ) (dF : Matrix a b ℂ) : Prop :=
  ∀ i j,HasDerivAt (fun e => F e i j) (dF i j) 0

theorem entry_product {a b c : Type*} [Fintype b]
    (F : ℝ → Matrix a b ℂ) (G : ℝ → Matrix b c ℂ)
    (dF : Matrix a b ℂ) (dG : Matrix b c ℂ)
    (hF : HasEntryDeriv F dF) (hG : HasEntryDeriv G dG) :
    HasEntryDeriv (fun e => F e*G e) (dF*G 0+F 0*dG) := by
  intro i j
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hF i k).mul (hG k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib,Pi.mul_apply] using h

theorem entry_adjoint {a b : Type*}
    (F : ℝ → Matrix a b ℂ) (dF : Matrix a b ℂ) (hF : HasEntryDeriv F dF) :
    HasEntryDeriv (fun e => (F e)ᴴ) dFᴴ := by
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hF j i)

theorem paired_comparison_derivative {a b κ : Type*} [Fintype κ]
    (PhiPlus : ℝ → Matrix κ a ℂ) (R : ℝ → Operator κ)
    (PhiMinus : ℝ → Matrix κ b ℂ)
    (dPhiPlus : Matrix κ a ℂ) (dR : Operator κ) (dPhiMinus : Matrix κ b ℂ)
    (hP : HasEntryDeriv PhiPlus dPhiPlus) (hR : HasEntryDeriv R dR)
    (hM : HasEntryDeriv PhiMinus dPhiMinus) :
    HasEntryDeriv (fun e => (PhiPlus e)ᴴ*R e*PhiMinus e)
      (dPhiPlusᴴ*R 0*PhiMinus 0+(PhiPlus 0)ᴴ*dR*PhiMinus 0+
        (PhiPlus 0)ᴴ*R 0*dPhiMinus) := by
  have h := entry_product _ _ _ _
    (entry_product _ _ _ _ (entry_adjoint PhiPlus dPhiPlus hP) hR) hM
  simpa only [Matrix.add_mul,Matrix.mul_assoc] using h

theorem expectation_derivative {a : Type*} [Fintype a]
    (rho D : ℝ → Operator a) (dRho dD : Operator a)
    (hRho : HasEntryDeriv rho dRho) (hD : HasEntryDeriv D dD) :
    HasDerivAt (fun e => (rho e*D e).trace)
      ((dRho*D 0).trace+(rho 0*dD).trace) 0 := by
  have hp := entry_product rho D dRho dD hRho hD
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hp i i)
  simpa only [Matrix.trace,Matrix.diag,Matrix.add_apply,Finset.sum_add_distrib] using h

section ClosedFamily
attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra

def closeLinear : M →ₗ[ℂ] Operator (Fin 4 × Index) where
  toFun Z := fixedFrame*((1:Operator (Fin 4)) ⊗ₖ Z)
  map_add' A B := by rw [Matrix.kronecker_add,Matrix.mul_add]
  map_smul' c Z := by rw [Matrix.kronecker_smul,Matrix.mul_smul]; rfl

def closedFamily (V : U4) (H : M) (e : ℂ) : Operator (Fin 4 × Index) :=
  closeLinear (NormedSpace.exp (e • (Complex.I • H))*(V:M))

theorem closedFamily_zero (V : U4) (H : M) : closedFamily V H 0=closed V := by
  simp only [closedFamily,zero_smul,NormedSpace.exp_zero,Matrix.one_mul]
  rfl

theorem closedFamily_hasDerivAt (V : U4) (H : M) :
    HasDerivAt (closedFamily V H) (closedTangent V H) 0 := by
  have hp : HasDerivAt (fun e : ℂ => NormedSpace.exp (e • (Complex.I • H))*(V:M))
      (Complex.I • (H*(V:M))) 0 := by
    convert (hasDerivAt_exp_smul_const (Complex.I • H) (0:ℂ)).mul_const (V:M) using 1;
      simp only [zero_smul,NormedSpace.exp_zero,Matrix.one_mul,Matrix.smul_mul]
  exact closeLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp

theorem generator_from_actual_derivative (V : U4) (H : M) :
    (-Complex.I) • (closedTangent V H*(closedFamily V H 0)ᴴ)=effective H := by
  rw [closedFamily_zero,tangent_is_effective,Matrix.smul_mul,smul_smul]
  rw [Matrix.mul_assoc,(PartVStationaryMomentumDerivation.actual_closed_unitary V).2,
    Matrix.mul_one]
  norm_num [Complex.I_mul_I]

end ClosedFamily







end
end PartVMatchedGeneratorVariation
