module
public import ChallengeIV.IV0
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open BoundaryV2
open scoped Matrix BigOperators Kronecker

def pauliProductLabel : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]
def productPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1,1,1,1],![1,1,Complex.I,-Complex.I],
    ![1,-Complex.I,1,Complex.I],![1,Complex.I,-Complex.I,1]]

private theorem phase_unit (a b : Fin 4) : star (productPhase a b)*productPhase a b=1 := by
  fin_cases a <;> fin_cases b <;> norm_num [productPhase,Complex.I_mul_I]

private theorem pauli_product (a b : Fin 4) :
    pauli a*pauli b = productPhase a b • pauli (pauliProductLabel a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli,pauliProductLabel,productPhase,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,Complex.I_mul_I]

theorem branch_product (a b : Fin 4) :
    windowBranch a*windowBranch b = productPhase a b • windowBranch (pauliProductLabel a b) := by
  simp only [windowBranch,leftAction,twoSided_mul,Matrix.one_mul,pauli_product]
  simp only [twoSided,Matrix.smul_kronecker]

theorem child_receiving (V : U4) (μ a : Fin 4) :
    adjointAction (windowBranch μ) (child V a) = child V (pauliProductLabel μ a) := by
  change adjointAction (windowBranch μ) (adjointAction (windowBranch a) (V : M)) = _
  rw [adjointAction_comp,branch_product]
  have hp (z : ℂ) (hz : star z*z=1) (A X : M) : adjointAction (z • A) X=adjointAction A X := by
    simp only [adjointAction,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hz,one_smul]
  rw [hp _ (phase_unit μ a)]
  rfl

private theorem rawOuter_phase (z : ℂ) (hz : star z*z=1) (A : Operator (Fin 2)) :
    rawOuter (z • A) (z • A)=rawOuter A A := by
  ext i j
  simp only [rawOuter,vec,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.star_apply,star_mul']
  calc
    _ = (star z*z)*(A i.1 i.2*star (A j.1 j.2)) := by ring
    _ = _ := by rw [hz,one_mul]

theorem line_receiving (μ a : Fin 4) :
    adjointAction (windowBranch μ) (pauliLine a) = pauliLine (pauliProductLabel μ a) := by
  unfold adjointAction
  rw [pauliLine,Matrix.mul_smul,Matrix.smul_mul,outer_left,outer_right]
  have hact (b : Fin 4) : act (windowBranch μ) (pauli b) = pauli μ*pauli b := by
    simp [windowBranch,leftAction,act_twoSided]
  rw [hact,pauli_product,rawOuter_phase _ (phase_unit μ a)]
  rfl

theorem receiving_label_self : ∀ μ : Fin 4, pauliProductLabel μ μ=0 := by decide
theorem receiving_label_inverse : ∀ μ a : Fin 4,
    pauliProductLabel μ (pauliProductLabel μ a)=a := by decide
theorem receiving_label_temporal : ∀ μ a : Fin 4,
    pauliProductLabel μ a=0 ↔ a=μ := by decide

theorem plaquette_receiving (V : U4) (μ a b : Fin 4) :
    adjointAction (windowBranch μ) (plaquette V a b) =
      plaquette V (pauliProductLabel μ a) (pauliProductLabel μ b) := by
  let B : U4 := ⟨windowBranch μ,windowBranch_unitary μ⟩
  have he := coordinate_plaquette B (child V a) (child V b)
  simpa only [coordinates,show (B : M)=windowBranch μ from rfl,
    child_receiving,plaquette] using he.symm

end
end ChallengeIV
