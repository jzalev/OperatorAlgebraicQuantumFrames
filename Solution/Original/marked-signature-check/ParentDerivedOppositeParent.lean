module
public import ParentDerivedProductCases
public import BranchClassificationSectors
@[expose] public section
/-! A scalar quadratic response need not be a product parent.
The only data below are a single unitary and the fixed Pauli branches. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def V := parent cycU (isMatrixUnitary_adjoint cycU)
abbrev A := actualSectorAlgebra V
def F₀ := parent unitB cycU
def move := BranchClassificationSectors.move F₀

def K (i : F) := blocks (pauli i) (pauli (rotateIndex i))
def Z := blocks 1 (-1)
def H := barredUnitary Z

theorem Kcoord (i : F) : coordinates F₀ (windowBranch i) = K i := by
  simp only [coordinates,adjointAction,F₀,parent,blocks_branch,blocks_mul,blocks_star,
    Matrix.conjTranspose_one,one_mul,mul_one,cycle_rotates,K,rotateIndex]

theorem Tcoord (i : F) : move (ParentDerivedCycle.T i) = barredUnitary (K i) := by
  rw [move,BranchClassificationSectors.move_apply,ParentDerivedCycle.T,
    barredUnitary_adjoint,barredUnitary_mul,barredUnitary_mul]
  exact congrArg barredUnitary (Kcoord i)

theorem Z_adj : Zᴴ = Z := by
  simp [Z,blocks_star]

theorem Z_sq : Z * Z = 1 := by
  simp [Z,blocks_mul,blocks_one]

theorem H_star : Hᴴ = H := by rw [H,barredUnitary_adjoint,Z_adj]
theorem H_sq : H * H = 1 := by rw [H,barredUnitary_mul,Z_sq,barredUnitary_one]

theorem KZ (a : F) : K a * Z = Z * K a := by
  simp [K,Z,blocks_mul]

theorem HT (a : F) : H * move (ParentDerivedCycle.T a) = move (ParentDerivedCycle.T a) * H := by
  rw [Tcoord,H,barredUnitary_mul,barredUnitary_mul,KZ]

theorem inv_cycle (d : F) : smallFace cycleBᴴ d =
    ![(1:B), -Complex.I • pauli 2, -Complex.I • pauli 3, -Complex.I • pauli 1] d := by
  fin_cases d <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp only [smallFace,matrixPlaquette,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> norm_num [cycleB,pauli,Matrix.one_apply,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem primary (d : F) (hd : d ≠ 0) :
    plaquette V 0 d = Complex.I • (Z * K (rotateIndex d)) := by
  rw [V,blocks_face,cycle_faces,inv_cycle,K,Z,blocks_mul,one_mul,neg_one_mul,blocks_smul,smul_neg]
  fin_cases d <;> first | contradiction | simp [rotateIndex,neg_smul]

theorem secondary (a b d : F) (he : pauliProductLabel a d = b) (hd : d ≠ 0) :
    plaquette V a b = blocks
      ((Complex.I * χ (rotateIndex d) a) • pauli (rotateIndex d))
      ((-Complex.I * χ (rotateIndex (rotateIndex d)) a) • pauli (rotateIndex (rotateIndex d))) := by
  have hh := plaquette_receiving V a 0 d
  rw [show pauliProductLabel a 0 = a by fin_cases a <;> rfl,he] at hh
  rw [← hh,primary d hd,adjointAction,branch_star,blocks_branch,K,Z,blocks_mul,one_mul,
    neg_one_mul,blocks_smul,blocks_mul,blocks_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_neg,neg_mul,pauli_sign,smul_smul,
    smul_neg,neg_smul]

theorem edge₁₂ : plaquette V 1 2 = (-Complex.I) • K 2 := by
  rw [secondary 1 2 3 (by decide) (by decide),K,blocks_smul]
  norm_num [χ,rotateIndex]

theorem edge₁₃ : plaquette V 1 3 = Complex.I • K 1 := by
  rw [secondary 1 3 2 (by decide) (by decide),K,blocks_smul]
  norm_num [χ,rotateIndex]

theorem edge₂₃ : plaquette V 2 3 = (-Complex.I) • K 3 := by
  rw [secondary 2 3 1 (by decide) (by decide),K,blocks_smul]
  norm_num [χ,rotateIndex]





end
end ParentDerivedOpposite

