module
public import ParentDerivedThreeTable
public import ParentDerivedScalarMultiplicity
@[expose] public section
/-! For every product parent, the second unitary cancels on all six faces.
The first factor is a determinant-one two by two commutator. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def direction {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v) : U4 :=
  ⟨u ⊗ₖ v,by
    change IsMatrixUnitary _
    constructor <;> simp only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      hu.1,hu.2,hv.1,hv.2,Matrix.one_kronecker_one]⟩

def step (u : B) (i : F) := pauli i * u * pauli i
def small (u : B) (p : Face) := matrixPlaquette (step u p.val.1) (step u p.val.2)

theorem tensor (A : B) : A ⊗ₖ (1:B) = blocks A A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [blocks,Matrix.one_apply]

variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)
include hu in
theorem step_unitary (i : F) : IsMatrixUnitary (step u i) := by
  have hi : IsMatrixUnitary (pauli i) := by
    simp only [IsMatrixUnitary,pauli_selfadjoint,pauli_square,and_self]
  exact isMatrixUnitary_mul (isMatrixUnitary_mul hi hu) hi

theorem children (i : F) :
    child (direction hu hv) i = step u i ⊗ₖ v := by
  simp only [child,direction,blocks_branch,← tensor,Matrix.conjTranspose_kronecker,
    pauli_selfadjoint,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,one_mul,mul_one,step]

theorem faces (p : Face) :
    W (direction hu hv) p = blocks (small u p) (small u p) := by
  rw [W,plaquette,children,children,← tensor]
  simp only [small,matrixPlaquette,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.mul_assoc,hv.2,Matrix.mul_one]

include hu in
theorem cosine (p : Face) : HasCos (small u p) ((small u p).trace/2) := by
  have hu' := step_unitary hu p.val.1
  have hv' := step_unitary hu p.val.2
  have ha := matrixPlaquette_unitary hu' hv'
  have hd : (small u p).det = 1 := by
    have h₁ := congrArg Matrix.det hu'.2
    have h₂ := congrArg Matrix.det hv'.2
    rw [Matrix.det_mul,Matrix.det_one] at h₁ h₂
    rw [small,matrixPlaquette,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
       mul_right_comm _ (step u p.val.2).det,h₁,one_mul,h₂]
  have ch (A : B) : A * A - A.trace • A + A.det • (1:B) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply] <;> ring
  have he := congrArg (fun X : B => X * (small u p)ᴴ) (ch (small u p))
  have ha' : small u p * (small u p)ᴴ = 1 := ha.2
  simp only [hd,one_smul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,
    Matrix.smul_mul,ha',Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul] at he
  have htr : (2:ℂ) * ((small u p).trace / 2) = (small u p).trace := by ring
  unfold HasCos
  rw [htr]
  exact ⟨rfl,by linear_combination (norm := module) he⟩

theorem scalar_gram (p : Face) : Scalar (faceLeftGram (direction hu hv) p) := by
  rw [actual_face_leftGram]
  rw [gram_formula]
  have hf := faces hu hv p
  unfold W at hf
  rw [hf]
  have h := (cosine hu p).2
  rw [show 2 * ((small u p).trace/2) = (small u p).trace by ring] at h
  have ht := congrArg Matrix.trace h
  have ht1 : (1:B).trace = 2 := by norm_num [Matrix.trace]
  rw [Matrix.trace_add,Matrix.trace_smul,ht1,smul_eq_mul] at ht
  have hs : (small u p)ᴴ.trace = (small u p).trace := by linear_combination ht
  rw [blocks_star,blocks_trace,blocks_trace,hs,sub_sub,← smul_add,blocks_add,h,
    ← blocks_smul,blocks_one,smul_smul,← sub_smul]
  exact ⟨_,rfl⟩

theorem induced : actualSectorAlgebra (direction hu hv) =
    StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (W (direction hu hv) p)) := by
  let A := StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (W (direction hu hv) p))
  apply le_antisymm
  · change actualSectorAlgebra (direction hu hv) ≤ A
    rw [← quadratic_eq_actual]
    apply StarAlgebra.adjoin_le
    rintro Y ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩)
    · obtain ⟨z,hz⟩ := scalar_gram hu hv p
      rw [hz,show twoSided (z • (1:M)) (1:M) = z • (1:EndM) by
        simp [twoSided,Matrix.smul_kronecker]]
      exact A.smul_mem A.one_mem z
    · obtain ⟨z,hz⟩ := scalar_gram hu hv p
      rw [hz,show twoSided (1:M) (z • (1:M)) = z • (1:EndM) by
        simp [twoSided,Matrix.kronecker_smul]]
      exact A.smul_mem A.one_mem z
    · exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨p,rfl⟩
  · apply StarAlgebra.adjoin_le
    rintro Y ⟨p,rfl⟩
    exact w_mem (direction hu hv) p






end
end ParentDerivedProduct

