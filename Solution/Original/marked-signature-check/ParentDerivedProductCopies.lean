module
public import ParentDerivedProductBasic
@[expose] public section
/-! The shuffle simply groups the two row and column qubit indices.
It keeps the entire represented algebra, including its complex phases. -/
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

def shuffle : (Index × Index) ≃ (Index × Index) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def copies (A : M) : EndM := (A ⊗ₖ (1:M)).submatrix shuffle shuffle

theorem copies_inj : Function.Injective copies := by
  intro A B h
  ext ⟨a,b⟩ ⟨c,d⟩
  have he := congrArg (fun X : EndM => X ((a,0),(b,0)) ((c,0),(d,0))) h
  simpa [copies,shuffle] using he

theorem copies_one : copies 1 = 1 := by
  ext i j
  simp [copies, Matrix.one_apply]

theorem copies_star (A : M) : (copies A)ᴴ = copies Aᴴ := by
  rw [copies,copies,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem copies_add (A C : M) : copies (A+C) = copies A + copies C := by
  ext i j
  simp [copies,add_mul]

theorem copies_smul (z : ℂ) (A : M) : copies (z • A) = z • copies A := by
  ext i j
  simp [copies,mul_assoc]

theorem copies_mul (A C : M) : copies (A*C) = copies A * copies C := by
  ext i j
  have h : (A*C) ⊗ₖ (1:M) = (A ⊗ₖ (1:M))*(C ⊗ₖ (1:M)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  unfold copies
  rw [h]
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  exact (Equiv.sum_comp shuffle (fun k => (A ⊗ₖ (1:M)) (shuffle i) k *
    (C ⊗ₖ (1:M)) k (shuffle j))).symm

theorem copies_trace (A : M) : (copies A).trace = A.trace * 4 := by
  have he : (copies A).trace = (A ⊗ₖ (1:M)).trace :=
    Equiv.sum_comp shuffle (fun i => (A ⊗ₖ (1:M)) i i)
  rw [he,Matrix.trace_kronecker]
  norm_num [Matrix.trace_one,Index,WindowIndex]

theorem copies_rank {A : M} (ha : A*A=A) : (copies A).rank = 4*A.rank := by
  have hb : copies A * copies A = copies A := by rw [← copies_mul,ha]
  have ht := copies_trace A
  rw [idempotent_trace_rank hb,idempotent_trace_rank ha,mul_comm] at ht
  exact_mod_cast ht

theorem copies_bar (A : B) :
    copies (barredUnitary A) = barredUnitary (blocks A A) := by
  ext ⟨⟨a,i⟩,⟨b,j⟩⟩ ⟨⟨c,k⟩,⟨d,l⟩⟩
  by_cases h : i=k <;> by_cases h' : j=l <;>
    simp [copies,shuffle,blocks,barredUnitary,twoSided,h,h']





end
end ParentDerivedProduct

