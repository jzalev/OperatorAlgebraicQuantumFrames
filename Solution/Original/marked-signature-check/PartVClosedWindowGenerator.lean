module
public import PartVReceivingSpatialLocation
@[expose] public section

/-! The full effective generator comes from varying the SAME parent
inside the existing closed dilation. No independent interaction
Hamiltonian is supplied. Record/window blocks retain the coupling
between all four realized children, before event restriction.
-/
namespace PartVClosedWindowGenerator
open BoundaryV2 ChallengeIV PartVPropagation PartVSourceInclusion
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def flatten (A : WindowPauliDilation.Block) : Operator (Fin 4 × Index) :=
  fun p q => A p.1 q.1 p.2 q.2

theorem flatten_mul (A B : WindowPauliDilation.Block) : flatten (A*B)=flatten A*flatten B := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [flatten,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

theorem flatten_star (A : WindowPauliDilation.Block) : flatten Aᴴ=(flatten A)ᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [flatten,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose]

theorem flatten_one : flatten 1=1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a=b <;> simp [flatten,Matrix.one_apply,hab,Prod.mk.injEq]

theorem flatten_diagonal (A : M) :
    flatten (Matrix.diagonal fun _ : Fin 4 => A)=(1:Operator (Fin 4)) ⊗ₖ A := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a=b <;>
    simp [flatten,Matrix.kroneckerMap_apply,hab]

def fixedFrame : Operator (Fin 4 × Index) :=
  flatten (PartVClosedStep.alignment*measurementDilation)

theorem fixedFrame_unitary : IsMatrixUnitary fixedFrame := by
  have h : (PartVClosedStep.alignment*measurementDilation)ᴴ*
      (PartVClosedStep.alignment*measurementDilation)=1 ∧
      (PartVClosedStep.alignment*measurementDilation)*
      (PartVClosedStep.alignment*measurementDilation)ᴴ=1 := by
    constructor <;>
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc PartVClosedStep.alignmentᴴ PartVClosedStep.alignment,
        ← Matrix.mul_assoc measurementDilation measurementDilationᴴ,
        PartVClosedStep.alignment_unitary.1,PartVClosedStep.alignment_unitary.2,
        measurementDilation_unitary.1,measurementDilation_unitary.2,Matrix.one_mul]
  constructor
  · rw [fixedFrame,← flatten_star,← flatten_mul,h.1,flatten_one]
  · rw [fixedFrame,← flatten_star,← flatten_mul,h.2,flatten_one]

def closed (V : U4) : Operator (Fin 4 × Index) :=
  fixedFrame*((1:Operator (Fin 4)) ⊗ₖ (V:M))

theorem actual_closed (V : U4) : closed V=flatten (PartVClosedStep.closed V) := by
  simp only [closed,fixedFrame,PartVClosedStep.closed,WindowPauliDilation.closed,
    WindowPauliDilation.parent,flatten_mul,flatten_diagonal,Matrix.mul_assoc]

def effective (H : M) : Operator (Fin 4 × Index) :=
  fixedFrame*((1:Operator (Fin 4)) ⊗ₖ H)*fixedFrameᴴ

theorem effective_hermitian (H : M) (hH : H.IsHermitian) :
    (effective H).IsHermitian := by
  change (effective H)ᴴ=effective H
  simp only [effective,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,hH.eq,Matrix.mul_assoc]

/-- Algebraic tangent of exp(i eps H)V in this SAME closed step. -/
def closedTangent (V : U4) (H : M) : Operator (Fin 4 × Index) :=
  fixedFrame*((1:Operator (Fin 4)) ⊗ₖ (Complex.I • (H*(V:M))))

theorem tangent_is_effective (V : U4) (H : M) :
    closedTangent V H=Complex.I • (effective H*closed V) := by
  simp only [closedTangent,effective,closed,Matrix.kronecker_smul,Matrix.mul_smul,
    Matrix.mul_assoc,← Matrix.mul_assoc fixedFrameᴴ fixedFrame,fixedFrame_unitary.1,
    Matrix.one_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem effective_block (H : M) (a b : Fin 4) (i j : Index) :
    effective H (a,i) (b,j)=
      (∑ c : Fin 4,
        (PartVClosedStep.alignment*measurementDilation) a c*H*
        ((PartVClosedStep.alignment*measurementDilation) b c)ᴴ) i j := by
  let F := PartVClosedStep.alignment*measurementDilation
  have he : effective H=flatten (F*(Matrix.diagonal fun _ : Fin 4 => H)*Fᴴ) := by
    simp only [effective,fixedFrame,flatten_mul,flatten_star,flatten_diagonal,F]
  rw [he]
  have hh : (F*(Matrix.diagonal fun _ : Fin 4 => H)*Fᴴ) a b=
      ∑ c : Fin 4,F a c*H*(F b c)ᴴ := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose]
  exact congrArg (fun Z : M => Z i j) hh

/-- Tensor coefficients are extracted from the actual full generator;
they are not supplied as a postulated tensor interaction. -/
def coefficient (H : M) (a b : Fin 4) : M :=
  ∑ c : Fin 4,(PartVClosedStep.alignment*measurementDilation) a c*H*
    ((PartVClosedStep.alignment*measurementDilation) b c)ᴴ

theorem record_tensor_expansion (Z : Operator (Fin 4 × Index)) :
    Z=∑ a : Fin 4,∑ b : Fin 4,
      E a b ⊗ₖ Z.submatrix (fun i => (a,i)) (fun j => (b,j)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,E,Matrix.single_apply,
    Matrix.submatrix_apply,ite_mul,one_mul,zero_mul]
  have hi (x : Fin 4) :
      (∑ y : Fin 4,if x=a ∧ y=b then Z (x,i) (y,j) else 0)=
      if x=a then Z (x,i) (b,j) else 0 := by
    by_cases hx : x=a <;> simp [hx]
  simp_rw [hi]
  simp

theorem effective_tensor_expansion (H : M) :
    effective H=∑ a : Fin 4,∑ b : Fin 4,E a b ⊗ₖ coefficient H a b := by
  have he (a b : Fin 4) :
      (effective H).submatrix (fun i => (a,i)) (fun j => (b,j))=coefficient H a b := by
    ext i j
    exact effective_block H a b i j
  rw [record_tensor_expansion (effective H)]
  simp_rw [he]

/-- Lift the same full generator to the operator algebra. Both sides of
its adjoint action are included; neither is a second chosen generator. -/
def onOperators (H : M) : Superoperator (Fin 4 × Index) :=
  twoSided (effective H) 1-twoSided 1 (effective H)

theorem onOperators_action (H : M) (X : Operator (Fin 4 × Index)) :
    act (onOperators H) X=effective H*X-X*effective H := by
  have hl := act_twoSided (effective H) 1 X
  have hr := act_twoSided 1 (effective H) X
  rw [Matrix.mul_one] at hl
  rw [Matrix.one_mul] at hr
  rw [← hl,← hr]
  ext i j
  change ((twoSided (effective H) 1-twoSided 1 (effective H))*ᵥvec X) (i,j)=_
  rw [Matrix.sub_mulVec]
  rfl

theorem onOperators_hermitian (H : M) (hH : H.IsHermitian) :
    (onOperators H).IsHermitian := by
  change (onOperators H)ᴴ=onOperators H
  simp only [onOperators,Matrix.conjTranspose_sub,twoSided_adjoint,
    Matrix.conjTranspose_one,(effective_hermitian H hH).eq]









end
end PartVClosedWindowGenerator
