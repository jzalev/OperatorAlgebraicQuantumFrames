module
public import PartVLocalRecord
@[expose] public section

/-! Finite operator-algebra lemmas for the entanglement proof.
No physical separability, statistics, or force law is an input. -/
namespace PartVPositiveTensor
open BoundaryV2
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem positive_gram {A : Operator ι} (hA : A.PosSemidef) :
    ∃ S : Operator ι, Sᴴ*S=A := by
  let U : Operator ι := hA.isHermitian.eigenvectorUnitary
  let D : Operator ι := Matrix.diagonal fun i =>
    (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  have hds : Dᴴ=D := by simp [D]
  have hd : Dᴴ*D = Matrix.diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ) := by
    rw [hds]
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  refine ⟨D*Uᴴ,?_⟩
  calc
    _ = U*(Dᴴ*D)*Uᴴ := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = A := by rw [hd]; exact hA.isHermitian.spectral_theorem.symm

theorem positive_kronecker {A : Operator ι} {B : Operator κ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  obtain ⟨S,rfl⟩ := positive_gram hA
  obtain ⟨T,rfl⟩ := positive_gram hB
  have h := Matrix.posSemidef_conjTranspose_mul_self (S ⊗ₖ T)
  simpa only [Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul] using h

theorem positive_zero_column {A : Operator ι} (hA : A.PosSemidef)
    (i : ι) (hi : A i i=0) : ∀ j, A j i=0 := by
  have hq : star (Pi.single i (1:ℂ)) ⬝ᵥ A *ᵥ Pi.single i (1:ℂ) = 0 := by
    simpa [dotProduct,Matrix.mulVec,Pi.single_apply] using hi
  have hz := hA.dotProduct_mulVec_zero_iff.mp hq
  intro j
  have hj := congrFun hz j
  simpa [Matrix.mulVec,Pi.single_apply] using hj

def partialTranspose (R : Operator (ι × κ)) : Operator (ι × κ) :=
  fun p q => R (p.1,q.2) (q.1,p.2)

theorem partialTranspose_tensor (A : Operator ι) (B : Operator κ) :
    partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

def Separable (R : Operator (ι × κ)) : Prop :=
  ∃ (n : ℕ) (A : Fin n → Operator ι) (B : Fin n → Operator κ),
    (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧ R=∑ i, A i ⊗ₖ B i

theorem separable_partialTranspose {R : Operator (ι × κ)} (hR : Separable R) :
    (partialTranspose R).PosSemidef := by
  obtain ⟨n,A,B,h,rfl⟩ := hR
  have he : partialTranspose (∑ i : Fin n, A i ⊗ₖ B i) =
      ∑ i : Fin n, A i ⊗ₖ (B i)ᵀ := by
    ext p q
    simp [partialTranspose,Matrix.sum_apply,Matrix.kroneckerMap_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _ => positive_kronecker (h i).1 (h i).2.transpose





end
end PartVPositiveTensor
