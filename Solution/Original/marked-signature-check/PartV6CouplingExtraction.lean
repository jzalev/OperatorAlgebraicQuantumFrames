module
public import PartV6CouplingEvaluationCases
@[expose] public section

/-!
Recover the three IV.5(vi) generator terms from the effective operator
itself, rather than supply them as independent inputs.  Partial-index
contractions determine the traceless left term, traceless right term, and
relative scalar.  The actual parent/dilation application is given below.

This does not assert proportionality to prescribed generators or replace
the actual momentum transfer by the generator response alone.
-/
namespace PartV6CouplingExtraction
open BoundaryV2 ChallengeIV PartV6DerivedCouplingTensors
open PartV6CouplingEvaluationCases PartV6SameWindowResponse
open PartV6OrientedSectorForces PartV6CoupledCurrentResponse PartVSourcePauliFrame
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Rectangles
variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]

omit [Fintype α] [DecidableEq α] [Nonempty α] [DecidableEq β] [Nonempty β] in
theorem leftTensor_kronecker (A : Operator α) (B : Operator β) :
    leftTensor (A ⊗ₖ B)=B.trace • A := by
  ext a b
  simp only [leftTensor,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.trace,Matrix.diag,← Finset.mul_sum]
  ring

omit [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem rightTensor_kronecker (A : Operator α) (B : Operator β) :
    rightTensor (A ⊗ₖ B)=A.trace • Bᵀ := by
  ext a b
  simp only [rightTensor,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.transpose_apply,Finset.sum_mul]

omit [Fintype α] [DecidableEq α] [Nonempty α] [DecidableEq β] [Nonempty β] in
theorem leftTensor_sub (A B : Operator (α × β)) :
    leftTensor (A-B)=leftTensor A-leftTensor B := by
  ext a b
  simp only [leftTensor,Matrix.sub_apply,Finset.sum_sub_distrib]

omit [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem rightTensor_sub (A B : Operator (α × β)) :
    rightTensor (A-B)=rightTensor A-rightTensor B := by
  ext a b
  simp only [rightTensor,Matrix.sub_apply,Finset.sum_sub_distrib]

omit [DecidableEq α] [Nonempty α] in
theorem mean_smul (z : ℂ) (A : Operator α) :
    matrixTraceMean (z • A)=z*matrixTraceMean A := by
  simp only [matrixTraceMean,Matrix.trace_smul,smul_eq_mul]
  ring

omit [DecidableEq α] [Nonempty α] in
theorem mean_sub (A B : Operator α) :
    matrixTraceMean (A-B)=matrixTraceMean A-matrixTraceMean B := by
  simp only [matrixTraceMean,Matrix.trace_sub,sub_div]

omit [Nonempty α] in
theorem centered_smul (z : ℂ) (A : Operator α) :
    centered (z • A)=z • centered A := by
  simp only [centered,mean_smul,smul_sub,smul_smul]

omit [Nonempty α] in
theorem centered_sub (A B : Operator α) :
    centered (A-B)=centered A-centered B := by
  simp only [centered,mean_sub,sub_smul]
  abel

theorem mean_one : matrixTraceMean (1 : Operator α)=1 := by
  simp only [matrixTraceMean,Matrix.trace_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem centered_identity : centered (1 : Operator α)=0 := by
  simp only [centered,mean_one,one_smul,sub_self]

omit [Fintype α] [Nonempty α] [Nonempty β] in
theorem leftTensor_effective (HL : Operator α) (HR : Operator β) :
    leftTensor (rectangularGenerator HL HR)=
      (Fintype.card β:ℂ) • HL-HR.trace • (1:Operator α) := by
  rw [rectangularGenerator,leftTensor_sub,leftTensor_kronecker,
    leftTensor_kronecker,Matrix.trace_one,Matrix.trace_transpose]

omit [Nonempty α] [Fintype β] [Nonempty β] in
theorem rightTensor_effective (HL : Operator α) (HR : Operator β) :
    rightTensor (rectangularGenerator HL HR)=
      HL.trace • (1:Operator β)-(Fintype.card α:ℂ) • HR := by
  rw [rectangularGenerator,rightTensor_sub,rightTensor_kronecker,
    rightTensor_kronecker,Matrix.trace_one,Matrix.transpose_one,Matrix.transpose_transpose]

def extractLeft (G : Operator (α × β)) : Operator (α × β) :=
  ((Fintype.card β:ℂ)⁻¹ • centered (leftTensor G)) ⊗ₖ (1:Operator β)

def extractRight (G : Operator (α × β)) : Operator (α × β) :=
  (1:Operator α) ⊗ₖ ((Fintype.card α:ℂ)⁻¹ • centered (rightTensor G))ᵀ

def extractRelative (G : Operator (α × β)) : Operator (α × β) :=
  matrixTraceMean G • 1

theorem extractLeft_effective (HL : Operator α) (HR : Operator β) :
    extractLeft (rectangularGenerator HL HR)=rectangularLeftGenerator (R:=β) HL := by
  have hn : (Fintype.card β:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [extractLeft,leftTensor_effective,centered_sub,centered_smul,
    centered_identity,smul_zero,sub_zero,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rfl

theorem extractRight_effective (HL : Operator α) (HR : Operator β) :
    extractRight (rectangularGenerator HL HR)=rectangularRightGenerator (L:=α) HR := by
  have hn : (Fintype.card α:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [extractRight,rightTensor_effective,centered_sub,centered_smul,
    centered_identity,smul_zero,zero_sub,smul_neg,smul_smul,
    inv_mul_cancel₀ hn,one_smul,Matrix.transpose_neg]
  ext a b
  simp only [rectangularRightGenerator,centered,Matrix.kroneckerMap_apply,
    Matrix.neg_apply,Matrix.transpose_apply,mul_neg]

theorem mean_effective (HL : Operator α) (HR : Operator β) :
    matrixTraceMean (rectangularGenerator HL HR)=matrixTraceMean HL-matrixTraceMean HR := by
  have ha : (Fintype.card α:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card β:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [matrixTraceMean,rectangularGenerator,Matrix.trace_sub,
    Matrix.trace_kronecker,Matrix.trace_one,Matrix.trace_transpose,Fintype.card_prod,
    Nat.cast_mul]
  field_simp

theorem extractRelative_effective (HL : Operator α) (HR : Operator β) :
    extractRelative (rectangularGenerator HL HR)=rectangularRelativeGenerator HL HR := by
  rw [extractRelative,mean_effective]
  rfl

theorem effective_reconstruction (HL : Operator α) (HR : Operator β) :
    rectangularGenerator HL HR=
      extractLeft (rectangularGenerator HL HR)+
        extractRight (rectangularGenerator HL HR)+
          extractRelative (rectangularGenerator HL HR) := by
  rw [extractLeft_effective,extractRight_effective,extractRelative_effective]
  exact rectangularEffectiveGenerator_decomposition HL HR

end Rectangles

/-- The effective operator comes from the actual parent direction and
the actual Pauli inclusion.  There are no independent HL and HR inputs. -/
def actualGenerator (V : U4) (T : M) : EndM :=
  (pauliInclusion V)ᴴ*pauliGenerator (orientedDirection V T)*pauliInclusion V

theorem actualGenerator_eq (V : U4) (T : M) (hT : T.IsHermitian) :
    actualGenerator V T=rectangularGenerator T T := by
  rw [actualGenerator,pauli_generator_pullback V T hT]
  unfold sourceGenerator rectangularGenerator leftAction twoSided
  rw [Matrix.transpose_one]

theorem actual_window_three_parts (V : U4) (T : M) (hT : T.IsHermitian) :
    extractLeft (actualGenerator V T)=rectangularLeftGenerator (R:=Index) T ∧
    extractRight (actualGenerator V T)=rectangularRightGenerator (L:=Index) T ∧
    extractRelative (actualGenerator V T)=0 := by
  rw [actualGenerator_eq V T hT,extractLeft_effective,extractRight_effective,
    extractRelative_effective]
  refine ⟨rfl,rfl,?_⟩
  simp only [rectangularRelativeGenerator,sub_self,zero_smul]

theorem actual_window_reconstruction (V : U4) (T : M) (hT : T.IsHermitian) :
    actualGenerator V T=extractLeft (actualGenerator V T)+
      extractRight (actualGenerator V T)+extractRelative (actualGenerator V T) := by
  rw [actualGenerator_eq V T hT]
  exact effective_reconstruction T T











end
end PartV6CouplingExtraction
