module
public import ParentDerivedThreeParent
@[expose] public section

/-! The three commutator actions are recovered from the actual faces,
using the receiving Pauli conjugations. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

abbrev K := windowBranch
def L (a : F) := twoSided (K a) 1
def R (a : F) := twoSided 1 (K a)
def C (a : F) := L a - R a

theorem Kstar (a : F) : (K a)ᴴ = K a := branch_star a
theorem KK (a : F) : K a * K a = 1 := by
  simpa only [K,branch_star] using (windowBranch_unitary a).1
theorem sign (a b : F) : K a * K b * K a = χ b a • K b := by
  simp only [K,blocks_branch,blocks_mul,pauli_sign,blocks_smul]

theorem moveC (a b : F) : ParentDerivedCovariance.move a (C b) = χ b a • C b := by
  rw [C,map_sub,L,R,ParentDerivedCovariance.left_move,ParentDerivedCovariance.right_move]
  have hs : adjointAction (windowBranch a) (K b) = χ b a • K b := by
    rw [adjointAction,branch_star]
    exact sign a b
  rw [hs,smul_sub]
  simp only [twoSided, Matrix.smul_kronecker,Matrix.transpose_smul,Matrix.kronecker_smul]

def comm (X : M) := twoSided X 1 - twoSided 1 X
theorem comm_sum (a b : F) (x y : ℂ) :
    comm (x • K a + y • K b) = x • C a + y • C b := by
  simp only [comm,C,L,R,twoSided,Matrix.smul_kronecker,Matrix.kronecker_smul,
    Matrix.transpose_smul,Matrix.transpose_add,Matrix.add_kronecker,Matrix.kronecker_add]
  module

theorem difference (X : M) (c : ℂ) (hs : Xᴴ = -X) (hc : star c = c) :
    barredUnitary (c • (1:M) + X) - (barredUnitary (c • (1:M) + X))ᴴ =
      (2*c) • comm X := by
  rw [barredUnitary_adjoint]
  simp only [barredUnitary,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hs,hc,comm,twoSided,
    Matrix.transpose_add,show -X = (-1:ℂ) • X from (neg_one_smul ℂ X).symm,Matrix.transpose_smul,
    Matrix.add_kronecker,Matrix.kronecker_add,Matrix.smul_kronecker,Matrix.kronecker_smul]
  module

theorem combine (d a b : F) (x y : ℂ)
    (hx : star x = -x) (hy : star y = -y)
    (hf : plaquette V 0 d = ((49:ℂ)/81) • (1:M) + (x • K a + y • K b)) :
    x • C a + y • C b ∈ B0 := by
  let c := (49:ℂ)/81
  let X := x • K a + y • K b
  have hs : Xᴴ = -X := by
    simp only [X,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Kstar,hx,hy,
      neg_smul,neg_add]
  have hc : star c = c := by simp [c]
  have hh : barredUnitary (c • (1:M) + X) ∈ B0 := by
    rw [show c • (1:M) + X = plaquette V 0 d from hf.symm]
    exact ParentDerivedCovariance.face_mem V 0 d
  have h' : (barredUnitary (c • (1:M) + X))ᴴ ∈ B0 := B0.star_mem' hh
  have h := B0.sub_mem hh h'
  rw [difference X c hs hc,show X=x • K a + y • K b from rfl,comm_sum] at h
  have hn : 2*c ≠ 0 := by norm_num [c]
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using B0.smul_mem h (2*c)⁻¹

theorem split (a b : F) (x y : ℂ) (hs : χ b a = -1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : x • C a + y • C b ∈ B0) : C a ∈ B0 ∧ C b ∈ B0 := by
  have ht := ParentDerivedCovariance.mem_forward V a _ hm
  have h1 : χ a a = 1 := by simp [χ]
  rw [map_add,map_smul,map_smul,moveC,moveC,h1,one_smul,hs,neg_one_smul,smul_neg] at ht
  have hA := B0.add_mem hm ht
  have hB := B0.sub_mem hm ht
  have ha : (2*x) • C a ∈ B0 := by
    rw [show (2*x) • C a = (x • C a + y • C b) + (x • C a + -(y • C b)) by module]
    exact hA
  have hb : (2*y) • C b ∈ B0 := by
    rw [show (2*y) • C b = (x • C a + y • C b) - (x • C a + -(y • C b)) by module]
    exact hB
  constructor
  · simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero two_ne_zero hx),one_smul]
      using B0.smul_mem ha (2*x)⁻¹
  · simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero two_ne_zero hy),one_smul]
      using B0.smul_mem hb (2*y)⁻¹

theorem base_one :
    plaquette V 0 1 = ((49:ℂ)/81) • (1:M) +
      ((Complex.I*32/81) • K 2 + (Complex.I*56/81) • K 3) := by
  rw [base,← blocks_one,show K 3 = _ from blocks_branch 3,show K 2 = _ from blocks_branch 2,blocks_smul,blocks_smul,
    blocks_smul,blocks_add,blocks_add,← add_assoc]
  rfl

theorem base_two :
    plaquette V 0 2 = ((49:ℂ)/81) • (1:M) +
      ((Complex.I*64/81) • K 1 + (-(Complex.I*8/81)) • K 3) := by
  rw [base,← blocks_one,show K 3 = _ from blocks_branch 3,show K 1 = _ from blocks_branch 1,blocks_smul,blocks_smul,
    blocks_smul,blocks_add,blocks_add,← add_assoc,neg_smul,← sub_eq_add_neg]
  rfl

theorem C_mem (a : F) : C a ∈ B0 := by
  have h1 := combine 1 2 3 _ _ (by simp;ring) (by simp;ring) base_one
  have h2 := combine 2 1 3 _ _ (by simp;ring) (by simp;ring) base_two
  have g1 := split 2 3 _ _ (by norm_num [χ]) (by norm_num) (by norm_num) h1
  have g2 := split 1 3 _ _ (by norm_num [χ]) (by norm_num) (by norm_num) h2
  fin_cases a
  · simp [C,L,R,K,branch_zero]
  · exact g2.1
  · exact g1.1
  · exact g1.2



end
end ParentDerivedThree

