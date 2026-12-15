module
public import ParentDerivedThreeSlots
@[expose] public section
/-! The four rank-four projections are minimal projections in the
represented algebra. Compression is proved using all six face actions. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem identical (p : Face) : ∃ A : B, W V p = blocks A A := by
  unfold W plaquette matrixPlaquette child V parent
  simp only [blocks_branch,blocks_mul,blocks_star]
  exact ⟨_,rfl⟩

theorem expand (A : B) :
    ∃ z : F → ℂ, twoSided (blocks A A) (1:M) = ∑ a, z a • L a ∧
      twoSided (1:M) (blocks A A) = ∑ a, z a • R a := by
  let z : F → ℂ := ![(A 0 0+A 1 1)/2,(A 0 1 + A 1 0)/2,
    Complex.I*(A 0 1 - A 1 0)/2,(A 0 0-A 1 1)/2]
  have he : A = z 0 • pauli 0 + z 1 • pauli 1 + z 2 • pauli 2 + z 3 • pauli 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [z,pauli,Matrix.one_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hb : blocks A A = z 0 • K 0 + z 1 • K 1 + z 2 • K 2 + z 3 • K 3 := by
    simp only [K,blocks_branch,blocks_smul,blocks_add]
    exact congrArg (fun X => blocks X X) he
  refine ⟨z,?_,?_⟩
  · rw [hb,Fin.sum_univ_four]
    simp only [L,twoSided, Matrix.add_kronecker,Matrix.smul_kronecker]
  · rw [hb,Fin.sum_univ_four]
    simp only [R,twoSided, Matrix.transpose_add,Matrix.transpose_smul,Matrix.kronecker_add,
      Matrix.kronecker_smul]

def line (i : F) := Submodule.span ℂ (Set.range fun a : F => L a * S i)
def holds (i : F) (Y : EndM) : Prop := ∀ X ∈ line i, Y * X ∈ line i

theorem preserves (i : F) (Y : EndM) (h : ∀ a, Y * (L a * S i) ∈ line i) :
    holds i Y := by
  intro X hx
  induction hx using Submodule.span_induction with
  | mem T ht => obtain ⟨a,rfl⟩ := ht; exact h a
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact (line i).add_mem ha hb
  | smul z _ _ ht => rw [mul_smul_comm]; exact (line i).smul_mem z ht

theorem holdL (i a : F) : holds i (L a) := by
  apply preserves
  intro b
  obtain ⟨z,hz⟩ := LL_prod a b
  rw [← mul_assoc,hz,smul_mul_assoc]
  exact (line i).smul_mem z (Submodule.subset_span ⟨_,rfl⟩)

theorem holdR (i a : F) : holds i (R a) := by
  apply preserves
  intro b
  rw [← mul_assoc,RL,← LR,mul_assoc,right_slot,mul_smul_comm]
  exact (line i).smul_mem _ (holdL i b _ (Submodule.subset_span ⟨_,rfl⟩))

theorem holdU (i : F) (A : B) : holds i (barredUnitary (blocks A A)) := by
  have he : barredUnitary (blocks A A) =
      twoSided (blocks A A) (1:M) * twoSided (1:M) (blocks Aᴴ Aᴴ) := by
    rw [barredUnitary,blocks_star,twoSided_mul,mul_one,mul_one]
  obtain ⟨z,hz,_⟩ := expand A
  obtain ⟨w,_,hw⟩ := expand Aᴴ
  intro X hx
  rw [he,hz,hw,mul_assoc,Finset.sum_mul]
  have h : (∑ a, w a • R a) * X ∈ line i := by
    rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun a _ => by rw [smul_mul_assoc]; exact (line i).smul_mem _ (holdR i a _ hx)
  exact Submodule.sum_mem _ fun a _ => by rw [smul_mul_assoc];exact (line i).smul_mem _ (holdL i a _ h)

theorem stable (i : F) (Y : EndM) (hy : Y ∈ B0) : holds i Y ∧ holds i Yᴴ := by
  rw [induced] at hy
  induction hy using StarAlgebra.adjoin_induction with
  | mem Z hZ =>
    obtain ⟨p,rfl⟩ := hZ
    obtain ⟨A,hA⟩ := identical p
    change holds i (barredUnitary (W V p)) ∧ holds i (barredUnitary (W V p))ᴴ
    rw [hA,barredUnitary_adjoint,blocks_star]
    exact ⟨holdU i _,holdU i _⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    constructor <;> intro X hx <;> rw [smul_mul_assoc,one_mul] <;> exact (line i).smul_mem _ hx
  | add _ _ _ _ hy hz =>
    rw [Matrix.conjTranspose_add]
    exact ⟨fun X hx => by rw [add_mul]; exact (line i).add_mem (hy.1 X hx) (hz.1 X hx),
      fun X hx => by rw [add_mul]; exact (line i).add_mem (hy.2 X hx) (hz.2 X hx)⟩
  | mul _ _ _ _ hy hz =>
    rw [Matrix.conjTranspose_mul]
    exact ⟨fun X hx => by rw [mul_assoc];exact hy.1 _ (hz.1 X hx),
      fun X hx => by rw [mul_assoc];exact hz.2 _ (hy.2 X hx)⟩
  | star _ _ hy => rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose];exact hy.symm

theorem compressed (i : F) (Y : EndM) (hy : Y ∈ B0) : S i * (Y * S i) ∈ ℂ ∙ S i := by
  have hi : S i ∈ line i := Submodule.subset_span ⟨0,by simp [Lzero]⟩
  have hh := (stable i _ hy).1 _ hi
  generalize Y * S i = Z at *
  induction hh using Submodule.span_induction with
  | mem T ht => obtain ⟨a,rfl⟩ := ht; exact self_compress a i
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul z _ _ ht => rw [mul_smul_comm]; exact Submodule.smul_mem _ z ht

theorem atom (i : F) : Atom B0 (S i) := by
  refine ⟨⟨s_mem i,S_star i,S_idem i,S_nonzero i⟩,?_⟩
  intro Q hQ hs
  have hh := compressed i Q hQ.mem
  rw [hs,rev hQ.selfadjoint (S_star i) hs] at hh
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hh
  have he : z • Q = Q := by rw [← hs,← mul_smul_comm,hz,hQ.idempotent,hs]
  have h1 := smul_left_injective ℂ hQ.nonzero (he.trans (one_smul ℂ Q).symm)
  rwa [h1,one_smul,eq_comm] at hz



end
end ParentDerivedThree

