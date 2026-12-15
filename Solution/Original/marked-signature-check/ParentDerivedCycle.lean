module
public import SmallFaces
public import ChallengeIV.IV4ChargeResolution
public import ChallengeIV.ActualSectors
@[expose] public section

/-! The minimal central sectors of the actual six-face algebra for the cycle parent. -/
namespace ParentDerivedCycle
open ChallengeIV BoundaryV2 ActualJointSpectrum
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

def fullDirection : U4 := parent cycU cycU
abbrev F := Fin 4
def T (a : F) : EndM := barredUnitary (windowBranch a)
abbrev alg := actualSectorAlgebra fullDirection

def rotateIndex (i : F) : F := ![0,3,1,2] i
theorem branch_star (a : F) : (windowBranch a)ᴴ = windowBranch a := by
  simp only [windowBranch,leftAction,twoSided_adjoint,pauli_selfadjoint,Matrix.conjTranspose_one]
theorem branch_zero : windowBranch 0 = 1 := (blocks_branch 0).trans blocks_one

theorem T_zero : T 0 = 1 := by rw [T,branch_zero,barredUnitary_one]
theorem T_star (a : F) : (T a)ᴴ = T a := by rw [T,barredUnitary_adjoint,branch_star]

theorem T_mul (a b : F) : T a * T b = T (pauliProductLabel a b) := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, windowBranch a * windowBranch b = z • windowBranch (pauliProductLabel a b) :=
    ⟨_,branch_product a b⟩
  have hu := (isMatrixUnitary_mul (windowBranch_unitary a) (windowBranch_unitary b)).1
  rw [hz,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    (windowBranch_unitary _).1] at hu
  have hc : star z * z = 1 := by
    simpa using congrArg (fun X : M => X (0,0) (0,0)) hu
  rw [T,T,barredUnitary_mul,hz,phases_disappear z hc]
  rfl

theorem T_comm (a b : F) : T a * T b = T b * T a := by
  have hs : ∀ a b, pauliProductLabel a b = pauliProductLabel b a := by decide
  rw [T_mul,T_mul,hs]

theorem base_face (d : F) (hd : d ≠ 0) :
    plaquette fullDirection 0 d = Complex.I • windowBranch (rotateIndex d) := by
  rw [fullDirection,blocks_face,cycle_faces,blocks_branch,blocks_smul]
  fin_cases d <;> first | contradiction | rfl

theorem base_action (d : F) (hd : d ≠ 0) :
    barredUnitary (plaquette fullDirection 0 d) = T (rotateIndex d) := by
  rw [base_face d hd,phases_disappear Complex.I (by simp)]
  rfl

theorem face_action (a b : F) (hab : a ≠ b) :
    barredUnitary (plaquette fullDirection a b) = T (rotateIndex (pauliProductLabel a b)) := by
  have hn : pauliProductLabel a b ≠ 0 :=
    fun h => hab ((receiving_label_temporal a b).mp h).symm
  have hh := plaquette_receiving fullDirection a 0 (pauliProductLabel a b)
  have h0 : ∀ d, pauliProductLabel d 0 = d := by decide
  rw [h0,receiving_label_inverse] at hh
  rw [← hh,adjointAction,← barredUnitary_mul,← barredUnitary_mul,branch_star,base_action _ hn]
  change T a * T _ * T a = _
  rw [T_comm,Matrix.mul_assoc,T_mul a a,receiving_label_self,T_zero,Matrix.mul_one]

theorem face_gram (p : Face) : faceLeftGram fullDirection p = (8:ℂ) • (1:M) := by
  let a := p.val.1
  let b := p.val.2
  have hn : pauliProductLabel a b ≠ 0 :=
    fun h => (ne_of_lt p.property) ((receiving_label_temporal a b).mp h).symm
  have ht := gram_covariant fullDirection a a b
  rw [receiving_label_self,gram_formula fullDirection 0 _,base_face _ hn] at ht
  have hz : Matrix.trace (windowBranch (rotateIndex (pauliProductLabel a b))) = 0 := by
    have h : ∀ i : F, i ≠ 0 → Matrix.trace (windowBranch (rotateIndex i)) = 0 := by
      intro i hi
      fin_cases i <;> first | contradiction |
        (rw [blocks_branch,blocks_trace]; norm_num [rotateIndex,pauli,Matrix.trace,Fin.sum_univ_two])
    exact h _ hn
  rw [Matrix.conjTranspose_smul,branch_star,Matrix.trace_smul,Matrix.trace_smul,hz] at ht
  simp only [smul_zero,zero_smul,sub_zero] at ht
  have h := congrArg (adjointAction (windowBranch a)ᴴ) ht
  rw [adjointAction_comp,(windowBranch_unitary a).1] at h
  change sampleLeftGram (defect fullDirection a b) = _
  simpa only [adjointAction,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,(windowBranch_unitary a).1] using h

theorem scalar_projector (p : Face) (x : ℝ) :
    ∃ z : ℂ, hermitianSpectralProjector (faceLeftGram_positive fullDirection p).isHermitian x =
      z • (1 : M) := by
  have hc : hermitianSpectralProjector (faceLeftGram_positive fullDirection p).isHermitian x ∈
      Subalgebra.center ℂ M := by
    apply Subalgebra.mem_center_iff.2
    intro X
    have h : Commute X (faceLeftGram fullDirection p) := by
      rw [face_gram]
      show _ * _ = _ * _
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    exact (commute_hermitianChargeProjector (faceLeftGram_positive fullDirection p).isHermitian h x).eq
  obtain ⟨z,hz⟩ := (Algebra.IsCentral.mem_center_iff (K := ℂ)).1 hc
  exact ⟨z,by simpa [Algebra.algebraMap_eq_smul_one] using hz⟩

theorem scalar_corner (p q : Face) (x y : ℝ) :
    ∃ z : ℂ, spectralCorner fullDirection p q x y = z • (1 : EndM) := by
  obtain ⟨z,hz⟩ := scalar_projector p x
  obtain ⟨w,hw⟩ := scalar_projector q y
  refine ⟨z*w,?_⟩
  rw [spectralCorner,hz,hw]
  simp [twoSided,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,mul_comm]

theorem T_mem (a : F) : T a ∈ alg := by
  have hm (d : F) (hd : 0 < d) : T (rotateIndex d) ∈ alg := by
    rw [← base_action d (ne_of_gt hd)]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨⟨(0,d),hd⟩,rfl⟩)
  fin_cases a
  · rw [show (⟨0,by decide⟩ : F) = 0 by rfl,T_zero]
    exact alg.one_mem
  · exact hm 2 (by decide)
  · exact hm 3 (by decide)
  · exact hm 1 (by decide)

theorem T_trace (i : F) (hi : i ≠ 0) : (T i).trace = 0 := by
  rw [T,barredUnitary,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,branch_star,
    blocks_branch,blocks_trace]
  fin_cases i <;> first | contradiction | norm_num [pauli,Matrix.trace,Fin.sum_univ_two]

def χ (a b : F) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

def S (a : F) : EndM :=
  (4:ℂ)⁻¹ • (T 0 + χ a 1 • T 1 + χ a 2 • T 2 + χ a 3 • T 3)

theorem S_mem (a : F) : S a ∈ alg := by
  exact alg.smul_mem (alg.add_mem (alg.add_mem (alg.add_mem (T_mem 0)
    (alg.smul_mem (T_mem 1) _)) (alg.smul_mem (T_mem 2) _)) (alg.smul_mem (T_mem 3) _)) _

theorem χ_star (a b : F) : star (χ a b) = χ a b := by
  unfold χ
  split <;> simp

theorem S_star (a : F) : (S a)ᴴ = S a := by
  simp [S,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,T_star,χ_star]

theorem S_complete : ∑ a : F, S a = 1 := by
  rw [Fin.sum_univ_four,←T_zero]
  norm_num [S,χ]
  module

theorem TS (a b : F) : T b * S a = χ a b • S a := by
  simp only [S,Matrix.mul_add,Matrix.mul_smul,T_mul]
  fin_cases a <;> fin_cases b <;> norm_num [χ,pauliProductLabel] <;> module

theorem ST (a b : F) : S a * T b = χ a b • S a := by
  have h := congrArg Matrix.conjTranspose (TS a b)
  rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,S_star,T_star,χ_star] at h

theorem S_mul (a b : F) : S a * S b = if a = b then S a else 0 := by
  conv_lhs => lhs; unfold S
  simp only [Matrix.add_mul,Matrix.smul_mul,TS]
  fin_cases a <;> fin_cases b <;> norm_num [χ] <;> module

theorem S_idem (a : F) : S a * S a = S a := by simp [S_mul]

theorem S_trace (a : F) : (S a).trace = 4 := by
  simp only [S,Matrix.trace_smul,Matrix.trace_add,T_trace 1 (by decide),
    T_trace 2 (by decide),T_trace 3 (by decide),T_zero]
  norm_num [Matrix.trace_one,Index,WindowIndex]

theorem S_rank (a : F) : (S a).rank = 4 := by
  exact_mod_cast (idempotent_trace_rank (S_idem a)).symm.trans (S_trace a)

theorem S_nonzero (a : F) : S a ≠ 0 := by
  intro he
  have h := S_trace a
  rw [he,Matrix.trace_zero] at h
  norm_num at h

theorem scalar_on (a : F) (X : EndM) (hx : X ∈ alg) :
    ∃ z : ℂ, X * S a = z • S a ∧ S a * X = z • S a := by
  unfold alg actualSectorAlgebra at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem X h =>
    rcases h with ⟨p,q,x,y,rfl⟩ | ⟨p,rfl⟩
    · obtain ⟨z,hz⟩ := scalar_corner p q x y
      rw [hz]
      exact ⟨z,by simp,by simp⟩
    · rw [face_action _ _ (ne_of_lt p.property)]
      exact ⟨_, TS _ _, ST _ _⟩
  | algebraMap z =>
    exact ⟨z, by simp [Algebra.algebraMap_eq_smul_one], by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨z,hz,zz⟩ := hX
    obtain ⟨w,hw,ww⟩ := hY
    exact ⟨z+w,by rw [Matrix.add_mul,hz,hw,add_smul],by rw [Matrix.mul_add,zz,ww,add_smul]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨z,hz,zz⟩ := hX
    obtain ⟨w,hw,ww⟩ := hY
    exact ⟨z*w,by rw [Matrix.mul_assoc,hw,Matrix.mul_smul,hz,smul_smul,mul_comm w z],
      by rw [← Matrix.mul_assoc,zz,Matrix.smul_mul,ww,smul_smul]⟩
  | star X _ hX =>
    obtain ⟨z,hz,zz⟩ := hX
    refine ⟨star z,?_,?_⟩
    · change Xᴴ * S a = _
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,S_star]
        using congrArg Matrix.conjTranspose zz
    · change S a * Xᴴ = _
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,S_star]
        using congrArg Matrix.conjTranspose hz

theorem S_central (a : F) : IsCentralSectorProjection alg (S a) := by
  refine ⟨S_mem a,S_star a,S_idem a,S_nonzero a,?_⟩
  intro X hx
  obtain ⟨_,h,k⟩ := scalar_on a X hx
  exact k.trans h.symm

theorem alg_exact (X : EndM) : X ∈ alg ↔ ∃ f : F → ℂ, X = ∑ a, f a • S a := by
  constructor
  · intro hx
    choose f hf using fun a => scalar_on a X hx
    refine ⟨f,?_⟩
    calc
      X = X * (∑ a : F, S a) := by rw [S_complete,Matrix.mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => (hf a).1
  · rintro ⟨f,rfl⟩
    exact sum_mem (fun i _ => alg.smul_mem (S_mem i) _ )

theorem central_product {X : EndM} (hx : IsCentralSectorProjection alg X)
    (a : F) (hne : X * S a ≠ 0) : X * S a = S a := by
  obtain ⟨z,hz,_⟩ := scalar_on a X hx.mem
  have h : z • (X * S a) = X * S a := by
    rw [← Matrix.mul_smul,← hz,← Matrix.mul_assoc,hx.idempotent]
  have h1 : (z-1) • (X * S a) = 0 := by rw [sub_smul,one_smul,h,sub_self]
  have h2 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hne)
  rw [hz,h2,one_smul]

theorem S_minimal (a : F) : IsMinimalCentralSectorProjection alg (S a) := by
  refine ⟨S_central a,?_⟩
  intro X hx he
  exact he.symm.trans (central_product hx a (by rw [he];exact hx.nonzero))

theorem S_injective : Function.Injective S := by
  intro a b he
  by_contra hne
  have h : S a * S b = 0 := by rw [S_mul,ite_eq_right hne]
  rw [← he,S_idem] at h
  exact S_nonzero a h

theorem sectors_exact (X : EndM) :
    IsMinimalCentralSectorProjection alg X ↔ ∃! a : F, X = S a := by
  constructor
  · intro hx
    have hn : ∃ a : F, X * S a ≠ 0 := by
      by_contra! hh
      have h : X * (∑ a : F, S a) = 0 := by rw [Finset.mul_sum]; simp only [hh,Finset.sum_const_zero]
      rw [S_complete,Matrix.mul_one] at h
      exact hx.1.nonzero h
    obtain ⟨a,ha⟩ := hn
    have hh : S a * X = S a := ((S_central a).central X hx.1.mem).eq.trans (central_product hx.1 a ha)
    have he := (hx.2 _ (S_central a) hh).symm
    exact ⟨a,he,fun _ h => S_injective (h.symm.trans he)⟩
  · rintro ⟨a,rfl,_⟩
    exact S_minimal a

theorem defect_eigen (a : F) (p : Face) :
    S a * defect fullDirection p.val.1 p.val.2 =
      (χ a (rotateIndex (pauliProductLabel p.val.1 p.val.2)) - 1) • S a := by
  rw [defect,face_action _ _ (ne_of_lt p.property),Matrix.mul_sub,ST,Matrix.mul_one,sub_smul,one_smul]

theorem vacuum_iff (a : F) :
    (∀ p : Face, S a * defect fullDirection p.val.1 p.val.2 = 0) ↔ a = 0 := by
  constructor
  · intro h
    by_contra hn
    have hv : ∀ a : F, a ≠ 0 → ∃ d : F, 0 < d ∧ rotateIndex d ≠ a ∧ rotateIndex d ≠ 0 := by
      decide
    obtain ⟨d,hd,hda,hd0⟩ := hv a hn
    specialize h ⟨(0,d),hd⟩
    rw [defect,base_action _ (ne_of_gt hd),Matrix.mul_sub,ST,Matrix.mul_one] at h
    apply S_nonzero a
    have hs : (χ a (rotateIndex d) - 1) • S a = 0 := by rwa [sub_smul,one_smul]
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num [χ,hn,hd0,Ne.symm hda])
  · rintro rfl p
    rw [defect_eigen]
    simp [χ]

/-- Each active central summand has dimension four as a subspace of the
operator Hilbert space; every element of the derived algebra acts there by a scalar. -/
theorem active_sectors (X : EndM) :
    (IsMinimalCentralSectorProjection alg X ∧
      ∃ p : Face, X * defect fullDirection p.val.1 p.val.2 ≠ 0) ↔
      ∃ a : F, a ≠ 0 ∧ X = S a := by
  constructor
  · rintro ⟨hx,hp⟩
    obtain ⟨a,rfl,_⟩ := (sectors_exact _).mp hx
    obtain ⟨p,hp⟩ := hp
    exact ⟨a,fun he => hp ((vacuum_iff a).mpr he p),rfl⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨S_minimal a,?_⟩
    by_contra! hn
    exact ha ((vacuum_iff a).mp hn)

theorem counts :
    Set.ncard {X : EndM | IsMinimalCentralSectorProjection alg X} = 4 ∧
    Set.ncard {X : EndM | IsMinimalCentralSectorProjection alg X ∧
      ∃ p : Face, X * defect fullDirection p.val.1 p.val.2 ≠ 0} = 3 := by
  have h1 : {X : EndM | IsMinimalCentralSectorProjection alg X} = Set.range S := by
    ext X
    constructor
    · intro h
      obtain ⟨a,he,_⟩ := (sectors_exact X).mp h
      exact ⟨a,he.symm⟩
    · rintro ⟨a,rfl⟩
      exact S_minimal a
  have h2 : {X : EndM | IsMinimalCentralSectorProjection alg X ∧
      ∃ p : Face, X * defect fullDirection p.val.1 p.val.2 ≠ 0} = S '' {a : F | a ≠ 0} := by
    ext X
    simp only [Set.mem_ofPred_eq,active_sectors,Set.mem_image,eq_comm (a := X)]
  rw [h1,h2,Set.ncard_range_of_injective S_injective,Set.ncard_image_of_injective _ S_injective]
  have hs : {a : F | a ≠ 0} = (↑({1,2,3} : Finset F) : Set F) := by
    ext i
    fin_cases i <;> decide
  rw [hs,Set.ncard_coe_finset]
  exact ⟨by simp [F],by decide⟩

theorem pauli_sign (a b : F) :
    pauli a * pauli b * pauli a = χ b a • pauli b := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [χ,pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]

theorem T_on_pauli (a b : F) (A : Operator (Fin 2)) :
    act (T a) (twoSided (pauli b) A) = χ b a • twoSided (pauli b) A := by
  rw [T,barredUnitary,act_twoSided,branch_star,windowBranch,leftAction,twoSided_mul,
    twoSided_mul,Matrix.one_mul,Matrix.mul_one,pauli_sign]
  simp only [twoSided,Matrix.smul_kronecker]

theorem S_on_pauli (a b : F) (A : Operator (Fin 2)) :
    act (S a) (twoSided (pauli b) A) =
      if a = b then twoSided (pauli b) A else 0 := by
  have hadd (X Y : EndM) (Z : M) : act (X + Y) Z = act X Z + act Y Z := by
    ext i j
    simp [act,Matrix.add_mulVec]
  have hsmul (c : ℂ) (X : EndM) (Z : M) : act (c • X) Z = c • act X Z := by
    ext i j
    simp [act,Matrix.smul_mulVec]
  simp only [S,hadd,hsmul,T_on_pauli]
  fin_cases a <;> fin_cases b <;> norm_num [χ] <;> module













end
end ParentDerivedCycle
