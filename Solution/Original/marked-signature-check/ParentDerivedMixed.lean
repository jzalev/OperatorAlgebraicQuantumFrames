module
public import ParentDerivedCycle
public import ParentDerivedQuadratic
@[expose] public section

/-!
Full central decomposition for one parent with identity and cycle blocks.
All operators below are derived from its six plaquettes.
-/
namespace ParentDerivedMixed
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
open ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 14000

def V : U4 := parent unitB cycU
abbrev A := actualSectorAlgebra V
def P : M := blocks 1 0
def Q : M := blocks 0 1
def B₁ (X : B) : M := blocks 0 X

theorem bz : blocks 0 0 = 0 := by ext i j; simp [blocks]
theorem P_star : Pᴴ = P := by simp [P,blocks_star]
theorem Q_star : Qᴴ = Q := by simp [Q,blocks_star]
theorem pp : P * P = P := by simp [P,blocks_mul]
theorem qq : Q * Q = Q := by simp [Q,blocks_mul]
theorem pq : P * Q = 0 := by simp [P,Q,blocks_mul,bz]
theorem qp : Q * P = 0 := by simp [P,Q,blocks_mul,bz]
theorem pq1 : P + Q = 1 := by simp [P,Q,blocks_add,blocks_one]
theorem b_star (X : B) : (B₁ X)ᴴ = B₁ Xᴴ := by simp [B₁,blocks_star]
theorem b_mul (X Y : B) : B₁ X * B₁ Y = B₁ (X*Y) := by simp [B₁,blocks_mul]
theorem b_smul (z : ℂ) (X : B) : B₁ (z • X) = z • B₁ X := by simp [B₁,blocks_smul]
theorem b_add (X Y : B) : B₁ (X+Y) = B₁ X + B₁ Y := by simp [B₁,blocks_add]
theorem brq (X : B) : B₁ X * Q = B₁ X := by simp [B₁,Q,blocks_mul]
theorem bqr (X : B) : Q * B₁ X = B₁ X := by simp [B₁,Q,blocks_mul]

def idx (p : Face) := rotateIndex (pauliProductLabel p.val.1 p.val.2)
def W (p : Face) : M := plaquette V p.val.1 p.val.2
def U (p : Face) : EndM := barredUnitary (W p)
def z (p : Face) : ℂ := Complex.I * χ (idx p) p.val.1

theorem idx_nonzero (p : Face) : idx p ≠ 0 := by
  have hr : ∀ i : Fin 4, rotateIndex i = 0 → i = 0 := by decide
  intro h
  exact (ne_of_lt p.property) ((receiving_label_temporal _ _).mp (hr _ h)).symm

theorem z_props (p : Face) : star (z p) = -z p ∧ star (z p) * z p = 1 := by
  unfold z χ
  split <;> norm_num [Complex.I_mul_I]

theorem z_ne (p : Face) : z p ≠ 0 := by
  intro he
  have h := (z_props p).2
  rw [he,mul_zero] at h
  exact zero_ne_one h

theorem W_eq (p : Face) : W p = blocks 1 (z p • pauli (idx p)) := by
  let a := p.val.1
  let b := p.val.2
  have hn : pauliProductLabel a b ≠ 0 :=
    fun h => (ne_of_lt p.property) ((receiving_label_temporal a b).mp h).symm
  have hh := plaquette_receiving V a 0 (pauliProductLabel a b)
  have h0 : ∀ d, pauliProductLabel d 0 = d := by decide
  rw [h0,receiving_label_inverse] at hh
  have hd : smallFace cycleB (pauliProductLabel a b) = Complex.I • pauli (idx p) := by
    have h : ∀ d : Fin 4, d ≠ 0 → smallFace cycleB d = Complex.I • pauli (rotateIndex d) := by
      intro d h
      rw [cycle_faces]
      fin_cases d <;> first | contradiction | rfl
    exact h _ hn
  change plaquette V a b = _
  rw [← hh,V,blocks_face,identity_faces,hd,adjointAction,branch_star,blocks_branch,blocks_mul,
      blocks_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,pauli_sign]
  have has : pauli a * pauli a = 1 := by
    generalize a = x
    fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  rw [has,smul_smul]
  rfl

theorem pauli_trace (i : Fin 4) (hi : i ≠ 0) : (pauli i).trace = 0 := by
  fin_cases i <;> first | contradiction | norm_num [pauli,Matrix.trace,Fin.sum_univ_two]

theorem W_props (p : Face) : (W p).trace = 2 ∧ (W p)ᴴ.trace = 2 ∧ W p + (W p)ᴴ = (2:ℂ) • P := by
  rw [W_eq,blocks_star,Matrix.conjTranspose_smul,pauli_selfadjoint,(z_props p).1,Matrix.conjTranspose_one,
    blocks_trace,blocks_trace,Matrix.trace_smul,Matrix.trace_smul,pauli_trace _ (idx_nonzero p)]
  simp [P,blocks_add,two_smul]

theorem gram (p : Face) : faceLeftGram V p = (8:ℂ) • (1:M) - (4:ℂ) • P := by
  change sampleLeftGram (defect V p.val.1 p.val.2) = _
  rw [gram_formula]
  change _ - (W p)ᴴ.trace • W p - (W p).trace • (W p)ᴴ = _
  rw [(W_props p).1,(W_props p).2.1,sub_sub,← smul_add,(W_props p).2.2,smul_smul]
  norm_num

theorem U_mem (p : Face) : U p ∈ A := StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)

theorem tL (X Y : M) : twoSided (X-Y) 1 = twoSided X 1 - twoSided Y 1 := by
  ext i j
  simp [twoSided,sub_mul]
theorem tR (X Y : M) : twoSided 1 (X-Y) = twoSided 1 X - twoSided 1 Y := by
  ext i j
  simp [twoSided,mul_sub]
theorem sL (c : ℂ) (X : M) : twoSided (c • X) 1 = c • twoSided X 1 := by
  simp only [twoSided,Matrix.smul_kronecker]
theorem sR (c : ℂ) (X : M) : twoSided 1 (c • X) = c • twoSided 1 X := by
  simp only [twoSided,Matrix.transpose_smul,Matrix.kronecker_smul]
theorem t1 : twoSided (1:M) 1 = 1 := by simp [twoSided]

theorem P_lr : twoSided P 1 ∈ A ∧ twoSided 1 P ∈ A := by
  let p : Face := ⟨(0,1),by decide⟩
  have hL : twoSided (faceLeftGram V p) 1 ∈ A := by
    rw [show A = quadraticAlgebra V from (quadratic_eq_actual V).symm]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl ⟨p,rfl⟩))
  have hR : twoSided 1 (faceLeftGram V p) ∈ A := by
    rw [show A = quadraticAlgebra V from (quadratic_eq_actual V).symm]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr ⟨p,rfl⟩))
  have hp : P = (4:ℂ)⁻¹ • ((8:ℂ) • (1:M) - faceLeftGram V p) := by
    rw [gram,sub_sub_cancel,smul_smul]
    norm_num
  rw [hp]
  constructor
  · simpa only [sL,tL,t1]
      using A.smul_mem (A.sub_mem (A.smul_mem A.one_mem (8:ℂ)) hL) (4:ℂ)⁻¹
  · simpa only [sR,tR,t1]
      using A.smul_mem (A.sub_mem (A.smul_mem A.one_mem (8:ℂ)) hR) (4:ℂ)⁻¹

theorem Q_lr : twoSided Q 1 ∈ A ∧ twoSided 1 Q ∈ A := by
  have he : Q = 1 - P := by rw [← pq1,add_sub_cancel_left]
  rw [he]
  constructor
  · rw [tL,t1];exact A.sub_mem A.one_mem P_lr.1
  · rw [tR,t1];exact A.sub_mem A.one_mem P_lr.2

def LL := twoSided P P
def DD := twoSided Q Q
def off (h : Bool) := if h then twoSided Q P else twoSided P Q
def emb (h : Bool) (X : B) := if h then twoSided (B₁ X) P else twoSided P (B₁ X)
def C (a : Fin 4) := S a * DD

theorem both {X Y : M} (hx : twoSided X 1 ∈ A) (hy : twoSided 1 Y ∈ A) : twoSided X Y ∈ A := by
  change twoSided X Y ∈ A.toSubalgebra
  simpa only [twoSided_mul,mul_one] using A.mul_mem hx hy

theorem LL_mem : LL ∈ A := both P_lr.1 P_lr.2
theorem DD_mem : DD ∈ A := both Q_lr.1 Q_lr.2
theorem off_mem (h : Bool) : off h ∈ A := by
  cases h
  · exact both P_lr.1 Q_lr.2
  · exact both Q_lr.1 P_lr.2

theorem simple_algebra : A = StarAlgebra.adjoin ℂ ({twoSided P 1,twoSided 1 P} ∪ Set.range U) := by
  apply le_antisymm
  · rw [show A = quadraticAlgebra V from (quadratic_eq_actual V).symm]
    let R := StarAlgebra.adjoin ℂ ({twoSided P 1,twoSided 1 P} ∪ Set.range U)
    have hl : twoSided P 1 ∈ R := StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl rfl))
    have hr : twoSided 1 P ∈ R := StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr rfl))
    apply StarAlgebra.adjoin_le
    rintro X ((⟨p,rfl⟩ | ⟨p,rfl⟩) | ⟨p,rfl⟩)
    · change twoSided (faceLeftGram V p) 1 ∈ R.toSubalgebra
      rw [gram]
      simpa only [sL,tL,t1] using
        R.sub_mem (R.smul_mem R.one_mem (8:ℂ)) (R.smul_mem hl (4:ℂ))
    · change twoSided 1 (faceLeftGram V p) ∈ R.toSubalgebra
      rw [gram]
      simpa only [sR,tR,t1] using
        R.sub_mem (R.smul_mem R.one_mem (8:ℂ)) (R.smul_mem hr (4:ℂ))
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)
  · apply StarAlgebra.adjoin_le
    rintro X ((rfl | h) | ⟨p,rfl⟩)
    · exact P_lr.1
    · rw [Set.mem_singleton_iff.mp h]
      exact P_lr.2
    · exact U_mem p

theorem compressed (K : EndM) (hs : Kᴴ=K) (hi : K*K=K)
    (L : EndM → Prop) (hl : ∀ z : ℂ, L (z • K))
    (ha : ∀ X Y, L X → L Y → L (X+Y)) (hm : ∀ X Y, L X → L Y → L (X*Y))
    (hstar : ∀ X, L X → L Xᴴ)
    (hg : ∀ X ∈ ({twoSided P 1,twoSided 1 P} ∪ Set.range U),
      X*K=K*X ∧ L (X*K)) :
    ∀ X ∈ A, X*K=K*X ∧ L (X*K) := by
  intro X hx
  rw [simple_algebra] at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem _ h => exact hg _ h
  | algebraMap z => simpa [Algebra.algebraMap_eq_smul_one] using hl z
  | add X Y _ _ hX hY =>
    rw [Matrix.add_mul,Matrix.mul_add]
    exact ⟨by rw [hX.1,hY.1],ha _ _ hX.2 hY.2⟩
  | mul X Y _ _ hX hY =>
    have he : X * K * (Y * K) = X * Y * K := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc X K,← hY.1,← Matrix.mul_assoc,
        Matrix.mul_assoc (X*Y),hi]
    refine ⟨?_,he ▸ hm _ _ hX.2 hY.2⟩
    rw [Matrix.mul_assoc,hY.1,← Matrix.mul_assoc,hX.1,Matrix.mul_assoc]
  | star X _ hX =>
    have he := congrArg Matrix.conjTranspose hX.1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hs] at he
    change Xᴴ*K=K*Xᴴ ∧ L (Xᴴ*K)
    refine ⟨he.symm,?_⟩
    simpa only [Matrix.conjTranspose_mul,hs,he] using hstar _ hX.2

theorem scalar_compressed (K : EndM) (hs : Kᴴ=K) (hi : K*K=K)
    (hg : ∀ X ∈ ({twoSided P 1,twoSided 1 P} ∪ Set.range U),
      X*K=K*X ∧ ∃ z : ℂ, X*K=z • K) :
    ∀ X ∈ A, X*K=K*X ∧ ∃ z : ℂ, X*K=z • K := by
  apply compressed K hs hi (fun Y => ∃ z : ℂ, Y = z • K) _ _ _ _ hg
  · exact fun z => ⟨z,rfl⟩
  · rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z+w, (add_smul z w K).symm⟩
  · rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z*w,by rw [Matrix.smul_mul,Matrix.mul_smul,hi,smul_smul]⟩
  · rintro X ⟨z,rfl⟩
    exact ⟨star z,by rw [Matrix.conjTranspose_smul,hs]⟩

theorem DD_star : DDᴴ = DD := by simp only [DD,twoSided_adjoint,Q_star]
theorem DD_idem : DD*DD=DD := by simp only [DD,twoSided_mul,qq]
theorem LL_star : LLᴴ = LL := by simp only [LL,twoSided_adjoint,P_star]
theorem LL_idem : LL*LL=LL := by simp only [LL,twoSided_mul,pp]
theorem off_star (h : Bool) : (off h)ᴴ = off h := by
  cases h <;> simp [off,twoSided_adjoint,P_star,Q_star]
theorem off_idem (h : Bool) : off h * off h = off h := by
  cases h <;> simp [off,twoSided_mul,pp,qq]
theorem LL_trace : LL.trace = 4 := by
  rw [LL,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,P,blocks_trace]
  norm_num [Matrix.trace_one]
theorem off_trace (h : Bool) : (off h).trace = 4 := by
  cases h <;> simp [off,twoSided,Matrix.trace_kronecker,P,Q,blocks_trace,Matrix.trace_one] <;> norm_num
theorem UL (p : Face) : U p*LL=LL ∧ LL*U p=LL := by
  simp [U,LL,barredUnitary,twoSided_mul,P,W_eq,blocks_mul,blocks_star]
theorem TL (a : Fin 4) : ParentDerivedCycle.T a * DD = DD * ParentDerivedCycle.T a := by
  simp [DD,ParentDerivedCycle.T,barredUnitary,twoSided_mul,Q,blocks_star,blocks_branch,blocks_mul]
theorem UD (p : Face) :
    U p*DD=ParentDerivedCycle.T (idx p)*DD ∧ DD*U p=ParentDerivedCycle.T (idx p)*DD := by
  have ht : ∀ z : ℂ, star z*z=1 → ∀ i : Fin 4,
      twoSided (blocks 0 (z • pauli i)) (blocks 0 (star z • pauli i)) =
      twoSided (blocks 0 (pauli i)) (blocks 0 (pauli i)) := by
    intro c hc i
    change twoSided (B₁ (c • pauli i)) (B₁ (star c • pauli i)) = _
    rw [b_smul,b_smul,twoSided,Matrix.transpose_smul,Matrix.smul_kronecker,
      Matrix.kronecker_smul,smul_smul,mul_comm c,hc,one_smul]
    rfl
  simp [DD,U,barredUnitary,ParentDerivedCycle.T,W_eq,blocks_star,Q,blocks_branch,
    twoSided_mul,blocks_mul,pauli_selfadjoint]
  exact ht _ (z_props p).2 _
theorem idx_surj (a : Fin 4) (ha : a ≠ 0) : ∃ p : Face, idx p = a := by
  fin_cases a
  · contradiction
  · exact ⟨⟨(0,2),by decide⟩,rfl⟩
  · exact ⟨⟨(0,3),by decide⟩,rfl⟩
  · exact ⟨⟨(0,1),by decide⟩,rfl⟩
theorem TD_mem (i : Fin 4) : ParentDerivedCycle.T i * DD ∈ A := by
  by_cases h : i = 0
  · rw [h,T_zero,one_mul]
    exact DD_mem
  obtain ⟨p,hp⟩ := idx_surj i h
  rw [← hp,← (UD p).1]
  exact A.mul_mem (U_mem p) DD_mem
theorem C_mem (a : Fin 4) : C a ∈ A := by
  unfold C S
  simp only [Matrix.smul_mul,Matrix.add_mul]
  exact A.smul_mem (A.add_mem (A.add_mem (A.add_mem (TD_mem 0)
    (A.smul_mem (TD_mem 1) _)) (A.smul_mem (TD_mem 2) _)) (A.smul_mem (TD_mem 3) _)) _
theorem SD (a : Fin 4) : S a * DD = DD * S a := by
  simp only [S,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_add,TL]
theorem C_star (a : Fin 4) : (C a)ᴴ = C a := by
  rw [C,Matrix.conjTranspose_mul,DD_star,S_star,SD]
theorem C_idem (a : Fin 4) : C a * C a = C a := by
  rw [C,Matrix.mul_assoc,← Matrix.mul_assoc DD,← SD,Matrix.mul_assoc _ DD,DD_idem,← Matrix.mul_assoc,S_idem]
theorem CT (a : Fin 4) : (C a).trace = 1 := by
  have ht (i : Fin 4) (hi : i ≠ 0) : (ParentDerivedCycle.T i * DD).trace = 0 := by
    rw [ParentDerivedCycle.T,barredUnitary,branch_star,DD,twoSided_mul,blocks_branch,Q,
      blocks_mul,blocks_mul,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,blocks_trace,blocks_trace]
    simp [pauli_trace i hi]
  have hd : DD.trace = 4 := by
    rw [DD,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,Q,blocks_trace]
    norm_num [Matrix.trace_one]
  simp only [C,S,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_smul,Matrix.trace_add,
    T_zero,one_mul,hd,ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)]
  norm_num
theorem UC (a : Fin 4) (p : Face) :
    U p * C a = χ a (idx p) • C a ∧ C a * U p = χ a (idx p) • C a := by
  constructor
  · rw [C,SD,← Matrix.mul_assoc,(UD p).1,Matrix.mul_assoc,← SD,← Matrix.mul_assoc,TS,Matrix.smul_mul,SD]
  · rw [C,Matrix.mul_assoc,(UD p).2,← Matrix.mul_assoc,ParentDerivedCycle.ST,Matrix.smul_mul]

theorem emb_one (h : Bool) : emb h 1 = off h := by cases h <;> rfl
theorem emb_mul (h : Bool) (X Y : B) :
    emb h X * emb h Y = emb h (if h then X * Y else Y * X) := by
  cases h <;> simp [emb,twoSided_mul,pp,b_mul]
theorem emb_star (h : Bool) (X : B) : (emb h X)ᴴ = emb h Xᴴ := by
  cases h <;> simp [emb,twoSided_adjoint,P_star,b_star]
theorem emb_smul (h : Bool) (c : ℂ) (X : B) : emb h (c • X) = c • emb h X := by
  cases h <;> simp [emb,b_smul,twoSided,Matrix.kronecker_smul,Matrix.smul_kronecker]
theorem emb_add (h : Bool) (X Y : B) : emb h (X+Y) = emb h X + emb h Y := by
  cases h <;> simp [emb,b_add,twoSided,Matrix.kronecker_add,Matrix.add_kronecker]
theorem emb_inj (h : Bool) : Function.Injective (emb h) := by
  intro X Y e
  ext a b
  cases h
  · simpa [emb,twoSided,P,B₁,blocks] using congrArg (fun Z : EndM => Z ((0,0),(b,1)) ((0,0),(a,1))) e
  · simpa [emb,twoSided,P,B₁,blocks] using congrArg (fun Z : EndM => Z ((a,1),(0,0)) ((b,1),(0,0))) e

theorem Uoff (h : Bool) (p : Face) :
    U p * off h = off h * U p ∧
    U p * off h = emb h ((if h then z p else star (z p)) • pauli (idx p)) := by
  cases h <;> simp [U,barredUnitary,off,W_eq,blocks_star,emb,twoSided_mul,Q,P,B₁,blocks_mul,pauli_selfadjoint]

theorem emb_pauli_mem (h : Bool) (a : Fin 4) : emb h (pauli a) ∈ A := by
  by_cases ha : a = 0
  · rw [ha,show pauli 0 = 1 by rfl,emb_one]
    exact off_mem h
  obtain ⟨p,hp⟩ := idx_surj a ha
  have hn : (if h then z p else star (z p)) ≠ 0 := by split <;> simp [z_ne]
  have hm := A.mul_mem (U_mem p) (off_mem h)
  rw [(Uoff h p).2,emb_smul,hp] at hm
  have hk := A.smul_mem hm (if h then z p else star (z p))⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hk

theorem emb_mem (h : Bool) (X : B) : emb h X ∈ A := by
  have he : X =
      ((X 0 0 + X 1 1)/2) • pauli 0 +
      ((X 0 1 + X 1 0)/2) • pauli 1 +
      ((X 1 0 - X 0 1)/2 * (-Complex.I)) • pauli 2 +
      ((X 0 0 - X 1 1)/2) • pauli 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauli,Matrix.one_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [he]
  simp only [emb_add,emb_smul]
  exact A.add_mem (A.add_mem (A.add_mem (A.smul_mem (emb_pauli_mem h 0) _)
    (A.smul_mem (emb_pauli_mem h 1) _)) (A.smul_mem (emb_pauli_mem h 2) _))
    (A.smul_mem (emb_pauli_mem h 3) _)

theorem off_compression (h : Bool) : ∀ X ∈ A,
    X*off h=off h*X ∧ ∃ Y : B, X*off h=emb h Y := by
  apply compressed (off h) (off_star h) (off_idem h) (fun Z => ∃ Y, Z=emb h Y)
  · intro z
    exact ⟨z • (1:B),by rw [emb_smul,emb_one]⟩
  · rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    exact ⟨_,(emb_add h X Y).symm⟩
  · rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    exact ⟨_,emb_mul h X Y⟩
  · rintro _ ⟨X,rfl⟩
    exact ⟨_,emb_star h X⟩
  · have hz : emb h 0 = 0 := by
      have he := emb_smul h 0 1
      simpa using he
    have ho := emb_one h
    rintro X ((rfl|he) | ⟨p,rfl⟩)
    · cases h
      · refine ⟨?_,1,?_⟩ <;> simp [off,twoSided_mul,pp,ho]
      · refine ⟨?_,0,?_⟩ <;> simp [off,twoSided_mul,pq,qp,hz]; simp [twoSided]
    · rw [Set.mem_singleton_iff.mp he]
      cases h
      · refine ⟨?_,0,?_⟩ <;> simp [off,twoSided_mul,pq,qp,hz]; simp [twoSided]
      · refine ⟨?_,1,?_⟩ <;> simp [off,twoSided_mul,pp,ho]
    · exact ⟨(Uoff h p).1,_,(Uoff h p).2⟩

theorem off_full (h : Bool) (Y : EndM) :
    (∃ X ∈ A, Y = X * off h) ↔ ∃ Z : B, Y = emb h Z := by
  constructor
  · rintro ⟨X,hx,rfl⟩
    exact (off_compression h X hx).2
  · rintro ⟨Z,rfl⟩
    refine ⟨_,emb_mem h Z,?_⟩
    rw [← emb_one,emb_mul]
    simp

theorem off_center (h : Bool) {X : EndM} (hx : IsCentralSectorProjection A X) :
    ∃ c : ℂ, X * off h = c • off h := by
  obtain ⟨Y,hy⟩ := (off_compression h X hx.mem).2
  have hc : Y ∈ Subalgebra.center ℂ B := by
    apply Subalgebra.mem_center_iff.mpr
    intro Z
    have hcomm := (hx.central _ (emb_mem h Z)).eq
    have he : emb h Y * emb h Z = emb h Z * emb h Y := by
      rw [← hy,Matrix.mul_assoc,← (off_compression _ _ (emb_mem h Z)).1,
        ← Matrix.mul_assoc,hcomm,Matrix.mul_assoc]
    rw [emb_mul,emb_mul] at he
    have hf := emb_inj h he
    cases h
    · exact hf
    · exact hf.symm
  obtain ⟨c,he⟩ := (Algebra.IsCentral.mem_center_iff (K:=ℂ)).mp hc
  have hz : Y = c • (1:B) := by simpa [Algebra.algebraMap_eq_smul_one] using he
  exact ⟨c,by rw [hy,hz,emb_smul,emb_one]⟩

theorem LL_compression : ∀ X ∈ A, X*LL=LL*X ∧ ∃ z : ℂ, X*LL=z • LL := by
  apply scalar_compressed LL LL_star LL_idem
  rintro X ((rfl|he) | ⟨p,rfl⟩)
  · refine ⟨?_,1,?_⟩ <;> simp [LL,twoSided_mul,pp]
  · rw [Set.mem_singleton_iff.mp he]
    refine ⟨?_,1,?_⟩ <;> simp [LL,twoSided_mul,pp]
  · exact ⟨(UL p).1.trans (UL p).2.symm,1,by rw [(UL p).1,one_smul]⟩

theorem C_compression (a : Fin 4) :
    ∀ X ∈ A, X*C a=C a*X ∧ ∃ z : ℂ, X*C a=z • C a := by
  apply scalar_compressed (C a) (C_star _) (C_idem _)
  have hh (X : EndM) (hx : X * DD = 0) (hy : DD * X = 0) :
      X*C a=C a*X ∧ ∃ z : ℂ, X*C a=z • C a := by
    have l : X * C a = 0 := by rw [C,SD,← Matrix.mul_assoc,hx,zero_mul]
    have r : C a * X = 0 := by rw [C,Matrix.mul_assoc,hy,mul_zero]
    exact ⟨l.trans r.symm,0,by rw [zero_smul,l]⟩
  rintro X ((rfl|he) | ⟨p,rfl⟩)
  · apply hh <;> rw [DD,twoSided_mul] <;> simp [pq,qp] <;> simp [twoSided]
  · rw [Set.mem_singleton_iff.mp he]
    apply hh <;> rw [DD,twoSided_mul] <;> simp [pq,qp] <;> simp [twoSided]
  · exact ⟨(UC a p).1.trans (UC a p).2.symm,_,(UC a p).1⟩

abbrev Label := Option (Bool ⊕ Fin 4)
def sector : Label → EndM
  | none => LL
  | some (.inl h) => off h
  | some (.inr a) => C a

theorem sector_central (i : Label) : IsCentralSectorProjection A (sector i) := by
  rcases i with _ | (h | a)
  · refine ⟨LL_mem,LL_star,LL_idem,?_,fun X hx => (LL_compression X hx).1.symm⟩
    change LL ≠ 0
    intro he
    have hl := LL_trace
    rw [he,Matrix.trace_zero] at hl
    norm_num at hl
  · refine ⟨off_mem h,off_star h,off_idem h,?_,fun X hx => (off_compression h X hx).1.symm⟩
    change off h ≠ 0
    intro he
    have hl := off_trace h
    rw [he,Matrix.trace_zero] at hl
    norm_num at hl
  · refine ⟨C_mem a,C_star a,C_idem a,?_,fun X hx => (C_compression a X hx).1.symm⟩
    change C a ≠ 0
    intro he
    have hl := CT a
    rw [he,Matrix.trace_zero] at hl
    norm_num at hl

theorem central_product (i : Label) {X : EndM} (hx : IsCentralSectorProjection A X)
    (hne : X * sector i ≠ 0) : X * sector i = sector i := by
  have hc : ∃ z : ℂ, X * sector i = z • sector i := by
    rcases i with _ | (h | a)
    · exact (LL_compression X hx.mem).2
    · exact off_center h hx
    · exact (C_compression a X hx.mem).2
  obtain ⟨z,hz⟩ := hc
  have h : z • (X * sector i) = X * sector i := by
    rw [← Matrix.mul_smul,← hz,← Matrix.mul_assoc,hx.idempotent]
  have h1 : (z-1) • (X * sector i) = 0 := by rw [sub_smul,one_smul,h,sub_self]
  have h2 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hne)
  rw [hz,h2,one_smul]

theorem sector_minimal (i : Label) : IsMinimalCentralSectorProjection A (sector i) := by
  refine ⟨sector_central i,?_⟩
  intro X hx he
  exact he.symm.trans (central_product i hx (by rw [he];exact hx.nonzero))

theorem all_C : ∑ a, C a = DD := by
  simp only [C,← Finset.sum_mul,S_complete,Matrix.one_mul]

theorem complete : LL + off false + off true + ∑ a, C a = 1 := by
  rw [all_C]
  have h : twoSided (P+Q) (P+Q) = 1 := by rw [pq1,t1]
  rw [← h]
  change twoSided P P + twoSided P Q + twoSided Q P + twoSided Q Q = _
  simp only [twoSided,Matrix.transpose_add,Matrix.add_kronecker,Matrix.kronecker_add]
  abel

theorem sector_rank (i : Label) : (sector i).rank =
    match i with
    | none | some (.inl _) => 4
    | some (.inr _) => 1 := by
  rcases i with _ | (h | a)
  · exact_mod_cast (idempotent_trace_rank LL_idem).symm.trans LL_trace
  · exact_mod_cast (idempotent_trace_rank (off_idem h)).symm.trans (off_trace h)
  · exact_mod_cast (idempotent_trace_rank (C_idem a)).symm.trans (CT a)

theorem C_inj : Function.Injective C := by
  intro a b he
  by_contra hn
  have h : S a * C b = 0 := by rw [C,← Matrix.mul_assoc,S_mul,ite_eq_right hn,zero_mul]
  rw [← he,C,← Matrix.mul_assoc,S_idem] at h
  exact (sector_central (some (.inr a))).nonzero h

theorem sep (h : Bool) : LL ≠ off h := by
  intro he
  have hh : LL * off h = 0 := by
    cases h <;> simp [LL,off,twoSided_mul,pq,qp] <;> simp [twoSided]
  rw [← he,LL_idem] at hh
  exact (sector_central none).nonzero hh

theorem off_inj : Function.Injective off := by
  have hn : off false ≠ off true := by
    intro he
    have hh : off false * off true = 0 := by
      simp [off,twoSided_mul,pq]
      simp [twoSided]
    rw [← he,off_idem] at hh
    exact (sector_central (some (.inl false))).nonzero hh
  intro a b he
  cases a <;> cases b <;> first | rfl | exact False.elim (hn he) | exact False.elim (hn he.symm)

theorem sector_inj : Function.Injective sector := by
  intro i j e
  have he := congrArg Matrix.trace e
  rcases i with _ | (h | a) <;> rcases j with _ | (k | b) <;>
    simp only [sector] at e he
  · rfl
  · exact False.elim (sep k e)
  · norm_num [CT,LL_trace] at he
  · exact False.elim (sep h e.symm)
  · rw [off_inj e]
  · norm_num [CT,off_trace] at he
  · norm_num [CT,LL_trace] at he
  · norm_num [CT,off_trace] at he
  · rw [C_inj e]

theorem exact_sectors (X : EndM) :
    IsMinimalCentralSectorProjection A X ↔ ∃! i : Label, X = sector i := by
  constructor
  · intro hx
    have hn : ∃ i : Label, X * sector i ≠ 0 := by
      by_contra! he
      have hc : ∀ a : Fin 4, X * C a = 0 := fun a => he (some (.inr a))
      have ho : ∀ h, X * off h = 0 := fun h => he (some (.inl h))
      have hl : X * LL = 0 := he none
      apply hx.1.nonzero
      calc
        X = X * (LL + off false + off true + ∑ a, C a) := by rw [complete,Matrix.mul_one]
        _ = 0 := by simp only [Matrix.mul_add,Finset.mul_sum,hl,ho,hc,Finset.sum_const_zero,add_zero]
    obtain ⟨i,hi⟩ := hn
    have hh : sector i * X = sector i :=
      ((sector_central i).central X hx.1.mem).eq.trans (central_product i hx.1 hi)
    have he := (hx.2 _ (sector_central i) hh).symm
    exact ⟨i,he,fun _ h => sector_inj (h.symm.trans he)⟩
  · rintro ⟨i,rfl,_⟩
    exact sector_minimal i

theorem count : Set.ncard {X : EndM | IsMinimalCentralSectorProjection A X} = 7 := by
  have he : {X : EndM | IsMinimalCentralSectorProjection A X} = Set.range sector := by
    ext X
    constructor
    · intro h
      obtain ⟨i,ei,_⟩ := (exact_sectors X).mp h
      exact ⟨i,ei.symm⟩
    · rintro ⟨a,rfl⟩
      exact sector_minimal a
  rw [he,Set.ncard_range_of_injective sector_inj]
  simp [Label]

def responds : Label → Prop
  | none => False
  | some (.inl _) => True
  | some (.inr a) => a ≠ 0

theorem off_response (h : Bool) (p : Face) : U p * off h ≠ off h := by
  intro he
  have h1 := (Uoff h p).2.symm.trans (he.trans (emb_one h).symm)
  have ht := congrArg Matrix.trace (emb_inj h h1)
  rw [Matrix.trace_smul,pauli_trace _ (idx_nonzero p)] at ht
  norm_num [Matrix.trace_one] at ht

theorem actual_response (i : Label) : (∃ p : Face,
    sector i * defect V p.val.1 p.val.2 ≠ 0) ↔ responds i := by
  have hh (p : Face) : sector i * defect V p.val.1 p.val.2 ≠ 0 ↔
      U p * sector i ≠ sector i := by
    change sector i * (U p - 1) ≠ 0 ↔ _
    rw [Matrix.mul_sub,Matrix.mul_one,((sector_central i).central _ (U_mem p)).eq,sub_ne_zero]
  simp_rw [hh]
  rcases i with _ | (h | a)
  · simp [sector,responds,(UL _).1]
  · exact ⟨fun _ => trivial,fun _ => ⟨⟨(0,1),by decide⟩,off_response h _⟩⟩
  · change (∃ p : Face, U p * C a ≠ C a) ↔ a ≠ 0
    constructor
    · rintro ⟨p,hp⟩ rfl
      exact hp (by rw [(UC 0 p).1]; simp [χ])
    · intro h
      have hv : ∀ b : Fin 4, ∃ c : Fin 4, c ≠ 0 ∧ c ≠ b := by decide
      obtain ⟨c,hc,ha⟩ := hv a
      obtain ⟨p,hp⟩ := idx_surj c hc
      refine ⟨p,?_⟩
      rw [(UC a p).1,hp]
      intro e
      have t := congrArg Matrix.trace e
      rw [Matrix.trace_smul,CT] at t
      norm_num [χ,h,hc,Ne.symm ha] at t

theorem active_count : Set.ncard {X : EndM | IsMinimalCentralSectorProjection A X ∧
    ∃ p : Face, X * defect V p.val.1 p.val.2 ≠ 0} = 5 := by
  have he : {X : EndM | IsMinimalCentralSectorProjection A X ∧
      ∃ p : Face, X * defect V p.val.1 p.val.2 ≠ 0} = sector '' {i : Label | responds i} := by
    ext X
    constructor
    · rintro ⟨h,hp⟩
      obtain ⟨i,rfl,_⟩ := (exact_sectors X).mp h
      exact ⟨i,(actual_response i).mp hp,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨sector_minimal a,(actual_response a).mpr ha⟩
  rw [he,Set.ncard_image_of_injective _ sector_inj]
  let inst : DecidablePred responds := by
    intro i
    rcases i with _ | (h | a) <;> simp only [responds] <;> infer_instance
  have h : {i : Label | responds i} = ↑(Finset.univ.filter responds) := by ext i; simp
  rw [h,Set.ncard_coe_finset]
  clear h he
  decide +revert











end
end ParentDerivedMixed
