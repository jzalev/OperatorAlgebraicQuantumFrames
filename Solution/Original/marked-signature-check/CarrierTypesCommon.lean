module
public import CarrierTypesSplit
@[expose] public section

/-! Rigidity of a common fixed rank-two projection for the carrier on the window. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

theorem face_factorization_fixed (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    let J := windowBranch (pauliProductLabel a b)
    ∃ K : M, Jᴴ = J ∧ Kᴴ = K ∧ J * J = 1 ∧ K * K = 1 ∧
      Matrix.trace J = 0 ∧ Matrix.trace K = 0 ∧ plaquette V a b = K * J := by
  let J := windowBranch (pauliProductLabel a b)
  let C := child V a * child V b
  have hc : IsMatrixUnitary C := isMatrixUnitary_mul (child_unitary V a) (child_unitary V b)
  obtain ⟨hs, hj, ht⟩ := branch_properties a b hab
  change Jᴴ = J at hs
  change J * J = 1 at hj
  have hs1 : J * child V a * J = child V b := by
    simpa only [adjointAction, show windowBranch (pauliProductLabel a b) = J from rfl, hs]
      using (swap_children V a b).1
  have hs2 : J * child V b * J = child V a := by
    simpa only [adjointAction, show windowBranch (pauliProductLabel a b) = J from rfl, hs]
      using (swap_children V a b).2
  have hc' : J * C * J = child V b * child V a := by
    calc
      _ = (J * child V a * J) * (J * child V b * J) := by
          simp only [C, Matrix.mul_assoc, show ∀ X : M, J * (J * X) = X from
            fun X => by rw [← Matrix.mul_assoc, hj, Matrix.one_mul]]
      _ = _ := by rw [hs1, hs2]
  refine ⟨C * J * Cᴴ, hs, ?_, hj, ?_, ht, (trace_conj C hc J).trans ht, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, Matrix.mul_assoc]
  · have hcancel (X : M) : Cᴴ * (C * X) = X := by
      rw [← Matrix.mul_assoc, hc.1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hcancel]
    rw [← Matrix.mul_assoc J, hj, Matrix.one_mul, hc.2]
  · have h := congrArg Matrix.conjTranspose hc'
    simp only [Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc] at h
    calc
      _ = C * ((child V a)ᴴ * (child V b)ᴴ) := by
        simp only [plaquette, matrixPlaquette, C, Matrix.mul_assoc]
      _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]; rfl


theorem commute_of_fixed {X P : M} (hu : IsMatrixUnitary X)
    (he : adjointAction X P = P) : Commute P X := by
  have h := congrArg (fun Y => Y * X) he
  simp only [adjointAction,Matrix.mul_assoc,hu.1,Matrix.mul_one] at h
  exact h.symm

theorem split_involution {D : B} {K : M} (hi : D*D=D) (ht : D.trace=1)
    (hc : Commute (liftD D) K) (hk : K*K=1) :
    ∃ Y : B, liftD D * K = Y ⊗ₖ D ∧ Y*Y=1 := by
  obtain ⟨Y,hy⟩ := split_compression D K hi ht hc
  refine ⟨Y,hy,cancel_D D _ _ ht ?_⟩
  have hh : liftD D * liftD D = liftD D := by
    rw [liftD,← Matrix.mul_kronecker_mul,Matrix.one_mul,hi]
  have he : liftD D * K * (liftD D * K) = liftD D := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc K,← hc.eq,Matrix.mul_assoc _ K K,hk,mul_one,hh]
  rw [hy,← Matrix.mul_kronecker_mul,hi] at he
  exact he

theorem trace_split {D : B} {X Y : B} {K : M}
    (ht : D.trace=1) (he : (1-D).trace=1)
    (hx : liftD D * K = X ⊗ₖ D) (hy : (1-liftD D) * K = Y ⊗ₖ (1-D)) :
    K.trace = X.trace + Y.trace := by
  have hh : liftD D*K+(1-liftD D)*K = K := by rw [← Matrix.add_mul,add_sub_cancel,one_mul]
  rw [hx,hy] at hh
  rw [← hh,Matrix.trace_add,Matrix.trace_kronecker,Matrix.trace_kronecker,ht,he,mul_one,mul_one]

theorem anticommute_local {D S X : B} {K : M}
    (hx : liftD D * K = X ⊗ₖ D) (ht : X.trace=0) (hs : S.trace=0) :
    liftD D * (K * (S ⊗ₖ (1:B)) + (S ⊗ₖ (1:B)) * K) = (X*S).trace • liftD D := by
  have hc : liftD D * (S ⊗ₖ (1:B)) = (S ⊗ₖ (1:B)) * liftD D := by
    simp [liftD,← Matrix.mul_kronecker_mul]
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc (liftD D),hc,Matrix.mul_assoc _ (liftD D),hx,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,mul_one,one_mul,← Matrix.add_kronecker,
    anti _ _ ht hs,Matrix.smul_kronecker]
  rfl

theorem common_gram (V : U4) (p : Face) (D : B)
    (hi : D*D=D) (ht : D.trace=1)
    (hc : Commute (liftD D) (W V p)) :
    ∃ z : ℂ, liftD D * faceLeftGram V p = z • liftD D := by
  let d := pauliProductLabel p.val.1 p.val.2
  let J := windowBranch d
  have hd : J = pauli d ⊗ₖ (1:B) := by simp [J,windowBranch,leftAction,twoSided]
  obtain ⟨K,hjs,hks,hj,hk,tj,tk,hw⟩ :=
    face_factorization_fixed V p.val.1 p.val.2 (ne_of_lt p.property)
  change W V p = K * J at hw
  change Jᴴ = J at hjs
  change J * J = 1 at hj
  change J.trace = 0 at tj
  have hst : (pauli d).trace=0 := by
    rw [hd,Matrix.trace_kronecker,Matrix.trace_one] at tj
    norm_num at tj
    exact tj
  have hPJ : Commute (liftD D) J := by
    show _ * _ = _ * _
    rw [hd,liftD]
    simp only [← Matrix.mul_kronecker_mul,mul_one,one_mul]
  have hPK : Commute (liftD D) K := by
    have h := hc.mul_right hPJ
    rwa [hw,Matrix.mul_assoc,hj,mul_one] at h
  have he : liftD (1-D) = 1-liftD D := by
    ext i j
    by_cases hij : i.2=j.2 <;> simp [liftD,mul_sub,Matrix.one_apply,Prod.ext_iff,hij]
  have hti : (1-D)*(1-D) = 1-D := by rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,hi,mul_one,sub_self,sub_zero]
  have hte : (1-D).trace=1 := by rw [Matrix.trace_sub,ht]; norm_num [Matrix.trace_one]
  have hQK : Commute (liftD (1-D)) K := by
    rw [he]
    exact (Commute.one_left K).sub_left hPK
  obtain ⟨X,hx,ix⟩ := split_involution hi ht hPK hk
  obtain ⟨Y,hy,iy⟩ := split_involution hti hte hQK hk
  rw [he] at hy
  have htw : (W V p)ᴴ.trace = (W V p).trace := by
    rw [hw,Matrix.conjTranspose_mul,hjs,hks,Matrix.trace_mul_comm]
  rw [actual_face_leftGram,gram_formula]
  change ∃ z : ℂ, liftD D * ((8:ℂ) • (1:M) - (W V p)ᴴ.trace • W V p -
    (W V p).trace • (W V p)ᴴ) = z • liftD D
  rw [htw,sub_sub,← smul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
  by_cases tx : X.trace=0
  · have heq : liftD D * (W V p + (W V p)ᴴ) = (X * pauli d).trace • liftD D := by
      rw [hw,Matrix.conjTranspose_mul,hjs,hks,hd]
      exact anticommute_local hx tx hst
    rw [heq,smul_smul,← sub_smul]
    exact ⟨_,rfl⟩
  · have ty : Y.trace ≠ 0 := by
      intro h
      have hh := trace_split ht hte hx hy
      exact tx (by rw [tk,h,add_zero] at hh; exact hh.symm)
    have ws : (W V p).trace = (X * pauli d).trace + (Y * pauli d).trace := by
      apply trace_split ht hte
      · rw [hw,← Matrix.mul_assoc,hx,hd,← Matrix.mul_kronecker_mul,mul_one]
      · rw [hw,← Matrix.mul_assoc,hy,hd,← Matrix.mul_kronecker_mul,mul_one]
    rw [ws,tr_nonzero _ _ ix tx hst,tr_nonzero _ _ iy ty hst,add_zero,zero_smul,sub_zero]
    exact ⟨_,rfl⟩

theorem scalar_transport {P X U : M} (hu : IsMatrixUnitary U) (hc : Commute P U)
    {z : ℂ} (he : P * X = z • P) : P * adjointAction U X = z • P := by
  rw [adjointAction,← Matrix.mul_assoc,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc U P X,he,
      Matrix.mul_smul,Matrix.smul_mul,← hc.eq,Matrix.mul_assoc,hu.2,mul_one]

theorem common_action (V : U4) {P : M} (hs : Pᴴ = P) (hi : P * P = P) (hr : P.rank = 2)
    (hf : ∀ a, receive a P = P) (hw : ∀ p, face V p P = P)
    (X : M) (hx : X ∈ carrier V) :
    ∃ z : ℂ, P * X = z • P ∧ X * P = z • P := by
  have hc (p : Face) : Commute P (W V p) :=
    commute_of_fixed (w_unitary _ _) (hw p)
  have hc' (p : Face) : Commute P (W V p)ᴴ := by
    have h := congrArg Matrix.conjTranspose (hc p).eq
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hs] at h
    exact h.symm
  have htr (U : M) (hu : IsMatrixUnitary U) (hpu : Commute P U) (hup : Commute P Uᴴ)
      {Y : M} {c : ℂ} (hl : P * Y = c • P) (hr : Y * P = c • P) :
      P * adjointAction U Y = c • P ∧ adjointAction U Y * P = c • P := by
    refine ⟨scalar_transport hu hpu hl,?_⟩
    rw [adjointAction,Matrix.mul_assoc,← hup.eq,← Matrix.mul_assoc,Matrix.mul_assoc U Y P,
      hr,Matrix.mul_smul,Matrix.smul_mul,← hpu.eq,Matrix.mul_assoc,hu.2,mul_one]
  change Generated V X at hx
  induction hx with
  | unit => exact ⟨1,by simp,by simp⟩
  | gram p =>
    obtain ⟨D,hd⟩ := fixed_form P hf
    change P = liftD D at hd
    obtain ⟨hd1,hd2⟩ := basic D (hd ▸ hi) (hd ▸ hr)
    obtain ⟨z,hz⟩ := common_gram V p D hd1 hd2 (hd ▸ hc p)
    rw [← hd] at hz
    have hcomm : Commute P (faceLeftGram V p) := by
      rw [actual_face_leftGram,gram_formula]
      change Commute P ((8:ℂ) • (1:M) - (W V p)ᴴ.trace • W V p -
        (W V p).trace • (W V p)ᴴ)
      exact (((Commute.one_right _).smul_right _).sub_right
        ((hc p).smul_right _)).sub_right ((hc' p).smul_right _)
    exact ⟨z,hz,hcomm.eq.symm.trans hz⟩
  | add _ _ ih ik =>
    obtain ⟨z,l,r⟩ := ih
    obtain ⟨w,s,t⟩ := ik
    exact ⟨z+w,by rw [Matrix.mul_add,l,s,add_smul],by rw [Matrix.add_mul,r,t,add_smul]⟩
  | smul c _ ih =>
    obtain ⟨z,l,r⟩ := ih
    exact ⟨c*z,by rw [Matrix.mul_smul,l,smul_smul],by rw [Matrix.smul_mul,r,smul_smul]⟩
  | mul _ _ ih ik =>
    obtain ⟨z,l,r⟩ := ih
    obtain ⟨w,s,t⟩ := ik
    exact ⟨z*w,by rw [← Matrix.mul_assoc,l,Matrix.smul_mul,s,smul_smul],
      by rw [Matrix.mul_assoc,t,Matrix.mul_smul,r,smul_smul,mul_comm w z]⟩
  | adj _ ih =>
    obtain ⟨z,l,r⟩ := ih
    refine ⟨star z,?_,?_⟩
    · simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hs] using congrArg Matrix.conjTranspose r
    · simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hs] using congrArg Matrix.conjTranspose l
  | transport p _ ih =>
    obtain ⟨z,l,r⟩ := ih
    exact ⟨z,htr _ (w_unitary _ _) (hc p) (hc' p) l r⟩
  | reverse p _ ih =>
    obtain ⟨z,l,r⟩ := ih
    exact ⟨z,htr _ (isMatrixUnitary_adjoint (w_unitary _ _)) (hc' p)
      (by rw [Matrix.conjTranspose_conjTranspose];exact hc p) l r⟩

theorem complement_rank {P : M} (hi : P*P=P) (hr : P.rank=2) :
    (1-P)*(1-P)=1-P ∧ (1-P).rank=2 := by
  have h : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hi,sub_self,sub_zero]
  refine ⟨h,?_⟩
  have ht := (idempotent_trace_rank h).symm
  rw [Matrix.trace_sub,Matrix.trace_one,idempotent_trace_rank hi,hr] at ht
  norm_num [Index,WindowIndex] at ht
  exact_mod_cast ht

theorem common_two (V : U4) {P : M} (hs : Pᴴ = P) (hi : P * P = P) (hr : P.rank=2)
    (hf : ∀ a, receive a P = P) (hw : ∀ p, face V p P = P)
    (X : M) (hx : X ∈ carrier V) :
    ∃ z w : ℂ, X=z • P + w • (1-P) := by
  obtain ⟨hc,hq⟩ := complement_rank hi hr
  obtain ⟨z,l,_⟩ := common_action V hs hi hr hf hw X hx
  obtain ⟨w,r,_⟩ := common_action V (P:=1-P)
    (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs]) hc hq
    (by intro a;rw [map_sub,map_one,hf a]) (by intro p;rw [map_sub,map_one,hw p]) X hx
  exact ⟨z,w,by rw [← l,← r,← Matrix.add_mul,add_sub_cancel,one_mul]⟩

theorem matrix_zero {X : M} (hr : X.rank = 0) : X=0 := by
  have hh : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.zero_mulVec]
  have hv : X.mulVecLin v ∈ LinearMap.range X.mulVecLin := ⟨v,rfl⟩
  rw [hh,Submodule.mem_bot] at hv
  exact hv

theorem partner_two {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (carrier V) P)
    (hr : P.rank = 2) :
    IsMinimalCentralSectorProjection (carrier V) (1-P) ∧ (1-P).rank = 2 := by
  have off : ∀ Y : M, IsMinimalCentralSectorProjection (carrier V) Y → Y.rank = 2 →
      Y ≠ P → Y = 1-P := by
    intro Y hy hry hne
    have h1 := distinctMinimalCentralSectors_mul_zero hy hp hne
    have h2 := distinctMinimalCentralSectors_mul_zero hp hy (Ne.symm hne)
    have hi : (Y+P)*(Y+P) = Y+P := by
      rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hy.1.idempotent,hp.1.idempotent,
        h1,h2,add_zero,zero_add]
    have hz : (1-(Y+P)) * (1-(Y+P)) = 1-(Y+P) := by
      rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hi,sub_self,sub_zero]
    have ht := (idempotent_trace_rank hz).symm
    rw [Matrix.trace_sub,Matrix.trace_one,Matrix.trace_add,idempotent_trace_rank hy.1.idempotent,
      idempotent_trace_rank hp.1.idempotent,hry,hr] at ht
    norm_num [Index,WindowIndex] at ht
    have he : 1-(Y+P)=0 := matrix_zero ht
    exact eq_sub_of_add_eq (sub_eq_zero.mp he).symm
  obtain ⟨hi,hr'⟩ := complement_rank hp.1.idempotent hr
  refine ⟨?_,hr'⟩
  by_cases hx : ∃ Y : M, IsMinimalCentralSectorProjection (carrier V) Y ∧ Y.rank = 2 ∧ Y ≠ P
  · obtain ⟨Y,hy,hry,hne⟩ := hx
    exact off Y hy hry hne ▸ hy
  have hf (a : Fin 4) : receive a P = P := by
    by_contra h
    exact hx ⟨_,minimal (branch_preserves V a) hp,(rank_preserved (windowBranch_unitary a) P).trans hr,h⟩
  have hw (p : Face) : face V p P = P := by
    by_contra h
    exact hx ⟨_,minimal (face_preserves V p) hp,(rank_preserved (w_unitary V p) P).trans hr,h⟩
  have hs : (1-P)ᴴ=1-P := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp.1.selfadjoint]
  have hm : IsCentralSectorProjection (carrier V) (1-P) := by
    refine ⟨(carrier V).sub_mem (carrier V).one_mem hp.1.mem,hs,hi,?_,?_⟩
    · intro e
      rw [e,Matrix.rank_zero] at hr'
      contradiction
    · exact fun Y hy => (Commute.one_left _).sub_left (hp.1.central Y hy)
  refine ⟨hm,?_⟩
  intro Z hz hZ
  obtain ⟨z,_,h⟩ := common_action V hs hi hr'
    (by intro a;rw [map_sub,map_one,hf a]) (by intro p;rw [map_sub,map_one,hw p]) Z hz.mem
  have he := hZ.symm.trans h
  have h0 : (z-1) • Z = 0 := by
    have hl : z • Z = Z := by
      calc
        z • Z = z • (Z * (1-P)) := by rw [hZ]
        _ = Z * Z := by rw [← Matrix.mul_smul,← he]
        _ = Z := hz.idempotent
    rw [sub_smul,one_smul,hl,sub_self]
  have hone := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hz.nonzero)
  exact he.trans (by rw [hone,one_smul])





end
end CarrierTypes
