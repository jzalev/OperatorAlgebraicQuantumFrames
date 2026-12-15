module
public import ParentDerivedFullCount
@[expose] public section

/-! Matrix representations of an arbitrary finite complex star algebra.
Same rank descent and corner argument as the parent-specific proof. -/
namespace ParentDerivedRepresentationGeneric
open ChallengeIV BoundaryV2 ParentDerivedQuadratic
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Projection (A : StarSubalgebra ℂ (Operator ι)) (P : (Operator ι)) : Prop where
  mem : P ∈ A
  selfadjoint : Pᴴ = P
  idempotent : P * P = P
  nonzero : P ≠ 0

def Atom (A : StarSubalgebra ℂ (Operator ι)) (P : (Operator ι)) : Prop :=
  Projection A P ∧ ∀ Q, Projection A Q → Q * P = Q → Q = P

omit [DecidableEq ι] in
theorem rev {P Q : (Operator ι)} (hp : Pᴴ=P) (hq : Qᴴ=Q)
    (he : P*Q=P) : Q*P=P := by
  have h := congrArg Matrix.conjTranspose he
  rwa [Matrix.conjTranspose_mul,hp,hq] at h

private theorem sectorProjection_rank_lt {P Q : (Operator ι)}
    (hQ : Q * Q = Q) (hQP : Q * P = Q) (hPQ : P * Q = Q) (hne : Q ≠ P) :
    Q.rank < P.rank := by
  have hle : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Q.mulVecLin x, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hPQ]
  have hproper : LinearMap.range Q.mulVecLin ≠ LinearMap.range P.mulVecLin := by
    intro heq
    apply hne
    have hmap : Q.mulVecLin = P.mulVecLin := by
      apply LinearMap.ext
      intro x
      have hx : P.mulVecLin x ∈ LinearMap.range Q.mulVecLin :=
        heq.symm ▸ LinearMap.mem_range_self _ x
      obtain ⟨y, hy⟩ := hx
      calc
        Q.mulVecLin x = Q.mulVecLin (P.mulVecLin x) := by
          rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hQP]
        _ = P.mulVecLin x := by
          rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hQ]
    exact Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply'] using hmap)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hproper)

private theorem atom_below (A : StarSubalgebra ℂ (Operator ι))
    (P : (Operator ι)) (hP : Projection A P) :
    ∃ Q : (Operator ι), Atom A Q ∧ Q * P = Q := by
  classical
  have H : ∃ n : ℕ, ∃ Q : (Operator ι),
      Projection A Q ∧ Q * P = Q ∧ Q.rank = n :=
    ⟨P.rank, P, hP, hP.idempotent, rfl⟩
  obtain ⟨Q, hQ, hQP, hRank⟩ := Nat.find_spec H
  refine ⟨Q, ⟨hQ, ?_⟩, hQP⟩
  intro T hT hTQ
  by_contra hne
  have hTP : T * P = T := by
    calc
      T * P = (T * Q) * P := by rw [hTQ]
      _ = T := by rw [mul_assoc, hQP, hTQ]
  have hlower : T.rank < Q.rank :=
    sectorProjection_rank_lt hT.idempotent hTQ
      (rev hT.selfadjoint hQ.selfadjoint hTQ) hne
  have hmin : Nat.find H ≤ T.rank :=
    Nat.find_min' H ⟨T, hT, hTP, rfl⟩
  omega

theorem decompose (A : StarSubalgebra ℂ (Operator ι))
    (P : (Operator ι)) (hmem : P ∈ A) (hself : Pᴴ = P) (hidem : P * P = P) :
    ∃ sectors : Finset (Operator ι),
      (∀ Q ∈ sectors, Atom A Q ∧ Q * P = Q) ∧
      (∑ Q ∈ sectors, Q = P) ∧
      (∀ Q ∈ sectors, ∀ T ∈ sectors, Q ≠ T → Q*T=0) := by
  classical
  generalize hn : P.rank = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hz : P = 0
    · exact ⟨∅, by simp, by simp [hz]⟩
    obtain ⟨Q, hQ, hQP⟩ := atom_below A P
      ⟨hmem, hself, hidem, hz⟩
    let R := P - Q
    have hPQ := rev hQ.1.selfadjoint hself hQP
    have hRP : R * P = R := by simp only [R, sub_mul, hidem, hQP]
    have hPR : P * R = R := by simp only [R, mul_sub, hidem, hPQ]
    have hRR : R * R = R := by
      simp only [R, sub_mul, mul_sub, hidem, hPQ, hQP, hQ.1.idempotent, sub_self, sub_zero]
    have hQR : Q * R = 0 := by simp only [R, mul_sub, hQP, hQ.1.idempotent, sub_self]
    have hne : R ≠ P := by
      intro h
      apply hQ.1.nonzero
      change P - Q = P at h
      exact sub_eq_self.mp h
    have hlt : R.rank < n := hn ▸ sectorProjection_rank_lt hRR hRP hPR hne
    obtain ⟨sectors, hs, hsum, horth⟩ := ih R.rank hlt R (sub_mem hmem hQ.1.mem)
      (by simp only [R, Matrix.conjTranspose_sub, hself, hQ.1.selfadjoint])
      hRR rfl
    have hnew : Q ∉ sectors := by
      intro h
      have hq := (hs Q h).2
      rw [hQR] at hq
      exact hQ.1.nonzero hq.symm
    refine ⟨insert Q sectors, ?_, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hQ, hQP⟩
      · obtain ⟨ht, hTR⟩ := hs T hT
        refine ⟨ht, ?_⟩
        calc
          T * P = (T * R) * P := by rw [hTR]
          _ = T := by rw [mul_assoc, hRP, hTR]
    · rw [Finset.sum_insert hnew, hsum]
      dsimp only [R]
      abel

    · have hzero (T : (Operator ι)) (ht : T ∈ sectors) : T*Q=0 ∧ Q*T=0 := by
        have hRQ : R * Q = 0 := by simp [R,sub_mul,hPQ,hQ.1.idempotent]
        have hTR := (hs _ ht).2
        have hTQ : T*Q=0 := by rw [← hTR,mul_assoc,hRQ,mul_zero]
        have hQT := congrArg Matrix.conjTranspose hTQ
        rw [Matrix.conjTranspose_mul,(hs _ ht).1.1.selfadjoint,hQ.1.selfadjoint,
          Matrix.conjTranspose_zero] at hQT
        exact ⟨hTQ,hQT⟩
      intro T ht U hu hne
      rcases Finset.mem_insert.mp ht with hT|ht1 <;> rcases Finset.mem_insert.mp hu with hU|hu1
      · exact False.elim (hne (hT.trans hU.symm))
      · rw [hT]; exact (hzero U hu1).2
      · rw [hU]; exact (hzero T ht1).1
      · exact horth T ht1 U hu1 hne

private theorem spectralProjection_mem_carrierAlgebra
    (A : (Operator ι)) (hA : A.IsHermitian) (level : ℝ) :
    hermitianSpectralProjector hA level ∈ StarAlgebra.adjoin ℂ ({A} : Set (Operator ι)) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ (Operator ι) hA.eigenvectorUnitary
  let f : Unit → ι → ℂ := fun _ i => (hA.eigenvalues i : ℂ)
  let S := StarAlgebra.adjoin ℂ ({A} : Set (Operator ι))
  have hdiag : φ (Matrix.diagonal (f ())) = A := hA.spectral_theorem.symm
  have hle : diagonalTestAlgebra f ≤ S.comap φ.toStarAlgHom := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨⟩, rfl⟩
    change φ (Matrix.diagonal (f ())) ∈ S
    rw [hdiag]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_singleton A)
  change φ (diagonalSpectralProjector hA.eigenvalues level) ∈ S
  by_cases h : ∃ i, hA.eigenvalues i = level
  · obtain ⟨i, hi⟩ := h
    have hP : diagonalSpectralProjector hA.eigenvalues level = diagonalJointSector f i := by
      rw [← hi, diagonalSpectralProjector, diagonalJointSector]
      congr 1
      funext j
      simp [f]
    rw [hP]
    exact hle (diagonalJointSector_mem f i)
  · have hP : diagonalSpectralProjector hA.eigenvalues level = 0 := by
      rw [diagonalSpectralProjector, ← Matrix.diagonal_zero]
      congr 1
      funext i
      exact ite_eq_right (fun hi => h ⟨i, hi⟩)
    rw [hP, map_zero]
    exact zero_mem S


theorem selfadj_scalar {A : StarSubalgebra ℂ (Operator ι)} {P Y : (Operator ι)}
    (hp : Atom A P) (hy : Y ∈ A) (hY : Y.IsHermitian) (hyP : Y*P=Y) :
    Y ∈ ℂ ∙ P := by
  have hPY : Commute P Y := (rev hY hp.1.selfadjoint hyP).trans hyP.symm
  have hm : StarAlgebra.adjoin ℂ ({Y} : Set (Operator ι)) ≤ A := by
    apply StarAlgebra.adjoin_le
    rintro X hx
    rwa [Set.mem_singleton_iff.mp hx]
  have hs := sectorChargeResolution hY hp.1.selfadjoint hp.1.idempotent hPY
  obtain ⟨q,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.1.trans_ne hp.1.nonzero)
  let Q := P * hermitianSpectralProjector hY q
  have hc : Projection A Q :=
    ⟨A.mul_mem hp.1.mem (hm (spectralProjection_mem_carrierAlgebra Y hY q)),
      (hs.2.1 q).1,(hs.2.1 q).2.1,hn⟩
  have hle : Q * P = Q := by
    have h : P*Q=Q := by unfold Q; rw [← mul_assoc,hp.1.idempotent]
    have he := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul,hp.1.selfadjoint,hc.selfadjoint] at he
  have he : Y * Q = (q : ℂ) • Q := (hs.2.1 q).2.2
  rw [hp.2 Q hc hle,hyP] at he
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem atom_scalar {A : StarSubalgebra ℂ (Operator ι)} {P X : (Operator ι)}
    (hp : Atom A P) (hx : X ∈ A) (hl : P*X=X) (hr : X*P=X) : X ∈ ℂ ∙ P := by
  have hs : Xᴴ ∈ A := star_mem hx
  have hst := congrArg Matrix.conjTranspose hl
  rw [Matrix.conjTranspose_mul,hp.1.selfadjoint] at hst
  have ha := selfadj_scalar hp (A.add_mem hx hs)
    (by simp [Matrix.IsHermitian,add_comm]) (by rw [add_mul,hr,hst])
  have hb := selfadj_scalar hp (A.smul_mem (A.sub_mem hx hs) Complex.I)
    (by simp [Matrix.IsHermitian,neg_smul,← smul_neg]) (by rw [smul_mul_assoc,sub_mul,hr,hst])
  have hd := (ℂ ∙ P).smul_mem (-Complex.I) hb
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hd
  have he := (ℂ ∙ P).add_mem ha hd
  rw [add_add_sub_cancel,← two_smul ℂ] at he
  simpa [smul_smul] using (ℂ ∙ P).smul_mem ((2:ℂ)⁻¹) he


variable {A : StarSubalgebra ℂ (Operator ι)} {P Q R X : Operator ι}
def Related (A : StarSubalgebra ℂ (Operator ι)) (P Q : (Operator ι)) : Prop :=
  ∃ U : (Operator ι), U ∈ A ∧ P*U=U ∧ U*Q=U ∧ U*Uᴴ=P ∧ Uᴴ*U=Q

theorem refle (hp : Atom A P) : Related A P P := by
  refine ⟨P,hp.1.mem,hp.1.idempotent,hp.1.idempotent,?_,?_⟩ <;>
    rw [hp.1.selfadjoint,hp.1.idempotent]

theorem Related.symm (h : Related A P Q) (hp : Atom A P) (hq : Atom A Q) : Related A Q P := by
  obtain ⟨U,hu,hl,hr,hu1,hu2⟩ := h
  refine ⟨Uᴴ,star_mem hu,?_,?_,?_,?_⟩
  · have he := congrArg Matrix.conjTranspose hr
    rwa [Matrix.conjTranspose_mul,hq.1.selfadjoint] at he
  · have he := congrArg Matrix.conjTranspose hl
    rwa [Matrix.conjTranspose_mul,hp.1.selfadjoint] at he
  · rw [Matrix.conjTranspose_conjTranspose,hu2]
  · rw [Matrix.conjTranspose_conjTranspose,hu1]

theorem Related.trans (h : Related A P Q) (g : Related A Q R) : Related A P R := by
  obtain ⟨U,hu,hl,hr,hu1,hu2⟩ := h
  obtain ⟨W,hw,hm,hn,hw1,hw2⟩ := g
  refine ⟨U*W,A.mul_mem hu hw,by rw [← mul_assoc,hl],by rw [mul_assoc,hn],?_,?_⟩
  · rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc W,hw1,← mul_assoc,hr,hu1]
  · rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Uᴴ,hu2,hm,hw2]

theorem scale {z : ℂ} (hn : X ≠ 0) (hq : Q*Q=Q) (hz : z • Q = Xᴴ*X) :
    ∃ c : ℂ, star c * c * z = 1 := by
  have h0 := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hn
  have hpos := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [← hz,Matrix.trace_smul,idempotent_trace_rank hq,smul_eq_mul] at h0 hpos
  have hr : Q.rank ≠ 0 := fun h => h0 (by simp [h])
  have hs : 0 < (Q.rank:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im] at hpos
  simp only [Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,zero_add] at hpos
  have hi : z.im = 0 := (mul_eq_zero.mp hpos.2.symm).resolve_right hs.ne'
  have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
  have hz0 : z ≠ 0 := fun h => h0 (by simp [h])
  have hz1 : z.re ≠ 0 := fun h => hz0 (by rw [← he,h,Complex.ofReal_zero])
  have hge : 0 ≤ z.re := nonneg_of_mul_nonneg_left hpos.1 hs
  refine ⟨((Real.sqrt z.re : ℂ)⁻¹),?_⟩
  have hsq : (Real.sqrt z.re : ℂ) * (Real.sqrt z.re : ℂ) = z := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hge,he]
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,hsq,inv_mul_cancel₀ hz0]

theorem related_of_corner (hp : Atom A P) (hq : Atom A Q)
    (hx : X ∈ A) (hne : P*X*Q ≠ 0) : Related A P Q := by
  let Y := P*X*Q
  have hy : Y ∈ A := A.mul_mem (A.mul_mem hp.1.mem hx) hq.1.mem
  have hl : P*Y=Y := by unfold Y; rw [← mul_assoc,← mul_assoc,hp.1.idempotent]
  have hr : Y*Q=Y := by unfold Y; rw [mul_assoc,hq.1.idempotent]
  have hl' := congrArg Matrix.conjTranspose hl
  have hr' := congrArg Matrix.conjTranspose hr
  rw [Matrix.conjTranspose_mul,hp.1.selfadjoint] at hl'
  rw [Matrix.conjTranspose_mul,hq.1.selfadjoint] at hr'
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar hq (A.mul_mem (show Yᴴ ∈ A from star_mem hy) hy)
      (by rw [← mul_assoc,hr']) (by rw [mul_assoc,hr]))
  obtain ⟨w,hw⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar hp (A.mul_mem hy (show Yᴴ ∈ A from star_mem hy))
      (by rw [← mul_assoc,hl]) (by rw [mul_assoc,hl']))
  have he : w • Y = z • Y := by
    calc
      _ = (w • P)*Y := by rw [smul_mul_assoc,hl]
      _ = Y*(z • Q) := by rw [hw,hz,mul_assoc]
      _ = _ := by rw [mul_smul_comm,hr]
  have heq := smul_left_injective ℂ (show Y ≠ 0 from hne) he
  subst w
  obtain ⟨c,hc⟩ := scale (show Y ≠ 0 from hne) hq.1.idempotent hz
  refine ⟨c • Y,A.smul_mem hy c,by rw [mul_smul_comm,hl],by rw [smul_mul_assoc,hr],?_,?_⟩
  · rw [Matrix.conjTranspose_smul,mul_smul_comm,smul_mul_assoc,← hw,
      smul_smul,smul_smul,hc,one_smul]
  · rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,← hz,
      smul_smul,smul_smul,hc,one_smul]


variable {O : Operator ι} {s : Finset (Operator ι)}
theorem connected (hp : IsMinimalCentralSectorProjection A P)
    (hs : ∀ Q ∈ s, Atom A Q ∧ Q*P=Q)
    (he : (∑ Q ∈ s, Q) = P)
    (ho : ∀ Q ∈ s, ∀ T ∈ s, Q ≠ T → Q*T=0)
    (hO : O ∈ s) : ∀ Q ∈ s, Related A Q O := by
  classical
  let t := s.filter fun Q => Related A Q O
  let R := ∑ Q ∈ t, Q
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have mt (Q : (Operator ι)) (hQ : Q ∈ s) : Q ∈ t ↔ Related A Q O := by
    simp [t,hQ]
  have hQt (Q : (Operator ι)) (hQ : Q ∈ t) : Q*R=Q := by
    unfold R
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem Q hQ]
    · exact (hs _ (hsub hQ)).1.1.idempotent
    · intro T hT ht
      exact ho Q (hsub hQ) T (hsub hT) (Ne.symm ht)
  have hr : Rᴴ = R := by
    unfold R
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hs _ (hsub hi)).1.1.selfadjoint
  have hrr : R*R=R := by
    change (∑ Q ∈ t, Q)*R=R
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hQt
  have hRP : R*P=R := by
    unfold R
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Q hQ => (hs _ (hsub hQ)).2
  have hn : R ≠ 0 := by
    intro hz
    have h := hQt O ((mt _ hO).mpr (refle (hs _ hO).1))
    rw [hz,mul_zero] at h
    exact (hs _ hO).1.1.nonzero h.symm
  have hh (X : (Operator ι)) (hx : X ∈ A) : X*R=R*(X*R) := by
    have hi : P*(X*R)=X*R := by
      rw [← mul_assoc,(hp.1.central _ hx).eq,mul_assoc,rev hr hp.1.selfadjoint hRP]
    apply hi.symm.trans
    conv_lhs => rw [← he]
    rw [Finset.sum_mul,show R*(X*R)=(∑ Q ∈ t, Q)*(X*R) from rfl,Finset.sum_mul]
    symm
    apply Finset.sum_subset hsub
    intro Q hQ hqt
    rw [← mul_assoc]
    unfold R
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro S hS
    by_contra hnz
    have hc := related_of_corner (hs _ hQ).1 (hs _ (hsub hS)).1 hx hnz
    exact hqt ((mt _ hQ).mpr (hc.trans ((mt _ (hsub hS)).mp hS)))
  have hc : IsCentralSectorProjection A R := by
    refine ⟨A.sum_mem fun Q hQ => (hs _ (hsub hQ)).1.1.mem,hr,hrr,hn,?_⟩
    intro X hx
    have h := congrArg Matrix.conjTranspose (hh Xᴴ (star_mem hx))
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hr,mul_assoc] at h
    exact h.trans (hh X hx).symm
  have hrp := hp.2 R hc hRP
  intro Q hQ
  apply (mt Q hQ).mp
  by_contra hqt
  have hz : Q*R=0 := by
    unfold R
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun T hT => ho Q hQ T (hsub hT) (fun h => hqt (h ▸ hT))
  rw [hrp,(hs _ hQ).2] at hz
  exact (hs _ hQ).1.1.nonzero hz

structure Units (A : StarSubalgebra ℂ (Operator ι)) (P : (Operator ι)) where
  s : Finset (Operator ι)
  O : (Operator ι)
  origin : O ∈ s
  atom : ∀ i : s, Atom A i.val
  le : ∀ i : s, i.val * P = i.val
  total : ∑ i : s, i.val = P
  orth : ∀ i j : s, i ≠ j → i.val * j.val = 0
  U : s → (Operator ι)
  mem : ∀ i, U i ∈ A
  left : ∀ i, i.val * U i = U i
  right : ∀ i, U i * O = U i
  front : ∀ i, U i * (U i)ᴴ = i.val
  back : ∀ i, (U i)ᴴ * U i = O

theorem units (hp : IsMinimalCentralSectorProjection A P) : Nonempty (Units A P) := by
  classical
  obtain ⟨t,hs,he,ho⟩ := decompose A P hp.1.mem hp.1.selfadjoint hp.1.idempotent
  obtain ⟨O,hO,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.1.nonzero)
  have h (i : t) := connected hp hs he ho hO i.val i.property
  unfold Related at h
  choose U hU using h
  refine ⟨⟨t,O,hO,fun i => (hs _ i.property).1,fun i => (hs _ i.property).2,?_,
    fun i j hne => ho _ i.property _ j.property (fun h => hne (Subtype.ext h)),
    U,fun i => (hU i).1,fun i => (hU i).2.1,fun i => (hU i).2.2.1,
    fun i => (hU i).2.2.2.1,fun i => (hU i).2.2.2.2⟩⟩
  exact (Finset.sum_attach t id).trans he


def block (A : StarSubalgebra ℂ (Operator ι)) (P : (Operator ι)) : Submodule ℂ (Operator ι) :=
  A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ P)

theorem positive_rank {X : (Operator ι)} (hX : Projection A X) : 0 < X.rank := by
  have h := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hX.nonzero
  rw [hX.selfadjoint,hX.idempotent,idempotent_trace_rank hX.idempotent] at h
  exact Nat.pos_of_ne_zero fun hz => h (by rw [hz,Nat.cast_zero])

namespace Units
variable (s : Units A P)
theorem base : Atom A s.O := s.atom ⟨s.O,s.origin⟩
theorem d_pos : 0 < s.s.card := Finset.card_pos.mpr ⟨s.O,s.origin⟩
theorem m_pos : 0 < s.O.rank := positive_rank s.base.1
theorem ranks (i : s.s) : i.val.rank = s.O.rank := by
  have he := Matrix.trace_mul_comm (s.U i) (s.U i)ᴴ
  rw [s.front,s.back,idempotent_trace_rank (s.atom i).1.idempotent,
    idempotent_trace_rank s.base.1.idempotent] at he
  exact_mod_cast he

theorem multiplicity (hp : P*P=P) : P.rank = s.s.card * s.O.rank := by
  have he := congrArg Matrix.trace s.total
  rw [Matrix.trace_sum,idempotent_trace_rank hp] at he
  have hi (i : s.s) : i.val.trace = (s.O.rank : ℂ) := by
    rw [idempotent_trace_rank (s.atom i).1.idempotent,s.ranks]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at he
  exact_mod_cast he.symm

theorem left_adj (i : s.s) : (s.U i)ᴴ * i.val = (s.U i)ᴴ := by
  have h := congrArg Matrix.conjTranspose (s.left i)
  rwa [Matrix.conjTranspose_mul,(s.atom i).1.selfadjoint] at h

theorem right_adj (i : s.s) : s.O * (s.U i)ᴴ = (s.U i)ᴴ := by
  have h := congrArg Matrix.conjTranspose (s.right i)
  rwa [Matrix.conjTranspose_mul,s.base.1.selfadjoint] at h

theorem zero_cross (i j : s.s) (hne : i ≠ j) : (s.U i)ᴴ * s.U j = 0 := by
  calc
    _ = ((s.U i)ᴴ * i.val) * (j.val * s.U j) := by rw [s.left_adj,s.left]
    _ = (s.U i)ᴴ * ((i.val*j.val)*s.U j) := by simp only [mul_assoc]
    _ = 0 := by rw [s.orth i j hne,zero_mul,mul_zero]

def e (i j : s.s) := s.U i * (s.U j)ᴴ

theorem e_mem (i j : s.s) : s.e i j ∈ A :=
  A.mul_mem (s.mem i) (show (s.U j)ᴴ ∈ A from star_mem (s.mem j))

theorem e_diag (i : s.s) : s.e i i = i.val := s.front i
theorem e_adj (i j : s.s) : (s.e i j)ᴴ = s.e j i := by
  rw [e,e,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem e_mul (i j k l : s.s) [DecidableEq s.s] :
    s.e i j * s.e k l = if j=k then s.e i l else 0 := by
  rw [e,e,mul_assoc,← mul_assoc (s.U j)ᴴ]
  split
  · rename_i h; subst k; rw [s.back,s.right_adj]; rfl
  · rename_i h; rw [s.zero_cross j k h,zero_mul,mul_zero]

theorem e_right (i j : s.s) : s.e i j * P = s.e i j := by
  have he : s.e i j * j.val = s.e i j := by rw [e,mul_assoc,s.left_adj]
  calc
    _ = s.e i j * (j.val*P) := by rw [← mul_assoc,he]
    _ = _ := by rw [s.le,he]

theorem e_coeff (i j : s.s) (X : (Operator ι)) (hx : X ∈ A) :
    ∃ z : ℂ, i.val * X * j.val = z • s.e i j := by
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar s.base (A.mul_mem (A.mul_mem (show (s.U i)ᴴ ∈ A from star_mem (s.mem i)) hx)
      (s.mem j)) (by rw [← mul_assoc,← mul_assoc,s.right_adj]) (by rw [mul_assoc,s.right]))
  refine ⟨z,?_⟩
  calc
    _ = s.U i * ((s.U i)ᴴ*X*s.U j) * (s.U j)ᴴ := by
      rw [← s.front i,← s.front j]; simp only [mul_assoc]
    _ = _ := by rw [← hz,mul_smul_comm,smul_mul_assoc,s.right]; rfl

theorem extract (i j k l : s.s) [DecidableEq s.s] :
    (s.U i)ᴴ * s.e k l * s.U j = if (k,l)=(i,j) then s.O else 0 := by
  rw [e,← mul_assoc,mul_assoc ((s.U i)ᴴ*s.U k)]
  by_cases hik : i=k
  · subst k
    rw [s.back]
    by_cases hlj : l=j
    · subst l; rw [s.back,s.base.1.idempotent,ite_eq_left rfl]
    · rw [s.zero_cross l j hlj,mul_zero,ite_eq_right (fun h => hlj (congrArg Prod.snd h))]
  · rw [s.zero_cross i k hik,zero_mul,ite_eq_right (fun h => hik (congrArg Prod.fst h.symm))]

theorem independent : LinearIndependent ℂ (fun a : s.s × s.s => s.e a.1 a.2) := by
  classical
  apply linearIndependent_iff'.mpr
  intro u w hw a ha
  have h := congrArg (fun X : (Operator ι) => (s.U a.1)ᴴ * X * s.U a.2) hw
  rw [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul,Finset.sum_eq_single_of_mem a ha] at h
  · rw [mul_smul_comm,smul_mul_assoc,s.extract,ite_eq_left rfl] at h
    exact (smul_eq_zero.mp h).resolve_right s.base.1.nonzero
  · intro b _ hne
    rw [mul_smul_comm,smul_mul_assoc,s.extract,ite_eq_right hne,smul_zero]

theorem span (hp : IsMinimalCentralSectorProjection A P) :
    Submodule.span ℂ (Set.range (fun a : s.s × s.s => s.e a.1 a.2)) = block A P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨s.e a.1 a.2,s.e_mem _ _,s.e_right _ _⟩
  · rintro _ ⟨X,hx,rfl⟩
    have h : X*P = P*X*P := by rw [(hp.1.central _ hx).eq,mul_assoc,hp.1.idempotent]
    have he : X*P = (∑ i : s.s, i.val)*X*(∑ i : s.s, i.val) := by rw [s.total,h]
    rw [LinearMap.mulRight_apply,he,Finset.sum_mul,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨z,hz⟩ := s.e_coeff i j X hx
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem block_size (hp : IsMinimalCentralSectorProjection A P) :
    Module.finrank ℂ (block A P) = s.s.card ^ 2 := by
  rw [← s.span hp,finrank_span_eq_card s.independent,Fintype.card_prod,Fintype.card_coe,sq]

end Units

theorem representation (hp : IsMinimalCentralSectorProjection A P) :
    ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ P.rank = d*m ∧
    Module.finrank ℂ (A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ P)) = d^2 := by
  obtain ⟨s⟩ := units hp
  exact ⟨s.s.card,s.O.rank,s.d_pos,s.m_pos,s.multiplicity hp.1.idempotent,s.block_size hp⟩

theorem scalar_iff (hp : IsMinimalCentralSectorProjection A P) :
    Module.finrank ℂ (A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ P)) = 1 ↔
    ∀ X ∈ A, ∃ z : ℂ, P*X = z • P := by
  have hle : ℂ ∙ P ≤ block A P := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨P,hp.1.mem,hp.1.idempotent⟩
  constructor
  · intro h X hx
    have he := Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton hp.1.nonzero).trans h.symm)
    have hm : X*P ∈ ℂ ∙ P := by rw [he]; exact ⟨X,hx,rfl⟩
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨z,((hp.1.central _ hx).eq).trans hz.symm⟩
  · intro h
    have he : block A P = ℂ ∙ P := by
      apply le_antisymm _ hle
      rintro _ ⟨X,hx,rfl⟩
      obtain ⟨z,hz⟩ := h X hx
      rw [LinearMap.mulRight_apply,← (hp.1.central _ hx).eq,hz]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    change Module.finrank ℂ (block A P) = 1
    rw [he,finrank_span_singleton hp.1.nonzero]



end
end ParentDerivedRepresentationGeneric

