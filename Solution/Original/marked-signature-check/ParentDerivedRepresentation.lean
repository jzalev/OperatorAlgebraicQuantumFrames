module
public import ParentDerivedFullCount
@[expose] public section

/-! A minimal *central* projection splits into orthogonal projections
minimal among all projections of the parent algebra. The rank descent and
spectral interpolation adapt CentralResolution and ParentDerivedFullRank. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

structure Projection (A : StarSubalgebra ℂ EndM) (P : EndM) : Prop where
  mem : P ∈ A
  selfadjoint : Pᴴ = P
  idempotent : P * P = P
  nonzero : P ≠ 0

def Atom (A : StarSubalgebra ℂ EndM) (P : EndM) : Prop :=
  Projection A P ∧ ∀ Q, Projection A Q → Q * P = Q → Q = P

theorem rev {P Q : EndM} (hp : Pᴴ=P) (hq : Qᴴ=Q)
    (he : P*Q=P) : Q*P=P := by
  have h := congrArg Matrix.conjTranspose he
  rwa [Matrix.conjTranspose_mul,hp,hq] at h

private theorem sectorProjection_rank_lt {P Q : EndM}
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

private theorem atom_below (A : StarSubalgebra ℂ EndM)
    (P : EndM) (hP : Projection A P) :
    ∃ Q : EndM, Atom A Q ∧ Q * P = Q := by
  classical
  have H : ∃ n : ℕ, ∃ Q : EndM,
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

theorem decompose (A : StarSubalgebra ℂ EndM)
    (P : EndM) (hmem : P ∈ A) (hself : Pᴴ = P) (hidem : P * P = P) :
    ∃ sectors : Finset EndM,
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

    · have hzero (T : EndM) (ht : T ∈ sectors) : T*Q=0 ∧ Q*T=0 := by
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
    (A : EndM) (hA : A.IsHermitian) (level : ℝ) :
    hermitianSpectralProjector hA level ∈ StarAlgebra.adjoin ℂ ({A} : Set EndM) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ EndM hA.eigenvectorUnitary
  let f : Unit → (Index × Index) → ℂ := fun _ i => (hA.eigenvalues i : ℂ)
  let S := StarAlgebra.adjoin ℂ ({A} : Set EndM)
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


theorem selfadj_scalar {A : StarSubalgebra ℂ EndM} {P Y : EndM}
    (hp : Atom A P) (hy : Y ∈ A) (hY : Y.IsHermitian) (hyP : Y*P=Y) :
    Y ∈ ℂ ∙ P := by
  have hPY : Commute P Y := (rev hY hp.1.selfadjoint hyP).trans hyP.symm
  have hm : StarAlgebra.adjoin ℂ ({Y} : Set EndM) ≤ A := by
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

theorem atom_scalar {A : StarSubalgebra ℂ EndM} {P X : EndM}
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



end
end ParentDerivedRepresentation

