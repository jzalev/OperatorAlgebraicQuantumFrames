module
public import ChallengeIV.IV2Sectors
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
structure IsCentralSectorProjection (A : StarSubalgebra ℂ (Operator ι))
    (P : Operator ι) : Prop where
  mem : P ∈ A
  selfadjoint : Pᴴ = P
  idempotent : P * P = P
  nonzero : P ≠ 0
  central : ∀ Y ∈ A, Commute P Y

/-- Minimality excludes proper nonzero central subprojections, while
allowing a sector to have any matrix size or representation multiplicity. -/
def IsMinimalCentralSectorProjection (A : StarSubalgebra ℂ (Operator ι))
    (P : Operator ι) : Prop :=
  IsCentralSectorProjection A P ∧
    ∀ Q, IsCentralSectorProjection A Q → Q * P = Q → Q = P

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

private theorem centralSector_mul {A : StarSubalgebra ℂ (Operator ι)}
    {P Q : (Operator ι)} (hP : IsCentralSectorProjection A P)
    (hQ : IsCentralSectorProjection A Q) (hne : P * Q ≠ 0) :
    IsCentralSectorProjection A (P * Q) := by
  have hc := hP.central Q hQ.mem
  refine ⟨A.mul_mem hP.mem hQ.mem, ?_, ?_, hne, ?_⟩
  · rw [Matrix.conjTranspose_mul, hP.selfadjoint, hQ.selfadjoint, ← hc.eq]
  · calc
      _ = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [← hc.eq]
      _ = P * Q := by rw [← mul_assoc P P Q, hP.idempotent, mul_assoc, hQ.idempotent]
  · intro X hX
    exact (hP.central X hX).mul_left (hQ.central X hX)

theorem distinctMinimalCentralSectors_mul_zero {A : StarSubalgebra ℂ (Operator ι)}
    {P Q : (Operator ι)} (hP : IsMinimalCentralSectorProjection A P)
    (hQ : IsMinimalCentralSectorProjection A Q) (hne : P ≠ Q) : P * Q = 0 := by
  by_contra hn
  have h := centralSector_mul hP.1 hQ.1 hn
  have hc := hP.1.central Q hQ.1.mem
  have hp : (P * Q) * P = P * Q := by rw [hc.eq, mul_assoc, hP.1.idempotent]
  have hq : (P * Q) * Q = P * Q := by rw [mul_assoc, hQ.1.idempotent]
  exact hne ((hP.2 _ h hp).symm.trans (hQ.2 _ h hq))

private theorem exists_minimalCentralSector_below (A : StarSubalgebra ℂ (Operator ι))
    (P : (Operator ι)) (hP : IsCentralSectorProjection A P) :
    ∃ Q : (Operator ι), IsMinimalCentralSectorProjection A Q ∧ Q * P = Q := by
  classical
  have H : ∃ n : ℕ, ∃ Q : (Operator ι),
      IsCentralSectorProjection A Q ∧ Q * P = Q ∧ Q.rank = n :=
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
      ((hQ.central T hT.mem).eq.trans hTQ) hne
  have hmin : Nat.find H ≤ T.rank :=
    Nat.find_min' H ⟨T, hT, hTP, rfl⟩
  omega

private theorem centralProjection_decomposes (A : StarSubalgebra ℂ (Operator ι))
    (P : (Operator ι)) (hmem : P ∈ A) (hself : Pᴴ = P) (hidem : P * P = P)
    (hcentral : ∀ X ∈ A, Commute P X) :
    ∃ sectors : Finset (Operator ι),
      (∀ Q ∈ sectors, IsMinimalCentralSectorProjection A Q ∧ Q * P = Q) ∧
      ∑ Q ∈ sectors, Q = P := by
  classical
  generalize hn : P.rank = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hz : P = 0
    · exact ⟨∅, by simp, by simp [hz]⟩
    obtain ⟨Q, hQ, hQP⟩ := exists_minimalCentralSector_below A P
      ⟨hmem, hself, hidem, hz, hcentral⟩
    let R := P - Q
    have hPQ := (hcentral Q hQ.1.mem).eq.trans hQP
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
    obtain ⟨sectors, hs, hsum⟩ := ih R.rank hlt R (sub_mem hmem hQ.1.mem)
      (by simp only [R, Matrix.conjTranspose_sub, hself, hQ.1.selfadjoint])
      hRR (fun X hX => (hcentral X hX).sub_left (hQ.1.central X hX)) rfl
    have hnew : Q ∉ sectors := by
      intro h
      have hq := (hs Q h).2
      rw [hQR] at hq
      exact hQ.1.nonzero hq.symm
    refine ⟨insert Q sectors, ?_, ?_⟩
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

/-- Every parent has a finite complete sector resolution. The membership
condition gives exhaustiveness independently of diagonal plaquettes. -/
theorem centralSectorResolution (A : StarSubalgebra ℂ (Operator ι)) :
    ∃ sectors : Finset (Operator ι),
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (A) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P * Q = 0) := by
  classical
  obtain ⟨sectors, hs, hsum⟩ := centralProjection_decomposes A 1 A.one_mem
    Matrix.conjTranspose_one (by simp) (fun X _ => Commute.one_left X)
  refine ⟨sectors, ?_, hsum, fun P hP Q hQ hne =>
    distinctMinimalCentralSectors_mul_zero (hs P hP).1 (hs Q hQ).1 hne⟩
  intro P
  refine ⟨fun h => (hs P h).1, fun h => ?_⟩
  by_contra hn
  have hzero : (∑ Q ∈ sectors, P * Q) = 0 := by
    apply Finset.sum_eq_zero
    intro Q hQ
    exact distinctMinimalCentralSectors_mul_zero h (hs Q hQ).1 (by
      intro he
      apply hn
      exact he.symm ▸ hQ)
  rw [← Finset.mul_sum, hsum, mul_one] at hzero
  exact h.1.nonzero hzero


end
end ChallengeIV
