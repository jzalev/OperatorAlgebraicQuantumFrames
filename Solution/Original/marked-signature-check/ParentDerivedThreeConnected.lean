module
public import ParentDerivedThreeAtoms
public import ParentDerivedTypeInactive
@[expose] public section

/-! The identity slot is fixed. Every spatial slot is linked to each
other spatial slot by a commutator in the actual algebra. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem fixes (p : Face) :
    barredUnitary (W V p) * S 0 = S 0 ∧ S 0 * barredUnitary (W V p) = S 0 := by
  have he : twoSided 1 (W V p)ᴴ * S 0 = twoSided (W V p)ᴴ 1 * S 0 := by
    obtain ⟨A,hA⟩ := identical p
    obtain ⟨z,hz,hw⟩ := expand Aᴴ
    rw [hA,blocks_star,hz,hw,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc,smul_mul_assoc,right_slot];simp [χ]
  have hh : barredUnitary (W V p) * S 0 = S 0 := by
    have hr : barredUnitary (W V p) = twoSided (W V p) 1 * twoSided 1 (W V p)ᴴ := by
      rw [barredUnitary,twoSided_mul,mul_one,mul_one]
    rw [hr,mul_assoc,he,← mul_assoc,twoSided_mul,(w_unitary V p).2,one_mul]
    simp [twoSided]
  have hs := congrArg Matrix.conjTranspose hh
  rw [Matrix.conjTranspose_mul,S_star] at hs
  refine ⟨hh,?_⟩
  calc
    _ = S 0 * (barredUnitary (W V p))ᴴ * barredUnitary (W V p) := by rw [hs]
    _ = _ := by rw [mul_assoc,(barredUnitary_unitary (w_unitary V p)).1,mul_one]

theorem zero_minimal : IsMinimalCentralSectorProjection B0 (S 0) := by
  have hn : B0 ≤ StarSubalgebra.centralizer ℂ ({S 0}:Set EndM) := by
    rw [induced]
    apply StarAlgebra.adjoin_le
    rintro _ ⟨p,rfl⟩
    change barredUnitary (W V p) ∈ StarSubalgebra.centralizer ℂ ({S 0} : Set EndM)
    rw [StarSubalgebra.mem_centralizer_iff]
    intro Z hZ
    obtain rfl : Z = S 0 := hZ
    have he := (fixes p).2.trans (fixes p).1.symm
    exact ⟨he,by rw [Matrix.star_eq_conjTranspose,S_star];exact he⟩
  refine ⟨⟨s_mem 0,S_star 0,S_idem 0,S_nonzero 0,?_⟩,?_⟩
  · intro X hX
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hn hX) _ (Set.mem_singleton _)).1
  · intro X hX
    exact (atom 0).2 X ⟨hX.mem,hX.selfadjoint,hX.idempotent,hX.nonzero⟩

theorem silent : Inactive V (S 0) := by
  refine ⟨zero_minimal,fun p => ?_⟩
  change S 0 * (barredUnitary (W V p)-1)=0
  rw [mul_sub,(fixes p).2,mul_one,sub_self]

def spatial := 1 - S 0
theorem ds : spatialᴴ = spatial := by
  rw [spatial,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,S_star]
theorem dd : spatial * spatial = spatial := by
  simp [spatial,sub_mul,mul_sub,S_idem]
theorem rank : spatial.rank = 12 := by
  have hh : spatial.trace = (12:ℂ) := by
    rw [spatial,Matrix.trace_sub,S_trace]
    norm_num [Matrix.trace_one,Index,WindowIndex]
  exact_mod_cast (idempotent_trace_rank dd).symm.trans hh

theorem hit (i : F) (h : i ≠ 0) : spatial * S i = S i := by
  rw [spatial,sub_mul,one_mul,S_mul,ite_eq_right (Ne.symm h),sub_zero]

theorem connection (i j : F) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    ∃ U ∈ B0, Uᴴ * U = S i ∧ U * Uᴴ = S j := by
  let a := pauliProductLabel i j
  have ht : ∀ i j : F, i ≠ 0 → j ≠ 0 → i ≠ j →
      pauliProductLabel i j ≠ 0 ∧ i ≠ pauliProductLabel i j ∧
      pauliProductLabel (pauliProductLabel i j) j = i := by decide
  obtain ⟨h1,h2,h3⟩ := ht i j hi hj hne
  have hc : χ i a = -1 := by simp [χ,a,hi,h1,h2]
  have hm : L a * S i ∈ B0 := by
    have h := B0.mul_mem (C_mem a) (s_mem i)
    rw [C,sub_mul,right_slot,hc,neg_one_smul,sub_neg_eq_add,← two_smul ℂ] at h
    simpa only [smul_smul,inv_mul_cancel₀ (two_ne_zero : (2:ℂ)≠0),one_smul]
      using B0.smul_mem h ((2:ℂ)⁻¹)
  have he : S j * L a = L a * S i := (moved a j).trans (by rw [show pauliProductLabel a j = i from h3])
  refine ⟨L a * S i,hm,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Lstar,S_star,mul_assoc,← mul_assoc (L a),LL,one_mul,S_idem]
  · rw [← he,Matrix.conjTranspose_mul,Lstar,S_star,mul_assoc,← mul_assoc (L a),LL,one_mul,S_idem]

theorem spatial_minimal : IsMinimalCentralSectorProjection B0 spatial := by
  have dn : spatial ≠ 0 := by intro h;have he := rank;rw [h,Matrix.rank_zero] at he;contradiction
  refine ⟨⟨B0.sub_mem B0.one_mem (s_mem 0),ds,dd,dn,
    fun Y hy => (Commute.one_left Y).sub_left (zero_minimal.1.central Y hy)⟩,?_⟩
  intro Q hQ hsub
  have h0 : Q * S 0 = 0 := by
    have h := hsub
    rw [spatial,mul_sub,mul_one] at h
    exact sub_eq_self.mp h
  have hh : (∑ i : F, Q * S i) ≠ 0 := by
    rw [← Finset.mul_sum,S_complete,mul_one]
    exact hQ.nonzero
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have hi0 : i ≠ 0 := by intro he; exact hi (he.symm ▸ h0)
  have he := (hQ.central _ (s_mem i)).eq
  have hqi : Q * S i = S i := by
    refine (atom i).2 _ ⟨B0.mul_mem hQ.mem (s_mem i),?_,?_,hi⟩ ?_
    · rw [Matrix.conjTranspose_mul,S_star,hQ.selfadjoint,he]
    · rw [mul_assoc,← mul_assoc (S i),← he,mul_assoc Q,S_idem,← mul_assoc,hQ.idempotent]
    · rw [mul_assoc,S_idem]
  have hall (j : F) (hj : j ≠ 0) : Q * S j = S j := by
    by_cases h : i = j
    · exact h ▸ hqi
    obtain ⟨U,hu,h1,h2⟩ := connection i j hi0 hj h
    have h3 : Q * S j * S j = S j * S j := by
      rw [← h2]
      calc
        _ = U * (Q * (Uᴴ*U)) * Uᴴ := by rw [← mul_assoc Q,(hQ.central _ hu).eq];simp only [mul_assoc]
        _ = _ := by rw [h1,hqi,← h1];simp only [mul_assoc]
    rwa [mul_assoc,S_idem] at h3
  have hsum : Q * spatial = spatial := by
    have hs : spatial = S 1 + S 2 + S 3 := by
      have h := S_complete
      rw [Fin.sum_univ_four] at h
      unfold spatial
      rw [← h]
      abel
    rw [hs,mul_add,mul_add,hall 1 (by decide),hall 2 (by decide),hall 3 (by decide)]
  exact hsub.symm.trans hsum




end
end ParentDerivedThree

