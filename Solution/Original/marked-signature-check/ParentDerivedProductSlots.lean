module
public import ParentDerivedProductFixed
@[expose] public section
/-! Every product parent preserves the identity slot. Compression
to any Pauli slot is scalar, even when the slot itself is not invariant. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open ParentDerivedThree
variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)
theorem stable (i : F) (Y : EndM) (hy : Y ∈ actualSectorAlgebra (direction hu hv)) : holds i Y ∧ holds i Yᴴ := by
  rw [induced] at hy
  induction hy using StarAlgebra.adjoin_induction with
  | mem Z hZ =>
    obtain ⟨p,rfl⟩ := hZ
    have hA := faces hu hv p
    change holds i (barredUnitary (W (direction hu hv) p)) ∧ holds i (barredUnitary (W (direction hu hv) p))ᴴ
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

theorem compressed (i : F) (Y : EndM) (hy : Y ∈ actualSectorAlgebra (direction hu hv)) : S i * (Y * S i) ∈ ℂ ∙ S i := by
  have hi : S i ∈ line i := Submodule.subset_span ⟨0,by simp [Lzero]⟩
  have hh := (stable hu hv i _ hy).1 _ hi
  generalize Y * S i = Z at *
  induction hh using Submodule.span_induction with
  | mem T ht => obtain ⟨a,rfl⟩ := ht; exact self_compress a i
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul z _ _ ht => rw [mul_smul_comm]; exact Submodule.smul_mem _ z ht

theorem fixes (p : Face) :
    barredUnitary (W (direction hu hv) p) * S 0 = S 0 ∧ S 0 * barredUnitary (W (direction hu hv) p) = S 0 := by
  have he : twoSided 1 (W (direction hu hv) p)ᴴ * S 0 = twoSided (W (direction hu hv) p)ᴴ 1 * S 0 := by
    have hA := faces hu hv p
    obtain ⟨z,hz,hw⟩ := expand (small u p)ᴴ
    rw [hA,blocks_star,hz,hw,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc,smul_mul_assoc,right_slot];simp [χ]
  have hh : barredUnitary (W (direction hu hv) p) * S 0 = S 0 := by
    have hr : barredUnitary (W (direction hu hv) p) = twoSided (W (direction hu hv) p) 1 * twoSided 1 (W (direction hu hv) p)ᴴ := by
      rw [barredUnitary,twoSided_mul,mul_one,mul_one]
    rw [hr,mul_assoc,he,← mul_assoc,twoSided_mul,(w_unitary (direction hu hv) p).2,one_mul]
    simp [twoSided]
  have hs := congrArg Matrix.conjTranspose hh
  rw [Matrix.conjTranspose_mul,S_star] at hs
  refine ⟨hh,?_⟩
  calc
    _ = S 0 * (barredUnitary (W (direction hu hv) p))ᴴ * barredUnitary (W (direction hu hv) p) := by rw [hs]
    _ = _ := by rw [mul_assoc,(barredUnitary_unitary (w_unitary (direction hu hv) p)).1,mul_one]


theorem zero_slot :
    ParentDerivedScalar.T (direction hu hv) * S 0 = S 0 := by
  apply ParentDerivedScalar.contains
  intro p
  change (barredUnitary (W (direction hu hv) p)-1) * S 0 = 0
  rw [sub_mul,(fixes hu hv p).1,one_mul,sub_self]

theorem scalar_slot {Y : EndM} (hy : Y ∈ actualSectorAlgebra (direction hu hv))
    (i : F) (hc : Y * S i = S i * Y) (hd : Y * Y = Y) :
    Y * S i = 0 ∨ Y * S i = S i := by
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (compressed hu hv i _ hy)
  rw [← mul_assoc,← hc,mul_assoc,S_idem] at hz
  by_cases h : Y * S i = 0
  · exact Or.inl h
  have ht : z • (Y * S i) = Y * S i := by rw [← mul_smul_comm,hz,← mul_assoc,hd]
  have h1 := smul_left_injective ℂ h (ht.trans (one_smul ℂ _).symm)
  rw [h1,one_smul] at hz
  exact Or.inr hz.symm




end
end ParentDerivedProduct

