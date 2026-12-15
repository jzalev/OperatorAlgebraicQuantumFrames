module
public import ParentDerivedOppositeSlots
@[expose] public section
/-! The rank two ranges are all the minimal central sectors. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 14000

local notation "R" => ParentDerivedCycle.T

theorem axis_action (a : F × Bool) (b : F) :
    move (R b) * P a = χ a.1 b • P a := by
  have ht : move (R b) * Q a.2 = Q a.2 * move (R b) := by
    simp only [Q,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one,HT]
  rw [P,← mul_assoc,ht,mul_assoc,← map_mul,TS,map_smul,mul_smul_comm]

theorem sign_action (a : F × Bool) : H * P a = sign a.2 • P a := by
  rw [P,← mul_assoc,QH,smul_mul_assoc]

theorem scalar_side {Y X : EndM} (hy : Yᴴ = Y) (hs : Xᴴ = X) {z : ℂ} (hz : star z = z)
    (he : X * Y = z • Y) : ScalarAction Y X := by
  refine ⟨z,he,?_⟩
  have h := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hy,hs,hz] at h
  exact h

theorem eigen (a : F × Bool) (p : Face) : ScalarAction (P a) (barredUnitary (W V p)) := by
  obtain ⟨b,h⟩ := acts p
  have hs : (move (R b))ᴴ = move (R b) :=
    (map_star move (R b)).symm.trans (congrArg move (T_star b))
  rcases h with h|h
  · rw [h]
    exact scalar_side (beta a) hs (χ_star _ _) (axis_action a b)
  · rw [h]
    have ht : (H*move (R b))ᴴ = H*move (R b) := by
      rw [Matrix.conjTranspose_mul,H_star,hs,HT]
    apply scalar_side (beta a) ht (z:=χ a.1 b * sign a.2)
    · rw [star_mul,χ_star,show star (sign a.2) = sign a.2 by unfold sign;split <;> simp,mul_comm]
    · rw [mul_assoc,axis_action,mul_smul_comm,sign_action,smul_smul]

theorem all_scalar (a : F × Bool) (X : EndM) (hx : X ∈ A) : ScalarAction (P a) X := by
  unfold A at hx
  rw [← quadratic_eq_actual] at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem X hX =>
    rcases hX with (⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
    · change ScalarAction (P a) (twoSided (faceLeftGram V p) 1)
      rw [scalar_gram]
      exact ⟨8,by simp [twoSided,Matrix.smul_kronecker],by simp [twoSided,Matrix.smul_kronecker]⟩
    · change ScalarAction (P a) (twoSided 1 (faceLeftGram V p))
      rw [scalar_gram]
      exact ⟨8,by simp [twoSided,Matrix.kronecker_smul],by simp [twoSided,Matrix.kronecker_smul]⟩
    · exact eigen a p
  | algebraMap r =>
    exact ⟨r,by simp [Algebra.algebraMap_eq_smul_one],by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z+w,by rw [Matrix.add_mul,hz,hw,add_smul],by rw [Matrix.mul_add,hz',hw',add_smul]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z*w,by rw [Matrix.mul_assoc,hw,Matrix.mul_smul,hz,smul_smul,mul_comm z w],
      by rw [← Matrix.mul_assoc,hz',Matrix.smul_mul,hw',smul_smul]⟩
  | star X _ hX =>
    obtain ⟨z,hz,hz'⟩ := hX
    have aux (A B : EndM) (he : A*B = z • P a) : Bᴴ*Aᴴ = star z • P a := by
      rw [← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_smul,beta]
    exact ⟨star z,by change Xᴴ * P a = _; simpa only [beta] using aux _ _ hz',
      by change P a * Xᴴ = _; simpa only [beta] using aux _ _ hz⟩


theorem minimal (a : F × Bool) : IsMinimalCentralSectorProjection A (P a) :=
  scalar_minimal (inA a) (beta a) (PPid a) (nonzero a) (all_scalar a)

theorem exact_minimals (X : EndM) :
    IsMinimalCentralSectorProjection A X ↔ X ∈ Set.range P := by
  constructor
  · intro hx
    by_contra hn
    have h : X * (∑ i : F × Bool, P i) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      exact distinctMinimalCentralSectors_mul_zero hx (minimal i) (fun e => hn ⟨i,e.symm⟩)
    rw [total,mul_one] at h
    exact hx.1.nonzero h
  · rintro ⟨i,rfl⟩
    exact minimal i

theorem type (a : F × Bool) : TypeOf V (P a) 1 2 := by
  have h := (ParentDerivedRepresentationGeneric.scalar_iff (minimal a)).mpr (by
    intro X hx
    obtain ⟨z,_,he⟩ := all_scalar a X hx
    exact ⟨z,he⟩)
  have he : degree V (P a) = 1 := by
    rw [degree,show Module.finrank ℂ (block A (P a)) = 1 from h,Nat.sqrt_one]
  have hm := (represented (V:=V) (minimal a)).1.2.2.1
  rw [he,one_mul,rankP] at hm
  exact (determined (minimal a) _ _).mpr ⟨he.symm,hm⟩



end
end ParentDerivedOpposite

