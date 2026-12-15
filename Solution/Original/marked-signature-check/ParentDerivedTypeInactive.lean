module
public import ParentDerivedTypeCounts
public import ParentDerivedScalarFixed
@[expose] public section

/-! Simultaneous left and right multiplication agree on any inactive
summand, forcing the represented simple algebra there to be one-dimensional. -/
namespace ParentDerivedTypeCounts
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

open ParentDerivedFullCarrier ParentDerivedFullWords
open scoped ComplexOrder
variable {V : U4} {P : EndM}

theorem inactive_fixed (hp : Inactive V P) (p : Face) :
    barredUnitary (W V p) * P = P ∧ P * barredUnitary (W V p) = P := by
  have hr : P * (barredUnitary (W V p)-1) = 0 := hp.2 p
  rw [mul_sub,mul_one,sub_eq_zero] at hr
  exact ⟨((hp.1.1.central _ (w_mem V p)).eq.symm.trans hr),hr⟩

theorem coincide (hp : Inactive V P) (p : Face) :
    twoSided (faceLeftGram V p) 1 * P = twoSided 1 (faceLeftGram V p) * P := by
  have ht : ParentDerivedScalar.T V * P = P :=
    ParentDerivedScalar.contains V P fun q =>
      ((hp.1.1.central _ (faceD_mem V q)).eq.symm.trans (hp.2 q))
  have hx (X : M) : Commute (W V p) (act P X) :=
    ((ParentDerivedScalar.physical_fixed V (act P X)).mp
      (by rw [← act_composition,ht])) p
  have hg (X : M) : Commute (faceLeftGram V p) (act P X) := by
    have h : (W V p)ᴴ * act P X = act P X * (W V p)ᴴ := by
      calc
        _ = (W V p)ᴴ * act P X * (W V p * (W V p)ᴴ) := by rw [(w_unitary V p).2,mul_one]
        _ = (W V p)ᴴ * (act P X * W V p) * (W V p)ᴴ := by simp only [mul_assoc]
        _ = _ := by rw [← (hx X).eq,← mul_assoc,(w_unitary V p).1,one_mul]
    have he : faceLeftGram V p = (8:ℂ) • (1:M) - (W V p)ᴴ.trace • W V p -
        (W V p).trace • (W V p)ᴴ := gram_formula V _ _
    rw [he]
    exact (((Commute.one_left _).smul_left _).sub_left ((hx X).smul_left _)).sub_left
      ((show Commute (W V p)ᴴ (act P X) from h).smul_left _)
  ext ⟨i,j⟩ k
  rw [← act_matrix_unit_entry (twoSided (faceLeftGram V p) 1 * P) k i j,
    ← act_matrix_unit_entry (twoSided 1 (faceLeftGram V p) * P) k i j,
    act_composition,act_composition,act_twoSided,act_twoSided,mul_one,one_mul]
  rw [(hg _).eq]

theorem central_left (hp : Inactive V P) (p : Face) :
    twoSided (faceLeftGram V p) 1 * P ∈ centre V := by
  let L := twoSided (faceLeftGram V p) 1
  let R := twoSided 1 (faceLeftGram V p)
  have hm : L ∈ actualSectorAlgebra V := (both (Generated.gram p)).1
  have hl : P * L = L * P := (hp.1.1.central _ hm).eq
  have hr : L*P = R*P := coincide hp p
  have hs : (L * P)ᴴ = L * P := by
    rw [Matrix.conjTranspose_mul,hp.1.1.selfadjoint,show Lᴴ = L by
      rw [show L=twoSided (faceLeftGram V p) 1 from rfl,twoSided_adjoint,
        show (faceLeftGram V p)ᴴ=faceLeftGram V p from (faceLeftGram_positive V p).isHermitian,
        Matrix.conjTranspose_one],hl]
  have gen : ∀ Y ∈ generators V, Commute (L*P) Y := by
    rintro Y ((⟨q,rfl⟩|⟨q,rfl⟩)|⟨q,rfl⟩)
    · rw [hr]
      exact Commute.mul_left (by unfold R Commute SemiconjBy; simp [twoSided_mul])
        (hp.1.1.central _ (both (Generated.gram q)).1)
    · exact Commute.mul_left (by unfold L Commute SemiconjBy; simp [twoSided_mul])
        (hp.1.1.central _ (both (Generated.gram q)).2)
    · unfold Commute SemiconjBy
      rw [mul_assoc,(inactive_fixed hp q).2,← hl,← mul_assoc,(inactive_fixed hp q).1]
  refine (exact_centre V (L*P)).mpr ⟨(actualSectorAlgebra V).mul_mem hm hp.1.1.mem,?_⟩
  apply (commutant V _).mp
  apply (finite_test V _).mpr
  rintro X (h|⟨Y,h,rfl⟩)
  · exact gen X h
  · have he := congrArg Matrix.conjTranspose (gen Y h).eq
    rw [Matrix.conjTranspose_mul (L*P) Y,Matrix.conjTranspose_mul Y (L*P),hs] at he
    exact he.symm

theorem scalar_action (hp : Inactive V P) :
    ∀ Y ∈ actualSectorAlgebra V, ScalarAction P Y := by
  have hs := hp.1.1.selfadjoint
  have both_sides (p : Face) :
      ScalarAction P (twoSided (faceLeftGram V p) 1) ∧
      ScalarAction P (twoSided 1 (faceLeftGram V p)) := by
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar hp.1 (central_left hp p))
    rw [mul_assoc,hp.1.1.idempotent] at hz
    have hr := hz.trans (coincide hp p)
    exact ⟨⟨z,hz.symm,(hp.1.1.central _ (both (Generated.gram p)).1).eq.trans hz.symm⟩,
      ⟨z,hr.symm,(hp.1.1.central _ (both (Generated.gram p)).2).eq.trans hr.symm⟩⟩
  intro Y hY
  rw [← quadratic_eq_actual] at hY
  unfold quadraticAlgebra at hY
  induction hY using StarAlgebra.adjoin_induction with
  | mem X h =>
    rcases h with (⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
    · exact (both_sides p).1
    · exact (both_sides p).2
    · exact ⟨1,by rw [one_smul];exact (inactive_fixed hp p).1,
        by rw [one_smul];exact (inactive_fixed hp p).2⟩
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
    have aux (A B : EndM) (he : A*B = z • P) : Bᴴ*Aᴴ = star z • P := by
      rw [← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_smul,hs]
    exact ⟨star z,by change Xᴴ * P = _; simpa only [hs] using aux _ _ hz',
      by change P * Xᴴ = _; simpa only [hs] using aux _ _ hz⟩


theorem inactive_degree (hp : Inactive V P) : degree V P = 1 := by
  have hb : block (actualSectorAlgebra V) P = ℂ ∙ P := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      obtain ⟨z,hz,_⟩ := scalar_action hp _ hX
      exact Submodule.mem_span_singleton.mpr ⟨z,hz.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨P,hp.1.1.mem,hp.1.1.idempotent⟩
  rw [degree,hb,finrank_span_singleton hp.1.1.nonzero,Nat.sqrt_one]

theorem all_active_of_degree (V : U4) (d m : ℕ) (hd : 1 < d) :
    activeCount V d m = allCount V d m := by
  rw [← active_exact,← all_exact]
  apply congrArg Set.ncard
  refine Set.ext fun P => ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hp,ht⟩
  refine ⟨⟨hp,?_⟩,ht⟩
  by_contra! h
  have he := ((determined hp d m).mp ht).1.trans (inactive_degree ⟨hp,h⟩)
  omega




end
end ParentDerivedTypeCounts

