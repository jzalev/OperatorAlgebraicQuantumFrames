module
public import PartV3SeparableTransfer
@[expose] public section

/-! Dimension-independent version of the pure-source classification.
The coefficient operator is arbitrary on a finite source occurrence space.
These are algebraic criteria; identifying that space with the actual source
occurrences remains a separate application theorem. The proof generalizes
PartVEntangledCarriers and PartVPureSource without a four-dimensional bound. -/
namespace PartV3PureSource
open BoundaryV2 PartVPositiveTensor PartVLocalRecord
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coefficient (π : Equiv.Perm ι) (a : ι → ℂ) : Operator ι :=
  fun i j => if j=π i then a i else 0

def paired (π : Equiv.Perm ι) (a : ι → ℂ) : Operator (ι × ι) :=
  rawOuter (coefficient π a) (coefficient π a)

theorem paired_entry (π : Equiv.Perm ι) (a : ι → ℂ) (i j k l : ι) :
    paired π a (i,j) (k,l) =
      if j=π i ∧ l=π k then a i * star (a k) else 0 := by
  by_cases h : j=π i <;> by_cases g : l=π k <;>
    simp [paired,rawOuter,Matrix.vecMulVec_apply,vec,coefficient,h,g]

theorem paired_positive (π : Equiv.Perm ι) (a : ι → ℂ) :
    (paired π a).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

theorem paired_rank (π : Equiv.Perm ι) (a : ι → ℂ)
    (ha : ∃ i, a i≠0) : (paired π a).rank=1 := by
  have hle := Matrix.rank_vecMulVec_le (vec (coefficient π a))
    (star (vec (coefficient π a)))
  change (paired π a).rank ≤ 1 at hle
  have hn : (paired π a).rank≠0 := by
    intro hz
    have h0 := Module.finrank_zero_iff.mp hz
    have hm : (paired π a).mulVecLin=0 :=
      LinearMap.range_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h0)
    have he : paired π a=0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero,Matrix.toLin'_apply'] using hm
    obtain ⟨i,hi⟩ := ha
    have hx := congrArg (fun R => R (i,π i) (i,π i)) he
    rw [paired_entry,ite_eq_left ⟨rfl,rfl⟩,Matrix.zero_apply] at hx
    exact mul_ne_zero hi (star_ne_zero.mpr hi) hx
  omega

def leftMarginal (ρ : Operator (ι × ι)) : Operator ι :=
  fun i k => ∑ j : ι, ρ (i,j) (k,j)

theorem paired_marginal (π : Equiv.Perm ι) (a : ι → ℂ) :
    leftMarginal (paired π a) = Matrix.diagonal fun i => a i * star (a i) := by
  ext i k
  simp only [leftMarginal,paired_entry,Matrix.diagonal_apply]
  by_cases h : i=k
  · subst k
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hj => h (π.injective (hj.1.symm.trans hj.2)))

theorem paired_marginal_rank (π : Equiv.Perm ι) (a : ι → ℂ) :
    (leftMarginal (paired π a)).rank = Fintype.card {i : ι // a i≠0} := by
  rw [paired_marginal,Matrix.rank_diagonal]
  simp

theorem paired_not_separable (π : Equiv.Perm ι) (a : ι → ℂ)
    (i j : ι) (hij : i≠j) (hi : a i≠0) (hj : a j≠0) :
    ¬ Separable (paired π a) := by
  intro h
  have hp := separable_partialTranspose h
  have hd : partialTranspose (paired π a) (i,π j) (i,π j)=0 := by
    change paired π a (i,π j) (i,π j)=0
    rw [paired_entry]
    exact ite_eq_right (fun he => hij (π.injective he.1).symm)
  have hz := positive_zero_column hp (i,π j) hd (j,π i)
  change paired π a (j,π j) (i,π i)=0 at hz
  rw [paired_entry,ite_eq_left ⟨rfl,rfl⟩] at hz
  exact mul_ne_zero hj (star_ne_zero.mpr hi) hz

theorem paired_single (π : Equiv.Perm ι) (i : ι) (z : ℂ) :
    paired π (Pi.single i z) =
      Matrix.vecMulVec (Pi.single i z) (star (Pi.single i z)) ⊗ₖ
      Matrix.vecMulVec (Pi.single (π i) (1:ℂ)) (star (Pi.single (π i) (1:ℂ))) := by
  ext ⟨j,k⟩ ⟨l,m⟩
  rw [paired_entry]
  by_cases hj : j=i <;> by_cases hl : l=i <;>
    by_cases hk : k=π i <;> by_cases hm : m=π i <;>
    simp [Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,hj,hl,hk,hm]

theorem paired_separable_iff (π : Equiv.Perm ι) (a : ι → ℂ) :
    Separable (paired π a) ↔ ∀ i j, a i≠0 → a j≠0 → i=j := by
  constructor
  · intro h i j hi hj
    by_contra hij
    exact paired_not_separable π a i j hij hi hj h
  · intro h
    by_cases hz : ∀ i, a i=0
    · have ha : a=0 := funext hz
      have hc : coefficient π (0:ι → ℂ)=0 := by
        ext i j
        simp [coefficient]
      refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
      simp [ha,paired,hc,rawOuter]
      rfl
    · push Not at hz
      obtain ⟨i,hi⟩ := hz
      have ha : a=Pi.single i (a i) := by
        funext j
        by_cases hj : j=i
        · subst j; simp
        · have hzj : a j=0 := by
            by_contra hn
            exact hj (h j i hn hi)
          simp [hj,hzj]
      rw [ha,paired_single]
      refine ⟨1,(fun _ => Matrix.vecMulVec (Pi.single i (a i))
          (star (Pi.single i (a i)))),
        (fun _ => Matrix.vecMulVec (Pi.single (π i) (1:ℂ))
          (star (Pi.single (π i) (1:ℂ)))),?_,?_⟩
      · exact fun _ => ⟨Matrix.posSemidef_vecMulVec_self_star _,
          Matrix.posSemidef_vecMulVec_self_star _⟩
      · simp

theorem selected_partner (π : Equiv.Perm ι) (a : ι → ℂ) (μ : ι) :
    prefixSupport μ * paired π a * prefixSupport μ =
      Matrix.single μ μ (a μ * star (a μ)) ⊗ₖ
        Matrix.single (π μ) (π μ) (1:ℂ) := by
  rw [corner_formula]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kroneckerMap_apply,suffix,Matrix.submatrix_apply,paired_entry]
  by_cases hi : i=μ <;> by_cases hk : k=μ <;>
    simp [Matrix.single_apply,hi,hk] <;> aesop

theorem factor_actions_commute (A B : Operator ι) :
    (A ⊗ₖ (1:Operator ι)) * ((1:Operator ι) ⊗ₖ B) =
      ((1:Operator ι) ⊗ₖ B) * (A ⊗ₖ (1:Operator ι)) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

theorem separable_local (P Q : Operator ι) {ρ : Operator (ι × ι)}
    (hρ : Separable ρ) : Separable (adjointAction (P ⊗ₖ Q) ρ) := by
  obtain ⟨n,A,B,h,rfl⟩ := hρ
  refine ⟨n,(fun i => adjointAction P (A i)),(fun i => adjointAction Q (B i)),?_,?_⟩
  · intro i
    constructor
    · simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
        (h i).1.conjTranspose_mul_mul_same Pᴴ
    · simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
        (h i).2.conjTranspose_mul_mul_same Qᴴ
  · simp only [adjointAction,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]

theorem outer_twoSided (P Q A : Operator ι) :
    adjointAction (twoSided P Q) (rawOuter A A)=rawOuter (P*A*Q) (P*A*Q) := by
  rw [adjointAction,outer_left,outer_right,act_twoSided]

theorem separable_twoSided (P Q : (Operator ι)ˣ) (A : Operator ι) :
    Separable (rawOuter ((P:Operator ι)*A*(Q:Operator ι))
      ((P:Operator ι)*A*(Q:Operator ι))) ↔ Separable (rawOuter A A) := by
  constructor
  · intro h
    have ht := separable_local ((↑(P⁻¹)):Operator ι) ((↑(Q⁻¹)):Operator ι)ᵀ h
    change Separable (adjointAction (twoSided (↑(P⁻¹)) (↑(Q⁻¹)))
      (rawOuter ((P:Operator ι)*A*(Q:Operator ι))
        ((P:Operator ι)*A*(Q:Operator ι)))) at ht
    rw [outer_twoSided] at ht
    have hi : ((↑(P⁻¹)):Operator ι)*((P:Operator ι)*A*(Q:Operator ι))*
        ((↑(Q⁻¹)):Operator ι)=A := by
      calc
        _ = (((↑(P⁻¹)):Operator ι)*(P:Operator ι))*A*
          ((Q:Operator ι)*((↑(Q⁻¹)):Operator ι)) := by
            simp only [Matrix.mul_assoc]
        _ = A := by rw [Units.inv_mul,Units.mul_inv,one_mul,mul_one]
    rw [hi] at ht
    exact ht
  · intro h
    have ht := separable_local (P:Operator ι) (Q:Operator ι)ᵀ h
    change Separable (adjointAction (twoSided (P:Operator ι) (Q:Operator ι))
      (rawOuter A A)) at ht
    rwa [outer_twoSided] at ht

theorem identity_coefficient (a : ι → ℂ) :
    coefficient (Equiv.refl ι) a=Matrix.diagonal a := by
  ext i j
  by_cases h : i=j
  · subst j; simp [coefficient]
  · simp [coefficient,h,Ne.symm h]

theorem diagonal_separable (a : ι → ℂ) :
    Separable (rawOuter (Matrix.diagonal a) (Matrix.diagonal a)) ↔
      (Matrix.diagonal a).rank≤1 := by
  rw [← identity_coefficient,← paired,paired_separable_iff,identity_coefficient,
    Matrix.rank_diagonal,Fintype.card_le_one_iff]
  constructor
  · intro h ⟨i,hi⟩ ⟨j,hj⟩
    exact Subtype.ext (h i j hi hj)
  · intro h i j hi hj
    exact congrArg Subtype.val (h ⟨i,hi⟩ ⟨j,hj⟩)

theorem pure_separable_iff (A : Operator ι) :
    Separable (rawOuter A A) ↔ A.rank≤1 := by
  obtain ⟨V,U,e,hV,hU,h⟩ := Matrix.exists_rank_normal_form A
  obtain ⟨V,rfl⟩ := hV
  obtain ⟨U,rfl⟩ := hU
  let a : ι → ℂ := fun i => Sum.elim (fun _ => 1) (fun _ => 0) (e i)
  have hn : (V:Operator ι)*A*(U:Operator ι)=Matrix.diagonal a := by
    rw [h,← Matrix.diagonal_one,← Matrix.diagonal_zero,Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv]
    rfl
  have hr : ((V:Operator ι)*A*(U:Operator ι)).rank=A.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit)]
  calc
    Separable (rawOuter A A) ↔
      Separable (rawOuter ((V:Operator ι)*A*(U:Operator ι))
        ((V:Operator ι)*A*(U:Operator ι))) := (separable_twoSided V U A).symm
    _ ↔ ((V:Operator ι)*A*(U:Operator ι)).rank≤1 := by
      rw [hn]; exact diagonal_separable a
    _ ↔ A.rank≤1 := by rw [hr]

theorem left_marginal (A : Operator ι) :
    leftMarginal (rawOuter A A)=A*Aᴴ := by
  ext i j
  simp only [leftMarginal,rawOuter,Matrix.vecMulVec_apply,vec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply]

theorem marginal_rank (A : Operator ι) :
    (leftMarginal (rawOuter A A)).rank=A.rank := by
  rw [left_marginal,Matrix.rank_self_mul_conjTranspose]


theorem right_marginal (A : Operator ι) :
    PartVLocalRecord.marginal (rawOuter A A)=(Aᴴ*A)ᵀ := by
  ext i j
  simp only [PartVLocalRecord.marginal,PartVLocalRecord.suffix,rawOuter,Matrix.vecMulVec_apply,vec,
    Matrix.sum_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem both_marginal_ranks (A : Operator ι) :
    (PartVLocalRecord.marginal (rawOuter A A)).rank=(leftMarginal (rawOuter A A)).rank := by
  rw [right_marginal,Matrix.rank_transpose,Matrix.rank_conjTranspose_mul_self,marginal_rank]

theorem rank_nonzero (A : Operator ι) (hA : A≠0) : A.rank≠0 := by
  intro hz
  have h0 := Module.finrank_zero_iff.mp hz
  have hm : A.mulVecLin=0 :=
    LinearMap.range_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h0)
  apply hA
  apply Matrix.toLin'.injective
  simpa only [map_zero,Matrix.toLin'_apply'] using hm

theorem nonzero_pure_criteria (A : Operator ι) (hA : A≠0) :
    (Separable (rawOuter A A) ↔ (leftMarginal (rawOuter A A)).rank=1) ∧
    (¬ Separable (rawOuter A A) ↔ 1<(leftMarginal (rawOuter A A)).rank) ∧
    (PartVLocalRecord.marginal (rawOuter A A)).rank=
      (leftMarginal (rawOuter A A)).rank := by
  have hn := rank_nonzero A hA
  constructor
  · rw [pure_separable_iff,marginal_rank]
    omega
  · constructor
    · rw [pure_separable_iff,marginal_rank]
      omega
    · exact both_marginal_ranks A





end
end PartV3PureSource
