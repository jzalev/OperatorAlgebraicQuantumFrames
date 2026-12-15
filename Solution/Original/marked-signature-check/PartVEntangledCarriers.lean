module
public import PartVPositiveTensor
@[expose] public section

/-! Paired carrier operators in the four-branch occurrence factors.
The pairing is source-configuration data, not an assumed universal Pauli
opposite. All operators are unscaled. -/
namespace PartVEntangledCarriers
open BoundaryV2 PartVLocalRecord PartVPositiveTensor
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

abbrev Label := Fin 4

def coefficient (π : Equiv.Perm Label) (a : Label → ℂ) : Operator Label :=
  fun i j => if j=π i then a i else 0

def paired (π : Equiv.Perm Label) (a : Label → ℂ) : Operator (Label × Label) :=
  rawOuter (coefficient π a) (coefficient π a)

theorem paired_entry (π : Equiv.Perm Label) (a : Label → ℂ) (i j k l : Label) :
    paired π a (i,j) (k,l) =
      if j=π i ∧ l=π k then a i * star (a k) else 0 := by
  by_cases h : j=π i <;> by_cases g : l=π k <;>
    simp [paired,rawOuter,Matrix.vecMulVec_apply,vec,coefficient,h,g]

theorem paired_positive (π : Equiv.Perm Label) (a : Label → ℂ) :
    (paired π a).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

theorem paired_rank (π : Equiv.Perm Label) (a : Label → ℂ)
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

def leftMarginal (ρ : Operator (Label × Label)) : Operator Label :=
  fun i k => ∑ j : Label, ρ (i,j) (k,j)

theorem paired_marginal (π : Equiv.Perm Label) (a : Label → ℂ) :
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

theorem paired_marginal_rank (π : Equiv.Perm Label) (a : Label → ℂ) :
    (leftMarginal (paired π a)).rank = Fintype.card {i : Label // a i≠0} := by
  rw [paired_marginal,Matrix.rank_diagonal]
  simp

theorem paired_not_separable (π : Equiv.Perm Label) (a : Label → ℂ)
    (i j : Label) (hij : i≠j) (hi : a i≠0) (hj : a j≠0) :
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

theorem paired_single (π : Equiv.Perm Label) (i : Label) (z : ℂ) :
    paired π (Pi.single i z) =
      Matrix.vecMulVec (Pi.single i z) (star (Pi.single i z)) ⊗ₖ
      Matrix.vecMulVec (Pi.single (π i) (1:ℂ)) (star (Pi.single (π i) (1:ℂ))) := by
  ext ⟨j,k⟩ ⟨l,m⟩
  rw [paired_entry]
  by_cases hj : j=i <;> by_cases hl : l=i <;>
    by_cases hk : k=π i <;> by_cases hm : m=π i <;>
    simp [Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,hj,hl,hk,hm]

theorem paired_separable_iff (π : Equiv.Perm Label) (a : Label → ℂ) :
    Separable (paired π a) ↔ ∀ i j, a i≠0 → a j≠0 → i=j := by
  constructor
  · intro h i j hi hj
    by_contra hij
    exact paired_not_separable π a i j hij hi hj h
  · intro h
    by_cases hz : ∀ i, a i=0
    · have ha : a=0 := funext hz
      have hc : coefficient π (0:Label → ℂ)=0 := by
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

theorem selected_partner (π : Equiv.Perm Label) (a : Label → ℂ) (μ : Label) :
    prefixSupport μ * paired π a * prefixSupport μ =
      Matrix.single μ μ (a μ * star (a μ)) ⊗ₖ
        Matrix.single (π μ) (π μ) (1:ℂ) := by
  rw [corner_formula]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kroneckerMap_apply,suffix,Matrix.submatrix_apply,paired_entry]
  by_cases hi : i=μ <;> by_cases hk : k=μ <;>
    simp [Matrix.single_apply,hi,hk] <;> aesop

theorem factor_actions_commute (A B : Operator Label) :
    (A ⊗ₖ (1:Operator Label)) * ((1:Operator Label) ⊗ₖ B) =
      ((1:Operator Label) ⊗ₖ B) * (A ⊗ₖ (1:Operator Label)) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp






end
end PartVEntangledCarriers
