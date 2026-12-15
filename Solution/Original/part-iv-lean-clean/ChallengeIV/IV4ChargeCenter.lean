module
public import ChallengeIV.IV2Z6
@[expose] public section
namespace ChallengeIV
open BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped Matrix

theorem rank32RelativeCircle_weight (z : unitary ℂ) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    let G := rank32CoverPair ((1, 1), z)
    rectangularAction G.1 G.2 X = (z : ℂ) • X := by
  intro G
  change ((((z : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * 1) * X) *
    (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = _
  simp [Matrix.smul_mul]

theorem rank32RelativeCircle_adjointWeight
    (z : unitary ℂ) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    let G := rank32CoverPair ((1, 1), z)
    (rectangularAction G.1 G.2 X)ᴴ = (((z⁻¹ : unitary ℂ) : ℂ)) • Xᴴ := by
  intro G
  rw [rank32RelativeCircle_weight, Matrix.conjTranspose_smul, ← Unitary.star_eq_inv,
    Unitary.coe_star]

theorem rank32RelativeCircle_isCentral (z : unitary ℂ) (G : Rank32FaithfulGroup) :
    Commute (rank32CoverToFaithful ((1, 1), z)) G := by
  obtain ⟨g, rfl⟩ := rank32CoverToFaithful_surjective G
  have h : Commute (((1, 1), z) : Rank32CoverGroup) g := by
    change (((1, 1), z) : Rank32CoverGroup) * g = g * ((1, 1), z)
    rcases g with ⟨⟨A, B⟩, u⟩
    simp [Prod.mul_def, mul_comm z u]
  exact h.map rank32CoverToFaithful


section UnitaryCenter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def matrixForPermutation (e : Equiv.Perm ι) : Operator ι :=
  fun i j => if e i = j then 1 else 0

omit [Nonempty ι] in
private theorem matrixForPermutation_mul (e f : Equiv.Perm ι) :
    matrixForPermutation e * matrixForPermutation f = matrixForPermutation (e.trans f) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (e i)]
  · simp [matrixForPermutation]; rfl
  · intro k h
    simp [matrixForPermutation, Ne.symm h]

omit [Fintype ι] [Nonempty ι] in
private theorem matrixForPermutation_adjoint (e : Equiv.Perm ι) :
    (matrixForPermutation e)ᴴ = matrixForPermutation e.symm := by
  ext i j
  have he : e j = i ↔ e.symm i = j :=
    ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩
  simp [matrixForPermutation, Matrix.conjTranspose_apply, he]

omit [Nonempty ι] in
private def unitaryForPermutation (e : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨matrixForPermutation e, by
    change (matrixForPermutation e)ᴴ * matrixForPermutation e = 1 ∧
      matrixForPermutation e * (matrixForPermutation e)ᴴ = 1
    rw [matrixForPermutation_adjoint, matrixForPermutation_mul, matrixForPermutation_mul,
      Equiv.symm_trans_self, Equiv.self_trans_symm]
    constructor <;> ext i j <;> (simp [matrixForPermutation, Matrix.one_apply]; rfl)⟩

private theorem unitaryMatrix_commutes_all_iff_scalar (A : Matrix.unitaryGroup ι ℂ) :
    (∀ U : Matrix.unitaryGroup ι ℂ, Commute A U) ↔
      ∃ z : unitary ℂ, A = scalarUnitaryMatrix ι z := by
  constructor
  · intro h
    let a := (A : Operator ι)
    have hOff (i j : ι) (hij : i ≠ j) : a i j = 0 := by
      let d (k : ι) : ℂ := if k = j then -1 else 1
      let D : Matrix.unitaryGroup ι ℂ := ⟨Matrix.diagonal d, by
        rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
        intro k
        by_cases hk : k = j <;> simp [d, hk, Unitary.mem_iff_star_mul_self]⟩
      have he := congrArg (fun T : Matrix.unitaryGroup ι ℂ => (T : Operator ι) i j) (h D).eq
      change (a * Matrix.diagonal d) i j = (Matrix.diagonal d * a) i j at he
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      simp [d, hij] at he
      linear_combination -he / 2
    have hdiag : a = Matrix.diagonal (fun i => a i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, hOff i j hij]
    have hSame (i j : ι) : a i i = a j j := by
      let e : Equiv.Perm ι := Equiv.swap i j
      have he := congrArg (fun T : Matrix.unitaryGroup ι ℂ => (T : Operator ι) i j)
        (h (unitaryForPermutation e)).eq
      change (a * matrixForPermutation e) i j = (matrixForPermutation e * a) i j at he
      rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      simpa [matrixForPermutation, e] using he
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have hs : a = a i i • (1 : Operator ι) := by
      conv_lhs => rw [hdiag]
      rw [Matrix.smul_one_eq_diagonal]
      exact congrArg Matrix.diagonal (funext fun j => hSame j i)
    have ha := Matrix.UnitaryGroup.star_mul_self A
    change aᴴ * a = 1 at ha
    rw [hs, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, smul_smul] at ha
    have hz := congrArg (fun M : Operator ι => M i i) ha
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hz
    exact ⟨⟨a i i, Unitary.mem_iff_star_mul_self.mpr hz⟩, Subtype.ext hs⟩
  · rintro ⟨z, rfl⟩ U
    apply Subtype.ext
    change ((z : ℂ) • (1 : Operator ι)) * (U : Operator ι) =
      (U : Operator ι) * ((z : ℂ) • (1 : Operator ι))
    simp

end UnitaryCenter

/-- A central phase of the rank-(3,2) rectangle is represented by placing
the relative scalar on the left support. -/
def rank32CentralPhase : unitary ℂ →* Rank32FaithfulGroup :=
  rank32CoverToFaithful.comp
    { toFun := fun z => ((1, 1), z)
      map_one' := rfl
      map_mul' := fun z u => by simp }

private theorem eq_one_of_scalar_identity {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {z : ℂ} (h : (1 : Operator ι) = z • 1) : z = 1 := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  have he := congrArg (fun A : Operator ι => A i i) h
  simpa using he.symm

private theorem rank32_left_eq_of_sameRight
    (A B : Matrix.unitaryGroup (Fin 3) ℂ) (R : Matrix.unitaryGroup (Fin 2) ℂ)
    (h : ((A, R) : Rank32FaithfulGroup) = ((B, R) : Rank32FaithfulGroup)) : A = B := by
  have hm := QuotientGroup.eq_iff_div_mem.mp h
  change (A / B, R / R) ∈ Rank32GaugeKernel at hm
  simp only [div_self'] at hm
  obtain ⟨z, _, hL, hR⟩ := (mem_ker_rectangularRepresentation_iff (A / B) 1).mp hm
  have hz : z = 1 := eq_one_of_scalar_identity (ι := Fin 2) hR
  have he : A / B = 1 := Subtype.ext (by simpa [hz] using hL)
  exact div_eq_one.mp he

private theorem rank32_right_eq_of_sameLeft
    (L : Matrix.unitaryGroup (Fin 3) ℂ) (A B : Matrix.unitaryGroup (Fin 2) ℂ)
    (h : ((L, A) : Rank32FaithfulGroup) = ((L, B) : Rank32FaithfulGroup)) : A = B := by
  have hm := QuotientGroup.eq_iff_div_mem.mp h
  change (L / L, A / B) ∈ Rank32GaugeKernel at hm
  simp only [div_self'] at hm
  obtain ⟨z, _, hL, hR⟩ := (mem_ker_rectangularRepresentation_iff 1 (A / B)).mp hm
  have hz : z = 1 := eq_one_of_scalar_identity (ι := Fin 3) hL
  have he : A / B = 1 := Subtype.ext (by simpa [hz] using hR)
  exact div_eq_one.mp he

private theorem rank32CentralPhase_eq_class (z : unitary ℂ) :
    rank32CentralPhase z =
      ((scalarUnitaryMatrix (Fin 3) z, (1 : Matrix.unitaryGroup (Fin 2) ℂ)) :
        Rank32FaithfulGroup) := by
  change ((scalarUnitaryMatrix (Fin 3) z * 1, (1 : Matrix.unitaryGroup (Fin 2) ℂ)) :
    Rank32FaithfulGroup) = _
  simp

theorem rank32CentralPhase_injective : Function.Injective rank32CentralPhase := by
  intro z w h
  rw [rank32CentralPhase_eq_class, rank32CentralPhase_eq_class] at h
  have he := rank32_left_eq_of_sameRight _ _ _ h
  apply Subtype.ext
  simpa [scalarUnitaryMatrix] using
    congrArg (fun A : Matrix.unitaryGroup (Fin 3) ℂ => (A : Operator (Fin 3)) 0 0) he

/-- Equation for the full center, including the uniqueness of its relative
scalar on the faithful rectangular representation. -/
theorem rank32Center_eq_relativePhases (G : Rank32FaithfulGroup) :
    (∀ H : Rank32FaithfulGroup, Commute G H) ↔
      ∃! z : unitary ℂ, G = rank32CentralPhase z := by
  constructor
  · intro h
    obtain ⟨⟨A, B⟩, rfl⟩ := QuotientGroup.mk'_surjective Rank32GaugeKernel G
    have hL (U : Matrix.unitaryGroup (Fin 3) ℂ) : Commute A U := by
      have he := (h ((U, (1 : Matrix.unitaryGroup (Fin 2) ℂ)) : Rank32FaithfulGroup)).eq
      change (((A * U, B * 1) : _) : Rank32FaithfulGroup) =
        (((U * A, 1 * B) : _) : Rank32FaithfulGroup) at he
      simp only [mul_one, one_mul] at he
      exact rank32_left_eq_of_sameRight _ _ _ he
    have hR (U : Matrix.unitaryGroup (Fin 2) ℂ) : Commute B U := by
      have he := (h (((1 : Matrix.unitaryGroup (Fin 3) ℂ), U) : Rank32FaithfulGroup)).eq
      change (((A * 1, B * U) : _) : Rank32FaithfulGroup) =
        (((1 * A, U * B) : _) : Rank32FaithfulGroup) at he
      simp only [mul_one, one_mul] at he
      exact rank32_right_eq_of_sameLeft _ _ _ he
    obtain ⟨zL, rfl⟩ := (unitaryMatrix_commutes_all_iff_scalar A).mp hL
    obtain ⟨zR, rfl⟩ := (unitaryMatrix_commutes_all_iff_scalar B).mp hR
    have he : ((scalarUnitaryMatrix (Fin 3) zL, scalarUnitaryMatrix (Fin 2) zR) :
        Rank32FaithfulGroup) = rank32CentralPhase (zL / zR) := by
      rw [rank32CentralPhase_eq_class]
      apply QuotientGroup.eq_iff_div_mem.mpr
      change (scalarUnitaryMatrix (Fin 3) zL / scalarUnitaryMatrix (Fin 3) (zL / zR),
        scalarUnitaryMatrix (Fin 2) zR / 1) ∈ Rank32GaugeKernel
      rw [div_one, ← map_div, div_div_cancel]
      exact (mem_ker_rectangularRepresentation_iff _ _).mpr
        ⟨zR, Unitary.coe_star_mul_self zR, rfl, rfl⟩
    refine ⟨zL / zR, he, fun z hz => rank32CentralPhase_injective (hz.symm.trans he)⟩
  · rintro ⟨z, rfl, _⟩ H
    exact rank32RelativeCircle_isCentral z H

def rank32FaithfulAction (G : Rank32FaithfulGroup) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 2) ℂ :=
  (rectangularFaithfulQuotientEquivRange (L := Fin 3) (R := Fin 2) G).val X

theorem rank32FaithfulAction_phase (z : unitary ℂ) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    rank32FaithfulAction (rank32CentralPhase z) X = (z : ℂ) • X :=
  rank32RelativeCircle_weight z X

/-- The phase action on the entire rectangle fixes the normalized homomorphism. -/
theorem rank32Center_normalizedHom_eq
    (G : unitary ℂ →* Rank32FaithfulGroup)
    (h : ∀ z X, rank32FaithfulAction (G z) X = (z : ℂ) • X) : G = rank32CentralPhase := by
  apply MonoidHom.ext
  intro z
  apply (rectangularFaithfulQuotientEquivRange (L := Fin 3) (R := Fin 2)).injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  exact (h z X).trans (rank32FaithfulAction_phase z X).symm

theorem rank32Center_normalizedHom_iff (G : unitary ℂ →* Rank32FaithfulGroup) :
    (∀ z X, rank32FaithfulAction (G z) X = (z : ℂ) • X) ↔ G = rank32CentralPhase := by
  constructor
  · exact rank32Center_normalizedHom_eq G
  · rintro rfl z X
    exact rank32FaithfulAction_phase z X





end
end ChallengeIV
