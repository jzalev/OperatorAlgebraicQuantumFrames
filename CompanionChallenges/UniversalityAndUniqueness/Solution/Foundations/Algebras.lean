module
public import Solution.CornerAlgebra
public import Mathlib.LinearAlgebra.Matrix.Reindex
@[expose] public section

/-!
# Uniqueness across two abstract algebras with matched transitions
-/
namespace PalomarChallenge.Uniqueness
open CornerAlgebra
noncomputable section
set_option autoImplicit false

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {P : A} {Q : B} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Take two complex star algebras with finite scalar-corner resolutions and a
bijection between their labels. Exactly one complex star algebra isomorphism takes
each elementary transition to its matched transition. The matching includes the
off-diagonal units that carry relative phase information. -/
theorem unique_between_algebras (d : Resolution P ι) (e : Resolution Q κ)
    (f : ι ≃ κ) :
    ∃! F : A ≃⋆ₐ[ℂ] B, ∀ i j, F (d.E i j) = e.E (f i) (f j) := by
  classical
  let F := (d.coordinates.trans (Matrix.reindexStarAlgEquiv ℂ ℂ f)).trans e.coordinates.symm
  have hf (i j : ι) : F (d.E i j) = e.E (f i) (f j) := by
    apply e.coordinates.injective
    change e.coordinates (F (d.E i j)) = e.coordinates (e.E (f i) (f j))
    rw [e.coordinates_E]
    unfold F
    rw [StarAlgEquiv.trans_apply, StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.trans_apply, d.coordinates_E]
    ext x y
    change Matrix.single i j (1 : ℂ) (f.symm x) (f.symm y) =
      Matrix.single (f i) (f j) (1 : ℂ) x y
    simp [Matrix.single_apply, Equiv.eq_symm_apply]
  refine ⟨F,hf,?_⟩
  intro G hg
  apply StarAlgEquiv.ext
  intro a
  rw [← d.expand_coeff a, Resolution.expand]
  simp only [map_sum, map_smul, hg, hf]

omit [StarModule ℂ A] [StarModule ℂ B] in
/-- To compare linear updates across resolved algebras it suffices to test every
transition unit. -/
theorem intertwining_iff {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (d : Resolution P ι) (e : Resolution Q κ) (f : ι ≃ κ)
    (F : A ≃⋆ₐ[ℂ] B) (hf : ∀ i j, F (d.E i j) = e.E (f i) (f j))
    (L : A →ₗ[ℂ] M) (R : B →ₗ[ℂ] M) :
    (∀ x, L x = R (F x)) ↔ (∀ i j, L (d.E i j) = R (e.E (f i) (f j))) := by
  constructor
  · intro h i j
    rw [h, hf]
  · intro h x
    rw [← d.expand_coeff x, Resolution.expand]
    simp only [map_sum, map_smul, hf, h]

end
end PalomarChallenge.Uniqueness
