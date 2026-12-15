module
public import PartVActualCarrierAdvance
@[expose] public section

/-! The complete four-child comparison keeps every off-diagonal record
block. This is a unitary comparison on the output of the already defined
closed dilation, not a replacement four-way stochastic dynamics. -/
namespace PartVCarrierBranches
open BoundaryV2 ChallengeIV PartVCarrierHistory PartVActualCarrierAdvance
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def allChildren (V : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    Matrix (Fin 4) (Fin 4) (Operator (σ × κ)) :=
  Matrix.diagonal fun μ => liftCarrier (σ:=σ) (V μ:Operator κ)

theorem allChildren_star (V : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    (allChildren (σ:=σ) V)ᴴ =
      Matrix.diagonal (fun μ => (liftCarrier (σ:=σ) (V μ:Operator κ))ᴴ) := by
  ext a b : 1
  by_cases h : a=b <;>
    simp [allChildren,Matrix.conjTranspose_apply,Matrix.star_eq_conjTranspose,h,Ne.symm]

theorem allChildren_unitary (V : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    (allChildren (σ:=σ) V)ᴴ * allChildren (σ:=σ) V=1 ∧
      allChildren (σ:=σ) V*(allChildren (σ:=σ) V)ᴴ=1 := by
  constructor
  · rw [allChildren_star,allChildren,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(liftCarrier_unitary (σ:=σ) (V a)).1,Matrix.one_apply]
  · rw [allChildren_star,allChildren,Matrix.diagonal_mul_diagonal]
    ext a b : 1
    simp [Matrix.diagonal_apply,(liftCarrier_unitary (σ:=σ) (V a)).2,Matrix.one_apply]

theorem allChildren_coherent_block (V : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (R : Matrix (Fin 4) (Fin 4) (Operator (σ × κ))) (μ ν : Fin 4) :
    (allChildren (σ:=σ) V * R * (allChildren (σ:=σ) V)ᴴ) μ ν =
      liftCarrier (σ:=σ) (V μ:Operator κ) * R μ ν *
        (liftCarrier (σ:=σ) (V ν:Operator κ))ᴴ := by
  rw [allChildren_star,allChildren,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem actual_four_children_closed (W : WindowUnitaryFamily)
    (k d L : ℕ) (r : Word k) (j : Word d) :
    let C := allChildren (σ:=Word L) (nextComparison W k d r j)
    Cᴴ*C=1 ∧ C*Cᴴ=1 := allChildren_unitary _

theorem actual_four_children_block (W : WindowUnitaryFamily)
    (k d L : ℕ) (r : Word k) (j : Word d)
    (R : Matrix (Fin 4) (Fin 4) (Operator (Word L × (Index × Index))))
    (μ ν : Fin 4) :
    let C := allChildren (σ:=Word L) (nextComparison W k d r j)
    (C*R*Cᴴ) μ ν =
      liftCarrier (σ:=Word L) (nextComparison W k d r j μ:EndM) * R μ ν *
        (liftCarrier (σ:=Word L) (nextComparison W k d r j ν:EndM))ᴴ :=
  allChildren_coherent_block _ R μ ν

/-- Arrival levels can use different remaining-history spaces. Only the
actual incidence predicate at each level is compared, not matrix sizes. -/
def FirstIncident (hit : ℕ → Prop) (n : ℕ) : Prop :=
  hit n ∧ ∀ m<n,¬hit m

theorem finite_incidence_has_first (hit : ℕ → Prop) (N : ℕ) :
    (∃ n≤N,hit n) ↔ ∃ n≤N,FirstIncident hit n := by
  classical
  constructor
  · intro h
    let n := Nat.find h
    have hn : n≤N ∧ hit n := Nat.find_spec h
    refine ⟨n,hn.1,hn.2,?_⟩
    intro m hm hhit
    exact (Nat.find_min h hm) ⟨(Nat.le_of_lt hm).trans hn.1,hhit⟩
  · rintro ⟨n,hn,hfirst⟩
    exact ⟨n,hn,hfirst.1⟩






end
end PartVCarrierBranches
