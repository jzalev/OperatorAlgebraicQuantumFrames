module
public import DilationDefectImage
public import PartIIINonlocalV2
@[expose] public section

/-! Part V.1: the algebra selected by a resolved prefixSupport and the state
functional on its unresolved suffix.  These are consequences of the existing
matrix-unit history algebra.  No maximally mixed state or branch law is added.
All operators are unscaled; trace-one conditioning is a later consequence. -/
namespace PartVLocalRecord
open BoundaryV2 ChallengeIV
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def suffix (ρ : Operator (α × β)) (j : α) : Operator β :=
  ρ.submatrix (fun b => (j,b)) (fun b => (j,b))

def prefixSupport (j : α) : Operator (α × β) :=
  Matrix.diagonal fun p => if p.1=j then 1 else 0

theorem prefix_eq (j : α) : prefixSupport (β:=β) j =
    Matrix.single j j (1:ℂ) ⊗ₖ (1:Operator β) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a=c <;> by_cases k : b=d <;> by_cases hj : a=j <;>
    simp [prefixSupport,Matrix.kroneckerMap_apply,Matrix.single_apply,
      Prod.mk.injEq,h,k,hj,eq_comm] <;> aesop

theorem prefix_star (j : α) : (prefixSupport (β:=β) j)ᴴ = prefixSupport j := by
  ext p q
  by_cases h : p=q
  · subst q; simp [prefixSupport]
  · simp [prefixSupport,h,Ne.symm h]

theorem prefix_idem (j : α) : prefixSupport (β:=β) j * prefixSupport j = prefixSupport j := by
  simp only [prefixSupport,Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

theorem corner_formula (ρ : Operator (α × β)) (j : α) :
    prefixSupport j * ρ * prefixSupport j = Matrix.single j j (1:ℂ) ⊗ₖ suffix ρ j := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [prefixSupport,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.kroneckerMap_apply,suffix,Matrix.submatrix_apply]
  by_cases ha : a=j <;> by_cases hc : c=j <;>
    simp [Matrix.single_apply,ha,hc] <;> aesop

theorem suffix_of_tensor (σ : Operator β) (j : α) :
    suffix (Matrix.single j j (1:ℂ) ⊗ₖ σ) j = σ := by
  ext b d
  simp [suffix,Matrix.kroneckerMap_apply]

theorem prefix_factorization (ρ : Operator (α × β)) (j : α) :
    prefixSupport j * ρ * prefixSupport j = ρ ↔
      ∃! σ : Operator β, ρ = Matrix.single j j (1:ℂ) ⊗ₖ σ := by
  constructor
  · intro h
    refine ⟨suffix ρ j,h.symm.trans (corner_formula ρ j),?_⟩
    intro σ hσ
    have he := congrArg (fun R => suffix R j) hσ
    simpa only [suffix_of_tensor] using he.symm
  · rintro ⟨σ,rfl,_⟩
    rw [corner_formula,suffix_of_tensor]

theorem suffix_positive (ρ : Operator (α × β)) (j : α) (h : ρ.PosSemidef) :
    (suffix ρ j).PosSemidef := h.submatrix _

theorem suffix_rank_bound (ρ : Operator (α × β)) (j : α) :
    (suffix ρ j).rank ≤ Fintype.card β := Matrix.rank_le_card_width _

theorem history_suffix_bound (k n : ℕ) (ρ : Operator (Word k × Word n)) (j : Word k) :
    (suffix ρ j).rank ≤ 4^n := by
  simpa only [word_card] using suffix_rank_bound ρ j

/-- The unnormalized selected suffix has exactly the expectations of the
corresponding prefixSupport-supported observables of the closed operator. -/
theorem suffix_expectation (ρ : Operator (α × β)) (j : α) (A : Operator β) :
    Matrix.trace (suffix ρ j * A) =
      Matrix.trace (ρ * (Matrix.single j j (1:ℂ) ⊗ₖ A)) := by
  have hd (a : α) (b : β) :
      (ρ * (Matrix.single j j (1:ℂ) ⊗ₖ A)) (a,b) (a,b) =
        if j=a then (suffix ρ j * A) b b else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    by_cases h : a=j
    · subst a
      rw [ite_eq_left rfl,Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply,suffix,Matrix.mul_apply]
      · intro a _ ha
        simp [Matrix.kroneckerMap_apply,Ne.symm ha]
      · simp
    · simp [Matrix.kroneckerMap_apply,Ne.symm h]
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,hd]
  symm
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem suffix_unique (ρ : Operator (α × β)) (j : α) (σ : Operator β) :
    (∀ A : Operator β, Matrix.trace (σ*A) =
      Matrix.trace (ρ*(Matrix.single j j (1:ℂ) ⊗ₖ A))) ↔ σ=suffix ρ j := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    exact (h A).trans (suffix_expectation ρ j A).symm
  · rintro rfl
    exact suffix_expectation ρ j

/-- The marginal on the suffix is DERIVED by agreement on I⊗A, not
postulated as the measurement that selects a path. -/
def marginal (ρ : Operator (α × β)) : Operator β := ∑ j : α, suffix ρ j

theorem marginal_expectation (ρ : Operator (α × β)) (A : Operator β) :
    Matrix.trace (marginal ρ * A) = Matrix.trace (ρ*((1:Operator α) ⊗ₖ A)) := by
  have he : (∑ j : α, Matrix.single j j (1:ℂ)) = (1:Operator α) := by
    ext a b
    by_cases h : a=b
    · subst b
      simp [Matrix.sum_apply,Matrix.single_apply]
    · simp [Matrix.sum_apply,Matrix.single_apply,h]
  simp only [marginal,Matrix.sum_mul,Matrix.trace_sum,suffix_expectation]
  rw [← Matrix.trace_sum,← Matrix.mul_sum]
  congr 2
  have hs : (∑ j : α, Matrix.single j j (1:ℂ) ⊗ₖ A) =
      (∑ j : α, Matrix.single j j (1:ℂ)) ⊗ₖ A := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [hs,he]

theorem marginal_unique (ρ : Operator (α × β)) (σ : Operator β) :
    (∀ A : Operator β, Matrix.trace (σ*A) =
      Matrix.trace (ρ*((1:Operator α) ⊗ₖ A))) ↔ σ=marginal ρ := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    exact (h A).trans (marginal_expectation ρ A).symm
  · rintro rfl
    exact marginal_expectation ρ

theorem marginal_positive (ρ : Operator (α × β)) (h : ρ.PosSemidef) :
    (marginal ρ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun j _ => suffix_positive ρ j h

theorem marginal_trace (ρ : Operator (α × β)) :
    (marginal ρ).trace = ρ.trace := by
  have h := marginal_expectation ρ (1:Operator β)
  simpa using h







end
end PartVLocalRecord
