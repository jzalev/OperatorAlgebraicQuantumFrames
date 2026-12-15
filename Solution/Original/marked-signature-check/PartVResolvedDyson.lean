module
public import PartVProjectedDyson
@[expose] public section

/-! Complete intermediate-sector resolution of the ordered propagator.
This includes paths leaving and returning to a selected sector, and all
cross terms in the density operator. These are insertion indices, not a
new replacement for the four-way physical history register. -/
namespace PartVResolvedDyson
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVInteractionSequence
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def component (P : ℕ → ProjectionResolution α ι) (U : ℕ → Operator ι) :
    (n : ℕ) → Copies α n → Operator ι
  | 0,_ => 1
  | n+1,q => (P (n+1)).proj q.1*U n*component P U n q.2

theorem reconstruct (P : ℕ → ProjectionResolution α ι)
    (hP : ∀ n,(P n).support=1) (U : ℕ → Operator ι) (n : ℕ) :
    (∑ q : Copies α n,component P U n q)=chronological U n := by
  induction n with
  | zero => change (∑ _ : Unit,(1:Operator ι))=1; simp
  | succ n ih =>
      change (∑ q : α × Copies α n,(P (n+1)).proj q.1*U n*component P U n q.2)=
        U n*chronological U n
      rw [Fintype.sum_prod_type]
      simp_rw [← Matrix.mul_sum,ih]
      rw [← Matrix.sum_mul,← Matrix.sum_mul,(P (n+1)).sum_eq,hP,Matrix.one_mul]

theorem density_reconstruct (P : ℕ → ProjectionResolution α ι)
    (hP : ∀ n,(P n).support=1) (U : ℕ → Operator ι) (n : ℕ) (R : Operator ι) :
    adjointAction (chronological U n) R=
      ∑ q : Copies α n,∑ r : Copies α n,component P U n q*R*(component P U n r)ᴴ := by
  have he : (∑ q : Copies α n,component P U n q)*R*(∑ r : Copies α n,component P U n r)ᴴ=
      ∑ q : Copies α n,∑ r : Copies α n,component P U n q*R*(component P U n r)ᴴ := by
    simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_comm
  rw [← he,reconstruct P hP U n]
  rfl

theorem event_count_reconstruct (P : ℕ → ProjectionResolution α ι)
    (hP : ∀ n,(P n).support=1) (U : ℕ → Operator ι) (n : ℕ)
    (R N E : Operator ι) :
    (E*adjointAction (chronological U n) R*Eᴴ*N).trace=
      ∑ q : Copies α n,∑ r : Copies α n,
        (E*component P U n q*R*(component P U n r)ᴴ*Eᴴ*N).trace := by
  rw [density_reconstruct P hP U n R]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.mul_assoc]




end
end PartVResolvedDyson
