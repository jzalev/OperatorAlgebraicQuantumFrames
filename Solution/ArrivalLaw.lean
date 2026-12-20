module
public import Solution.Arrival
@[expose] public section

namespace PalomarChallenge.Arrival
open Part8Draft Part9Draft Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! S.V.7(i–ii). Trace weights, first arrival and repeated incidence.
The variable R denotes the source contribution on the whole record and
all represented occurrence factors. No diagonal form of R is assumed. -/
open scoped Kronecker ComplexOrder Classical

variable {L m : ℕ}
abbrev Density (L m : ℕ) := Operator (Word L × Copies SourceIndex m)

def mass (R : Density L m) (η : Word L) : ℝ :=
  (Matrix.trace (R * recordLift L m (E η η))).re

theorem mass_nonneg {R : Density L m} (h : R.PosSemidef) (η : Word L) :
    0 ≤ mass R η := by
  rw [mass, atomicWeight_source]
  exact (Complex.nonneg_iff.mp (h.submatrix (fun a => (η,a))).trace_nonneg).1

theorem sum_mass (R : Density L m) : ∑ η, mass R η = R.trace.re := by
  simp only [mass, atomicWeight_source]
  simp only [PartVRegionalCount.diagonalBlock, Matrix.trace,
    Matrix.diag, Matrix.submatrix_apply, Fintype.sum_prod_type, Complex.re_sum]

def probability (R : Density L m) (η : Word L) : ℝ := mass R η / R.trace.re

theorem normalized {R : Density L m} (h : R.PosSemidef) (ht : 0 < R.trace.re) :
    (∀ η, 0 ≤ probability R η) ∧ (∑ η, probability R η) = 1 := by
  refine ⟨fun η => div_nonneg (mass_nonneg h η) ht.le, ?_⟩
  simp only [probability, ← Finset.sum_div, sum_mass, div_self ht.ne']

/-- Existence on the positive support suffices. The value on a zero-mass
continuation is immaterial. At the last step the remaining suffix is empty. -/
theorem finite_first (incident : Word L → ℕ → Prop) (w : Word L → ℝ)
    (hend : ∀ η, 0 < w η → incident η L) :
    ∃ τ : Word L → Fin (L+1), ∀ η, 0 < w η →
      incident η (τ η).val ∧ ∀ i < (τ η).val, ¬ incident η i := by
  have ht : ∀ η, ∃ n : Fin (L+1), 0 < w η →
      incident η n.val ∧ ∀ i < n.val, ¬ incident η i := by
    intro η
    by_cases h : 0 < w η
    · have ex : ∃ n, incident η n := ⟨L,hend η h⟩
      exact ⟨⟨Nat.find ex,Nat.lt_succ_of_le (Nat.find_min' ex (hend η h))⟩,
        fun _ => ⟨Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩⟩
    · exact ⟨0,fun p => (h p).elim⟩
  exact ⟨fun η => (ht η).choose, fun η => (ht η).choose_spec⟩

theorem uniform_law (τ : Word L → Fin (L+1)) (n : Fin (L+1)) :
    (∑ η, if τ η = n then (1:ℝ) / 4^L else 0) =
      ((Finset.univ.filter fun η => τ η = n).card : ℝ) / 4^L := by
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem positive_dispersion {α : Type} [Fintype α] (p f : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    0 < ∑ i, p i * (f i - ∑ j, p j * f j)^2 ↔
      ∃ i j, 0 < p i ∧ 0 < p j ∧ f i ≠ f j := by
  let μ := ∑ j, p j * f j
  constructor
  · intro hv
    by_contra h
    have hz : ∀ i, p i * (f i - μ)^2 = 0 := by
      intro i
      by_cases hi : p i = 0
      · simp [hi]
      have e : μ = f i := by
        calc
          μ = ∑ j, p j * f i := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : p j = 0
            · simp [hj]
            have eq : f j = f i := by
              by_contra he
              exact h ⟨j,i,lt_of_le_of_ne (hp j) (Ne.symm hj),
                lt_of_le_of_ne (hp i) (Ne.symm hi),he⟩
            rw [eq]
          _ = f i := by rw [← Finset.sum_mul,hn,one_mul]
      simp [e]
    exact (ne_of_gt hv) (Finset.sum_eq_zero (fun i _ => hz i))
  · rintro ⟨i,j,hi,hj,hij⟩
    have aux (a : α) (ha : 0 < p a) (he : f a ≠ μ) :
        0 < ∑ b, p b * (f b - μ)^2 := by
      exact lt_of_lt_of_le (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
        (Finset.single_le_sum (f := fun b => p b * (f b - μ)^2)
          (fun b _ => mul_nonneg (hp b) (sq_nonneg _)) (Finset.mem_univ a))
    by_cases e : f i = μ
    · exact aux j hj (fun h => hij (e.trans h.symm))
    · exact aux i hi e

/-- Trace of the entire zero-event compression, including all suffixes
in its preimage. The occurrence factors carry the identity. -/
theorem zero_event (x : EventQuery L) (R : Density L m) :
    let P := recordLift L m (eventProjection L x {0})
    (P * R * P).trace.re = ∑ η, if x η = 0 then mass R η else 0 := by
  have he : eventProjection L x {0} * eventProjection L x {0} =
      eventProjection L x {0} := by
    rw [eventProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext η
    split <;> simp
  have hp : recordLift L m (eventProjection L x {0}) *
      recordLift L m (eventProjection L x {0}) = recordLift L m (eventProjection L x {0}) := by
    simp only [recordLift, ← Matrix.mul_kronecker_mul, he, one_mul]
  dsimp only
  rw [Matrix.trace_mul_comm, ← mul_assoc, hp, Matrix.trace_mul_comm]
  have hw := snapshot_reduction L m R x (fun _ => 1) {0}
  simp only [eventNumerator,recordObservable, Matrix.diagonal_one, mul_one] at hw
  rw [hw,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : x η = 0 <;> simp [h,mass]

#print axioms mass_nonneg
#print axioms sum_mass
#print axioms normalized
#print axioms finite_first
#print axioms uniform_law
#print axioms positive_dispersion
#print axioms zero_event
end
end PalomarChallenge.Arrival
end
