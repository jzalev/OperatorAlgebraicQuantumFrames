module
public import Solution.EventQuotient
@[expose] public section

/-!
# Excluding other event maps, including non-diagonal effects

Start with a finite positive resolution of the identity, with arbitrary
outcome names and arbitrary real four-tuples attached to them. No
orthogonality, diagonal form, rank, or map from words is assumed.
The first moments on each word and ONE scalar sum of second moments
characterize equality on every region. This last equality is the
zero-excess second-moment condition. All squares here are squares of real
test answers. They are unrelated to the signed interval form.
-/
namespace PalomarChallenge.Part9Draft.SharpPushforward
open Part8Draft RecordGeometry
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

variable {n : ℕ} {ι : Type} [Fintype ι]
variable {F : ι → Operator (Word n)} {z : ι → EventPoint} {X : EventQuery n}

structure Resolution (F : ι → Operator (Word n)) : Prop where
  positive : ∀ a, (F a).PosSemidef
  total : ∑ a, F a = 1

def weight (F : ι → Operator (Word n)) (η : Word n) (a : ι) : ℝ := (F a η η).re

def Mean (F : ι → Operator (Word n)) (z : ι → EventPoint) (X : EventQuery n) : Prop :=
  ∀ η i, ∑ a, weight F η a * z a i = X η i

def Second (F : ι → Operator (Word n)) (z : ι → EventPoint) (X : EventQuery n) : Prop :=
  (∑ η, ∑ i, ∑ a, weight F η a * (z a i)^2) = ∑ η, ∑ i, (X η i)^2

def Supported (F : ι → Operator (Word n)) (z : ι → EventPoint) (X : EventQuery n) : Prop :=
  ∀ a η, z a ≠ X η → ∀ ξ, F a ξ η = 0

open scoped Classical in
def region (F : ι → Operator (Word n)) (z : ι → EventPoint) (M : Set EventPoint) :
    Operator (Word n) := ∑ a, if z a ∈ M then F a else 0

theorem Resolution.nonneg (h : Resolution F) (η : Word n) (a : ι) :
    0 ≤ weight F η a := (Complex.nonneg_iff.mp ((h.positive a).diag_nonneg (i := η))).1

theorem Resolution.sum (h : Resolution F) (η : Word n) :
    ∑ a, weight F η a = 1 := by
  have he := congrArg (fun A : Operator (Word n) => (A η η).re) h.total
  simpa [Matrix.sum_apply,weight] using he

theorem Resolution.null_column (h : Resolution F) {a : ι} {η : Word n}
    (hw : weight F η a = 0) (ξ : Word n) : F a ξ η = 0 := by
  have he : F a η η = 0 := Complex.ext hw
    (Complex.nonneg_iff.mp ((h.positive a).diag_nonneg (i := η))).2.symm
  have hz : F a *ᵥ (Pi.single η 1) = 0 := by
    apply (h.positive a).dotProduct_mulVec_zero_iff.mp
    simp [Matrix.mulVec_single, he, dotProduct, Pi.single_apply]
  simpa [Matrix.mulVec_single] using congrFun hz ξ

theorem variance (h : Resolution F) (hm : Mean F z X) (η : Word n) (i : Fin 4) :
    ∑ a, weight F η a * (z a i - X η i)^2 =
      (∑ a, weight F η a * (z a i)^2) - (X η i)^2 := by
  calc
    _ = ∑ a, (weight F η a * (z a i)^2 -
        weight F η a * z a i * (2 * X η i) + weight F η a * (X η i)^2) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
        hm η i,h.sum η]
      ring

theorem forced (h : Resolution F) (hm : Mean F z X) (hs : Second F z X) : Supported F z X := by
  have hz : ∑ η, ∑ i, ∑ a, weight F η a * (z a i - X η i)^2 = 0 := by
    simp_rw [variance h hm, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hs
  have hn (η : Word n) (i : Fin 4) (a : ι) :
      0 ≤ weight F η a * (z a i - X η i)^2 := mul_nonneg (h.nonneg η a) (sq_nonneg _)
  have hi (η : Word n) (i : Fin 4) :
      0 ≤ ∑ a, weight F η a * (z a i - X η i)^2 := Finset.sum_nonneg fun a _ => hn η i a
  intro a η hne
  apply h.null_column
  have hη := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
    Finset.sum_nonneg (fun j _ => hi p j))).mp hz η (Finset.mem_univ _)
  by_contra hw
  apply hne
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hi η j)).mp hη i (Finset.mem_univ _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn η i b)).mp h' a (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left hw))

theorem moment (h : Resolution F) (hp : Supported F z X) (η : Word n) (f : EventPoint → ℝ) :
    ∑ a, weight F η a * f (z a) = f (X η) := by
  calc
    _ = ∑ a, weight F η a * f (X η) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases e : z a = X η
      · rw [e]
      · simp [weight,hp a η e η]
    _ = _ := by rw [← Finset.sum_mul,h.sum,one_mul]

theorem moments_iff (h : Resolution F) : Mean F z X ∧ Second F z X ↔ Supported F z X := by
  constructor
  · exact fun e => forced h e.1 e.2
  · intro hp
    refine ⟨fun η i => moment h hp η (fun x => x i),?_⟩
    unfold Second
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro i _
    exact moment h hp η (fun x => (x i)^2)


theorem region_eq (h : Resolution F) (hp : Supported F z X) (M : Set EventPoint) :
    region F z M = eventProjection n X M := by
  classical
  ext ξ η
  calc
    _ = ∑ a, if X η ∈ M then F a ξ η else 0 := by
      rw [region, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha hη hη
      · rfl
      · exact hp a η (fun he => hη (he ▸ ha)) ξ
      · exact (hp a η (fun he => ha (he.symm ▸ hη)) ξ).symm
      · rfl
    _ = _ := by
      have e : ∑ a, F a ξ η = (1 : Operator (Word n)) ξ η := by
        rw [← Matrix.sum_apply,h.total]
      by_cases hη : X η ∈ M
      · simp only [ite_eq_left hη,e]
        by_cases he : ξ = η
        · subst ξ
          simp [eventProjection,hη]
        · simp [eventProjection,he]
      · by_cases he : ξ = η
        · subst ξ
          simp [eventProjection,hη]
        · simp [eventProjection,he,hη]

theorem supported_of_region (h : Resolution F)
    (he : ∀ M, region F z M = eventProjection n X M) : Supported F z X := by
  classical
  intro a η hne
  apply h.null_column
  have e := congrArg (fun A : Operator (Word n) => (A η η).re) (he {z a})
  have hz : ∑ b, (if z b = z a then weight F η b else 0) = 0 := by
    simp [region, Matrix.sum_apply, eventProjection, Ne.symm hne] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro b _
    by_cases hba : z b = z a <;> simp [hba,weight]
  have hn (b : ι) (_ : b ∈ Finset.univ) :
      0 ≤ if z b = z a then weight F η b else 0 := by
    split
    · exact h.nonneg _ _
    · exact le_rfl
  simpa using (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz a (Finset.mem_univ _)

/-- Necessary and sufficient, even if the alternative effects are not
projectors, commute with nothing a priori, or split one value across many
names. Equality is asserted on regions, not on the extra names. -/
theorem sharp_iff (h : Resolution F) :
    Mean F z X ∧ Second F z X ↔ ∀ M, region F z M = eventProjection n X M :=
  (moments_iff h).trans ⟨region_eq h, supported_of_region h⟩

/-- The statistics are specified by scalar path tests before a candidate
event map is supplied. This is an equality of the actual D061 numerators
for arbitrary mixed inputs, including regions of weight zero. -/
theorem from_tests (T : Transports) (k : ℕ) (j : Word k) (h : Resolution F)
    (hm : Mean F z (testPoint T n k j)) (hs : Second F z (testPoint T n k j))
    (m : ℕ) (ρ : Operator (Word n × Copies SourceIndex m)) (o : Word n → ℂ)
    (M : Set EventPoint) :
    Matrix.trace (ρ * recordLift n m (region F z M * recordObservable n o)) =
      eventPushforward n (testPoint T n k j)
        (fun η => Matrix.trace (ρ * recordLift n m (E η η)) * o η) M := by
  rw [(sharp_iff h).mp ⟨hm,hs⟩ M]
  exact event_pushforward n m ρ _ o M


/-- Reproducing arbitrary scalar tests as operators follows on the nose.
Only completeness and support are used in this direction. -/
theorem functional (h : Resolution F) (hp : Supported F z X) (f : EventPoint → ℂ) :
    ∑ a, f (z a) • F a = recordObservable n (fun η => f (X η)) := by
  ext ξ η
  calc
    _ = ∑ a, f (X η) * F a ξ η := by
      rw [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      by_cases e : z a = X η
      · simp [e,Matrix.smul_apply]
      · simp [Matrix.smul_apply,hp a η e ξ]
    _ = _ := by
      rw [← Finset.mul_sum,← Matrix.sum_apply,h.total]
      by_cases he : ξ = η
      · subst ξ
        simp [recordObservable]
      · simp [recordObservable, he]

/-- For orthogonal projectors, matching the four operator responses
already forces the support. There is no second moment hypothesis. -/
theorem projective_support [DecidableEq ι]
    (hp : ∀ a b, F a * F b = if a = b then F a else 0)
    (ha : ∀ i, ∑ b, (z b i : ℂ) • F b = coordinateObservable n X i) :
    Supported F z X := by
  intro a η hne ξ
  by_contra hn
  apply hne
  funext i
  have e := congrArg (fun A => F a * A) (ha i)
  simp only [Matrix.mul_sum, Matrix.mul_smul, hp, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at e
  have he := congrArg (fun A : Operator (Word n) => A ξ η) e
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hn
  simpa only [Matrix.smul_apply, smul_eq_mul, coordinateObservable, Matrix.mul_diagonal,
    mul_comm] using he

/-- Necessary and sufficient, including unitarily rotated resolutions,
permutations, and refinements with repeated labels. -/
theorem projective_iff [DecidableEq ι] (h : Resolution F)
    (hp : ∀ a b, F a * F b = if a = b then F a else 0) :
    (∀ i, ∑ a, (z a i : ℂ) • F a = coordinateObservable n X i) ↔
      ∀ M, region F z M = eventProjection n X M :=
  ⟨fun ha => region_eq h (projective_support hp ha),
   fun he i => functional h (supported_of_region h he) (fun x => (x i : ℂ))⟩

end
end PalomarChallenge.Part9Draft.SharpPushforward
