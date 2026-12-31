module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.PriorResults
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open BoundaryV2.InheritedAction BoundaryV2.OrbitUniqueness
open scoped InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Zero innovation would keep the finite support invariant. Injectivity then
makes the restriction onto, so the inverse leaves it invariant as well.
Generation would force this finite support to be the infinite ambient space. -/
theorem generated_innovation {I : Type} [Infinite I] (S : FiniteSupport I)
    (U : positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I) (hg : Generated S.space U) :
    innovation S.space U ≠ 0 := by
  intro he
  have hf (x : positionHilbert I) (hx : x ∈ S.space) : U x ∈ S.space := by
    have hz := congrArg (fun L : S.space →L[ℂ] positionHilbert I => L ⟨x,hx⟩) he
    change U x - S.space.starProjection (U x) = 0 at hz
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm
  let R : S.space →ₗ[ℂ] S.space := (U : positionHilbert I →ₗ[ℂ] positionHilbert I).restrict hf
  have hi : Function.Injective R := fun _ _ h =>
    Subtype.ext (U.injective (congrArg Subtype.val h))
  have hb (x : positionHilbert I) (hx : x ∈ S.space) : U.symm x ∈ S.space := by
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
    have hy' : U (y : positionHilbert I) = x := congrArg Subtype.val hy
    rw [← hy', U.symm_apply_apply]
    exact y.property
  have ht := hg S.space S.space.isClosed_of_finiteDimensional le_rfl hf hb
  apply GaugeStatements.ambient_infinite_dimension I
  apply Module.Finite.of_surjective S.space.subtype
  exact fun x => ⟨⟨x, by rw [ht]; trivial⟩, rfl⟩

/-- In a generated infinite ambient space the only response test left after
the initial line and the forward spans is retention of the basis and its sum.
The earlier admission criterion constructs the inherited action. -/
theorem advances_iff_retention {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (U : ℕ → positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I)
    (hg : ∀ k, Generated (S k).space (U k)) :
    Advances S (fun k => U k) ↔
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (U k)) ∧
      ∀ k, RetainedQuestions (stdOrthonormalBasis ℂ (S k).space) (U k) := by
  rw [advances_iff S U hg]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun k => (c k).1⟩,
    fun ⟨a,b,c⟩ => ⟨a,b,fun k => ⟨c k, generated_innovation _ _ (hg k)⟩⟩⟩

section Answers
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {S : Submodule ℂ H} {T : Submodule ℂ K}
    {V : H ≃ₗᵢ[ℂ] H} {W : K ≃ₗᵢ[ℂ] K} {e : S ≃ₗᵢ[ℂ] T}

private theorem shift_answers (V : H ≃ₗᵢ[ℂ] H) (m n : ℤ) (x y : H) :
    inner ℂ ((V ^ m) x) ((V ^ n) y) = inner ℂ x ((V ^ (n-m)) y) := by
  rw [← (V ^ m).inner_map_map x ((V ^ (n-m)) y)]
  have h : (V ^ m) ((V ^ (n-m)) y) = (V ^ n) y := by
    change (V ^ m * V ^ (n-m)) y = _
    rw [← zpow_add, show m + (n-m) = n by omega]
  rw [h]

/-- All two-age comparisons are fixed by responses against the original
support. The compared moves can act on different ambient spaces. -/
theorem same_overlap_of_answers
    (h : ∀ (n : ℤ) (x y : S),
      inner ℂ (x : H) ((V ^ n) (y : H)) = inner ℂ (e x : K) ((W ^ n) (e y : K))) :
    SameOverlap e V W := by
  intro m n x y
  rw [shift_answers, shift_answers W, h]

variable [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ S]

/-- Responses transfer all retained lines from an advancing reference.
No inherited action or generation of the competitor is used for this step. -/
theorem retention_of_overlap (r : RealizedAdvance S)
    (h : SameOverlap e r.direction W) (w : T) : Retains W w := by
  apply retains_iff.mpr
  obtain ⟨y,rfl⟩ := e.surjective w
  intro x hx n
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [e.inner_map_map] at hx
  have he := h n 0 y z
  simp only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] at he
  exact he.symm.trans (separated_of_step r.sourceStep y z hx n)

end Answers

/-- Match an advancing reference on old-support responses at each grade.
The initial line and successive forward spans are checked on the competitor.
The competitor needs no advance, inheritance, innovation or growth witness. -/
theorem advances_of_orbit_answers {I J : Type} [Infinite I] [Infinite J]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (T : ℕ → FiniteSupport J) (U : ℕ → positionHilbert J ≃ₗᵢ[ℂ] positionHilbert J)
    (h0 : (T 0).space = initialSupport J)
    (next : ∀ k, (T (k+1)).space = forwardSupport (T k).space (U k))
    (hg : ∀ k, Generated (T k).space (U k))
    (e : ∀ k, (S k).space ≃ₗᵢ[ℂ] (T k).space)
    (h : ∀ k (n : ℤ) (x y : (S k).space),
      inner ℂ (x : positionHilbert I) (((r k).direction ^ n) (y : positionHilbert I)) =
      inner ℂ (e k x : positionHilbert J) ((U k ^ n) (e k y : positionHilbert J))) :
    Advances T (fun k => U k) := by
  refine (advances_iff_retention T U hg).mpr ⟨h0,next,?_⟩
  intro k
  have ht := retention_of_overlap (r k) (same_overlap_of_answers (h k))
  exact ⟨fun i => ht _, ht _⟩


section Labels
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {S : Submodule ℂ H} {T : Submodule ℂ K}
    {V : H ≃ₗᵢ[ℂ] H} {W : K ≃ₗᵢ[ℂ] K}

/-- Generation means that the closed span of the translates is the
whole space. A reducing summand missed by every test is excluded here. -/
theorem generated_iff_total_orbit : Generated S V ↔ Total (orbit S V) := by
  refine ⟨total_orbit, ?_⟩
  intro ht M hc hs hf hb
  have hspan : Submodule.span ℂ (Set.range (orbit S V)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,x⟩,rfl⟩
    change (V ^ n) (x : H) ∈ M
    induction n with
    | zero => simpa using hs x.property
    | succ n ih =>
      rw [Int.add_comm, zpow_add, zpow_one]
      exact hf _ ih
    | pred n ih =>
      rw [Int.sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg_one]
      exact hb _ ih
  have hh := Submodule.topologicalClosure_minimal _ hspan hc
  rw [Submodule.dense_iff_topologicalClosure_eq_top.mp ht] at hh
  exact top_unique hh

variable {ι : Type} {v : ι → S} {w : ι → T}

/-- Extending each response in both slots from a total family uses
linearity and conjugate symmetry, without extra labels. -/
private theorem extend_label_answers (V : H →L[ℂ] H) (W : K →L[ℂ] K) (hv : Total v) (e : S ≃ₗᵢ[ℂ] T)
    (h : ∀ i j, inner ℂ (v i : H) (V (v j : H)) =
      inner ℂ (e (v i) : K) (W (e (v j) : K))) (x y : S) :
    inner ℂ (x : H) (V (y : H)) = inner ℂ (e x : K) (W (e y : K)) := by
  let E := T.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let P := V.comp S.subtypeL
  let Q := W.comp E
  have h' (i : ι) : (innerSL ℂ (v i : H)).comp P = (innerSL ℂ (E (v i))).comp Q := by
    apply ContinuousLinearMap.ext_on hv
    rintro _ ⟨j,rfl⟩
    exact h i j
  have h'' : (innerSL ℂ (P y)).comp S.subtypeL = (innerSL ℂ (Q y)).comp E := by
    apply ContinuousLinearMap.ext_on hv
    rintro _ ⟨i,rfl⟩
    change inner ℂ (P y) (v i : H) = inner ℂ (Q y) (E (v i))
    rw [← inner_conj_symm, ← inner_conj_symm (Q y)]
    exact congrArg (starRingEnd ℂ) (congrArg (fun L : S →L[ℂ] ℂ => L y) (h' i))
  rw [← inner_conj_symm, ← inner_conj_symm (e x : K)]
  exact congrArg (starRingEnd ℂ) (congrArg (fun L : S →L[ℂ] ℂ => L x) h'')

private theorem negative_answer (V : H ≃ₗᵢ[ℂ] H) (n : ℕ) (x y : H) :
    inner ℂ x ((V ^ (-(n : ℤ))) y) = inner ℂ ((V ^ n) x) y := by
  simpa using (shift_answers V n 0 x y).symm

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]

/-- Matching forward readings on total old labels already determines the
unique old-space identification and every two-age overlap. Age zero invokes
the original Gram theorem. Matching inverse readings is a consequence. -/
theorem label_answers_overlap (hv : Total v) (hw : Total w)
    (h : ∀ (n : ℕ) i j, inner ℂ (v i : H) ((V ^ n) (v j : H)) =
      inner ℂ (w i : K) ((W ^ n) (w j : K))) :
    ∃! e : S ≃ₗᵢ[ℂ] T, (∀ i, e (v i) = w i) ∧ SameOverlap e V W := by
  have hz : EqualGram v w := by
    intro i j
    change inner ℂ (v i : H) (v j : H) = inner ℂ (w i : K) (w j : K)
    simpa only [pow_zero, LinearIsometryEquiv.coe_one, id_eq] using h 0 i j
  obtain ⟨e,he,hu⟩ := (match_iff hv hw).mp hz
  refine ⟨e,⟨he,same_overlap_of_answers ?_⟩,fun f hf => hu f hf.1⟩
  have hn (n : ℕ) (x y : S) : inner ℂ (x : H) ((V ^ n) (y : H)) =
      inner ℂ (e x : K) ((W ^ n) (e y : K)) := by
    apply extend_label_answers (V ^ n).toContinuousLinearEquiv.toContinuousLinearMap
      (W ^ n).toContinuousLinearEquiv.toContinuousLinearMap hv e
    intro i j
    rw [he,he]
    exact h n i j
  intro n x y
  cases n with
  | ofNat n => simpa using hn n x y
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, negative_answer, negative_answer]
    rw [← inner_conj_symm, hn, inner_conj_symm]

end Labels

/-- A competitor matching forward answers on total labels inherits every
advance. Its ambient vectors must be generated by the observed orbits.
No support identification, inherited action or innovation is supplied. -/
theorem advances_of_label_answers {I J : Type} [Infinite I] [Infinite J]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (T : ℕ → FiniteSupport J) (U : ℕ → positionHilbert J ≃ₗᵢ[ℂ] positionHilbert J)
    (h0 : (T 0).space = initialSupport J)
    (next : ∀ k, (T (k+1)).space = forwardSupport (T k).space (U k))
    (ht : ∀ k, Total (orbit (T k).space (U k))) {ι : ℕ → Type}
    (v : ∀ k, ι k → (S k).space) (w : ∀ k, ι k → (T k).space)
    (hv : ∀ k, Total (v k)) (hw : ∀ k, Total (w k))
    (h : ∀ k (n : ℕ) i j,
      inner ℂ (v k i : positionHilbert I) (((r k).direction ^ n) (v k j : positionHilbert I)) =
      inner ℂ (w k i : positionHilbert J) ((U k ^ n) (w k j : positionHilbert J))) :
    Advances T (fun k => U k) := by
  choose e he using fun k => (label_answers_overlap (hv k) (hw k) (h k)).exists
  apply advances_of_orbit_answers S r T U h0 next (fun k => generated_iff_total_orbit.mpr (ht k)) e
  intro k n x y
  simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] using (he k).2 0 n x y


section Stationarity
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A map on arbitrary vectors is forced to be unitary when it shifts a
total two-sided record and preserves the response against each shifted
test. Preservation on the record supplies the Gram comparison. All-input
readings determine the original map even outside the labelled vectors. -/
theorem stationary_record_unitary (F : H → H) (a : ℤ → ι → H)
    (ht : Total (fun p : ℤ × ι => a p.1 p.2))
    (hshift : ∀ n i, F (a n i) = a (n+1) i)
    (hresp : ∀ n i x, inner ℂ (a (n+1) i) (F x) = inner ℂ (a n i) x) :
    ∃! U : H ≃ₗᵢ[ℂ] H, (∀ x, U x = F x) ∧ ∀ n i, (U ^ (n : ℤ)) (a 0 i) = a n i := by
  let f := fun p : ℤ × ι => a p.1 p.2
  let g := fun p : ℤ × ι => a (p.1+1) p.2
  have hg : Total g := by
    have hr : Set.range g = Set.range f := by
      ext y
      constructor
      · rintro ⟨⟨n,i⟩,rfl⟩
        exact ⟨(n+1,i),rfl⟩
      · rintro ⟨⟨n,i⟩,rfl⟩
        exact ⟨(n-1,i),by simp [f,g]⟩
    unfold Total
    rw [hr]
    exact ht
  have he : EqualGram f g := by
    rintro ⟨n,i⟩ ⟨m,j⟩
    exact ((hresp n i (a m j)).symm.trans
      (congrArg (inner ℂ (a (n+1) i)) (hshift m j)))
  obtain ⟨U,hU,hu⟩ := (match_iff ht hg).mp he
  have hu' (n : ℤ) (i : ι) : U (a n i) = a (n+1) i := hU (n,i)
  have hF (x : H) : U x = F x := by
    have hL : innerSL ℂ (U x) = innerSL ℂ (F x) := by
      apply ContinuousLinearMap.ext_on hg
      rintro _ ⟨⟨n,i⟩,rfl⟩
      change inner ℂ (U x) (a (n+1) i) = inner ℂ (F x) (a (n+1) i)
      rw [← inner_conj_symm, ← inner_conj_symm (F x), hresp, ← hu', U.inner_map_map]
    exact ext_inner_right ℂ fun y => congrArg (fun L : H →L[ℂ] ℂ => L y) hL
  refine ⟨U,⟨hF,?_⟩,fun W hw => DFunLike.ext _ _ fun x => (hw.1 x).trans (hF x).symm⟩
  intro n i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.add_comm, zpow_add, zpow_one]
    change U ((U ^ (n : ℤ)) (a 0 i)) = a (1 + (n : ℤ)) i
    rw [ih,hu',Int.add_comm]
  | pred n ih =>
    rw [Int.sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg_one]
    apply U.injective
    change U (U.symm ((U ^ (-(n : ℤ))) (a 0 i))) = U (a (-1 + (-(n : ℤ))) i)
    rw [U.apply_symm_apply, ih, hu',show -1 + -(n : ℤ) + 1 = -(n : ℤ) by omega]

end Stationarity

/-- Exact test without an advancing reference. On total stationary records
with the initial line and least-span updates, there is an advance at every
grade iff each forward response matrix is scalar times its age-zero Gram
matrix. The scalar can depend on the grade and age. -/
theorem advances_iff_stationary_answers {J : Type} [Infinite J]
    (T : ℕ → FiniteSupport J) (F : ℕ → positionHilbert J → positionHilbert J)
    (h0 : (T 0).space = initialSupport J)
    (next : ∀ k (M : Submodule ℂ (positionHilbert J)), (T (k+1)).space ≤ M ↔
      (T k).space ≤ M ∧ ∀ x ∈ (T k).space, F k x ∈ M)
    {ι : ℕ → Type} (w : ∀ k, ι k → (T k).space)
    (hw : ∀ k, Total (w k))
    (a : ∀ k, ℤ → ι k → positionHilbert J)
    (ha : ∀ k i, a k 0 i = (w k i : positionHilbert J))
    (ht : ∀ k, Total (fun p : ℤ × ι k => a k p.1 p.2))
    (hshift : ∀ k n i, F k (a k n i) = a k (n+1) i)
    (hresp : ∀ k n i x, inner ℂ (a k (n+1) i) (F k x) = inner ℂ (a k n i) x)
    : Advances T F ↔ ∀ k (n : ℕ), ∃ c : ℂ, ∀ i j,
      inner ℂ (a k 0 i) (a k n j) = c * inner ℂ (a k 0 i) (a k 0 j) := by
  choose U hu using fun k =>
    (stationary_record_unitary (F k) (a k) (ht k) (hshift k) (hresp k)).exists
  have hnext (k : ℕ) : (T (k+1)).space = forwardSupport (T k).space (U k) := by
    have hle (M : Submodule ℂ (positionHilbert J)) :
        (T (k+1)).space ≤ M ↔ forwardSupport (T k).space (U k) ≤ M := by
      rw [next,forwardSupport,sup_le_iff,Submodule.map_le_iff_le_comap]
      apply and_congr_right
      intro _
      exact ⟨fun h x hx => show U k x ∈ M by rw [(hu k).1]; exact h x hx,
        fun h x hx => by rw [← (hu k).1]; exact h hx⟩
    exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
  have htot (k : ℕ) : Total (orbit (T k).space (U k)) := by
    apply Dense.mono _ (ht k)
    apply Submodule.span_mono
    rintro _ ⟨⟨n,i⟩,rfl⟩
    exact ⟨(n,w k i),by simpa only [orbit,ha] using (hu k).2 n i⟩
  have hF : F = fun k => ⇑(U k) := funext fun k => funext fun x => ((hu k).1 x).symm
  have hg (k : ℕ) := generated_iff_total_orbit.mpr (htot k)
  have hr (k : ℕ) (n : ℕ) (i : ι k) :
      a k n i = (U k ^ n) (w k i : positionHilbert J) := by
    rw [← (hu k).2 (n : ℤ) i,ha,zpow_natCast]
  rw [hF,advances_iff_retention T U hg]
  constructor
  · rintro ⟨_,_,hq⟩ k n
    obtain ⟨c,hc⟩ := scalar_iff_overlap.mp
      ((orbit_iff_scalar _).mp ((questions_iff _).mp (hq k)))
    refine ⟨c n, fun i j => ?_⟩
    rw [hr,ha,ha]
    change inner ℂ (w k i : positionHilbert J) ((U k ^ n) (w k j : positionHilbert J)) = c n * inner ℂ (w k i) (w k j)
    simpa only [zpow_zero,LinearIsometryEquiv.coe_one,id_eq,sub_zero,zpow_natCast]
      using hc 0 n (w k i) (w k j)
  intro hs
  refine ⟨h0,hnext,?_⟩
  intro k
  have hn (n : ℕ) (x y : (T k).space) (hxy : inner ℂ x y = 0) :
      inner ℂ (x : positionHilbert J) ((U k ^ n) (y : positionHilbert J)) = 0 := by
    obtain ⟨c,hc⟩ := hs k n
    have eq := extend_label_answers (U k ^ n).toContinuousLinearEquiv.toContinuousLinearMap
      (c • ContinuousLinearMap.id ℂ (positionHilbert J)) (hw k)
      (LinearIsometryEquiv.refl ℂ (T k).space) (fun i j => by
        change inner ℂ (w k i : positionHilbert J) ((U k ^ n) (w k j : positionHilbert J)) =
          inner ℂ (w k i : positionHilbert J) (c • (w k j : positionHilbert J))
        rw [inner_smul_right]
        simpa only [hr k n,ha] using hc i j) x y
    change inner ℂ (x : positionHilbert J) ((U k ^ n) (y : positionHilbert J)) =
      inner ℂ (x : positionHilbert J) (c • (y : positionHilbert J)) at eq
    rw [eq, inner_smul_right]
    exact (congrArg (c * ·) hxy).trans (mul_zero _)
  have all (x : (T k).space) : Retains (U k) x := by
    apply retains_iff.mpr
    intro y hxy n
    cases n with
    | ofNat n =>
      rw [inner_eq_zero_symm]
      simpa using hn n y x (inner_eq_zero_symm.mp hxy)
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, inner_eq_zero_symm, negative_answer, inner_eq_zero_symm]
      exact hn _ x y hxy
  exact ⟨fun _ => all _, all _⟩

/-- Start with arbitrary candidate maps. Their stationary, total records
supply unitarity and generation. Matching the old forward answers then
supplies every advance. The support update tests the least span containing
the old vectors and their images, with no linearity in the input type. -/
theorem advances_of_stationary_labels {I J : Type} [Infinite I] [Infinite J]
    (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
    (T : ℕ → FiniteSupport J) (F : ℕ → positionHilbert J → positionHilbert J)
    (h0 : (T 0).space = initialSupport J)
    (next : ∀ k (M : Submodule ℂ (positionHilbert J)), (T (k+1)).space ≤ M ↔
      (T k).space ≤ M ∧ ∀ x ∈ (T k).space, F k x ∈ M)
    {ι : ℕ → Type} (v : ∀ k, ι k → (S k).space) (w : ∀ k, ι k → (T k).space)
    (_hv : ∀ k, Total (v k)) (hw : ∀ k, Total (w k))
    (a : ∀ k, ℤ → ι k → positionHilbert J)
    (ha : ∀ k i, a k 0 i = (w k i : positionHilbert J))
    (ht : ∀ k, Total (fun p : ℤ × ι k => a k p.1 p.2))
    (hshift : ∀ k n i, F k (a k n i) = a k (n+1) i)
    (hresp : ∀ k n i x, inner ℂ (a k (n+1) i) (F k x) = inner ℂ (a k n i) x)
    (h : ∀ k (n : ℕ) i j,
      inner ℂ (v k i : positionHilbert I) (((r k).direction ^ n) (v k j : positionHilbert I)) =
      inner ℂ (a k 0 i) (a k n j)) : Advances T F := by
  apply (advances_iff_stationary_answers T F h0 next w hw a ha ht hshift hresp).mpr
  intro k n
  have hs := (orbit_iff_scalar (stdOrthonormalBasis ℂ (S k).space) (V := (r k).direction)).mp
    ⟨fun _ => separated_of_step (r k).sourceStep _,separated_of_step (r k).sourceStep _⟩
  obtain ⟨c,hc⟩ := scalar_iff_overlap.mp hs
  refine ⟨c n, fun i j => ?_⟩
  have hz : inner ℂ (a k 0 i) (a k 0 j) = inner ℂ (v k i : positionHilbert I) (v k j : positionHilbert I) := by
    simpa using (h k 0 i j).symm
  rw [← h,hz]
  change inner ℂ (v k i : positionHilbert I) (((r k).direction ^ n) (v k j : positionHilbert I)) = c n * inner ℂ (v k i) (v k j)
  simpa only [zpow_zero,LinearIsometryEquiv.coe_one,id_eq,sub_zero,zpow_natCast]
    using hc 0 n (v k i) (v k j)

end
end PalomarChallenge.Uniqueness.Joint
