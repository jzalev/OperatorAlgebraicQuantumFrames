module
public import Solution.InheritedAction
@[expose] public section

/-!
# The orbit data determine a generated unitary system

Fix one comparison between the old supports. The complete overlap kernel
of their translates is an exact invariant of a generated unitary move.
The comparison extends uniquely, simultaneously for every integer time.
For whole-frame moves the invariant reduces to a sequence of scalars.
-/

namespace BoundaryV2.OrbitUniqueness
open InheritedAction
open scoped InnerProductSpace BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

section DenseFamilies
variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Total (v : ι → H) : Prop := Dense (Submodule.span ℂ (Set.range v) : Set H)

def EqualGram (v : ι → H) (w : ι → K) : Prop :=
  ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)

private def pairs (v : ι → H) (w : ι → K) : Submodule ℂ (H × K) :=
  Submodule.span ℂ (Set.range fun i => (v i,w i))

private theorem inner_pairs {v : ι → H} {w : ι → K} (h : EqualGram v w)
    (p q : H × K) (hp : p ∈ pairs v w) (hq : q ∈ pairs v w) :
    inner ℂ p.1 q.1 = inner ℂ p.2 q.2 := by
  refine Submodule.span_induction₂
    (p := fun a b _ _ => inner ℂ a.1 b.1 = inner ℂ a.2 b.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact h i j
  · intro a _
    simp
  · intro a _
    simp
  · intro a b c _ _ _ ha hb
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, ha, hb]
  · intro a b c _ _ _ hb hc
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hb, hc]
  · intro r a b _ _ hab
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hab]
  · intro r a b _ _ hab
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hab]

private theorem equal_norm {v : ι → H} {w : ι → K} (h : EqualGram v w)
    (p : (pairs v w).topologicalClosure) : ‖p.val.1‖ = ‖p.val.2‖ := by
  have closed : IsClosed {z : H × K | ‖z.1‖ = ‖z.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  apply closure_minimal _ closed p.property
  intro z hz
  change ‖z.1‖ = ‖z.2‖
  have he : ‖z.1‖ ^ 2 = ‖z.2‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, inner_pairs h z z hz hz]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem onto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {v : ι → H} (hv : Total v) (f : E →ₗᵢ[ℂ] H) (h : ∀ i, ∃ x, f x = v i) :
    Function.Surjective f := by
  have sub : Submodule.span ℂ (Set.range v) ≤ LinearMap.range f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have cl : IsClosed (Set.range f) := f.isometry.isClosedEmbedding.isClosed_range
  intro y
  exact closure_minimal (s := (Submodule.span ℂ (Set.range v) : Set H)) sub cl (hv y)

theorem total_ext {v : ι → H} (hv : Total v) {U W : H ≃ₗᵢ[ℂ] K}
    (h : ∀ i, U (v i) = W (v i)) : U = W := by
  have e : U.toContinuousLinearEquiv.toContinuousLinearMap =
      W.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hv
    rintro _ ⟨i,rfl⟩
    exact h i
  exact DFunLike.ext _ _ fun x => congrArg (fun f : H →L[ℂ] K => f x) e

variable [CompleteSpace H] [CompleteSpace K]

/-- The closed span of the paired vectors is a graph. Both coordinate
projections on that graph are surjective linear isometries. -/
theorem match_iff {v : ι → H} {w : ι → K} (hv : Total v) (hw : Total w) :
    EqualGram v w ↔ ∃! U : H ≃ₗᵢ[ℂ] K, ∀ i, U (v i) = w i := by
  constructor
  · intro h
    let G := (pairs v w).topologicalClosure
    let a : G →ₗᵢ[ℂ] H :=
      { toFun := fun p => p.val.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun p => by
          change ‖p.val.1‖ = ‖p.val‖
          rw [Prod.norm_def, equal_norm h p, max_self] }
    let b : G →ₗᵢ[ℂ] K :=
      { toFun := fun p => p.val.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun p => by
          change ‖p.val.2‖ = ‖p.val‖
          rw [Prod.norm_def, equal_norm h p, max_self] }
    let u : ι → G := fun i =>
      ⟨(v i,w i), (pairs v w).le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)⟩
    let A := LinearIsometryEquiv.ofSurjective a (onto hv a fun i => ⟨u i,rfl⟩)
    let B := LinearIsometryEquiv.ofSurjective b (onto hw b fun i => ⟨u i,rfl⟩)
    let U := A.symm.trans B
    have hu (i : ι) : U (v i) = w i := by
      change B (A.symm (A (u i))) = B (u i)
      rw [A.symm_apply_apply]
    exact ⟨U,hu,fun W hw' => total_ext hv fun i => (hw' i).trans (hu i).symm⟩
  · rintro ⟨U,h,_⟩ i j
    rw [← h i, ← h j, U.inner_map_map]

end DenseFamilies

section Orbits
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {S : Submodule ℂ H} {T : Submodule ℂ K}
variable {V : H ≃ₗᵢ[ℂ] H} {W : K ≃ₗᵢ[ℂ] K} {J : S ≃ₗᵢ[ℂ] T}

def orbit (S : Submodule ℂ H) (V : H ≃ₗᵢ[ℂ] H) (p : ℤ × S) : H :=
  (V ^ p.1) (p.2 : H)

theorem total_orbit (hg : Generated S V) : Total (orbit S V) := by
  let L := Submodule.span ℂ (Set.range (orbit S V))
  have stable (U : H ≃ₗᵢ[ℂ] H) (step : ∀ n : ℤ, ∃ m : ℤ, U * V ^ n = V ^ m) :
      ∀ x ∈ L.topologicalClosure, U x ∈ L.topologicalClosure := by
    let F := U.toContinuousLinearEquiv.toContinuousLinearMap
    have hsub : L.map F.toLinearMap ≤ L := by
      unfold L
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨⟨n,x⟩,rfl⟩,rfl⟩
      obtain ⟨m,hm⟩ := step n
      refine ⟨(m,x),?_⟩
      change (V ^ m) (x : H) = (U * V ^ n) (x : H)
      rw [hm]
    have he := (L.topologicalClosure_map F).trans (Submodule.topologicalClosure_mono hsub)
    exact fun x hx => he ⟨x,hx,rfl⟩
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply hg L.topologicalClosure L.isClosed_topologicalClosure
  · intro x hx
    apply L.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨(0,⟨x,hx⟩), by simp [orbit]⟩
  · apply stable
    exact fun n => ⟨1+n, by rw [zpow_add, zpow_one]⟩
  · apply stable
    exact fun n => ⟨-1+n, by rw [zpow_add, zpow_neg_one]; rfl⟩

def targetOrbit (J : S ≃ₗᵢ[ℂ] T) (W : K ≃ₗᵢ[ℂ] K) (p : ℤ × S) : K :=
  (W ^ p.1) (J p.2 : K)

theorem total_target (J : S ≃ₗᵢ[ℂ] T) (hg : Generated T W) : Total (targetOrbit J W) := by
  have he : Set.range (targetOrbit J W) = Set.range (orbit T W) := by
    ext x
    constructor
    · rintro ⟨⟨n,y⟩,rfl⟩
      exact ⟨(n,J y),rfl⟩
    · rintro ⟨⟨n,y⟩,rfl⟩
      exact ⟨(n,J.symm y), by simp [targetOrbit, orbit]⟩
  unfold Total
  rw [he]
  exact total_orbit hg

def SameOverlap (J : S ≃ₗᵢ[ℂ] T) (V : H ≃ₗᵢ[ℂ] H) (W : K ≃ₗᵢ[ℂ] K) : Prop :=
  ∀ (m n : ℤ) (x y : S), inner ℂ ((V ^ m) (x : H)) ((V ^ n) (y : H)) =
    inner ℂ ((W ^ m) (J x : K)) ((W ^ n) (J y : K))

def Compares (J : S ≃ₗᵢ[ℂ] T) (V : H ≃ₗᵢ[ℂ] H) (W : K ≃ₗᵢ[ℂ] K)
    (U : H ≃ₗᵢ[ℂ] K) : Prop :=
  (∀ x : S, U (x : H) = (J x : K)) ∧ ∀ x : H, U (V x) = W (U x)

/-- Transport and the old comparison fix all the integer translates. -/
theorem Compares.translates {U : H ≃ₗᵢ[ℂ] K} (h : Compares J V W U) (n : ℤ) (x : S) :
    U ((V ^ n) (x : H)) = (W ^ n) (J x : K) := by
  induction n with
  | zero => simpa using h.1 x
  | succ n ih =>
    rw [Int.add_comm, zpow_add, zpow_add, zpow_one, zpow_one]
    change U (V ((V ^ (n : ℤ)) (x : H))) = W ((W ^ (n : ℤ)) (J x : K))
    rw [h.2, ih]
  | pred n ih =>
    rw [Int.sub_eq_add_neg, Int.add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one]
    change U (V.symm ((V ^ (-(n : ℤ))) (x : H))) = W.symm ((W ^ (-(n : ℤ))) (J x : K))
    apply W.injective
    rw [← h.2, V.apply_symm_apply, W.apply_symm_apply, ih]

theorem compares_iff {U : H ≃ₗᵢ[ℂ] K} (hg : Generated S V) :
    Compares J V W U ↔ ∀ p, U (orbit S V p) = targetOrbit J W p := by
  constructor
  · exact fun h p => h.translates p.1 p.2
  · intro h
    constructor
    · exact fun x => by simpa [orbit, targetOrbit] using h (0,x)
    · have he : V.trans U = U.trans W := by
        apply total_ext (total_orbit hg)
        rintro ⟨n,x⟩
        change U (V (orbit S V (n,x))) = W (U (orbit S V (n,x)))
        rw [h]
        simpa only [orbit, targetOrbit, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul,
          Function.comp_apply] using h (1+n,x)
      exact fun x => congrArg (fun R : H ≃ₗᵢ[ℂ] K => R x) he

variable [CompleteSpace H] [CompleteSpace K]

/-- Agreement of the full overlap data characterizes a unique simultaneous
comparison, even without the whole-frame assumption. -/
theorem orbit_uniqueness (hs : Generated S V) (ht : Generated T W) :
    SameOverlap J V W ↔ ∃! U, Compares J V W U := by
  have he : SameOverlap J V W ↔ EqualGram (orbit S V) (targetOrbit J W) :=
    ⟨fun h x y => h x.1 y.1 x.2 y.2, fun h m n x y => h (m,x) (n,y)⟩
  rw [he, match_iff (total_orbit hs) (total_target J ht)]
  simp only [compares_iff hs]

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]

/-- On a whole-frame system the scalar response can be read on *any*
chosen unit vector of the old support. No nonvanishing condition is imposed
on these readings at later times. -/
theorem returns_from_one_vector (hs : Generated S V) (m : WholeFrameStep S V)
    {e : S} (he : ‖e‖ = 1) (a b : ℤ) (x y : S) :
    inner ℂ ((V ^ a) (x : H)) ((V ^ b) (y : H)) =
      inner ℂ (e : H) ((V ^ (b-a)) (e : H)) * inner ℂ x y := by
  obtain ⟨c,hc⟩ := scalar_iff_overlap.mp ((scalar_iff_step hs).mpr ⟨m⟩)
  have hh (n : ℤ) : inner ℂ (e : H) ((V ^ n) (e : H)) = c n := by
    simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq, sub_zero,
      inner_self_eq_norm_sq_to_K, he, RCLike.ofReal_one, one_pow, mul_one] using hc 0 n e e
  rw [hh, hc]

/-- A scalar sequence on one old unit vector is a complete invariant for
generated whole-frame moves, relative to the chosen old comparison J. -/
theorem one_vector_iff (hs : Generated S V) (ht : Generated T W)
    (ms : WholeFrameStep S V) (mt : WholeFrameStep T W) {e : S} (he : ‖e‖ = 1) :
    (∀ n : ℤ, inner ℂ (e : H) ((V ^ n) (e : H)) =
      inner ℂ (J e : K) ((W ^ n) (J e : K))) ↔ ∃! U, Compares J V W U := by
  rw [← orbit_uniqueness hs ht]
  constructor
  · intro h a b x y
    have ht' : ‖J e‖ = 1 := (J.norm_map e).trans he
    rw [returns_from_one_vector hs ms he, returns_from_one_vector ht mt ht',
      J.inner_map_map, h]
  · intro h n
    simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] using h 0 n e e

end Orbits

/-! ### Labelled families

The alphabet may index a different unitary at each grade or history. Words
record products with the most recent letter at the head. The result uses
all finite words in that alphabet. Include inverse labels if they are
needed to generate the space. For the old-support comparison take the
initial vectors indexed by x ∈ S to be x and J x, respectively.
-/
section Words
variable {H K α ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def run (V : α → H ≃ₗᵢ[ℂ] H) (v : ι → H) : List α → ι → H
  | [], i => v i
  | a :: rest, i => V a (run V v rest i)

def words (V : α → H ≃ₗᵢ[ℂ] H) (v : ι → H) (p : List α × ι) : H :=
  run V v p.1 p.2

def MatchesGates (V : α → H ≃ₗᵢ[ℂ] H) (W : α → K ≃ₗᵢ[ℂ] K)
    (v : ι → H) (w : ι → K) (U : H ≃ₗᵢ[ℂ] K) : Prop :=
  (∀ i, U (v i) = w i) ∧ ∀ a x, U (V a x) = W a (U x)

variable {V : α → H ≃ₗᵢ[ℂ] H} {W : α → K ≃ₗᵢ[ℂ] K} {v : ι → H} {w : ι → K}

/-- Intertwining all gates at once is equivalent to matching the entire
labelled tree of vectors when its span is dense in the source. -/
theorem gates_iff_words (hv : Total (words V v)) (U : H ≃ₗᵢ[ℂ] K) :
    MatchesGates V W v w U ↔ ∀ p, U (words V v p) = words W w p := by
  constructor
  · rintro h ⟨l,i⟩
    change U (run V v l i) = run W w l i
    induction l with
    | nil => exact h.1 i
    | cons a l ih => rw [run, run, h.2, ih]
  · intro h
    refine ⟨fun i => h ([],i), ?_⟩
    intro a x
    have he : (V a).trans U = U.trans (W a) := by
      apply total_ext hv
      rintro ⟨l,i⟩
      change U (V a (words V v (l,i))) = W a (U (words V v (l,i)))
      rw [h]
      exact h (a::l,i)
    exact congrArg (fun R : H ≃ₗᵢ[ℂ] K => R x) he

/-- One comparison for all labels and all levels, including all overlaps
between different words. Distinct gates may have distinct actions. -/
theorem labelled_uniqueness [CompleteSpace H] [CompleteSpace K]
    (hv : Total (words V v)) (hw : Total (words W w)) :
    (∀ (s t : List α) (i j : ι), inner ℂ (run V v s i) (run V v t j) =
      inner ℂ (run W w s i) (run W w t j)) ↔
    ∃! U, MatchesGates V W v w U := by
  have h : (∀ (s t : List α) (i j : ι), inner ℂ (run V v s i) (run V v t j) =
      inner ℂ (run W w s i) (run W w t j)) ↔ EqualGram (words V v) (words W w) :=
    ⟨fun f p q => f p.1 q.1 p.2 q.2, fun f s t i j => f (s,i) (t,j)⟩
  rw [h, match_iff hv hw]
  simp only [gates_iff_words hv]

end Words
end
end BoundaryV2.OrbitUniqueness
