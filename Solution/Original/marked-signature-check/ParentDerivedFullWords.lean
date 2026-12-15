module
public import ParentDerivedFullCarrier
@[expose] public section

/-!
Bounded linear-span computation from a single parent. The length bounds
count compositions inside the finite algebra, not frame updates.
-/
namespace ParentDerivedFullWords
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic ParentDerivedFullCarrier
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 16000

def generators (V : U4) : Set EndM :=
  ({S | ∃ p : Face, S = twoSided (faceLeftGram V p) 1} ∪
   {S | ∃ q : Face, S = twoSided 1 (faceLeftGram V q)} ∪
   {S | ∃ p : Face, S = barredUnitary (W V p)})

def letters (V : U4) : Set EndM := generators V ∪ (fun S : EndM => Sᴴ) '' generators V

theorem letter_mem (V : U4) (S : EndM) (h : S ∈ letters V) :
    S ∈ actualSectorAlgebra V := by
  rw [← quadratic_eq_actual]
  change S ∈ StarAlgebra.adjoin ℂ (generators V)
  rcases h with h|⟨T,hT,rfl⟩
  · exact StarAlgebra.subset_adjoin ℂ _ h
  · exact star_mem (StarAlgebra.subset_adjoin ℂ _ hT)

section Bound
variable {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
variable (V : U4) (f : EndM → D → D) (e : D)

def step (L : Submodule ℂ D) : Submodule ℂ D :=
  L ⊔ Submodule.span ℂ {Y | ∃ T ∈ letters V, ∃ X ∈ L, f T X = Y}

def words : ℕ → Submodule ℂ D
  | 0 => ℂ ∙ e
  | n+1 => step V f (words n)

omit [FiniteDimensional ℂ D] in
theorem inc (n : ℕ) : words V f e n ≤ words V f e (n+1) := by
  rw [words,step]
  exact le_sup_left

omit [FiniteDimensional ℂ D] in
theorem unit_mem (n : ℕ) : e ∈ words V f e n := by
  induction n with
  | zero => exact Submodule.mem_span_singleton_self e
  | succ n ih => exact inc V f e n ih

omit [FiniteDimensional ℂ D] in
theorem fixed_of_eq (L : Submodule ℂ D) (h : step V f L = L) :
    ∀ T ∈ letters V, ∀ X ∈ L, f T X ∈ L := by
  intro T ht X hx
  rw [← h]
  exact (show Submodule.span ℂ {Y | ∃ T ∈ letters V, ∃ X ∈ L, f T X = Y} ≤ step V f L
    from le_sup_right) (Submodule.subset_span ⟨T,ht,X,hx,rfl⟩)

theorem stable_step (he : e ≠ 0) (n : ℕ) (hd : Module.finrank ℂ D ≤ n+1) :
    step V f (words V f e n) = words V f e n := by
  have grow (k : ℕ) : step V f (words V f e k) ≠ words V f e k →
      k + 1 < Module.finrank ℂ (words V f e (k+1)) := by
    induction k with
    | zero =>
      intro hn
      have hlt : words V f e 0 < words V f e 1 :=
        lt_of_le_of_ne (inc V f e 0) (Ne.symm hn)
      have h := Submodule.finrank_lt_finrank_of_lt hlt
      rwa [show words V f e 0 = ℂ ∙ e from rfl,finrank_span_singleton he] at h
    | succ k ih =>
      intro hn
      have hprev : step V f (words V f e k) ≠ words V f e k := by
        intro h
        apply hn
        rw [words,h,h]
      have hlt : words V f e (k+1) < words V f e (k+1+1) :=
        lt_of_le_of_ne (inc V f e _) (Ne.symm hn)
      exact lt_of_le_of_lt (ih hprev) (Submodule.finrank_lt_finrank_of_lt hlt)
  by_contra hn
  exact (not_lt_of_ge ((words V f e (n+1)).finrank_le.trans hd)) (grow n hn)

omit [FiniteDimensional ℂ D] in
theorem words_in (L : Submodule ℂ D) (he : e ∈ L)
    (h : ∀ T ∈ actualSectorAlgebra V, ∀ X ∈ L, f T X ∈ L) (n : ℕ) :
    words V f e n ≤ L := by
  induction n with
  | zero =>
    rw [words]
    apply Submodule.span_le.mpr
    intro X hx
    rwa [Set.mem_singleton_iff.mp hx]
  | succ n ih =>
    rw [words,step]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨T,ht,X,hx,rfl⟩
    exact h T (letter_mem V T ht) X (ih hx)

omit [FiniteDimensional ℂ D] in
theorem extend (L : Submodule ℂ D) (h : step V f L = L)
    (ha : ∀ S T X, f (S + T) X = f S X + f T X)
    (hm : ∀ S T X, f (S * T) X = f S (f T X))
    (hz : ∀ (z : ℂ) X, f (z • 1) X = z • X)
    (T : EndM) (ht : T ∈ actualSectorAlgebra V) :
    ∀ X ∈ L, f T X ∈ L := by
  rw [← quadratic_eq_actual] at ht
  change T ∈ StarAlgebra.adjoin ℂ (generators V) at ht
  have he : (∀ X ∈ L, f T X ∈ L) ∧ (∀ X ∈ L, f Tᴴ X ∈ L) := by
    induction ht using StarAlgebra.adjoin_induction with
    | mem S hs =>
      exact ⟨fixed_of_eq V f L h _ (Or.inl hs),fixed_of_eq V f L h _ (Or.inr ⟨S,hs,rfl⟩)⟩
    | algebraMap z =>
      rw [Algebra.algebraMap_eq_smul_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
      constructor <;> intro X hX <;> rw [hz] <;> exact L.smul_mem _ hX
    | add S T _ _ hS hT =>
      rw [Matrix.conjTranspose_add]
      exact ⟨fun X hx => by rw [ha]; exact L.add_mem (hS.1 _ hx) (hT.1 _ hx),
        fun X hx => by rw [ha]; exact L.add_mem (hS.2 _ hx) (hT.2 _ hx)⟩
    | mul S T _ _ hS hT =>
      rw [Matrix.conjTranspose_mul]
      exact ⟨fun X hx => by rw [hm]; exact hS.1 _ (hT.1 _ hx),
        fun X hx => by rw [hm]; exact hT.2 _ (hS.2 _ hx)⟩
    | star S _ hS =>
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
      exact hS.symm
  exact he.1
end Bound

def onWindow (S : EndM) (X : M) : M := act S X
def onAlgebra (S : EndM) (X : EndM) : EndM := S * X

theorem window_fifteen (V : U4) (X : M) :
    X ∈ words V onWindow (1:M) 15 ↔ X ∈ carrier V := by
  constructor
  · exact fun h => words_in V onWindow (1:M) (carrier V).toSubalgebra.toSubmodule
      (show (1:M) ∈ carrier V from one_mem _) (fun T ht => (stable V T ht).1) 15 h
  · intro h
    obtain ⟨T,hT,rfl⟩ := (carrier_at_identity V X).mp h
    have ha (S T : EndM) (Y : M) : onWindow (S+T) Y = onWindow S Y + onWindow T Y := by
      ext i j
      exact congrFun (Matrix.add_mulVec S T (vec Y)) (i,j)
    have hz (z : ℂ) (Y : M) : onWindow (z • 1) Y = z • Y := by
      ext i j
      simp [onWindow,act,vec,Matrix.smul_mulVec]
    exact extend V onWindow _ (stable_step V onWindow 1 one_ne_zero 15
      (by rw [boundaryMatrix_finrank])) ha act_composition hz T hT 1 (unit_mem V onWindow 1 _)

theorem algebra_stable (V : U4) (X : EndM) (n : ℕ) (hd : Module.finrank ℂ EndM ≤ n+1) :
    X ∈ words V onAlgebra 1 n ↔ X ∈ actualSectorAlgebra V := by
  constructor
  · exact fun h => words_in V onAlgebra 1 (actualSectorAlgebra V).toSubalgebra.toSubmodule
      (show (1:EndM) ∈ actualSectorAlgebra V from one_mem _)
      (fun T ht Y hy => (actualSectorAlgebra V).mul_mem ht hy) n h
  · intro h
    have he := extend V onAlgebra _ (stable_step V onAlgebra 1 one_ne_zero n hd)
      Matrix.add_mul Matrix.mul_assoc
      (fun z Y => by simp [onAlgebra]) X h 1 (unit_mem V onAlgebra 1 _)
    rwa [onAlgebra,mul_one] at he

theorem algebra_bound (V : U4) (X : EndM) :
    X ∈ words V onAlgebra 1 255 ↔ X ∈ actualSectorAlgebra V :=
  algebra_stable V X 255 (by simp [EndM,Superoperator,Index,WindowIndex,Module.finrank_matrix])

theorem full_test (V : U4) :
    words V onWindow 1 15 = ⊤ ↔ actualSectorAlgebra V = ⊤ := by
  rw [← carrier_full_iff]
  constructor
  · intro h
    apply top_unique
    intro X _
    exact (window_fifteen V X).mp (by rw [h]; exact Submodule.mem_top)
  · intro h
    apply top_unique
    intro X _
    exact (window_fifteen V X).mpr (by rw [h]; exact Set.mem_univ _)





end
end ParentDerivedFullWords

