module
public import Solution.WindowSymmetry
public import Solution.ResponseHistory
@[expose] public section

/-!
# From input and response to operators on transition tables

The state set S has no assumed vector space, metric or Hilbert space.
For each input a response rule sends a state to a successor. It can also
specify a finite weighted list of successors. Formal finite combinations
of complete state labels have a uniquely induced linear evolution.

A partial view can lose part of the state or input. We characterize when
the update is single-valued in that view and retain the set of possible
responses in every case. Retaining the earlier state gives an explicit
left inverse to the enlarged update.

Finally, a chosen finite encoding of the state as a transition matrix
raises a second question. Exactly which updates act linearly on the
matrix entries themselves? The criterion below is preservation of all
finite complex linear relations. It gives the exact ambiguity off the
span and the expansion in the original T matrix units.
-/

namespace PalomarChallenge.TransitionLift
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {S T U A : Type}

/-- Formal combinations have finite support even when S is infinite. -/
abbrev Formal (S : Type) := S →₀ ℂ

def label (s : S) : Formal S := Finsupp.single s 1

/-- Columns can encode deterministic or finitely supported weighted responses.
No probabilistic interpretation is needed for the linear extension. -/
def lift (K : S → Formal T) : Formal S →ₗ[ℂ] Formal T :=
  Finsupp.linearCombination ℂ K

@[simp] theorem lift_label (K : S → Formal T) (s : S) : lift K (label s) = K s := by
  simp [lift, label]

theorem label_ext {M : Type} [AddCommMonoid M] [Module ℂ M]
    {f g : Formal S →ₗ[ℂ] M} (h : ∀ s, f (label s) = g (label s)) : f = g := by
  apply Finsupp.lhom_ext
  intro s z
  rw [← Finsupp.smul_single_one s z, map_smul, map_smul]
  exact congrArg (z • ·) (h s)

theorem unique_lift (K : S → Formal T) :
    ∃! L : Formal S →ₗ[ℂ] Formal T, ∀ s, L (label s) = K s :=
  ⟨lift K, lift_label K, fun _ h => label_ext fun s => (h s).trans (lift_label K s).symm⟩

theorem weighted_composition (K : S → Formal T) (J : T → Formal U) :
    (lift J).comp (lift K) = lift (fun s => lift J (K s)) := by
  apply label_ext
  intro s
  simp

/-- Conservation of the sum of coefficients is exactly column normalization.
Positivity, unitarity and preservation of the input are separate predicates. -/
def total (S : Type) : Formal S →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun _ => 1)

@[simp] theorem total_label (s : S) : total S (label s) = 1 := by
  simp [total, label]

theorem total_iff (K : S → Formal T) :
    (∀ w, total T (lift K w) = total S w) ↔ ∀ s, total T (K s) = 1 := by
  constructor
  · intro h s
    simpa using h (label s)
  · intro h w
    have eq : (total T).comp (lift K) = total S := label_ext fun s => by simp [h]
    exact DFunLike.congr_fun eq w

def push (f : S → T) : Formal S →ₗ[ℂ] Formal T := lift (fun s => label (f s))

@[simp] theorem push_label (f : S → T) (s : S) : push f (label s) = label (f s) :=
  lift_label _ _

theorem push_comp (g : T → U) (f : S → T) :
    (push g).comp (push f) = push (g ∘ f) := by
  exact label_ext fun s => by simp

@[simp] theorem push_id : push (id : S → S) = LinearMap.id :=
  label_ext fun s => by simp

/-- Keeping the earlier state and input alongside the successor makes the
enlarged transition injective, even for a many-to-one update. -/
def record (step : A → S → S) (x : A × S) : (A × S) × S := (x, step x.1 x.2)

theorem record_split (step : A → S → S) :
    (push Prod.fst).comp (push (record step)) = LinearMap.id ∧
    (push Prod.snd).comp (push (record step)) = push (fun x => step x.1 x.2) := by
  rw [push_comp, push_comp]
  exact ⟨push_id, rfl⟩

/-- A word acts in input order, with its first input applied first. -/
def run (step : A → S → S) : List A → S → S
  | [] => id
  | a :: w => run step w ∘ step a

theorem run_append (step : A → S → S) (u v : List A) :
    run step (u ++ v) = run step v ∘ run step u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, run, run, ih]; rfl

theorem history_composition (step : A → S → S) (u v : List A) :
    push (run step (u ++ v)) = (push (run step v)).comp (push (run step u)) := by
  rw [run_append, push_comp]

/-- For a finite state set the same rule has an ordinary response matrix.
Each column is the successor of the corresponding input label. -/
theorem unique_response_matrix [Fintype S] [DecidableEq S] (K : S → T → ℂ) :
    ∃! M : Matrix T S ℂ, ∀ s, M *ᵥ Pi.single s 1 = K s := by
  refine ⟨Matrix.of (fun t s => K s t), fun s => by rw [Matrix.mulVec_single_one]; rfl, ?_⟩
  intro M h
  ext t s
  have hc := h s
  rw [Matrix.mulVec_single_one] at hc
  exact congrFun hc t

/-- Deterministic specialization. The only finite-data requirement here is
a finite label set, with no linearity required of the original rule. -/
theorem unique_state_matrix [Fintype S] [DecidableEq S] (step : S → S) :
    ∃! M : Operator S, ∀ s, M *ᵥ Pi.single s 1 = Pi.single (step s) 1 :=
  unique_response_matrix (fun s => Pi.single (step s) 1)

section PartialView
variable {B Y : Type} (step : A → S → S) (input : A → B) (view : S → Y)

/-- All successors still compatible with the information available on the
input and state. The hidden choices remain subject to the full rule. -/
def possible (b : B) (y : Y) : Set Y :=
  {z | ∃ a s, input a = b ∧ view s = y ∧ view (step a s) = z}

theorem actual_possible (a : A) (s : S) :
    view (step a s) ∈ possible step input view (input a) (view s) :=
  ⟨a, s, rfl, rfl, rfl⟩

/-- Equality of all responses within each visible fibre is necessary and
sufficient for a deterministic update using only what is visible. -/
theorem visible_iff :
    (∃ next : B → Y → Y, ∀ a s, next (input a) (view s) = view (step a s)) ↔
      ∀ a a' s s', input a = input a' → view s = view s' →
        view (step a s) = view (step a' s') := by
  constructor
  · rintro ⟨next,h⟩ a a' s s' ha hs
    rw [← h, ← h a' s', ha, hs]
  · intro h
    let f : A × S → B × Y := fun x => (input x.1, view x.2)
    let g : A × S → Y := fun x => view (step x.1 x.2)
    have hf : Function.FactorsThrough g f := by
      intro x x' hx
      exact h _ _ _ _ (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    exact ⟨fun b y => Function.extend f g Prod.snd (b,y),
      fun a s => hf.extend_apply Prod.snd (a,s)⟩

theorem visible_iff_singleton :
    (∃ next : B → Y → Y, ∀ a s, next (input a) (view s) = view (step a s)) ↔
      ∀ a s, possible step input view (input a) (view s) = {view (step a s)} := by
  rw [visible_iff]
  constructor
  · intro h a s
    apply Set.ext
    intro z
    constructor
    · rintro ⟨b,t,hb,ht,rfl⟩
      exact h b a t s hb ht
    · rintro rfl
      exact actual_possible step input view a s
  · intro h a a' s s' ha hs
    have hz := actual_possible step input view a s
    rw [ha, hs, h] at hz
    exact hz

/-- An exact one-step description propagates through every finite history. -/
theorem visible_run (next : B → Y → Y)
    (h : ∀ a s, next (input a) (view s) = view (step a s)) (w : List A) (s : S) :
    run next (w.map input) (view s) = view (run step w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, run, Function.comp_apply, h, ih]

end PartialView

section Tables

variable {ι : Type} (X Y : S → Operator ι)

/-- A relation among represented input states must hold among their
prescribed outputs. Coefficients range over all finite supports. -/
def PreservesRelations : Prop :=
  ∀ w : Formal S, Finsupp.linearCombination ℂ X w = 0 →
    Finsupp.linearCombination ℂ Y w = 0

theorem relations_iff_linear :
    PreservesRelations X Y ↔
      ∃ L : Operator ι →ₗ[ℂ] Operator ι, ∀ s, L (X s) = Y s := by
  constructor
  · intro h
    let F := Finsupp.linearCombination ℂ X
    let G := Finsupp.linearCombination ℂ Y
    have hker : F.rangeRestrict.ker ≤ G.ker := by
      rw [LinearMap.ker_rangeRestrict]
      exact fun w hw => LinearMap.mem_ker.mpr (h w (LinearMap.mem_ker.mp hw))
    let L := LinearMap.liftOfSurjective F.surjective_rangeRestrict ⟨G,hker⟩
    obtain ⟨H,hH⟩ := L.exists_extend
    have hFG (w : Formal S) : H (F w) = G w := by
      have eq : H (F w) = L (F.rangeRestrict w) :=
        DFunLike.congr_fun hH (F.rangeRestrict w)
      exact eq.trans (LinearMap.equivOfSurjective_apply F.surjective_rangeRestrict hker)
    exact ⟨H, fun s => by simpa [F, G, label] using hFG (label s)⟩
  · rintro ⟨L,hL⟩ w hw
    rw [show Y = L ∘ X from (funext hL).symm,
      Finsupp.linearCombination_linear_comp, LinearMap.comp_apply, hw, map_zero]

/-- Reindex a window table by its ordered pair of entries. -/
def coordinates (ι : Type) : Operator ι ≃ₗ[ℂ] ((ι × ι) → ℂ) where
  toFun := vec
  invFun v := Matrix.of (fun i j => v (i,j))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Every linear table update has an actual matrix in the original
superoperator convention, with no additional choice of basis. -/
def asSuperoperator (L : Operator ι →ₗ[ℂ] Operator ι) : Superoperator ι :=
  LinearMap.toMatrix' ((coordinates ι).toLinearMap.comp
    (L.comp (coordinates ι).symm.toLinearMap))

theorem asSuperoperator_act (L : Operator ι →ₗ[ℂ] Operator ι) (M : Operator ι) :
    act (asSuperoperator L) M = L M := by
  apply (coordinates ι).injective
  change (asSuperoperator L) *ᵥ vec M = vec (L M)
  rw [asSuperoperator, LinearMap.toMatrix'_mulVec]
  rfl

omit [DecidableEq ι] in
/-- Existence of a genuine superoperator on the original table entries. -/
theorem superoperator_iff :
    (∃ D : Superoperator ι, ∀ s, act D (X s) = Y s) ↔ PreservesRelations X Y := by
  rw [relations_iff_linear]
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨linearAct D,hD⟩
  · classical
    rintro ⟨L,hL⟩
    exact ⟨asSuperoperator L, fun s => (asSuperoperator_act L _).trans (hL s)⟩

/-- The matrix units used for this expansion are those of the original
OAQF construction. Every admissible output has such an expansion. -/
theorem transition_units_iff :
    (∃ D : Superoperator ι, ∀ s,
      act (∑ α, ∑ β, D α β • BoundaryV2.T α β) (X s) = Y s) ↔
      PreservesRelations X Y := by
  rw [← superoperator_iff]
  simp only [← BoundaryV2.expand_superoperator]

omit [DecidableEq ι] in
/-- Any two realizations agree on all linear combinations of the known
inputs. This is the entire extent of agreement forced by those data. -/
theorem agree_on_span {D E : Superoperator ι}
    (hD : ∀ s, act D (X s) = Y s) (hE : ∀ s, act E (X s) = Y s)
    {M : Operator ι} (hM : M ∈ Submodule.span ℂ (Set.range X)) :
    act D M = act E M := by
  rw [← Finsupp.range_linearCombination] at hM
  obtain ⟨w, rfl⟩ := hM
  change linearAct D _ = linearAct E _
  rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination,
    show linearAct D ∘ X = Y from funext hD, show linearAct E ∘ X = Y from funext hE]

omit [DecidableEq ι] in
/-- On one input outside the known span we can prescribe *any* additional
output without altering the prior responses. This is an existence theorem
for linear extensions. Such an extension need not be unitary. -/
theorem arbitrary_outside (h : PreservesRelations X Y) {M : Operator ι}
    (hM : M ∉ Submodule.span ℂ (Set.range X)) (N : Operator ι) :
    ∃ D : Superoperator ι, (∀ s, act D (X s) = Y s) ∧ act D M = N := by
  classical
  let P := Submodule.span ℂ (Set.range X)
  obtain ⟨L,hL⟩ := (relations_iff_linear X Y).mp h
  obtain ⟨H,hH,hm⟩ := (L.domRestrict P).exists_extend_of_notMem hM N
  refine ⟨asSuperoperator H, ?_, (asSuperoperator_act H M).trans hm⟩
  intro s
  have hs : X s ∈ P := Submodule.subset_span ⟨s,rfl⟩
  have he : H (X s) = L (X s) := DFunLike.congr_fun hH ⟨X s,hs⟩
  exact (asSuperoperator_act H _).trans (he.trans (hL s))

omit [DecidableEq ι] in
/-- Exactly when the table data force a single superoperator on all entries. -/
theorem unique_superoperator_iff :
    (∃! D : Superoperator ι, ∀ s, act D (X s) = Y s) ↔
      PreservesRelations X Y ∧ Submodule.span ℂ (Set.range X) = ⊤ := by
  constructor
  · rintro ⟨D,hD,hu⟩
    have h := (superoperator_iff X Y).mp ⟨D,hD⟩
    refine ⟨h, Submodule.eq_top_iff'.mpr ?_⟩
    intro M
    by_contra hn
    have hzero (N : Operator ι) : act D M = N := by
      obtain ⟨F,hF,hm⟩ := arbitrary_outside X Y h hn N
      rwa [hu F hF] at hm
    have e : M = 0 := (hzero M).symm.trans (hzero 0)
    exact hn (e.symm ▸ Submodule.zero_mem _)
  · rintro ⟨h,ht⟩
    obtain ⟨D,hD⟩ := (superoperator_iff X Y).mpr h
    refine ⟨D,hD,?_⟩
    intro E hE
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have ha := agree_on_span X Y hE hD
      (Submodule.eq_top_iff'.mp ht ((coordinates ι).symm v))
    exact congrArg vec ha

end Tables

section Histories
variable {ι : Type} [Fintype ι] (X : S → Operator ι)

/-- Even with weighted successors, passage from formal labels to the
original table entries is equivalent to preservation of the encoding kernel. -/
theorem weighted_descent (K : S → Formal S) :
    (∃ D : Superoperator ι, ∀ w : Formal S,
      act D (Finsupp.linearCombination ℂ X w) =
        Finsupp.linearCombination ℂ X (lift K w)) ↔
    ∀ w : Formal S, Finsupp.linearCombination ℂ X w = 0 →
      Finsupp.linearCombination ℂ X (lift K w) = 0 := by
  let q := Finsupp.linearCombination ℂ X
  constructor
  · rintro ⟨D,hD⟩ w hw
    rw [← hD, hw]
    exact (linearAct D).map_zero
  · intro h
    have hc : PreservesRelations X (fun s => q (K s)) := by
      intro w hw
      change Finsupp.linearCombination ℂ (q ∘ K) w = 0
      rw [Finsupp.linearCombination_linear_comp]
      exact h w hw
    obtain ⟨D,hD⟩ := (superoperator_iff _ _).mpr hc
    have he : (linearAct D).comp q = q.comp (lift K) := by
      apply label_ext
      intro s
      simp only [LinearMap.comp_apply, lift_label]
      have ha : q (label s) = X s := by simp [q,label]
      rw [ha]
      exact hD s
    exact ⟨D, fun w => DFunLike.congr_fun he w⟩

variable [DecidableEq ι]

/-- The transition matrix for a list of inputs, in the same order as run. -/
def product (D : A → Superoperator ι) : List A → Superoperator ι
  | [] => 1
  | a :: w => product D w * D a

/-- A single family of matrix updates realizes every finite input sequence
if and only if each input respects the relations on the original data. -/
theorem history_superoperator_iff (step : A → S → S) :
    (∃ D : A → Superoperator ι, ∀ w s, act (product D w) (X s) = X (run step w s)) ↔
      ∀ a, PreservesRelations X (X ∘ step a) := by
  constructor
  · rintro ⟨D,hD⟩ a
    apply (superoperator_iff _ _).mp
    exact ⟨D a, fun s => by simpa [product,run] using hD [a] s⟩
  · intro h
    choose D hD using fun a => (superoperator_iff X (X ∘ step a)).mpr (h a)
    refine ⟨D, ?_⟩
    intro w s
    induction w generalizing s with
    | nil => exact act_one (X s)
    | cons a w ih =>
      rw [product, act_mul, hD, run, Function.comp_apply, Function.comp_apply, ih]

end Histories

section FiniteReversibility
variable [Fintype S] [DecidableEq S]

/-- For deterministic updates of finite *labels*, preservation of distinct
inputs is exactly what makes the response matrix itself unitary. -/
theorem state_unitary_iff (f : S → S) (M : Operator S)
    (hM : ∀ s, M *ᵥ Pi.single s 1 = Pi.single (f s) 1) :
    IsMatrixUnitary M ↔ Function.Injective f := by
  have he (s t : S) : M t s = if t = f s then 1 else 0 := by
    have h := hM s
    rw [Matrix.mulVec_single_one] at h
    exact (congrFun h t).trans (Pi.single_apply _ _ _)
  have gram (s t : S) : (Mᴴ * M) s t = if f s = f t then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, he, eq_comm]
  constructor
  · intro h s t hst
    have hs := gram s t
    rw [h.1, Matrix.one_apply, ite_eq_left hst] at hs
    by_contra hne
    rw [ite_eq_right hne] at hs
    exact zero_ne_one hs
  · intro h
    have hm : Mᴴ * M = 1 := by
      ext s t
      simp only [gram, Matrix.one_apply, h.eq_iff]
    exact ⟨hm,mul_eq_one_comm.mp hm⟩

/-- One reversible completion of an arbitrary response keeps the earlier
label and exchanges the blank output tag with the indicated successor.
This construction only uses distinguishable labels. -/
def exchange (f : S → S) (x : S × Option S) : S × Option S :=
  (x.1, Equiv.swap none (some (f x.1)) x.2)

omit [Fintype S] in
theorem exchange_involutive (f : S → S) : Function.Involutive (exchange f) := by
  rintro ⟨s,t⟩
  simp [exchange]

/-- A finite closed extension exists for every deterministic response,
even when the successor on its own does not determine the previous state.
The construction does not assert uniqueness of the extension or that
an arbitrary unknown unitary acts as this label permutation. -/
theorem reversible_completion (f : S → S) :
    ∃ M : Operator (S × Option S), IsMatrixUnitary M ∧ M * M = 1 ∧
      ∀ s, M *ᵥ Pi.single (s, none) 1 = Pi.single (s, some (f s)) 1 := by
  obtain ⟨M,hM,_⟩ := unique_state_matrix (exchange f)
  refine ⟨M, (state_unitary_iff _ M hM).mpr (exchange_involutive f).injective, ?_, ?_⟩
  · obtain ⟨N,_,hn⟩ := unique_state_matrix (id : S × Option S → S × Option S)
    have h1 : (1 : Operator (S × Option S)) = N :=
      hn 1 (fun x => Matrix.one_mulVec _)
    rw [h1]
    apply hn
    intro x
    rw [← Matrix.mulVec_mulVec, hM, hM, exchange_involutive f x]
    rfl
  · intro s
    rw [hM]
    simp [exchange]

end FiniteReversibility

section ResponseTables
open ResponseHistory
variable {B O : Type}

/-- With only the visible part of the input, two exact conditions arise.
Each complete stimulus preserves the matrix relations. Stimuli with the
same visible part must also agree on the updated represented states.
No representative can be substituted mid-history to force an answer. -/
theorem visible_history_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : S → Operator ι) (step : A → S → S) (input : A → B) :
    (∃ D : B → Superoperator ι, ∀ w s,
      act (product D (w.map input)) (X s) = X (run step w s)) ↔
    (∀ a, PreservesRelations X (X ∘ step a)) ∧
    (∀ a b, input a = input b → ∀ s, X (step a s) = X (step b s)) := by
  constructor
  · rintro ⟨D,hD⟩
    have hs (a : A) (s : S) : act (D (input a)) (X s) = X (step a s) := by
      simpa [product, run] using hD [a] s
    refine ⟨fun a => (superoperator_iff _ _).mp ⟨D (input a), hs a⟩, ?_⟩
    intro a b h s
    rw [← hs, ← hs b, h]
  · rintro ⟨hrel,hsame⟩
    have existsD (b : B) :
        ∃ D : Superoperator ι, ∀ a, input a = b → ∀ s, act D (X s) = X (step a s) := by
      by_cases h : ∃ a, input a = b
      · obtain ⟨a,rfl⟩ := h
        obtain ⟨D,hD⟩ := (superoperator_iff _ _).mpr (hrel a)
        exact ⟨D, fun a' ha s => (hD s).trans (hsame a a' ha.symm s)⟩
      · exact ⟨1, fun a ha => (h ⟨a,ha⟩).elim⟩
    choose D hD using existsD
    refine ⟨D,?_⟩
    intro w s
    induction w generalizing s with
    | nil => exact act_one (X s)
    | cons a w ih => rw [List.map_cons, product, act_mul, hD _ a rfl, run,
                         Function.comp_apply, ih]

/-- The canonical state is the residual response table derived solely
from answers f to finite histories. Each next input forces a unique
linear action on formal combinations of these tables. -/
theorem canonical_formal_update (f : List A → O) (a : A) :
    ∃! L : Formal (ResponseHistory.State f) →ₗ[ℂ] Formal (ResponseHistory.State f),
      ∀ j, L (label (point f j)) = label (point f (j ++ [a])) := by
  let step := fun s => (canonical f).step s a
  refine ⟨push step, ?_, ?_⟩
  · intro j
    rw [push_label, show step (point f j) = _ from step_point f j a]
  · intro L hL
    apply label_ext
    rintro ⟨_, j, rfl⟩
    change L (label (point f j)) = push step (label (point f j))
    rw [hL, push_label, show step (point f j) = _ from step_point f j a]

/-- The same test on the original transition matrix coordinates of
residual tables. Histories j are arbitrary root histories and w ranges
over all finite continuations. -/
theorem canonical_tables_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : List A → O) (X : ResponseHistory.State f → Operator ι) (input : A → B) :
    (∃ D : B → Superoperator ι, ∀ j w : List A,
      act (product D (w.map input)) (X (point f j)) = X (point f (j ++ w))) ↔
    (∀ a, PreservesRelations X (fun s => X ((canonical f).step s a))) ∧
    (∀ a b, input a = input b → ∀ j,
      X (point f (j ++ [a])) = X (point f (j ++ [b]))) := by
  let step := fun a s => (canonical f).step s a
  have eq (w j : List A) : run step w (point f j) = point f (j ++ w) := by
    induction w generalizing j with
    | nil => simp [run]
    | cons a w ih =>
      rw [run, Function.comp_apply, show step a (point f j) = _ from step_point f j a, ih]
      simp
  have hvisible := visible_history_iff X step input
  constructor
  · rintro ⟨D,hD⟩
    have hw : ∀ w s, act (product D (w.map input)) (X s) = X (run step w s) := by
      rintro w ⟨_, j, rfl⟩
      change act _ (X (point f j)) = X (run step w (point f j))
      rw [eq]
      exact hD j w
    obtain ⟨h1,h2⟩ := hvisible.mp ⟨D,hw⟩
    refine ⟨h1, ?_⟩
    intro a b h j
    simpa only [step, step_point] using h2 a b h (point f j)
  · rintro ⟨h1,h2⟩
    have hs : ∀ a b, input a = input b → ∀ s, X (step a s) = X (step b s) := by
      rintro a b h ⟨_, j, rfl⟩
      change X (step a (point f j)) = X (step b (point f j))
      simpa only [step, step_point] using h2 a b h j
    obtain ⟨D,hD⟩ := hvisible.mpr ⟨h1,hs⟩
    exact ⟨D, fun j w => (hD w (point f j)).trans (congrArg X (eq w j))⟩

end ResponseTables

end
end PalomarChallenge.TransitionLift
