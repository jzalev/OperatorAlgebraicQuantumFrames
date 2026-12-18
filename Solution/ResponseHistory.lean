module
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.List.Basic
@[expose] public section

/-!
# What information an update must carry

Inputs are arbitrary symbols. A symbol can include the applied stimulus and
the outcome on which the next state is conditioned. The answer type can
itself be a table of tests, a distribution, or a set of possible responses.
For a specified symbol, the new information state is definite. This makes
no assumption about probabilities for choosing that symbol.

The first construction starts from answers on finite histories alone.
It uses neither a state carrier supplied in advance nor a vector space.
Equal answers to the tests available so far can conceal different answers
to longer continuations. The finite-horizon result identifies exactly when
one may update a summary at fixed resolution without resolving that ambiguity.
-/

namespace PalomarChallenge.ResponseHistory
set_option autoImplicit false
universe u v w w'
variable {I : Type u} {O : Type v} {S : Type w} {T : Type w'}

/-- An information state gives an answer and carries each input to a new state.
Take O = I → Y for a table of immediate answers to all input actions. -/
structure Machine (I : Type u) (O : Type v) (S : Type w) where
  read : S → O
  step : S → I → S

/-- The state indexed by history j records all answers for future inputs η. -/
def remaining (f : List I → O) (j : List I) : List I → O :=
  fun η => f (j ++ η)

/-- Only residual tables which occur at some finite history are retained. -/
def State (f : List I → O) := {g : List I → O // ∃ j, remaining f j = g}

def point (f : List I → O) (j : List I) : State f :=
  ⟨remaining f j, j, rfl⟩

/-- Advancing on μ takes the μ-section of the whole response table. -/
def canonical (f : List I → O) : Machine I O (State f) where
  read s := s.val []
  step s μ := ⟨fun η => s.val (μ :: η), by
    rcases s with ⟨_, j, rfl⟩
    exact ⟨j ++ [μ], by funext η; simp [remaining]⟩⟩

theorem step_point (f : List I → O) (j : List I) (μ : I) :
    (canonical f).step (point f j) μ = point f (j ++ [μ]) := by
  apply Subtype.ext
  funext η
  change f (j ++ μ :: η) = f ((j ++ [μ]) ++ η)
  simp

/-- On these actual tables both the readout and the update are forced by
their values on histories. No choice of a representative enters the update. -/
theorem canonical_unique (f : List I → O) :
    ∃! M : Machine I O (State f),
      (∀ j, M.read (point f j) = f j) ∧
      (∀ j μ, M.step (point f j) μ = point f (j ++ [μ])) := by
  refine ⟨canonical f, ⟨?_, step_point f⟩, ?_⟩
  · intro j
    change f (j ++ []) = f j
    rw [List.append_nil]
  · rintro ⟨r, d⟩ ⟨hr, hd⟩
    have er : r = (canonical f).read := by
      funext s
      rcases s with ⟨_, j, rfl⟩
      exact (hr j).trans (congrArg f (List.append_nil j)).symm
    have ed : d = (canonical f).step := by
      funext s μ
      rcases s with ⟨_, j, rfl⟩
      exact (hd j μ).trans (step_point f j μ).symm
    rw [er, ed]

namespace Machine

variable (M : Machine I O S)

def reach (s : S) : List I → S
  | [] => s
  | μ :: η => reach (M.step s μ) η

def answer (s : S) (η : List I) := M.read (M.reach s η)

theorem reach_append (s : S) (j η : List I) :
    M.reach s (j ++ η) = M.reach (M.reach s j) η := by
  induction j generalizing s with
  | nil => rfl
  | cons μ j ih => exact ih (M.step s μ)

theorem answer_after (s : S) (j : List I) :
    M.answer (M.reach s j) = remaining (M.answer s) j := by
  funext η
  simp only [answer, remaining, reach_append]

def Same (s t : S) : Prop := M.answer s = M.answer t

/-- Every response-preserving update congruence obeys these two conditions.
The maximality argument works even for relations without equivalence laws. -/
def Compatible (R : S → S → Prop) : Prop :=
  ∀ s t, R s t → M.read s = M.read t ∧ ∀ μ, R (M.step s μ) (M.step t μ)

theorem compatible_same : M.Compatible M.Same := by
  intro s t h
  refine ⟨congrFun h [], ?_⟩
  intro μ
  exact funext fun η => congrFun h (μ :: η)

theorem largest (R : S → S → Prop) (h : M.Compatible R) :
    ∀ s t, R s t → M.Same s t := by
  intro s t hst
  unfold Same
  funext η
  induction η generalizing s t with
  | nil => exact (h s t hst).1
  | cons μ η ih => exact ih _ _ ((h s t hst).2 μ)

def indistinguishable : Setoid S where
  r := M.Same
  iseqv := ⟨fun _ => rfl, fun h => Eq.symm h, fun h g => Eq.trans h g⟩

abbrev Visible := Quotient M.indistinguishable

def project (s : S) : M.Visible := Quotient.mk M.indistinguishable s

theorem project_eq (s t : S) : M.project s = M.project t ↔ M.Same s t :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

def visibleMachine : Machine I O M.Visible where
  read := Quotient.lift M.read (fun s t h => (M.compatible_same s t h).1)
  step := Quotient.lift (fun s μ => M.project (M.step s μ))
    (fun s t h => funext fun μ => Quotient.sound ((M.compatible_same s t h).2 μ))

theorem quotient_forced :
    ∃! N : Machine I O M.Visible, (∀ s, N.read (M.project s) = M.read s) ∧
      (∀ s μ, N.step (M.project s) μ = M.project (M.step s μ)) := by
  refine ⟨M.visibleMachine, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨r,d⟩ ⟨hr,hd⟩
  have er : r = M.visibleMachine.read := by
    funext q
    exact Quotient.inductionOn q fun s => hr s
  have ed : d = M.visibleMachine.step := by
    funext q μ
    exact Quotient.inductionOn q fun s => hd s μ
  rw [er,ed]

theorem quotient_preserves_answers (s : S) :
    M.visibleMachine.answer (M.project s) = M.answer s := by
  funext η
  induction η generalizing s with
  | nil => rfl
  | cons μ η ih => exact ih (M.step s μ)

/-- At horizon n, all input tests of length at most n are available.
No cardinality assumption on the input alphabet or answer space is made. -/
def SameAt (n : ℕ) (s t : S) : Prop :=
  ∀ η : List I, η.length ≤ n → M.answer s η = M.answer t η

theorem same_iff_all (s t : S) : M.Same s t ↔ ∀ n, M.SameAt n s t := by
  constructor
  · exact fun h _ η _ => congrFun h η
  · exact fun h => funext fun η => h η.length η (Nat.le_refl _)

theorem sameAt_step (n : ℕ) (s t : S) :
    M.SameAt (n+1) s t ↔ M.read s = M.read t ∧
      ∀ μ, M.SameAt n (M.step s μ) (M.step t μ) := by
  constructor
  · intro h
    exact ⟨h [] (Nat.zero_le _), fun μ η hη => h (μ :: η) (Nat.succ_le_succ hη)⟩
  · rintro ⟨h,g⟩ (_ | ⟨μ,η⟩) hη
    · exact h
    · exact g μ η (Nat.le_of_succ_le_succ hη)

def horizon (n : ℕ) : Setoid S where
  r := M.SameAt n
  iseqv := ⟨fun _ _ _ => rfl, fun h η l => (h η l).symm,
    fun h g η l => (h η l).trans (g η l)⟩

abbrev View (n : ℕ) := Quotient (M.horizon n)

def view (n : ℕ) (s : S) : M.View n := Quotient.mk (M.horizon n) s

theorem view_eq (n : ℕ) (s t : S) : M.view n s = M.view n t ↔ M.SameAt n s t :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- A step from the (n+1)-view always determines the n-view of the successor. -/
theorem successor_forced (n : ℕ) :
    ∃! d : M.View (n+1) → I → M.View n,
      ∀ s μ, d (M.view (n+1) s) μ = M.view n (M.step s μ) := by
  refine ⟨Quotient.lift (fun s μ => M.view n (M.step s μ))
    (fun s t h => funext fun μ => Quotient.sound (((M.sameAt_step n s t).mp h).2 μ)),
    fun _ _ => rfl, ?_⟩
  intro d hd
  funext q μ
  exact Quotient.inductionOn q fun s => hd s μ

/-- An update within one fixed horizon exists exactly when the next tests
cannot split a class of the current view. The original update still exists
when this condition fails. -/
theorem fixed_update_iff (n : ℕ) :
    (∃! d : M.View n → I → M.View n,
      ∀ s μ, d (M.view n s) μ = M.view n (M.step s μ)) ↔
    ∀ s t, M.SameAt n s t → M.SameAt (n+1) s t := by
  constructor
  · rintro ⟨d,h,_⟩ s t hst
    refine (M.sameAt_step n s t).mpr ⟨hst [] (Nat.zero_le _), ?_⟩
    intro μ
    apply (M.view_eq n _ _).mp
    rw [← h, ← h, (M.view_eq n s t).mpr hst]
  · intro h
    refine ⟨Quotient.lift (fun s μ => M.view n (M.step s μ))
      (fun s t e => funext fun μ => Quotient.sound
        (((M.sameAt_step n s t).mp (h s t e)).2 μ)), fun _ _ => rfl, ?_⟩
    intro d hd
    funext q μ
    exact Quotient.inductionOn q fun s => hd s μ

/-- Once two consecutive horizons induce the same partition, no later
continuation at any finite length can distinguish states in those classes. -/
theorem stable_iff_complete (n : ℕ) :
    (∀ s t, M.SameAt n s t → M.SameAt (n+1) s t) ↔
    ∀ s t, M.SameAt n s t → M.Same s t := by
  constructor
  · intro h
    apply M.largest
    intro s t e
    exact (M.sameAt_step n s t).mp (h s t e)
  · intro h s t e
    exact (M.same_iff_all s t).mp (h s t e) _

end Machine

namespace Machine

variable (M : Machine I O S) (N : Machine I O T)

def Reachable (r : S) : Prop := ∀ s, ∃ j, M.reach r j = s
def Separated : Prop := ∀ s t, M.Same s t → s = t

/-- A comparison must identify the roots, all readouts, and every update,
with the input alphabet held fixed. -/
def Relabels (r : S) (q : T) (e : S ≃ T) : Prop :=
  e r = q ∧ (∀ s, N.read (e s) = M.read s) ∧
    (∀ s μ, e (M.step s μ) = N.step (e s) μ)

theorem relabels_reach {r : S} {q : T} {e : S ≃ T} (h : M.Relabels N r q e)
    (s : S) (j : List I) : e (M.reach s j) = N.reach (e s) j := by
  induction j generalizing s with
  | nil => rfl
  | cons μ j ih => rw [reach, reach, ih, h.2.2]

theorem relabels_answer {r : S} {q : T} {e : S ≃ T} (h : M.Relabels N r q e) :
    M.answer r = N.answer q := by
  funext j
  rw [answer, answer, ← h.2.1, M.relabels_reach N h, h.1]

theorem relabels_unique {r : S} {q : T} (hr : M.Reachable r)
    {e e' : S ≃ T} (h : M.Relabels N r q e) (h' : M.Relabels N r q e') :
    e = e' := by
  apply Equiv.ext
  intro s
  obtain ⟨j,rfl⟩ := hr s
  rw [M.relabels_reach N h, M.relabels_reach N h', h.1, h'.1]

/-- Every reachable implementation maps onto the residual tables. Distinct
internal states can map to one table if their future answers coincide. -/
def tableMap {r : S} {f : List I → O} (hr : M.Reachable r) (hf : M.answer r = f)
    (s : S) : State f :=
  ⟨M.answer s, by
    obtain ⟨j,rfl⟩ := hr s
    exact ⟨j, by rw [← hf, answer_after]⟩⟩

theorem tableMap_onto {r : S} {f : List I → O} (hr : M.Reachable r)
    (hf : M.answer r = f) : Function.Surjective (M.tableMap hr hf) := by
  rintro ⟨_, j, rfl⟩
  refine ⟨M.reach r j, Subtype.ext ?_⟩
  change M.answer (M.reach r j) = remaining f j
  rw [answer_after, hf]

theorem tableMap_injective {r : S} {f : List I → O} (hr : M.Reachable r)
    (hf : M.answer r = f) : Function.Injective (M.tableMap hr hf) ↔ M.Separated := by
  constructor
  · exact fun h s t e => h (Subtype.ext e)
  · exact fun h s t e => h s t (congrArg Subtype.val e)

theorem canonical_relabelling {r : S} {f : List I → O} (hr : M.Reachable r)
    (hs : M.Separated) (hf : M.answer r = f) :
    ∃! e, M.Relabels (canonical f) r (point f []) e := by
  let e := Equiv.ofBijective (M.tableMap hr hf)
    ⟨(M.tableMap_injective hr hf).mpr hs, M.tableMap_onto hr hf⟩
  have he : M.Relabels (canonical f) r (point f []) e := by
    refine ⟨Subtype.ext ?_, fun _ => rfl, fun _ _ => Subtype.ext rfl⟩
    change M.answer r = remaining f []
    rw [hf]
    rfl
  exact ⟨e, he, fun _ h => M.relabels_unique _ hr h he⟩

/-- The entire root response is a complete invariant of reachable separated
presentations. There is one relabelling compatible with all finite histories. -/
theorem minimal_iff {r : S} {q : T} (hr : M.Reachable r) (hs : M.Separated)
    (hq : N.Reachable q) (ht : N.Separated) :
    M.answer r = N.answer q ↔ ∃! e, M.Relabels N r q e := by
  constructor
  · intro ha
    obtain ⟨u,hu,_⟩ := M.canonical_relabelling hr hs ha
    obtain ⟨v,hv,_⟩ := N.canonical_relabelling hq ht (rfl : N.answer q = N.answer q)
    let e := u.trans v.symm
    have hstep (s : S) : v (e s) = u s := v.apply_symm_apply _
    have he : M.Relabels N r q e := by
      refine ⟨v.injective ((hstep r).trans (hu.1.trans hv.1.symm)), ?_, ?_⟩
      · intro s
        rw [← hv.2.1, hstep, hu.2.1]
      · intro s μ
        apply v.injective
        rw [hstep, hv.2.2, hstep, hu.2.2]
    exact ⟨e, he, fun _ h => M.relabels_unique N hr h he⟩
  · rintro ⟨e,h,_⟩
    exact M.relabels_answer N h

end Machine

theorem canonical_reach (f : List I → O) (j η : List I) :
    (canonical f).reach (point f j) η = point f (j ++ η) := by
  induction η generalizing j with
  | nil => rw [List.append_nil]; rfl
  | cons μ η ih => rw [Machine.reach, step_point, ih]; simp

theorem canonical_answer (f : List I → O) (s : State f) :
    (canonical f).answer s = s.val := by
  rcases s with ⟨_,j,rfl⟩
  funext η
  change (canonical f).read ((canonical f).reach (point f j) η) = f (j ++ η)
  rw [canonical_reach]
  change f ((j ++ η) ++ []) = f (j ++ η)
  rw [List.append_nil]

/-- Existence for every response law and uniqueness up to relabelling among
all reachable separated implementations of that law. -/
theorem representation (f : List I → O) :
    (canonical f).answer (point f []) = f ∧
    (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧
    ∀ (M : Machine I O S) (r : S), M.Reachable r → M.Separated →
      (M.answer r = f ↔ ∃! e, M.Relabels (canonical f) r (point f []) e) := by
  have ha : (canonical f).answer (point f []) = f := canonical_answer f _
  have hr : (canonical f).Reachable (point f []) := by
    rintro ⟨_, j, rfl⟩
    exact ⟨j, canonical_reach f [] j⟩
  have hs : (canonical f).Separated := by
    intro s t h
    apply Subtype.ext
    exact (canonical_answer f s).symm.trans (h.trans (canonical_answer f t))
  refine ⟨ha, hr, hs, ?_⟩
  intro M r hM hS
  exact (show M.answer r = f ↔ M.answer r = (canonical f).answer (point f []) by rw [ha]).trans
    (M.minimal_iff _ hM hS hr hs)


namespace Machine
variable {A : Type*} (M : Machine I O S) (π : S → A)

/-- A local description π might forget a component that a later stimulus
uses. A possible answer at the end of j must have a single witness for
the entire input history. New hidden states cannot be substituted midword. -/
def Possible (a : A) (j : List I) (b : A) : Prop :=
  ∃ s, π s = a ∧ π (M.reach s j) = b

theorem possible_nonempty (s : S) (j : List I) :
    ∃ b, M.Possible π (π s) j b :=
  ⟨_,s,rfl,rfl⟩

/-- A specified stimulus has a definite effect at the available resolution
exactly when it cannot distinguish any two hidden representatives at that
resolution. Other stimuli may still be ambiguous. -/
theorem stimulus_iff (μ : I) :
    (∀ s, ∃! b, M.Possible π (π s) [μ] b) ↔
    ∀ s t, π s = π t → π (M.step s μ) = π (M.step t μ) := by
  constructor
  · intro h s t e
    exact (h s).unique ⟨s,rfl,rfl⟩ ⟨t,e.symm,rfl⟩
  · intro h s
    refine ⟨_,⟨s,rfl,rfl⟩,?_⟩
    rintro _ ⟨t,e,rfl⟩
    exact h t s e

/-- No information is needed beyond the retained description to update it
along any finite history iff one stimulus at a time already has this property. -/
theorem arbitrary_history_iff :
    (∀ s j, ∃! b, M.Possible π (π s) j b) ↔
    ∀ μ s t, π s = π t → π (M.step s μ) = π (M.step t μ) := by
  constructor
  · exact fun h μ => (M.stimulus_iff π μ).mp fun s => h s [μ]
  · intro h s j
    refine ⟨_,⟨s,rfl,rfl⟩,?_⟩
    rintro _ ⟨t,e,rfl⟩
    induction j generalizing s t with
    | nil => exact e
    | cons μ j ih => exact ih _ _ (h μ _ _ e)

/-- If a local description reproduces every immediate answer and gives
a well-defined update for all inputs, it refines the full response quotient. -/
theorem descends_to_future
    (hread : ∀ s t, π s = π t → M.read s = M.read t)
    (hstep : ∀ μ s t, π s = π t → π (M.step s μ) = π (M.step t μ)) :
    ∀ s t, π s = π t → M.project s = M.project t := by
  intro s t e
  apply (M.project_eq s t).mpr
  exact M.largest (fun a b => π a = π b)
    (fun a b h => ⟨hread a b h, fun μ => hstep μ a b h⟩) s t e

end Machine
end PalomarChallenge.ResponseHistory
