module
public import Solution.ResponseHistory
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
@[expose] public section

/-!
# Finite linear realization of complex responses

Start with the answers f(j) on every finite input history. The rows
η ↦ f(j ++ η) are precisely the residual tables from ResponseHistory.
Their complex linear span is the carrier constructed here. No ambient
Hilbert space, choice of basis, or bound on the alphabet enters its definition.

Finite linear realization is equivalent to finite dimension of this span.
The equivalences between reachable observable linear realizations are linear.
Unitarity and the existence of a positive invariant inner product are further
questions.
-/

namespace PalomarChallenge.ResponseHistory.ResidualSpan

noncomputable section
set_option autoImplicit false
universe u v w
variable {I : Type u} {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A complex linear realization is specified by an initial vector, one
linear transition per input, and a linear readout. -/
structure Presentation (I : Type u) (V : Type v) [AddCommGroup V] [Module ℂ V] where
  initial : V
  step : I → V →ₗ[ℂ] V
  read : V →ₗ[ℂ] ℂ

def space (f : List I → ℂ) : Submodule ℂ (List I → ℂ) :=
  Submodule.span ℂ (Set.range (remaining f))

def row (f : List I → ℂ) (j : List I) : space f :=
  ⟨remaining f j, Submodule.subset_span (Set.mem_range_self j)⟩

def prepend (μ : I) : (List I → ℂ) →ₗ[ℂ] (List I → ℂ) where
  toFun g η := g (μ :: η)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prepend_remaining (f : List I → ℂ) (μ : I) (j : List I) :
    prepend μ (remaining f j) = remaining f (j ++ [μ]) := by
  funext η
  change f (j ++ μ :: η) = f ((j ++ [μ]) ++ η)
  simp

theorem prepend_closed (f : List I → ℂ) (μ : I) :
    ∀ x ∈ space f, prepend μ x ∈ space f := by
  intro x h
  change x ∈ Submodule.span ℂ (Set.range (remaining f)) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [prepend_remaining]
    exact (row f (j ++ [μ])).property
  | zero => rw [map_zero]; exact (space f).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (space f).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (space f).smul_mem a hx

def canonical (f : List I → ℂ) : Presentation I (space f) where
  initial := row f []
  step μ := (prepend μ).restrict (prepend_closed f μ)
  read := { toFun := fun g => g.val [], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem step_row (f : List I → ℂ) (μ : I) (j : List I) :
    (canonical f).step μ (row f j) = row f (j ++ [μ]) :=
  Subtype.ext (prepend_remaining f μ j)

theorem read_row (f : List I → ℂ) (j : List I) : (canonical f).read (row f j) = f j :=
  congrArg f (List.append_nil j)

namespace Presentation

variable (M : Presentation I V) (N : Presentation I W)

def run : List I → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | μ :: η => (run η).comp (M.step μ)

def table : V →ₗ[ℂ] (List I → ℂ) where
  toFun x η := M.read (M.run η x)
  map_add' x y := by funext η; simp
  map_smul' a x := by funext η; simp

def Realizes (f : List I → ℂ) : Prop := M.table M.initial = f

def orbit (j : List I) := M.run j M.initial

def reachableSpace := Submodule.span ℂ (Set.range M.orbit)

def Reachable : Prop := M.reachableSpace = ⊤

def Observable : Prop := Function.Injective M.table

theorem run_append (j η : List I) (x : V) :
    M.run (j ++ η) x = M.run η (M.run j x) := by
  induction j generalizing x with
  | nil => rfl
  | cons μ j ih => exact ih (M.step μ x)

theorem table_step (μ : I) (x : V) : M.table (M.step μ x) = prepend μ (M.table x) := rfl

theorem table_orbit {f : List I → ℂ} (h : M.Realizes f) (j : List I) :
    M.table (M.orbit j) = remaining f j := by
  unfold Realizes at h
  rw [← h]
  funext η
  exact congrArg M.read (M.run_append j η M.initial).symm

/-- The observed image of the reachable span is exactly the intrinsic row
span, even when the given presentation has extra states. -/
theorem image_reachable {f : List I → ℂ} (h : M.Realizes f) :
    M.reachableSpace.map M.table = space f := by
  have hf : M.table ∘ M.orbit = remaining f := funext (M.table_orbit h)
  rw [reachableSpace, Submodule.map_span, ← Set.range_comp, hf, space]

theorem space_le_range {f : List I → ℂ} (h : M.Realizes f) :
    space f ≤ M.table.range := by
  rw [← M.image_reachable h]
  rintro _ ⟨x, _, rfl⟩
  exact LinearMap.mem_range.mpr ⟨x, rfl⟩

theorem finite_of_realizes [FiniteDimensional ℂ V] {f : List I → ℂ} (h : M.Realizes f) :
    FiniteDimensional ℂ (space f) :=
  FiniteDimensional.of_injective (Submodule.inclusion (M.space_le_range h))
    (Submodule.inclusion_injective _)

theorem dimension_bound [FiniteDimensional ℂ V] {f : List I → ℂ} (h : M.Realizes f) :
    Module.finrank ℂ (space f) ≤ Module.finrank ℂ V :=
  (Submodule.finrank_mono (M.space_le_range h)).trans (LinearMap.finrank_range_le M.table)

end Presentation

theorem canonical_table (f : List I → ℂ) (s : space f) :
    (canonical f).table s = s.val := by
  funext η
  induction η generalizing s with
  | nil => rfl
  | cons μ η ih => exact ih ((canonical f).step μ s)

theorem canonical_realizes (f : List I → ℂ) : (canonical f).Realizes f :=
  canonical_table f _

theorem canonical_observable (f : List I → ℂ) : (canonical f).Observable := by
  intro s t h
  apply Subtype.ext
  exact (canonical_table f s).symm.trans (h.trans (canonical_table f t))

theorem canonical_orbit (f : List I → ℂ) (j : List I) : (canonical f).orbit j = row f j :=
  Subtype.ext ((canonical_table f _).symm.trans
    ((canonical f).table_orbit (canonical_realizes f) j))

theorem canonical_reachable (f : List I → ℂ) : (canonical f).Reachable := by
  apply top_unique
  intro x _
  have hx : (canonical f).table x ∈ space f := by rw [canonical_table]; exact x.property
  have him := ((canonical f).image_reachable (canonical_realizes f)).ge hx
  obtain ⟨y,hy,he⟩ := him
  rw [← canonical_observable f he]
  exact hy

theorem span_rows (f : List I → ℂ) :
    Submodule.span ℂ (Set.range (row f)) = ⊤ := by
  rw [← show (canonical f).orbit = row f from funext (canonical_orbit f)]
  exact canonical_reachable f

/-- Specifying the next row and the empty-continuation answer already forces
the entire linear structure of transitions and readout on the row span. -/
theorem forced (f : List I → ℂ) :
    ∃! M : Presentation I (space f), M.initial = row f [] ∧
      (∀ μ j, M.step μ (row f j) = row f (j ++ [μ])) ∧
      (∀ j, M.read (row f j) = f j) := by
  refine ⟨canonical f, ⟨rfl, step_row f, read_row f⟩, ?_⟩
  rintro ⟨s,d,r⟩ ⟨hs,hd,hr⟩
  have hs' : s = (canonical f).initial := hs
  have hd' : d = (canonical f).step := by
    funext μ
    exact LinearMap.ext_on_range (span_rows f) fun j => (hd μ j).trans (step_row f μ j).symm
  have hr' : r = (canonical f).read :=
    LinearMap.ext_on_range (span_rows f) fun j => (hr j).trans (read_row f j).symm
  rw [hs',hd',hr']

namespace Presentation

variable (M : Presentation I V) (N : Presentation I W)

/-- One linear comparison must work for the initial vector, the entire
response functional and every labelled input transition at once. -/
def Isomorphism (e : V ≃ₗ[ℂ] W) : Prop :=
  e M.initial = N.initial ∧ (∀ x, N.read (e x) = M.read x) ∧
    ∀ μ x, e (M.step μ x) = N.step μ (e x)

theorem table_of_isomorphism {e : V ≃ₗ[ℂ] W} (h : M.Isomorphism N e) (x : V) :
    N.table (e x) = M.table x := by
  funext η
  induction η generalizing x with
  | nil => exact h.2.1 x
  | cons μ η ih =>
    change N.table (N.step μ (e x)) η = M.table (M.step μ x) η
    rw [← h.2.2]
    exact ih _

theorem isomorphism_of_table (ho : N.Observable) (e : V ≃ₗ[ℂ] W)
    (h0 : N.table N.initial = M.table M.initial)
    (h : ∀ x, N.table (e x) = M.table x) : M.Isomorphism N e := by
  refine ⟨ho ((h M.initial).trans h0.symm), fun x => congrFun (h x) [], ?_⟩
  intro μ x
  apply ho
  rw [h, table_step, table_step, h]

theorem isomorphism_unique (ho : N.Observable) {e e' : V ≃ₗ[ℂ] W}
    (he : M.Isomorphism N e) (he' : M.Isomorphism N e') : e = e' := by
  apply LinearEquiv.ext
  intro x
  exact ho ((M.table_of_isomorphism N he x).trans (M.table_of_isomorphism N he' x).symm)

/-- Any reachable observable realization is linearly equivalent to the
intrinsic carrier, via exactly its own continuation table. -/
theorem canonical_equiv {f : List I → ℂ} (hf : M.Realizes f)
    (hr : M.Reachable) (ho : M.Observable) :
    ∃! e : V ≃ₗ[ℂ] space f, M.Isomorphism (canonical f) e := by
  have him : M.table.range = space f := by
    have h := M.image_reachable hf
    rw [show M.reachableSpace = ⊤ from hr, Submodule.map_top] at h
    exact h
  let a : V →ₗ[ℂ] space f := M.table.codRestrict (space f)
    (fun x => him.le (LinearMap.mem_range.mpr ⟨x,rfl⟩))
  have ha : Function.Bijective a := by
    refine ⟨fun _ _ h => ho (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (him.ge y.property)
    exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective a ha
  have he : M.Isomorphism (canonical f) e :=
    M.isomorphism_of_table _ (canonical_observable f) e
      (Eq.trans (canonical_realizes f) (Eq.symm hf)) (fun x => canonical_table f (e x))
  exact ⟨e,he,fun _ h => M.isomorphism_unique _ (canonical_observable f) h he⟩

/-- Completeness of the response law as an invariant of minimal linear
realizations. The alphabet is fixed and the two carriers may differ. -/
theorem minimal_iff (hr : M.Reachable) (ho : M.Observable)
    (hs : N.Reachable) (ht : N.Observable) :
    M.table M.initial = N.table N.initial ↔ ∃! e, M.Isomorphism N e := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := M.canonical_equiv (f := N.table N.initial) h hr ho
    obtain ⟨b,hb,_⟩ := N.canonical_equiv (f := N.table N.initial) rfl hs ht
    let e := a.trans b.symm
    have he : M.Isomorphism N e := by
      refine M.isomorphism_of_table _ ht e h.symm ?_
      intro x
      have hx : b (e x) = a x := b.apply_symm_apply _
      rw [← N.table_of_isomorphism _ hb (e x), hx, M.table_of_isomorphism _ ha]
    exact ⟨e,he,fun _ h' => M.isomorphism_unique N ht h' he⟩
  · rintro ⟨e,he,_⟩
    exact (M.table_of_isomorphism N he M.initial).symm.trans (congrArg N.table he.1)

/-- Transport a presentation to a new basis or any linearly equivalent carrier. -/
def transport (e : V ≃ₗ[ℂ] W) : Presentation I W where
  initial := e M.initial
  read := M.read.comp e.symm.toLinearMap
  step μ := e.toLinearMap.comp ((M.step μ).comp e.symm.toLinearMap)

theorem transport_iso (e : V ≃ₗ[ℂ] W) : M.Isomorphism (M.transport e) e := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x
    change M.read (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  · intro μ x
    change _ = e (M.step μ (e.symm (e x)))
    rw [e.symm_apply_apply]

theorem transport_realizes {f : List I → ℂ} (hf : M.Realizes f) (e : V ≃ₗ[ℂ] W) :
    (M.transport e).Realizes f :=
  (M.table_of_isomorphism _ (M.transport_iso e) M.initial).trans hf

end Presentation

/-- The lower bound on dimension is attained in ordinary finite complex
coordinates. The coordinate choice can be made after constructing the span. -/
theorem optimal (f : List I → ℂ) [FiniteDimensional ℂ (space f)] :
    ∃ M : Presentation I (Fin (Module.finrank ℂ (space f)) → ℂ), M.Realizes f :=
  let e := (Module.finBasis ℂ (space f)).equivFun
  ⟨(canonical f).transport e, (canonical f).transport_realizes (canonical_realizes f) e⟩

/-- Exactly those response laws with a finite-dimensional residual span
have finite-dimensional complex linear transition systems. -/
theorem finite_iff (f : List I → ℂ) :
    FiniteDimensional ℂ (space f) ↔
    ∃ (n : ℕ) (M : Presentation I (Fin n → ℂ)), M.Realizes f := by
  constructor
  · intro h
    exact ⟨_,optimal f⟩
  · rintro ⟨n,M,h⟩
    exact M.finite_of_realizes h

end
end PalomarChallenge.ResponseHistory.ResidualSpan
