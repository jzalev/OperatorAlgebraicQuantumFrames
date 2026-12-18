module
public import Solution.EffectReadout
public import Solution.ColumnReading
public import Solution.SharpPushforward
public import Solution.CommonWindow
@[expose] public section

/-!
# What a second construction would have to change

The input C is a table of blank recording columns at all histories. Its
type contains no coordinates, metric, curvature, chosen geometry or
candidate tangent. Consistency is checked directly on the decoded data.
For arbitrary columns, existence is conditional. For each arc the
construction supplies existence. Any admissible alternative has the same
operator answers on every region, even with a different finite resolution.
-/
namespace PalomarChallenge.Part9Draft.ExclusionChain
open Part8Draft ArcFamily RecordGeometry MeasurementRecovery SharpPushforward
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

abbrev Data := (k : ℕ) → Word k → ParentRecovery.Column
def decoded (C : Data) : ParentDirections := fun k j => ParentRecovery.decode (C k j)
def columns (V : ParentDirections) : Data := fun k j => closedColumn (V k j)

theorem decode_columns {V : ParentDirections} (hu : UnitaryDirections V) :
    decoded (columns V) = V :=
  funext fun k => funext fun j => ParentRecovery.decode_closedColumn _ (hu k j)

structure Fits (C : Data) (V : ParentDirections) (g : EventRepresentation) : Prop where
  unitary : UnitaryDirections V
  data : columns V = C
  geometry : RealizesGeometry V g
  readings : ∀ k j, Reproduces (V k j) (fun μ => g.events k j 1 ((),μ))
  axes : ∀ k j v, g.tangent k j v = ∑ i, (v i : ℂ) • readAxes (V k j) i

variable {C : Data} {U V : ParentDirections} {g h : EventRepresentation}

theorem Fits.decode (a : Fits C U g) : decoded C = U := by
  rw [← a.data,decode_columns a.unitary]

theorem Fits.spectrum (a : Fits C U g) : Spectral U g :=
  (spectral_iff_reproduces a.unitary g).mpr a.readings

/-- This part does not suppose an arc parent or even a constant family. -/
theorem unique (a : Fits C U g) (b : Fits C V h) : U = V ∧ g = h := by
  have e := a.decode.symm.trans b.decode
  subst V
  have ax : g.tangent = h.tangent := by
    funext k j
    apply LinearMap.ext
    intro v
    rw [a.axes,b.axes]
  exact ⟨rfl, representation_unique a.geometry b.geometry ax
    ((spectral_iff a.unitary g).mp a.spectrum) ((spectral_iff b.unitary h).mp b.spectrum)⟩

theorem actual (p : Arc) : Fits (columns (parent p)) (parent p) (geometry p) :=
  ⟨parent_unitary p,rfl,realizes_geometry p,
    (spectral_iff_reproduces (parent_unitary p) _).mp (CommonWindow.arc_spectral p),
    fun k j v => by rw [read_axes]; exact tangent_form p v⟩

theorem unique_actual (p : Arc) :
    ∃! W : ParentDirections × EventRepresentation,
      Fits (columns (parent p)) W.1 W.2 :=
  ⟨(parent p,geometry p),actual p,fun _ b => Prod.ext
    (unique b (actual p)).1 (unique b (actual p)).2⟩

theorem Fits.events (a : Fits C U g) (n k : ℕ) (j : Word k) :
    testPoint g.transport n k j = g.events k j n :=
  testPoint_eq (calibrated_readout a.geometry ((spectral_iff a.unitary g).mp a.spectrum) n k j)

/-- This statement quantifies over both the competing geometry and the
competing readout. The statistics use the scalar path tests of that
competitor. Agreement is with the original geometry in every region. -/
theorem all_regions (a : Fits C U g) (b : Fits C V h)
    {n : ℕ} (k : ℕ) (j : Word k) {ι : Type} [Fintype ι]
    {F : ι → Operator (Word n)} (hf : Resolution F) (z : ι → EventPoint) :
    (Mean F z (testPoint h.transport n k j) ∧ Second F z (testPoint h.transport n k j)) ↔
    ∀ M, region F z M = eventProjection n (g.events k j n) M := by
  rw [sharp_iff hf, b.events, (unique a b).2]

theorem all_intervals (a : Fits C U g) (b : Fits C V h) (k : ℕ) (j : Word k)
    (n : ℕ) (y : EventPoint) :
    geometricIntervalComponents g k j n y = geometricIntervalComponents h k j n y := by
  rw [(unique a b).2]

end
end PalomarChallenge.Part9Draft.ExclusionChain
