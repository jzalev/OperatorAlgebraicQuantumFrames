module
public import Solution.AtomicGreen
@[expose] public section

/-!
# Atomic black holes, trapping and radiation

The trapped sector models the one-step escape test for an atomic black hole.
The one-step condition can coexist with growth of curvature inside the cell.
No disjointness of the four proposed cases is assumed here.
-/
namespace AtomicGreen
noncomputable section
open scoped Classical

/-- The boundary function is positive outside the cell. Each child interval
and time increment is measured from the original atom. -/
structure Cell where
  boundary : ℝ
  childBoundary : Fin 4 → ℝ
  interval : Fin 4 → ℝ
  elapsed : Fin 4 → ℝ

/-- One-step trapping at the atom, as defined in J. Zalev, Technical Review,
“The four Green sectors for one atom”, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def trapped (D : Cell) : Prop :=
  D.boundary ≤ 0 ∧ ∀ c, ¬ (0 < D.childBoundary c ∧ 0 ≤ D.interval c ∧ 0 < D.elapsed c)

variable {W ι : Type} [Fintype W] [Fintype ι]

variable (ρ : Op ι) (X : W → Event) (B : W → Op ι)

/-- A positive trapped response in M requires at least one trapped continuation
in M of positive signal. Conversely any such word suffices if the other
signals are nonnegative. The trapping test is local to one further step. -/
theorem trapped_positive (D : W → Cell) (M : Set Event)
    (h : ∀ w, 0 ≤ signal ρ (B w)) :
    0 < response ρ X B (fun w => trapped (D w)) M ↔
      ∃ w, trapped (D w) ∧ X w ∈ M ∧ 0 < signal ρ (B w) := by
  rw [green_sum]
  constructor
  · intro hp
    by_contra hn
    apply (not_le.mpr hp)
    apply Finset.sum_nonpos
    intro w _
    split
    · next hw => exact le_of_not_gt (fun ht => hn ⟨w, hw.1, hw.2, ht⟩)
    · exact le_rfl
  · rintro ⟨w, hw, hx, hp⟩
    apply Finset.sum_pos'
    · intro u _
      split
      · exact h u
      · exact le_rfl
    · exact ⟨w, Finset.mem_univ _, by rw [ite_eq_left ⟨hw, hx⟩]; exact hp⟩

/-- A trapped word with positive signal away from the spatial origin forces
a direction-dependent Green response on that shell. This is a consequence of
the finite support in J. Zalev, Technical Review, https://doi.org/10.6084/m9.figshare.32900999.v2.
Existence of the word is a hypothesis about the frame, cell and transported source. -/
theorem trapped_anisotropy (D : W → Cell) (h : ∀ w, 0 ≤ signal ρ (B w))
    (w : W) (ht : trapped (D w)) (hr : 0 < radiusSq (X w))
    (hs : 0 < signal ρ (B w)) :
    ¬ isotropic (response ρ X B (fun u => trapped (D u))) := by
  have hp := (trapped_positive ρ X B D {X w} h).2 ⟨w, ht, Set.mem_singleton _, hs⟩
  exact finite_anisotropy ρ X B _ (X w) hr hp.ne'

/-- With nonnegative signals, isotropy excludes every detectable trapped
continuation at positive spatial radius. A signal confined to the center
remains possible. The local trapping test is from J. Zalev, Technical Review
§13.3.8, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem trapped_isotropic_iff (D : W → Cell) (h : ∀ w, 0 ≤ signal ρ (B w)) :
    isotropic (response ρ X B (fun w => trapped (D w))) ↔
      ∀ w, trapped (D w) → 0 < radiusSq (X w) → signal ρ (B w) = 0 := by
  constructor
  · intro hi w ht hr
    exact le_antisymm (le_of_not_gt fun hp => trapped_anisotropy ρ X B D h w ht hr hp hi) (h w)
  · intro h0
    apply (isotropic_iff_on_axis ρ X B _).2
    intro p hp
    rw [green_sum]
    apply Finset.sum_eq_zero
    intro w _
    split
    · next hw =>
        have ex : X w = p := hw.2
        exact h0 w hw.1 (by rwa [ex])
    · rfl

/-- No isotropic trapped response reaches a positive detection threshold
in a region disjoint from the spatial origin. This uses the Green signal
in M and assumes no identification of signal with mass or curvature. -/
theorem no_isotropic_trapped_region (D : W → Cell) (h : ∀ w, 0 ≤ signal ρ (B w))
    (M : Set Event) (away : ∀ p ∈ M, 0 < radiusSq p)
    (detected : 0 < response ρ X B (fun w => trapped (D w)) M) :
    ¬ isotropic (response ρ X B (fun w => trapped (D w))) := by
  obtain ⟨w, ht, hm, hs⟩ := (trapped_positive ρ X B D M h).1 detected
  exact trapped_anisotropy ρ X B D h w ht (away _ hm) hs

/-- A continuation is classified using its location, signed interval, local
time, curvature increment and mode intensities. The type index ranges over
the original mode and the allowed output modes. J. Zalev, Technical Review
§13.3.8, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Continuation (τ : Type) where
  cell : Cell
  interval : ℝ
  elapsed : ℝ
  curvatureChange : ℝ
  intensity : τ → ℝ

variable {τ : Type}

/-- An outgoing continuation must be future causal and detectable. -/
def radiation (a : Continuation τ) : Prop :=
  0 < a.cell.boundary ∧ 0 ≤ a.interval ∧ 0 < a.elapsed ∧ ∃ t, 0 < a.intensity t

/-- Curvature increases while the continuation stays in the cell. -/
def aggregation (a : Continuation τ) : Prop :=
  a.cell.boundary ≤ 0 ∧ 0 < a.curvatureChange

/-- The input type t attains its supplied maximal intensity with no conversion
or curvature change. The maximum depends on the chosen source normalization. -/
def freeCarry (a : Continuation τ) (t : τ) (maximum : ℝ) : Prop :=
  a.intensity t = maximum ∧ a.curvatureChange = 0 ∧ ∀ u, u ≠ t → a.intensity u = 0

/-- The four tests apply to each continuation separately. Radiation excludes
trapping and aggregation. A trapped continuation can still aggregate, in
which case it cannot be a free carry. -/
theorem continuation_cases (a : Continuation τ) (t : τ) (maximum : ℝ) :
    (radiation a → ¬ trapped a.cell ∧ ¬ aggregation a) ∧
    (trapped a.cell → (aggregation a ↔ 0 < a.curvatureChange)) ∧
    (aggregation a → ¬ freeCarry a t maximum) := by
  refine ⟨fun hr => ⟨fun ht => hr.1.not_ge ht.1, fun ha => hr.1.not_ge ha.1⟩,
    fun ht => ⟨fun ha => ha.2, fun hk => ⟨ht.1, hk⟩⟩, ?_⟩
  exact fun ha hf => ha.2.ne' hf.2.1

/-- Orthogonal selection of radiation paths after D further measurements.
The paths are continuations of a fixed source history. S lists the paths
detected by the observer. J. Zalev, Technical Review §10.9.7,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def radiationProjector {D : ℕ} (S : Finset (Fin D → Fin 4)) : Op (Fin D → Fin 4) :=
  Matrix.diagonal fun ω => if ω ∈ S then 1 else 0

/-- Different paths give orthogonal alternatives in the history basis. -/
theorem radiation_projection {D : ℕ} (S : Finset (Fin D → Fin 4)) :
    (radiationProjector S).conjTranspose = radiationProjector S ∧
    radiationProjector S * radiationProjector S = radiationProjector S := by
  unfold radiationProjector
  constructor
  · rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext ω
    by_cases h : ω ∈ S <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext ω
    by_cases h : ω ∈ S <;> simp [h]

/-- For a density matrix ρ the detection probability is the sum of the
diagonal entries on the selected paths. The trace identity holds for
any matrix, even with off-diagonal coherence. J. Zalev, Technical Review
§10.9.7, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem radiation_trace {D : ℕ} (S : Finset (Fin D → Fin 4)) (ρ : Op (Fin D → Fin 4)) :
    Matrix.trace (ρ * radiationProjector S) = ∑ ω ∈ S, ρ ω ω := by
  unfold radiationProjector
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

/-- A uniform diagonal assigns 4⁻ᴰ to each exact path. The resulting
probability is the fraction of the 4ᴰ paths selected by the projector.
J. Zalev, Technical Review §10.9.7, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem radiation_uniform {D : ℕ} (S : Finset (Fin D → Fin 4)) (ρ : Op (Fin D → Fin 4))
    (hu : ∀ ω, ρ ω ω = ((4 : ℂ) ^ D)⁻¹) :
    Matrix.trace (ρ * radiationProjector S) = (S.card : ℂ) / 4 ^ D := by
  rw [radiation_trace]
  simp [hu, nsmul_eq_mul, div_eq_mul_inv]

/-! ## Trapping and escape in the observer's chart -/

open BoundaryV2 (Word)
open scoped Matrix

variable {k d n : ℕ} {σ : Type} [DecidableEq ι]
variable {a : Atom k d σ τ} {F : WindowData (k+d) σ τ ι}

/-- The endpoint and all four possible children are measured in the same
observer chart, with intervals and time increments taken from the atom.
J. Zalev, Technical Review §§10.5, 13.1.6, 13.3.8,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def cellAt (a : Atom k d σ τ) (J : Chart k d) (ω : Word n) : Cell where
  boundary := J.boundary (event (position a J ω))
  childBoundary c := J.boundary (event (position a J (n := n+1) (ω, c)))
  interval c := intervalSq (displacement a J (n := n+1) (ω, c))
  elapsed c := (displacement a J (n := n+1) (ω, c)).t

def continuationAt (P : Propagation n a F) (J : Chart k d) (ω : Word n) : Continuation τ where
  cell := cellAt a J ω
  interval := intervalSq (displacement a J ω)
  elapsed := (displacement a J ω).t
  curvatureChange := AtomicGreen.curvatureChange P ω
  intensity := modeIntensity P ω

/-- Each sector selects words in the same Green trace. For free carry the
maximal intensity is supplied for the input mode and normalization. -/
inductive Sector where
  | trap
  | rad
  | growth
  | free (maximum : ℝ)

def selected (P : Propagation n a F) (J : Chart k d) (c : Sector) (ω : Word n) : Prop :=
  let u := continuationAt P J ω
  match c with
  | .trap => trapped u.cell
  | .rad => radiation u
  | .growth => aggregation u
  | .free peak => freeCarry u a.mode peak

/-- G for the chosen case and region M after n hops, evaluated against the
joint density of the observing frame. J. Zalev, Technical Review §§13.1.7,
13.2.6, 13.3.9, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def sectorGreen (P : Propagation n a F) (J : Chart k d) (c : Sector)
    (M : Set Event) (ρ : Op (Word (d+n) × ι)) : ℂ :=
  greenTrace P J (selected P J c) M ρ

open scoped ComplexOrder

/-- Each detected word is evaluated relative to the source tetrad.
This centers the isotropy test on the atom even when the observer's
origin is elsewhere. The selection and joint blocks are those of
sectorGreen for the trapped sector. -/
def trappedAtSource (P : Propagation n a F) (J : Chart k d)
    (ρ : Op (Word (d+n) × ι)) : Set Event → ℝ :=
  response ρ (displacement a J) (jointBlock P) (selected P J .trap)

/-- At finite depth an isotropic trapped response of a positive joint
density can have support only on the atom's time axis. In particular
a trapped contribution at nonzero spatial distance with positive signal
rules out isotropy. This concerns the exact point response before smoothing. -/
theorem source_isotropic_iff (P : Propagation n a F) (J : Chart k d)
    {ρ : Op (Word (d+n) × ι)} (hρ : ρ.PosSemidef) :
    isotropic (trappedAtSource P J ρ) ↔
      ∀ ω, selected P J .trap ω → 0 < radiusSq (displacement a J ω) →
        signal ρ (jointBlock P ω) = 0 := by
  exact trapped_isotropic_iff ρ (displacement a J) (jointBlock P) (cellAt a J)
    (joint_signal_nonneg P hρ)

/-- A trapped continuation excludes every immediate radiating child,
including one with an off-type signal. -/
theorem no_radiating_child (P : Propagation n a F) (P' : Propagation (n+1) a F)
    (J : Chart k d) (ω : Word n) (h : selected P J .trap ω) (c : Fin 4) :
    ¬ selected P' J .rad (ω,c) := by
  intro hr
  exact h.2 c ⟨hr.1, hr.2.1, hr.2.2.1⟩

/-! ## Radiation Green function and the outgoing packet -/

/-- U is the determinant-one unitary link. H is the separate SL(2,ℂ) label
in the propagation data. The width θ and complex coefficient are inputs.
J. Zalev, Technical Review §§13.2.7, 13.3.10,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Link where
  U : Op (Fin 2)
  det_one : U.det = 1
  unitary : Uᴴ * U = 1
  θ : ℝ
  width_pos : 0 < θ
  coefficient : ℂ

/-- The caller supplies spin labels q, dimensions d_q and matrices D⁽q⁾
in the chosen representations. The heat-kernel exponent is −θ q(q+1).
J. Zalev, Technical Review §13.3.10, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure SpinData (I : Type) where
  q : I → ℝ
  dim : I → ℕ
  D : (i : I) → Op (Fin 2) → Op (Fin (dim i))

variable {I : Type}

def heatTerm (s : SpinData I) (L : Link) (H : Lift) (i : I) : ℂ :=
  (s.dim i : ℂ) * (Real.exp (-L.θ * s.q i * (s.q i + 1)) : ℂ) *
    Matrix.trace (s.D i (L.U * H.H⁻¹))

/-- A value of the heat kernel comes with convergence of its spin sum.
The construction makes no assumption of convergence for arbitrary lifts. -/
structure HeatValue (s : SpinData I) (L : Link) (H : Lift) where
  value : ℂ
  series : HasSum (heatTerm s L H) value

/-- Sum the detector-selected radiation amplitudes for output mode t.
The coherent packet and the density-matrix detection probability are
different observables. J. Zalev, Technical Review §§13.2.7, 13.3.10,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def outgoingPacket (P : Propagation n a F) (J : Chart k d) (s : SpinData I)
    (L : Word n → Link) (K : ∀ ω, HeatValue s (L ω) (P.frame ω)) (t : τ) : Op ι :=
  ∑ ω, if selected P J .rad ω then
    ((L ω).coefficient * (K ω).value) • P.target ω t else 0

/-- If the radiation sector is empty both its Green trace and the outgoing
packet vanish for all regions, density matrices and output types. -/
theorem radiation_absent (P : Propagation n a F) (J : Chart k d) (s : SpinData I)
    (L : Word n → Link) (K : ∀ ω, HeatValue s (L ω) (P.frame ω)) (t : τ)
    (h : ∀ ω, ¬ selected P J .rad ω) (M : Set Event) (ρ : Op (Word (d+n) × ι)) :
    sectorGreen P J .rad M ρ = 0 ∧ outgoingPacket P J s L K t = 0 := by
  constructor
  · rw [sectorGreen, green_trace_sum]
    exact Finset.sum_eq_zero fun ω _ => ite_eq_right (fun hw => h ω hw.1)
  · exact Finset.sum_eq_zero fun ω _ => ite_eq_right (h ω)

/-- On aggregate source support S, the radiation projection R must fix
the entire escaping part E S. This criterion permits a nonzero radiation
channel. J. Zalev, Technical Review §§13.1.10, 13.3.13,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem macroscopic_trapping_iff (S E R : Op ι) :
    (1 - R) * E * S = 0 ↔ R * (E * S) = E * S := by
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero, eq_comm]

end
end AtomicGreen
