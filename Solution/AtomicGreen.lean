module
public import PartIIIV2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Green response of an atomic defect at a finite refinement

The event positions below are displacements from the atom in one local basis.
At horizon n take W = Fin n → Fin 4. The proofs use only finiteness of W.
The case operator uses the already transported block on the joint space for
each word. No independence of words or factorization of the density is assumed.

-/
namespace AtomicGreen
noncomputable section
open scoped Classical

/-- Time and three spatial components in the local basis of the atom. -/
structure Event where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def radiusSq (p : Event) : ℝ := p.x ^ 2 + p.y ^ 2 + p.z ^ 2

variable {W ι : Type} [Fintype W] [Fintype ι]
abbrev Op (ι : Type) := Matrix ι ι ℂ

/-- B w represents the history projection tensored with the transported source.
The predicate Ω selects the contributing words.
J. Zalev, Technical Review, “Green functions for the four cases”, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def greenOp (X : W → Event) (B : W → Op ι) (Ω : W → Prop) (M : Set Event) : Op ι :=
  ∑ w, if Ω w ∧ X w ∈ M then B w else 0

/-- Real part of the scalar Green trace in J. Zalev, Technical Review,
“Green functions for the four cases”, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def response (ρ : Op ι) (X : W → Event) (B : W → Op ι) (Ω : W → Prop)
    (M : Set Event) : ℝ := (Matrix.trace (ρ * greenOp X B Ω M)).re

def signal (ρ C : Op ι) : ℝ := (Matrix.trace (ρ * C)).re

/-- Spatial isotropy of the point response is tested at equal time and radius
in the ambient event space, including positions of zero signal. -/
def isotropic (G : Set Event → ℝ) : Prop :=
  ∀ p q : Event, p.t = q.t → radiusSq p = radiusSq q → G {p} = G {q}

variable (ρ : Op ι) (X : W → Event) (B : W → Op ι) (Ω : W → Prop)

/-- Taking the trace sums the individual transported signals, including all
words that reach the same event in M. -/
theorem green_sum (M : Set Event) :
    response ρ X B Ω M = ∑ w, if Ω w ∧ X w ∈ M then signal ρ (B w) else 0 := by
  unfold response greenOp
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Ω w ∧ X w ∈ M <;> simp [h, signal]

/-- At positive spatial radius a nonzero atomic response cannot be isotropic.
A point of the same time and radius can be found outside the finite image.
The conclusion applies to any sector with finite support. -/
theorem finite_anisotropy (p : Event) (hp : 0 < radiusSq p)
    (hs : response ρ X B Ω {p} ≠ 0) :
    ¬ isotropic (response ρ X B Ω) := by
  intro hi
  let r := Real.sqrt (radiusSq p)
  obtain ⟨u, hu, hout⟩ := (Set.Ioo_infinite (Real.sqrt_pos.2 hp)).exists_notMem_finite
    (Set.finite_range fun w => (X w).x)
  let q : Event := ⟨p.t, u, Real.sqrt (radiusSq p - u ^ 2), 0⟩
  have hsq : r ^ 2 = radiusSq p := Real.sq_sqrt hp.le
  have hlt : u < r := hu.2
  have hrem : 0 ≤ radiusSq p - u ^ 2 := by nlinarith [hu.1]
  have he : radiusSq p = radiusSq q := by
    change radiusSq p = u ^ 2 + Real.sqrt (radiusSq p - u ^ 2) ^ 2 + (0:ℝ) ^ 2
    rw [Real.sq_sqrt hrem]
    ring
  apply hs
  rw [hi p q rfl he, green_sum]
  apply Finset.sum_eq_zero
  intro w _
  apply ite_eq_right
  intro hw
  have heq : X w = q := hw.2
  exact hout ⟨w, congrArg Event.x heq⟩

/-- No spatially extended isotropic point response is possible at finite depth.
Isotropy at every time is equivalent to support on the spatial origin.
This test is on the net signal and allows cancellations within an event.
It concerns the exact atomic Green function of J. Zalev, Technical Review
§13.3.9, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem isotropic_iff_on_axis :
    isotropic (response ρ X B Ω) ↔
      ∀ p, 0 < radiusSq p → response ρ X B Ω {p} = 0 := by
  constructor
  · intro hi p hp
    exact Classical.byContradiction fun hn => finite_anisotropy ρ X B Ω p hp hn hi
  · intro h p q ht hr
    by_cases hp : 0 < radiusSq p
    · exact (h p hp).trans (h q (hr ▸ hp)).symm
    have axis (a : Event) (ha : ¬ 0 < radiusSq a) : a = ⟨a.t, 0, 0, 0⟩ := by
      unfold radiusSq at ha
      have hx : a.x = 0 := by nlinarith [sq_nonneg a.y, sq_nonneg a.z]
      have hy : a.y = 0 := by nlinarith [sq_nonneg a.x, sq_nonneg a.z]
      have hz : a.z = 0 := by nlinarith [sq_nonneg a.x, sq_nonneg a.y]
      exact (show a = ⟨a.t, a.x, a.y, a.z⟩ from rfl).trans (by rw [hx, hy, hz])
    have he : p = q := (axis p hp).trans
      ((congrArg (fun t => Event.mk t 0 0 0) ht).trans (axis q (hr ▸ hp)).symm)
    rw [he]

/-- Single-atom profile after Gaussian coarse-graining.
Q is the spatial restriction of the shape form at fixed local time.
J. Zalev, Technical Review, “Analytic coarse-grained contours”, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def profile (κ Z : ℝ) (Q : Event → ℝ) (p : Event) : ℝ :=
  κ / Z * Real.exp (-(Q p) / 2)

/-- At finite resolution the shape form alone decides whether two samples
of a nonzero one-atom profile agree. A radial shape remains possible. -/
theorem profile_equal_iff {κ Z : ℝ} (hk : κ ≠ 0) (hz : 0 < Z)
    (Q : Event → ℝ) (p q : Event) :
    profile κ Z Q p = profile κ Z Q q ↔ Q p = Q q := by
  unfold profile
  rw [mul_right_inj' (div_ne_zero hk hz.ne'), Real.exp_injective.eq_iff]
  constructor <;> intro h <;> linarith

open BoundaryV2 (Word futureLeaf EventPoint PauliFourierAmplitude pauliFourierEventPosition)
open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-! ## Observable parameters of an atomic defect -/

/-- A source history ℓ = (j,η) with the face, signature and type of its local
defect. The suffix η selects the source window. The ordered face belongs
to that window. J. Zalev, Technical Review §§10.9, 13.2.1,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Atom (k d : ℕ) (σ τ : Type) where
  j : Word k
  η : Word d
  μ : Fin 4
  ν : Fin 4
  face : μ < ν
  signature : σ
  mode : τ

/-- The observer supplies the Pauli–Fourier amplitudes and the represented
tetrad at the source. Both event positions use that observer's chart.
J. Zalev, Technical Review §§13.2.2–4, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Chart (k d : ℕ) where
  amplitude : Word k → (m : ℕ) → PauliFourierAmplitude m
  tetrad : Matrix (Fin 4) (Fin 4) ℝ
  inverse : Matrix (Fin 4) (Fin 4) ℝ
  leftInverse : inverse * tetrad = 1
  rightInverse : tetrad * inverse = 1
  boundary : Event → ℝ

variable {k d n : ℕ} {σ τ : Type}

def event (v : EventPoint) : Event := ⟨v 0, v 1, v 2, v 3⟩

def sourcePosition (a : Atom k d σ τ) (J : Chart k d) : EventPoint :=
  pauliFourierEventPosition d (J.amplitude a.j d) a.η

def position (a : Atom k d σ τ) (J : Chart k d) (ω : Word n) : EventPoint :=
  pauliFourierEventPosition (d+n) (J.amplitude a.j (d+n)) (futureLeaf d n a.η ω)

/-- Local displacement Δz = T⁻¹ Δx. The region test uses the endpoint x in
the observer's chart. The interval uses Δz in the source basis.
J. Zalev, Technical Review §13.2.4, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def displacement (a : Atom k d σ τ) (J : Chart k d) (ω : Word n) : Event :=
  event (J.inverse *ᵥ (position a J ω - sourcePosition a J))

def intervalSq (z : Event) : ℝ := z.t ^ 2 - radiusSq z

/-- The review specifies cosh χ on future timelike displacements.
A null displacement has no finite rapidity in this formula. -/
def rapidityCosh (z : Event) : Option ℝ :=
  if 0 < z.t ∧ 0 < intervalSq z then some (z.t / Real.sqrt (intervalSq z)) else none

/-- The spatial direction is undefined at rest. -/
def direction (z : Event) : Option (Fin 3 → ℝ) :=
  if 0 < radiusSq z then some (fun i => ![z.x,z.y,z.z] i / Real.sqrt (radiusSq z)) else none

/-- H is the event-tangent frame label, with determinant one. -/
structure Lift where
  H : Op (Fin 2)
  det_one : H.det = 1

/-- Window data in one common representation. The signature and type
projectors compress the aligned plaquette defect at the source.
J. Zalev, Technical Review §13.3.1, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure WindowData (m : ℕ) (σ τ ι : Type) where
  aligned : Word m → Fin 4 → Fin 4 → Op ι
  signatureP : Word m → Fin 4 → Fin 4 → σ → Op ι
  typeP : Word m → τ → Op ι

def sourceType (a : Atom k d σ τ) (F : WindowData (k+d) σ τ ι) : Op ι :=
  F.typeP (futureLeaf k d a.j a.η) a.mode

variable [DecidableEq ι]

def defect (a : Atom k d σ τ) (F : WindowData (k+d) σ τ ι) : Op ι :=
  let ℓ := futureLeaf k d a.j a.η
  let L := F.signatureP ℓ a.μ a.ν a.signature
  let P := sourceType a F
  P * (L * (F.aligned ℓ a.μ a.ν - 1) * L) * P

/-- S is the orthogonal support projection of DᴴD, specified by its kernel.
The transport preserving the chosen type intertwines its projectors.
The unrestricted transport also allows transitions to other types.
J. Zalev, Technical Review §§13.1.3, 13.2.1–4,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Propagation (n : ℕ) (a : Atom k d σ τ) (F : WindowData (k+d) σ τ ι) where
  support : Op ι
  selfAdjoint : supportᴴ = support
  idempotent : support * support = support
  kernel : ∀ v : ι → ℂ, support *ᵥ v = 0 ↔ defect a F *ᵥ v = 0
  target : Word n → τ → Op ι
  full : Word n → Op ι
  preserving : Word n → Op ι
  intertwines : ∀ ω, target ω a.mode * preserving ω = preserving ω * sourceType a F
  frame : Word n → Lift

variable {a : Atom k d σ τ} {F : WindowData (k+d) σ τ ι}

/-- The reverse transport is the adjoint. -/
def carry (P : Propagation n a F) (ω : Word n) (A : Op ι) : Op ι :=
  P.preserving ω * A * (P.preserving ω)ᴴ

def curvatureAmount (D : Op ι) : ℝ := (Matrix.trace (Dᴴ * D)).re

def curvatureChange (P : Propagation n a F) (ω : Word n) : ℝ :=
  curvatureAmount (carry P ω (defect a F)) - curvatureAmount (defect a F)

/-- The squared operator norm of the block from τ to the requested output
mode. J. Zalev, Technical Review §13.2.4, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def modeIntensity (P : Propagation n a F) (ω : Word n) (t : τ) : ℝ :=
  ‖P.target ω t * P.full ω * sourceType a F‖ ^ 2

/-- The history projector E and transported support T S Tᴴ act on different
factors of the joint space. J. Zalev, Technical Review §§13.1.4, 13.3.9,
https://doi.org/10.6084/m9.figshare.32900999.v2 -/
def jointBlock (P : Propagation n a F) (ω : Word n) : Op (Word (d+n) × ι) :=
  let ηω := futureLeaf d n a.η ω
  Matrix.single ηω ηω (1 : ℂ) ⊗ₖ carry P ω P.support

/-- The scalar Green trace for a sector Ω in M after n continuations.
The joint density retains the full history and carrier indices. -/
def greenTrace (P : Propagation n a F) (J : Chart k d) (Ω : Word n → Prop)
    (M : Set Event) (ρ : Op (Word (d+n) × ι)) : ℂ :=
  Matrix.trace (ρ * greenOp (fun ω => event (position a J ω)) (jointBlock P) Ω M)

/-- Every selected history reaching M contributes its own trace, even if
another selected history has the same event coordinates. -/
theorem green_trace_sum (P : Propagation n a F) (J : Chart k d) (Ω : Word n → Prop)
    (M : Set Event) (ρ : Op (Word (d+n) × ι)) :
    greenTrace P J Ω M ρ = ∑ ω, if Ω ω ∧ event (position a J ω) ∈ M
      then Matrix.trace (ρ * jointBlock P ω) else 0 := by
  unfold greenTrace greenOp
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Ω ω ∧ event (position a J ω) ∈ M <;> simp [h]

/-- The real part agrees with the general finite response. -/
theorem green_trace_re (P : Propagation n a F) (J : Chart k d) (Ω : Word n → Prop)
    (M : Set Event) (ρ : Op (Word (d+n) × ι)) :
    (greenTrace P J Ω M ρ).re =
      response ρ (fun ω => event (position a J ω)) (jointBlock P) Ω M := by
  rfl

/-! ## Detector response at finite resolution -/

/-- Evaluation point minus the event at which the kernel is centered. -/
def offset (x : Event) (y : EventPoint) : Event :=
  ⟨x.t - y 0, x.x - y 1, x.y - y 2, x.z - y 3⟩

/-- A detector supplies the normalization and shape at resolution ε and
spin frame H. The shape is evaluated on the event offset. This positive
profile is separate from the signed interval used for causality.
J. Zalev, Technical Review §§13.3.5, 13.3.11, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
structure Detector where
  ε : ℝ
  resolution_pos : 0 < ε
  Z : ℝ → Lift → ℝ
  normalized : ∀ H, 0 < Z ε H
  shape : ℝ → Lift → Event → ℝ
  nonnegative : ∀ H z, 0 ≤ shape ε H z

def kernelAt (P : Propagation n a F) (J : Chart k d) (K : Detector) (x : Event)
    (ω : Word n) : ℝ :=
  let H := P.frame ω
  profile 1 (K.Z K.ε H) (K.shape K.ε H) (offset x (position a J ω))

open scoped ComplexOrder

/-- A positive joint density gives a nonnegative signal for each
continuation. Factor the full history and carrier block as T Tᴴ first,
so that no factorization of the density or sign assumption is needed. -/
theorem joint_signal_nonneg (P : Propagation n a F)
    {ρ : Op (Word (d+n) × ι)} (hρ : ρ.PosSemidef) (ω : Word n) :
    0 ≤ signal ρ (jointBlock P ω) := by
  let u := futureLeaf d n a.η ω
  let T := Matrix.single u u (1 : ℂ) ⊗ₖ (P.preserving ω * P.support)
  have fac : jointBlock P ω = T * Tᴴ := by
    dsimp only [jointBlock, carry, T, u]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul,
      Matrix.conjTranspose_mul, P.selfAdjoint]
    rw [← Matrix.mul_assoc (P.preserving ω * P.support),
      Matrix.mul_assoc (P.preserving ω) P.support P.support, P.idempotent]
  unfold signal
  rw [fac, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same T).trace_nonneg).1

/-- The inverse tetrad gives the same signed interval as the observer's
tetrad pullback of diag(1,−1,−1,−1). -/
theorem local_interval (a : Atom k d σ τ) (J : Chart k d) (ω : Word n) :
    let v := J.inverse *ᵥ (position a J ω - sourcePosition a J)
    intervalSq (displacement a J ω) =
      (v 0) ^ 2 - (v 1) ^ 2 - (v 2) ^ 2 - (v 3) ^ 2 := by
  dsimp [intervalSq, radiusSq, displacement, event]
  ring

/-- The direction is normalized on the nonzero spatial part of a step. -/
theorem unit_direction (z : Event) (v : Fin 3 → ℝ) (h : direction z = some v) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  unfold direction at h
  split at h
  · next hp =>
      obtain rfl := Option.some.inj h
      change (z.x / Real.sqrt (radiusSq z)) ^ 2 + (z.y / Real.sqrt (radiusSq z)) ^ 2 +
        (z.z / Real.sqrt (radiusSq z)) ^ 2 = 1
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, Real.sq_sqrt hp.le]
      exact div_self hp.ne'
  · contradiction

end
end AtomicGreen
