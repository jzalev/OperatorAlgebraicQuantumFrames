module
public import Solution.JointBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
@[expose] public section

/-!
Stereographic coordinates from the south pole and the inward shell of a
fixed terminal grade K. Use the Euclidean sum of squares explicitly.
Only the radial tree coordinate is being represented. Distinct angular
coordinates are not assumed to measure the tree distance or an event interval.
-/
namespace OAQF.Shell
open PalomarChallenge
noncomputable section
set_option autoImplicit false

abbrev Point := ℝ × ℝ × ℝ

def q (x : Point) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2
def a (w : ℂ) : ℝ := w.re ^ 2 + w.im ^ 2

def onShell (r : ℝ) (w : ℂ) : Point :=
  (2*r*w.re/(1+a w), 2*r*w.im/(1+a w), r*(1-a w)/(1+a w))

def plane (r : ℝ) (x : Point) : ℂ :=
  ⟨x.1/(r+x.2.2), x.2.1/(r+x.2.2)⟩

theorem radial (r : ℝ) (w : ℂ) : q (onShell r w) = r^2 := by
  have h : 0 < 1+a w := by unfold a; positivity
  simp only [q, onShell]
  field_simp
  unfold a
  ring

theorem from_south {r : ℝ} (h : 0 < r) (w : ℂ) :
    0 < r + (onShell r w).2.2 := by
  have hd : 0 < 1+a w := by unfold a; positivity
  show 0 < r + r*(1-a w)/(1+a w)
  rw [add_div' _ _ _ hd.ne']
  exact div_pos (by nlinarith) hd

theorem chart_inverse {r : ℝ} (h : 0 < r) (w : ℂ) : plane r (onShell r w) = w := by
  have hd : 0 < 1+a w := by unfold a; positivity
  have he : r + r*(1-a w)/(1+a w) = 2*r/(1+a w) := by field_simp; ring
  apply Complex.ext <;> simp only [plane, onShell, he] <;> field_simp

theorem chart_injective {r : ℝ} (h : 0 < r) : Function.Injective (onShell r) :=
  Function.LeftInverse.injective (chart_inverse h)

theorem centre (w : ℂ) : onShell 0 w = (0,0,0) := by simp [onShell]

/-- At local depth k with a fixed terminal address, the radius counts only
the hops remaining to this frame's own completion. -/
def inward {K : ℕ} (mark : Word K → ℂ) (k : ℕ) (j : Word K) : Point :=
  onShell ((K-k : ℕ) : ℝ) (mark j)

theorem shell_radius {K : ℕ} (mark : Word K → ℂ) (k : ℕ) (j : Word K) :
    q (inward mark k j) = ((K-k : ℕ) : ℝ)^2 := radial _ _

theorem separate_before_centre {K : ℕ} (mark : Word K → ℂ) (h : Function.Injective mark)
    {k : ℕ} (hk : k < K) : Function.Injective (inward mark k) :=
  (chart_injective (show (0:ℝ) < ((K-k : ℕ) : ℝ) by
    exact_mod_cast Nat.sub_pos_of_lt hk)).comp h

theorem common_centre {K : ℕ} (mark : Word K → ℂ) (j : Word K) :
    inward mark K j = (0,0,0) := by simp [inward, centre]

theorem one_step {K k : ℕ} (h : k < K) : K-k = K-(k+1)+1 := by omega

/-- Common prefix length as a recursion on lists of letters. -/
def shared : List (Fin 4) → List (Fin 4) → ℕ
  | a :: as', b :: bs => if a = b then 1 + shared as' bs else 0
  | _, _ => 0

def distance (u v : List (Fin 4)) : ℕ := u.length + v.length - 2 * shared u v

def letters : (k : ℕ) → Word k → List (Fin 4)
  | 0, _ => []
  | k+1, (j,μ) => letters k j ++ [μ]

theorem letters_length (k : ℕ) (j : Word k) : (letters k j).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rcases j with ⟨j,μ⟩; simp [letters, ih]

theorem letters_append {k : ℕ} (j : Word k) (L : ℕ) (η : Word L) :
    letters (k+L) (appendWord j L η) = letters k j ++ letters L η := by
  induction L with
  | zero => cases η; simp [letters,appendWord]
  | succ L ih => rcases η with ⟨η,μ⟩; simp [appendWord,letters,ih]

theorem shared_own (u v : List (Fin 4)) : shared u (u ++ v) = u.length := by
  induction u with
  | nil => cases v <;> rfl
  | cons a u ih => simp [shared,ih,Nat.add_comm]

theorem tree_radius {k : ℕ} (j : Word k) (L : ℕ) (η : Word L) :
    distance (letters k j) (letters (k+L) (appendWord j L η)) = (k+L)-k := by
  rw [letters_append, distance, shared_own, List.length_append, letters_length,letters_length]
  omega

theorem address_pair (k L : ℕ) :
    Function.Bijective (fun p : Word k × Word L => appendWord p.1 L p.2) := by
  induction L with
  | zero =>
    constructor
    · rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h
      change a = b at h
      rw [h]
    · exact fun j => ⟨(j,()),rfl⟩
  | succ L ih =>
    constructor
    · rintro ⟨a,η,μ⟩ ⟨b,ξ,ν⟩ h
      change (appendWord a L η,μ) = (appendWord b L ξ,ν) at h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      have hp : (a,η) = (b,ξ) := ih.1 h1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      rw [h2]
    · rintro ⟨j,μ⟩
      obtain ⟨⟨a,η⟩,ha⟩ := ih.2 j
      refine ⟨(a,(η,μ)), ?_⟩
      exact congrArg (fun w => (w,μ)) ha

/-- The number of distinct terminal addresses compatible with one local
prefix. No equal probabilities or independent copies are used. -/
theorem compatible_count {k : ℕ} (j : Word k) (L : ℕ) :
    Fintype.card (Set.range (appendWord j L)) = 4^L := by
  have inj : Function.Injective (appendWord j L) := by
    intro a b h
    have he : (j,a) = (j,b) := (address_pair k L).1 h
    exact (Prod.mk.inj he).2
  rw [← Fintype.card_congr (Equiv.ofInjective _ inj)]
  clear inj
  induction L with
  | zero => rfl
  | succ L ih =>
    refine (Fintype.card_prod (α := Word L) (β := Fin 4)).trans ?_
    rw [Fintype.card_fin,pow_succ,ih]

end
end OAQF.Shell

/-!
A fixed quadratic map and an explicit spherical texture source.
Each quaternary symbol is two inverse steps of z ↦ z² − 1. The order
t,x,y,z = 00,01,10,11 uses the high bit first. A zero bit means the
principal square root and a one bit its negative. This choice of dynamics
and ordering is extra data for drawing the history labels.
-/

namespace OAQF.Julia
open PalomarChallenge
noncomputable section
set_option autoImplicit false

def F (z : ℂ) : ℂ := z ^ 2 - 1

def φ : ℂ := (1 + (Real.sqrt 5 : ℂ)) / 2

theorem φ_fixed : F φ = φ := by
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold F φ
  linear_combination hs / 4

def Safe (z : ℂ) : Prop := z ≠ 0 ∧ z ≠ -1

theorem φ_safe : Safe φ := by
  constructor
  · intro h
    have e := φ_fixed
    rw [h] at e
    norm_num [F] at e
  · intro h
    have e := φ_fixed
    rw [h] at e
    norm_num [F] at e

theorem safe_preimage {z : ℂ} (h : Safe (F z)) : Safe z := by
  constructor
  · intro he
    apply h.2
    simp [he, F]
  · intro he
    apply h.1
    norm_num [he, F]

def lift (z : ℂ) (b : Fin 2) : ℂ :=
  if b = 0 then (z+1) ^ ((2 : ℂ)⁻¹) else -((z+1) ^ ((2 : ℂ)⁻¹))

theorem lift_sq (z : ℂ) (b : Fin 2) : lift z b ^ 2 = z + 1 := by
  have e : ((z+1) ^ ((2 : ℂ)⁻¹)) ^ 2 = z+1 := by
    simp
  unfold lift
  split <;> simp [e]

theorem forward (z : ℂ) (b : Fin 2) : F (lift z b) = z := by
  simp [F, lift_sq]

theorem lift_safe {z : ℂ} (h : Safe z) (b : Fin 2) : Safe (lift z b) :=
  safe_preimage (by rw [forward]; exact h)

theorem lift_injective {z : ℂ} (h : Safe z) : Function.Injective (lift z) := by
  have nz : (z+1) ^ ((2 : ℂ)⁻¹) ≠ 0 := (lift_safe h 0).1
  have hn : (z+1) ^ ((2 : ℂ)⁻¹) ≠ -((z+1) ^ ((2 : ℂ)⁻¹)) := by
    intro e
    apply nz
    linear_combination e / 2
  intro a b he
  fin_cases a <;> fin_cases b <;> first | rfl | exact (hn he).elim | exact (hn he.symm).elim

theorem lift_complete (w : ℂ) : ∃ b : Fin 2, lift (F w) b = w := by
  have e : lift (F w) 0 ^ 2 = w ^ 2 := by rw [lift_sq, F, sub_add_cancel]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  · exact ⟨0, he⟩
  · refine ⟨1, ?_⟩
    change -lift (F w) 0 = w
    rw [he, neg_neg]

def hi (μ : Fin 4) : Fin 2 := ⟨μ.val/2, by omega⟩
def lo (μ : Fin 4) : Fin 2 := ⟨μ.val%2, by omega⟩

def child (z : ℂ) (μ : Fin 4) : ℂ := lift (lift z (hi μ)) (lo μ)

theorem two_steps (z : ℂ) (μ : Fin 4) : F (F (child z μ)) = z := by
  rw [child, forward, forward]

theorem child_injective {z : ℂ} (h : Safe z) : Function.Injective (child z) := by
  intro a b he
  unfold child at he
  have eq := congrArg F he
  rw [forward, forward] at eq
  have hh := lift_injective h eq
  rw [hh] at he
  have hl := lift_injective (lift_safe h (hi b)) he
  have h1 := congrArg Fin.val hh
  have h2 := congrArg Fin.val hl
  simp only [hi,lo] at h1 h2
  omega

theorem child_complete (w : ℂ) : ∃ μ : Fin 4, child (F (F w)) μ = w := by
  obtain ⟨a,ha⟩ := lift_complete (F w)
  obtain ⟨b,hb⟩ := lift_complete w
  let μ : Fin 4 := ⟨2*a.val+b.val, by omega⟩
  have hh : hi μ = a := Fin.ext (by simp only [hi,μ]; omega)
  have hl : lo μ = b := Fin.ext (by simp only [lo,μ]; omega)
  exact ⟨μ, by rw [child, hh, hl, ha, hb]⟩

def leaf : (K : ℕ) → Word K → ℂ
  | 0, _ => φ
  | K+1, (j,μ) => child (leaf K j) μ

theorem leaf_safe (K : ℕ) (j : Word K) : Safe (leaf K j) := by
  induction K with
  | zero => exact φ_safe
  | succ K ih =>
    rcases j with ⟨j,μ⟩
    apply safe_preimage
    apply safe_preimage
    rw [leaf,two_steps]
    exact ih j

theorem leaf_injective (K : ℕ) : Function.Injective (leaf K) := by
  induction K with
  | zero => intro i j _; cases i; cases j; rfl
  | succ K ih =>
    rintro ⟨i,μ⟩ ⟨j,ν⟩ h
    rw [leaf,leaf] at h
    have e := congrArg (fun z => F (F z)) h
    simp only [two_steps] at e
    have hij := ih e
    subst j
    have hμν := child_injective (leaf_safe K i) h
    subst ν
    rfl

theorem leaf_iterate (K : ℕ) (j : Word K) : F^[2*K] (leaf K j) = φ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rcases j with ⟨j,μ⟩
    rw [Nat.mul_succ, Function.iterate_add_apply, leaf]
    change F^[2*K] (F (F (child (leaf K j) μ))) = φ
    rw [two_steps,ih]

theorem preimages (K : ℕ) : Set.range (leaf K) = {z : ℂ | F^[2*K] z = φ} := by
  induction K with
  | zero =>
    ext z
    constructor
    · rintro ⟨j,rfl⟩; exact leaf_iterate 0 j
    · intro h; exact ⟨(), (show z = φ from h).symm⟩
  | succ K ih =>
    ext z
    constructor
    · rintro ⟨j,rfl⟩; exact leaf_iterate (K+1) j
    · intro h
      change F^[2*(K+1)] z = φ at h
      rw [Nat.mul_succ, Function.iterate_add_apply] at h
      have hm : F (F z) ∈ Set.range (leaf K) := by rw [ih]; exact h
      obtain ⟨j,hj⟩ := hm
      obtain ⟨μ,hμ⟩ := child_complete z
      exact ⟨(j,μ), by rw [leaf,hj,hμ]⟩

theorem preimage_count (K : ℕ) :
    {z : ℂ | F^[2*K] z = φ}.ncard = 4^K := by
  rw [← preimages,Set.ncard_range_of_injective (leaf_injective K),Nat.card_eq_fintype_card]
  induction K with
  | zero => rfl
  | succ K ih =>
    exact (Fintype.card_prod (Word K) (Fin 4)).trans
      (by rw [ih,Fintype.card_fin,pow_succ])

end
end OAQF.Julia

/-!
A direct frontier proof for the polynomial F(w) = w² − 1. Here the filled
Julia set consists of points with bounded forward orbit. The unfilled Julia
set is its topological frontier. There is no finite escape-time approximation
in these definitions or results.
-/

namespace OAQF.JuliaBoundary
noncomputable section
set_option autoImplicit false

def F (z : ℂ) : ℂ := z^2 - 1

def filled : Set ℂ := {z | ∃ C : ℝ, ∀ n : ℕ, ‖F^[n] z‖ ≤ C}

theorem filled_iff (z : ℂ) : z ∈ filled ↔ F z ∈ filled := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun n => h (n+1)⟩
  · rintro ⟨C,h⟩
    refine ⟨max ‖z‖ C, ?_⟩
    rintro (_|n)
    · exact le_max_left _ _
    · exact (h n).trans (le_max_right _ _)

variable {r : ℝ}

/-- Outside the fixed radius the norm grows by at least the original
positive excess on every step. -/
theorem escapes (hr : 1 < r) (hfix : r^2 - 1 = r) (z : ℂ)
    (hz : r < ‖z‖) : z ∉ filled := by
  have grow (n : ℕ) : ‖z‖ + n * (‖z‖ - r) ≤ ‖F^[n] z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n : ℝ) * (‖z‖ - r) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hz.le)
      have big : r < ‖F^[n] z‖ := by linarith
      have mul : 0 ≤ (‖F^[n] z‖ - r) * (‖F^[n] z‖ + r - 2) :=
        mul_nonneg (by linarith) (by linarith)
      have lower := norm_sub_norm_le ((F^[n] z)^2) (1 : ℂ)
      rw [norm_pow, norm_one] at lower
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      change _ ≤ ‖(F^[n] z)^2 - 1‖
      linarith
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((C - ‖z‖) / (‖z‖ - r))
  have := (div_lt_iff₀ (sub_pos.mpr hz)).mp hn
  linarith [grow n, hC n]

/-- Of the two square roots, at least one is near the desired preimage. -/
theorem lift_near (w y : ℂ) {ε : ℝ} (he : 0 < ε)
    (h : dist (F w) y < ε*ε) : ∃ u : ℂ, F u = y ∧ dist w u < ε := by
  let u := (y + 1) ^ (2⁻¹ : ℂ)
  have sq : u^2 = y+1 := Complex.cpow_ofNat_inv_pow (y+1) 2
  have hu : F u = y := by simp [F,sq]
  have hu' : F (-u) = y := by simp [F,sq]
  have prod : dist w u * dist w (-u) = dist (F w) y := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_mul]
    congr 1
    unfold F
    rw [show (w-u)*(w - -u) = w^2-u^2 by ring, sq]
    ring
  by_cases h₁ : dist w u < ε
  · exact ⟨u,hu,h₁⟩
  refine ⟨-u,hu',?_⟩
  by_contra! h₂
  exact (not_le.mpr h) (prod ▸ mul_le_mul (le_of_not_gt h₁) h₂ he.le dist_nonneg)

/-- The frontier pulls back through even the critical preimage. -/
theorem backward (w : ℂ) (hw : F w ∈ frontier filled) : w ∈ frontier filled := by
  rw [frontier_eq_closure_inter_closure] at hw ⊢
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff.mp hw.1 (ε*ε) (mul_pos he he)
    obtain ⟨u,hu,hd⟩ := lift_near w y he h
    exact ⟨u, (filled_iff u).mpr (hu.symm ▸ hy), hd⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff.mp hw.2 (ε*ε) (mul_pos he he)
    obtain ⟨u,hu,hd⟩ := lift_near w y he h
    exact ⟨u, fun h' => hy (hu ▸ (filled_iff u).mp h'), hd⟩

theorem fixed_frontier (hr : 1 < r) (hfix : r^2 - 1 = r) :
    (r : ℂ) ∈ frontier filled := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · apply subset_closure
    have e : F (r : ℂ) = r := by unfold F; exact_mod_cast hfix
    refine ⟨‖(r : ℂ)‖,fun n => ?_⟩
    have h : F^[n] (r : ℂ) = r := Function.iterate_fixed e n
    exact le_of_eq (congrArg (fun w : ℂ => ‖w‖) h)
  · apply Metric.mem_closure_iff.mpr
    intro ε he
    refine ⟨((r + ε/2 : ℝ) : ℂ), escapes hr hfix _ ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith

/-- Every finite inverse image of the positive fixed point lies on the
actual Julia boundary. -/
theorem preimage_frontier (hr : 1 < r) (hfix : r^2 - 1 = r) (n : ℕ) (w : ℂ)
    (h : F^[n] w = (r : ℂ)) : w ∈ frontier filled := by
  induction n generalizing w with
  | zero => rw [Function.iterate_zero_apply] at h; exact h.symm ▸ fixed_frontier hr hfix
  | succ n ih => exact backward w (ih (F w) h)

/-- The explicit fixed point used by the quaternary address map. -/
theorem golden_preimage (n : ℕ) (w : ℂ)
    (h : F^[n] w = (1 + (Real.sqrt 5 : ℂ)) / 2) :
    w ∈ frontier filled := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  refine preimage_frontier (r := (1 + Real.sqrt 5)/2) ?_ ?_ n w ?_
  · nlinarith
  · linarith
  · push_cast
    exact h

end
end OAQF.JuliaBoundary



namespace OAQF.JuliaShell
open PalomarChallenge
noncomputable section
set_option autoImplicit false

theorem on_boundary (K : ℕ) (j : Word K) :
    Julia.leaf K j ∈ frontier JuliaBoundary.filled := by
  exact JuliaBoundary.golden_preimage (2*K) (Julia.leaf K j) (Julia.leaf_iterate K j)

/-- A frozen grade K and the inward clock k. At k=K only the chart position
coincides. The theorem is an enumeration for a chosen chart. -/
def location (K k : ℕ) : Word K → Shell.Point := Shell.inward (Julia.leaf K) k

theorem shell (K k : ℕ) (h : k < K) :
    Function.Injective (location K k) ∧
    (Set.range (location K k)).ncard = 4^K ∧
    ∀ j : Word K, Shell.q (location K k j) = ((K-k : ℕ) : ℝ)^2 ∧
      Shell.plane ((K-k : ℕ) : ℝ) (location K k j) ∈ frontier JuliaBoundary.filled := by
  have hi : Function.Injective (location K k) := Shell.separate_before_centre _ (Julia.leaf_injective K) h
  refine ⟨hi,?_,?_⟩
  · rw [Set.ncard_range_of_injective hi]
    have hcard := Julia.preimage_count K
    rw [← Julia.preimages, Set.ncard_range_of_injective (Julia.leaf_injective K)] at hcard
    exact hcard
  · intro j
    refine ⟨Shell.shell_radius _ _ _, ?_⟩
    unfold location Shell.inward
    rw [Shell.chart_inverse (show (0:ℝ) < ((K-k : ℕ) : ℝ) by exact_mod_cast Nat.sub_pos_of_lt h)]
    exact on_boundary K j

theorem centre_keeps_labels (K : ℕ) :
    (∀ j, location K K j = (0,0,0)) ∧
    Function.Injective (fun j : Word K => (j,location K K j)) :=
  ⟨Shell.common_centre (Julia.leaf K),fun _ _ h => congrArg Prod.fst h⟩

theorem radius_is_remaining_distance (k L : ℕ) (j : Word k) (η : Word L) :
    Shell.q (location (k+L) k (appendWord j L η)) =
      (Shell.distance (Shell.letters k j)
        (Shell.letters (k+L) (appendWord j L η)) : ℝ)^2 := by
  rw [Shell.tree_radius]
  exact Shell.shell_radius _ _ _

end
end OAQF.JuliaShell

namespace OAQF.JuliaShell
open PalomarChallenge
noncomputable section

/-- The four possible outputs of a one-symbol test cannot name every point
of a full shell of depth greater than one. This covers arbitrary four-valued
tests, including a reading of the first symbol. -/
theorem cannot_read_from_one_symbol {K k : ℕ} (hK : 1 < K) (hk : k < K)
    (test : Word K → Fin 4) (read : Fin 4 → Shell.Point) :
    location K k ≠ read ∘ test := by
  intro h
  have hi : Function.Injective test := fun a b ha => by
    apply (shell K k hk).1
    rw [h]
    exact congrArg read ha
  have hcard : Fintype.card (Word K) = 4^K := by
    have e := Julia.preimage_count K
    rw [← Julia.preimages, Set.ncard_range_of_injective (Julia.leaf_injective K),
        Nat.card_eq_fintype_card] at e
    exact e
  have hl := Fintype.card_le_of_injective _ hi
  rw [hcard,Fintype.card_fin] at hl
  exact (not_lt.mpr hl) (by
    simpa using (Nat.pow_lt_pow_right (show 1 < 4 by decide) hK))

end
end OAQF.JuliaShell
