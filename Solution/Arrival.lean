module
public import Solution.RecordGeometry
@[expose] public section

/-!
# First supported arrival in a fixed initial event fiber

S.III.3, S.V.2 and S.V.6(iii)(d). After any prefix, a suffix is at the
new origin exactly when the original event coordinates of the entire
word and of that prefix coincide. Restricting a given contribution to an
initial event q makes the resulting zero-event test constant across the
remaining supported suffixes at a fixed prefix. The label of the source
alone would not imply that restriction.

The last statements group the resulting finite record weights by first
visit. ArrivalLaw.lean develops the probabilities and the first-visit
projectors. ArrivalExample.lean checks a finite example separately.
The geometry hypotheses here are the ones in the release.
-/

namespace PalomarChallenge.Arrival
open Part8Draft Part9Draft Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Prepend the observed outcomes in their chronological order. -/
def prepend (n : ℕ) (η : Word n) :
    (u : List (Fin 4)) → Word (n + u.length)
  | [] => η
  | μ :: u => firstWord (n + u.length) μ (prepend n η u)

/-- Evaluate the suffix in the receiving frame after the indicated prefix. -/
def received (g : EventRepresentation) (n : ℕ) (η : Word n) :
    (u : List (Fin 4)) → (k : ℕ) → Word k → EventPoint
  | [], k, j => g.events k j n η
  | μ :: u, k, j => received g n η u (k+1) (j,μ)

def original (g : EventRepresentation) (k : ℕ) (j : Word k)
    (u : List (Fin 4)) (n : ℕ) (η : Word n) : EventPoint :=
  g.events k j (n + u.length) (prepend n η u)

variable {V : ParentDirections} {g : EventRepresentation}

/-- Advancing by one outcome preserves equality of two event evaluations,
even when the suffix lengths differ. -/
theorem step_eq (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (μ : Fin 4)
    (n m : ℕ) (η : Word n) (ξ : Word m) :
    g.events (k+1) (j,μ) n η = g.events (k+1) (j,μ) m ξ ↔
    g.events k j (n+1) (firstWord n μ η) = g.events k j (m+1) (firstWord m μ ξ) := by
  constructor
  · intro h
    rw [affine_update hg k j n μ η, affine_update hg k j m μ ξ, h]
  · intro h
    rw [diagonal_update hg k j n μ η, diagonal_update hg k j m μ ξ, h]

/-- The zero-event test in S.V.2(iii) can be evaluated in the starting frame. -/
theorem origin_iff (hg : RealizesGeometry V g) (n : ℕ) (η : Word n)
    (u : List (Fin 4)) (k : ℕ) (j : Word k) :
    received g n η u k j = 0 ↔
    original g k j u n η = original g k j u 0 () := by
  induction u generalizing k with
  | nil => simp [received, original, prepend, hg.origin]
  | cons μ u ih =>
    exact (ih (k+1) (j,μ)).trans (step_eq hg k j μ (n + u.length) (0 + u.length)
      (prepend n η u) (prepend 0 () u))

/-- All diagonal weights in this prefix belong to the initially selected
event q. The complete incident trace is either the entire prefix weight
or zero. No uniform distribution is required. -/
theorem sharp_response (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (u : List (Fin 4)) (n : ℕ) (q : EventPoint) (w : Word n → ℝ)
    (hq : ∀ ξ, w ξ ≠ 0 → original g k j u n ξ = q) :
    (∑ ξ : Word n, if received g n ξ u k j = 0 then w ξ else 0) =
    if original g k j u 0 () = q then ∑ ξ, w ξ else 0 := by
  classical
  by_cases h : original g k j u 0 () = q
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro ξ _
    by_cases e : w ξ = 0
    · simp [e]
    exact ite_eq_left ((origin_iff hg n ξ u k j).mpr ((hq ξ e).trans h.symm))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro ξ _
    by_cases e : w ξ = 0
    · simp [e]
    exact ite_eq_right (fun hz => h (((origin_iff hg n ξ u k j).mp hz).symm.trans (hq ξ e)))

/-- First visits count once even if the event is visited repeatedly. -/
def firstAt (x : ℕ → EventPoint) (q : EventPoint) (n : ℕ) : Prop :=
  x n = q ∧ ∀ i < n, x i ≠ q

theorem unique_first {x : ℕ → EventPoint} {q : EventPoint} {n m : ℕ}
    (hn : firstAt x q n) (hm : firstAt x q m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hm.2 n h hn.1).elim
  · exact h
  · exact (hn.2 m h hm.1).elim

theorem first_by_endpoint {x : ℕ → EventPoint} {q : EventPoint} {L : ℕ}
    (he : x L = q) : ∃ n ≤ L, firstAt x q n := by
  classical
  have ex : ∃ n, x n = q := ⟨L, he⟩
  exact ⟨Nat.find ex, Nat.find_min' ex he, Nat.find_spec ex,
    fun i hi => Nat.find_min ex hi⟩

/-- Push forward a normalized or unnormalized record law by a finite
first-visit time. Taking f constant gives mass, f n = n gives the moment. -/
theorem grouped (L : ℕ) (w : Word L → ℝ) (τ : Word L → Fin (L+1))
    (f : Fin (L+1) → ℝ) :
    (∑ n, f n * ∑ η, if τ η = n then w η else 0) =
      ∑ η, f (τ η) * w η := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  simp [mul_ite]

/-- A nonempty selected prefix first supports incidence when its original
coordinate reaches q. Positivity of the prefix is essential. -/
theorem sharp_incidence (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (u : List (Fin 4)) (n : ℕ) (q : EventPoint) (w : Word n → ℝ)
    (hq : ∀ ξ, w ξ ≠ 0 → original g k j u n ξ = q)
    (hw : 0 < ∑ ξ, w ξ) :
    0 < (∑ ξ : Word n, if received g n ξ u k j = 0 then w ξ else 0) ↔
      original g k j u 0 () = q := by
  rw [sharp_response hg k j u n q w hq]
  split <;> simp_all

/-- The partition keeps the total carrier weight before normalization. -/
theorem total_mass (L : ℕ) (w : Word L → ℝ) (τ : Word L → Fin (L+1)) :
    (∑ n, ∑ η, if τ η = n then w η else 0) = ∑ η, w η := by
  simpa using grouped L w τ (fun _ => 1)

#print axioms sharp_incidence
#print axioms total_mass
#print axioms step_eq
#print axioms origin_iff
#print axioms sharp_response
#print axioms unique_first
#print axioms first_by_endpoint
#print axioms grouped
end
end PalomarChallenge.Arrival
end
