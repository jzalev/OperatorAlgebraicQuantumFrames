module
public import Solution.Arrival
@[expose] public section

namespace PalomarChallenge.Arrival
open Part8Draft Part9Draft Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Six successive measurements in S.V.7

This finite example starts from the two supported Pauli outcomes σ_t and σ_z
of the equal-amplitude recording column on the identity line. Each returns
that line with probability 1/2. The other two outcomes have zero weight.
Here t and z name the two outcomes, not coordinates. The chart on the
invariant plane is (u,b₁,b₂,b₃) = (t+x/√2,y,z,t+√2 x).
The two restricted adjoint actions interchange the first and third spatial
components with signs (+,+) and (-,-), respectively, and reverse the second.
Both are involutions. Substitution in the event recursion of S.III.3(vi)
gives the integer recurrence below. This checks the finite statistics
from these inputs. It makes no claim of nonzero tangent curvature or of
an unrestricted detection law.
-/
namespace Six
inductive Outcome | t | z deriving DecidableEq, Repr
open Outcome
abbrev Path := List Outcome
abbrev Point := ℤ × ℤ × ℤ × ℤ

def pos : Path → Point
  | [] => (0,0,0,0)
  | t :: w => let (u,a,b,c) := pos w; (u+1,c,-b,a+1)
  | z :: w => let (u,a,b,c) := pos w; (u,-c,1-b,-a)

def paths : ℕ → List Path
  | 0 => [[]]
  | n+1 => (paths n).map (t :: ·) ++ (paths n).map (z :: ·)

theorem complete (w : Path) (n : ℕ) : w ∈ paths n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [paths]
  | succ n ih =>
    cases w with
    | nil => simp [paths]
    | cons a w => cases a <;> simp [paths, ih]

theorem multiplicity : (paths 6).length = 64 ∧ (paths 6).Nodup := by decide

def weight : Path → ℚ
  | [] => 1
  | _ :: w => weight w / 2

theorem equal_weight (w : Path) (hw : w ∈ paths 6) : weight w = 1/64 := by
  have h : ∀ v : Path, weight v = (1/2:ℚ)^v.length := by
    intro v
    induction v with
    | nil => simp [weight]
    | cons a v ih => simp [weight, ih, pow_succ, div_eq_mul_inv]
  rw [h, (complete w 6).mp hw]
  norm_num

/-- Prefix zero is tested too. A return is a later incidence of the same word. -/
def visits (q : Point) (w : Path) : List ℕ :=
  (List.range (w.length + 1)).filter fun n => decide (pos (w.take n) = q)
def fiber (q : Point) : List Path := (paths 6).filter fun w => decide (pos w = q)
def firsts (q : Point) : List ℕ := (fiber q).filterMap fun w => (visits q w).head?
def arrivals (q : Point) (n : ℕ) := (firsts q).count n
def q₀ : Point := pos [t,z]
def r : Point := pos [t,t]
def s : Point := pos [t,t,t,t]

theorem at_source : q₀ = (1,0,-1,1) ∧
    fiber q₀ = [[t,z,z,z,z,z],[z,z,t,z,z,z],[z,z,z,z,t,z]] ∧
    (fiber q₀).map (visits q₀) = [[2,4,6],[4,6],[6]] ∧
    firsts q₀ = [2,4,6] := by decide

theorem same_ray : r = (2,1,0,1) ∧ s = (2*r.1,2*r.2.1,2*r.2.2.1,2*r.2.2.2) ∧
    (fiber r).length = 6 ∧ (fiber s).length = 5 ∧
    (arrivals r 2, arrivals r 4, arrivals r 6) = (1,2,3) ∧
    (arrivals s 2, arrivals s 4, arrivals s 6) = (0,1,4) := by decide

def mean (q : Point) : ℚ := ((firsts q).map fun n => (n:ℚ)).sum / (fiber q).length
def variance (q : Point) : ℚ :=
  ((firsts q).map fun n => ((n:ℚ) - mean q)^2).sum / (fiber q).length

theorem moments : ((fiber q₀).map weight).sum = 3/64 ∧ mean q₀ = 4 ∧
    variance q₀ = 8/3 ∧ mean r = 14/3 ∧ mean s = 28/5 ∧ mean s ≠ 2 * mean r := by
  have hr : firsts r = [2,4,6,4,6,6] := by decide
  have hs : firsts s = [4,6,6,6,6] := by decide
  have hq := at_source.2.1
  have ht := at_source.2.2.2
  have hl := same_ray.2.2.1
  have hn := same_ray.2.2.2.1
  norm_num [variance, mean, hr, hs, ht, hq, hl, hn, weight]

#print axioms complete
#print axioms multiplicity
#print axioms equal_weight
#print axioms at_source
#print axioms same_ray
#print axioms moments
end Six
end
end PalomarChallenge.Arrival
end
