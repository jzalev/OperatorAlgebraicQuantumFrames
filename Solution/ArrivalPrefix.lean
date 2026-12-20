module
public import Solution.ArrivalLaw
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

/-! S.V.7. The successive conditional states use the comparisons of S.V.2(ii).
An arbitrary source contribution can be propagated. Restricting a source to
one event is only needed to interpret a first visit as a prefix position. -/
open scoped Kronecker Classical
variable {L m : ℕ} {V : ParentDirections}

def advance (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4)
    (R : Density (L+1) m) : Density L m :=
  let f := fun a : Word L × Copies SourceIndex m => (firstWord L μ a.1,a.2)
  adjointAction (stepComparison V k j L m μ) (R.submatrix f f)

/-- This update agrees with the existing joint state when applied to that state. -/
theorem advance_joint (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    advance (L := L) V k j μ (jointState V h ell k j (L+1) m) =
      jointState V h ell (k+1) (j,μ) L m :=
  (jointState_next V h ell k j L m μ).symm

theorem mass_conjugate (R : Density L m) (U : Operator (Copies SourceIndex m))
    (hu : IsMatrixUnitary U) (η : Word L) :
    mass (adjointAction ((1 : Operator (Word L)) ⊗ₖ U) R) η = mass R η := by
  let B := (1 : Operator (Word L)) ⊗ₖ U
  let P := recordLift L m (E η η)
  have hb : Bᴴ * P * B = P := by
    simp only [B,P,recordLift,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul,mul_one,hu.1]
  change ((B * R * Bᴴ * P).trace).re = (R * P).trace.re
  rw [mul_assoc (B*R), Matrix.trace_mul_comm, ← mul_assoc, hb, Matrix.trace_mul_comm]

theorem advance_mass (hv : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4)
    (R : Density (L+1) m) (η : Word L) :
    mass (advance V k j μ R) η = mass R (firstWord L μ η) := by
  let B := barred (childWindow V k j μ)
  have hB := barred_unitary (childWindow_unitary V hv k j μ)
  have hc : ∀ n, IsMatrixUnitary (copyMap B n) := by
    intro n
    induction n with
    | zero => constructor <;> simp [copyMap]
    | succ n ih =>
      change IsMatrixUnitary (B ⊗ₖ copyMap B n)
      constructor <;> simp only [Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, show Bᴴ * B = 1 from hB.1,
        show B * Bᴴ = 1 from hB.2, ih.1, ih.2, Matrix.one_kronecker_one]
  unfold advance stepComparison
  dsimp only
  rw [mass_conjugate _ _ (hc m)]
  simp only [mass,atomicWeight_source]
  rfl

/-- The subscript on the receiving history is k plus the prefix length.
L counts the measurements still to come after that prefix. -/
def follow (V : ParentDirections) (L m : ℕ) :
    (u : List (Fin 4)) → (k : ℕ) → Word k → Density (L + u.length) m → Density L m
  | [], _, _, R => R
  | μ :: u, k, j, R => follow V L m u (k+1) (j,μ) (advance V k j μ R)

theorem follow_mass (hv : UnitaryDirections V) (u : List (Fin 4))
    (k : ℕ) (j : Word k) (R : Density (L + u.length) m) (η : Word L) :
    mass (follow V L m u k j R) η = mass R (prepend L η u) := by
  induction u generalizing k with
  | nil => rfl
  | cons μ u ih =>
    rw [follow, ih, advance_mass hv]
    rfl

/-- Full zero-event compression after a prefix, with the source trace
used only once for normalization. -/
theorem prefix_response (hv : UnitaryDirections V) (u : List (Fin 4))
    (k : ℕ) (j : Word k) (R : Density (L + u.length) m) (x : EventQuery L) :
    let P := recordLift L m (eventProjection L x {0})
    (P * follow V L m u k j R * P).trace.re / R.trace.re =
      ∑ η : Word L, if x η = 0 then probability R (prepend L η u) else 0 := by
  dsimp only
  rw [zero_event,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro η _
  rw [follow_mass hv]
  split <;> simp [probability]

/-- At the last measurement of this finite comparison the suffix is empty.
This proves terminal support on each positive word. -/
theorem terminal_incidence (hv : UnitaryDirections V) {g : EventRepresentation}
    (hg : RealizesGeometry V g) (u : List (Fin 4)) (k : ℕ) (j : Word k)
    (R : Density (0 + u.length) m) (h : 0 < mass R (prepend 0 () u)) :
    let x : EventQuery 0 := fun η => received g 0 η u k j
    let P := recordLift 0 m (eventProjection 0 x {0})
    0 < (P * follow V 0 m u k j R * P).trace.re := by
  dsimp only
  rw [zero_event]
  have hx : received g 0 () u k j = 0 := (origin_iff hg 0 () u k j).mpr rfl
  have un : (Finset.univ : Finset (Word 0)) = {()} := by
    ext η
    cases η
    simp
  rw [un,Finset.sum_singleton,ite_eq_left hx,follow_mass hv]
  exact h

#print axioms advance_joint
#print axioms mass_conjugate
#print axioms advance_mass
#print axioms follow_mass
#print axioms prefix_response
#print axioms terminal_incidence
end
end PalomarChallenge.Arrival
end
