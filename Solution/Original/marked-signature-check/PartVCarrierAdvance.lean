module
public import PartVGeneratedEntanglement
public import PartVHistoryConsistency
@[expose] public section

/-!
Step-by-step carrier information, recovered from C0426 messages 60--65.
The propagation is the EXISTING shared-root branch action, not a newly
chosen channel and not the rank-one blank-record component. Source and
observing paths can diverge from their common root. The same action moves
every source operator and its observable algebra. The receiving zero-event
projection is tested AFTER the step and is not used as the propagation rule.

All source operators are quantified. Thus the identities apply to the actual
defect samples and full source bimodule, without assuming a paired source,
particular spectrum, independent carrier dynamics or nonzero arrival.
The event-coordinate family is the supplied Part-III observable family;
this file does not assert that an arbitrary event map is the framework's
derived geometry, or that every continuation has a finite arrival.
No momentum result is used.
-/
namespace PartVCarrierAdvance
open BoundaryV2 ChallengeIV PartVHistoryConsistency
open PartVEntangledCarriers PartVConditionalCarriers
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def relative (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) : M :=
  sharedRootWindowTransport W k r d j *
    (sharedRootWindowTransport W k r s ell)ᴴ

theorem relative_unitary (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) :
    IsMatrixUnitary (relative W k r s d ell j) :=
  isMatrixUnitary_mul (sharedRootWindowTransport_unitary W k r d j)
    (isMatrixUnitary_adjoint (sharedRootWindowTransport_unitary W k r s ell))

theorem relative_succ (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4) :
    relative W k r s (d+1) ell (j,μ) =
      derivedChildWindow W (k+d) (futureLeaf k d r j) μ *
        relative W k r s d ell j := by
  simp only [relative,sharedRootWindowTransport,Matrix.mul_assoc]

/-- The matrix of the existing branch action on the operator space. -/
def operatorFlow (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) : EndM :=
  barredUnitary (relative W k r s d ell j)

theorem operatorFlow_unitary (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) :
    IsMatrixUnitary (operatorFlow W k r s d ell j) :=
  barredUnitary_unitary (relative_unitary W k r s d ell j)

/-- A source information operator in the frame reached by the local path. -/
def information (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (A : EndM) : EndM :=
  adjointAction (operatorFlow W k r s d ell j) A

theorem information_succ (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4) (A : EndM) :
    information W k r s (d+1) ell (j,μ) A =
      adjointAction
        (barredUnitary (derivedChildWindow W (k+d) (futureLeaf k d r j) μ))
        (information W k r s d ell j A) := by
  unfold information operatorFlow
  rw [relative_succ,← barredUnitary_mul,adjointAction_comp]

theorem information_mul (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (A B : EndM) :
    information W k r s d ell j (A*B) =
      information W k r s d ell j A * information W k r s d ell j B := by
  have h := (operatorFlow_unitary W k r s d ell j).1
  simp only [information,adjointAction,Matrix.mul_assoc,
    ← Matrix.mul_assoc (operatorFlow W k r s d ell j)ᴴ
      (operatorFlow W k r s d ell j),h,one_mul]

theorem information_commutator (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (A B : EndM) :
    information W k r s d ell j A * information W k r s d ell j B -
      information W k r s d ell j B * information W k r s d ell j A =
        information W k r s d ell j (A*B-B*A) := by
  rw [← information_mul,← information_mul]
  simp only [information,adjointAction,Matrix.mul_sub,Matrix.sub_mul]

/-- Unscaled source corner; an arbitrary source algebra element, not a
postulated density matrix or a selected numerical particle example. -/
def carrierDensity (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (X : M) : EndM :=
  information W k r s d ell j (rawOuter X X)

theorem carrierDensity_positive (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (X : M) :
    (carrierDensity W k r s d ell j X).PosSemidef := by
  have hp : (rawOuter X X).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  simpa only [carrierDensity,information,adjointAction,
    Matrix.conjTranspose_conjTranspose] using
      hp.conjTranspose_mul_mul_same (operatorFlow W k r s d ell j)ᴴ

theorem information_expectation (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (X : M) (A : EndM) :
    (carrierDensity W k r s d ell j X * information W k r s d ell j A).trace =
      (rawOuter X X*A).trace := by
  rw [carrierDensity,← information_mul]
  exact trace_adjointAction (operatorFlow_unitary W k r s d ell j).1

def zeroEvent (x : Index × Index → EventPoint) : EndM := eventProjector x {0}

def incident (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) : EndM :=
  zeroEvent x * carrierDensity W k r s d ell j X * zeroEvent x

theorem incident_succ (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4)
    (xChild : Index × Index → EventPoint) (X : M) :
    incident W k r s (d+1) ell (j,μ) xChild X =
      zeroEvent xChild *
        adjointAction
          (barredUnitary (derivedChildWindow W (k+d) (futureLeaf k d r j) μ))
          (carrierDensity W k r s d ell j X) * zeroEvent xChild := by
  unfold incident carrierDensity
  rw [information_succ]

theorem incident_positive (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) :
    (incident W k r s d ell j x X).PosSemidef := by
  have hp : (zeroEvent x)ᴴ=zeroEvent x := eventProjector_selfadjoint x {0}
  simpa only [incident,hp] using
    (carrierDensity_positive W k r s d ell j X).conjTranspose_mul_mul_same (zeroEvent x)

theorem incident_nonzero_iff_weight (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) :
    incident W k r s d ell j x X≠0 ↔
      (incident W k r s d ell j x X).trace≠0 :=
  not_congr (incident_positive W k r s d ell j x X).trace_eq_zero_iff.symm

/-- What the arriving part says about the source information. No event
projection is assumed to commute with the carrier information operator. -/
theorem delivered_information (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) (A : EndM) :
    (incident W k r s d ell j x X * information W k r s d ell j A).trace =
      ((adjointAction (operatorFlow W k r s d ell j)ᴴ (zeroEvent x)) *
        rawOuter X X *
        (adjointAction (operatorFlow W k r s d ell j)ᴴ (zeroEvent x)) * A).trace := by
  let U := operatorFlow W k r s d ell j
  let P := zeroEvent x
  have hU : IsMatrixUnitary U := operatorFlow_unitary W k r s d ell j
  change ((P * adjointAction U (rawOuter X X) * P) * adjointAction U A).trace = _
  have he : adjointAction Uᴴ
      ((P * adjointAction U (rawOuter X X) * P) * adjointAction U A) =
      adjointAction Uᴴ P * rawOuter X X * adjointAction Uᴴ P * A := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      hU.1,mul_one]
  have ht := trace_adjointAction (U:=Uᴴ) (X:=
      (P * adjointAction U (rawOuter X X) * P) * adjointAction U A)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hU.2)
  rw [he] at ht
  exact ht.symm

def historyPrefix (γ : ℕ → Fin 4) : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => (historyPrefix γ n,γ n)

def arrivalAlong (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (γ : ℕ → Fin 4)
    (x : ℕ → (Index × Index → EventPoint)) (X : M) (n : ℕ) : EndM :=
  incident W k r s (d+n) ell (append d n j (historyPrefix γ n)) (x n) X

def FirstArrival (A : ℕ → EndM) (n : ℕ) : Prop :=
  A n≠0 ∧ ∀ m<n,A m=0

theorem finite_arrival_has_first (A : ℕ → EndM) (N : ℕ) :
    (∃ n≤N,A n≠0) ↔ ∃ n≤N,FirstArrival A n := by
  classical
  constructor
  · intro h
    let n := Nat.find h
    have hn : n≤N ∧ A n≠0 := Nat.find_spec h
    refine ⟨n,hn.1,hn.2,?_⟩
    intro m hm
    by_contra hmz
    have hsmall : m≤N ∧ A m≠0 := ⟨(Nat.le_of_lt hm).trans hn.1,hmz⟩
    exact (Nat.find_min h hm) hsmall
  · rintro ⟨n,hn,hfirst⟩
    exact ⟨n,hn,hfirst.1⟩









end
end PartVCarrierAdvance
