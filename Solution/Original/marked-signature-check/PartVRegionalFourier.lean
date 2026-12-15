module
public import PartVRegionalResponse
@[expose] public section

/-! Apply V.4 to the existing Part-III Pauli–Fourier event observables.
The incoming map is the first-symbol restriction of the parent observable;
the receiving map is the observable relative to the receiving frame.
There is no additional per-coordinate state, propagation kernel or event
position map. The coefficients remain those supplied by Part III. -/
namespace PartVRegionalFourier
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVRegionalResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def incomingPosition (L : ℕ) (a : PauliFourierAmplitude (1+L)) (μ : Fin 4) :
    Word L → EventPoint :=
  fun η => pauliFourierEventPosition (1+L) a
    (PartVActualSourceState.firstWord L (μ,η))

theorem same_observable_reconstruction (L : ℕ) (a : PauliFourierAmplitude L)
    (A : Word L → Operator κ) (M : Set EventPoint) :
    regional
      (pauliFourierEventPosition L
        (pauliFourierCoefficient L (pauliFourierEventPosition L a))) A M =
      regional (pauliFourierEventPosition L a) A M := by
  rw [pauliFourier_reconstructs_eventMap]

theorem event_selection_is_partIII (L : ℕ) (a : PauliFourierAmplitude L)
    (A : Word L → Operator κ) (M : Set EventPoint) :
    regional (pauliFourierEventPosition L a) A M =
      (pauliFourierEventProjector L a M ⊗ₖ (1:Operator κ))*recordOperator A :=
  regional_as_event_selection _ _ _

theorem generated_fourier_response (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (A B : Word L → Operator (Copies Source m)) (M : Set EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    changeValue R U (incomingPosition L aParent μ)
      (pauliFourierEventPosition L aChild) A B M =
      (R*(adjointAction Uᴴ
        (regional (pauliFourierEventPosition L aChild) B M)-
        regional (incomingPosition L aParent μ) A M)).trace :=
  generated_branch_response W k j L m μ _ _ A B M

theorem generated_all_coordinates (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (A B : Word L → Operator (Copies Source m)) (M : Set EventPoint) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    let xMinus := incomingPosition L aParent μ
    let xPlus := pauliFourierEventPosition L aChild
    changeValue R U xMinus xPlus A B M =
      ∑ p∈(BoundaryV2.eventSupport xMinus∪BoundaryV2.eventSupport xPlus),
        eventIndicator M p*changeValue R U xMinus xPlus A B {p} :=
  change_atomic _ _ _ _ _ _ _

theorem generated_origin_response (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4)
    (aParent : PauliFourierAmplitude (1+L)) (aChild : PauliFourierAmplitude L)
    (A B : Word L → Operator (Copies Source m)) :
    let R := incomingSource W k j L m μ
    let U : Operator (Word L × Copies Source m) := childComparison W k j L m μ
    changeValue R U (incomingPosition L aParent μ)
      (pauliFourierEventPosition L aChild) A B {0} =
      (R*(adjointAction Uᴴ
        (regional (pauliFourierEventPosition L aChild) B {0})-
        regional (incomingPosition L aParent μ) A {0})).trace :=
  generated_fourier_response W k j L m μ aParent aChild A B {0}






end
end PartVRegionalFourier
