module
public import PartVArrivalWeights
@[expose] public section

/-! Event-space distance decomposition of the actual coherent window
response. No radial decay kernel, force sign, field equation or surface
area law is introduced. These identities do not assert an inverse-square law.
Temporal coordinate0 is omitted only in the stated spatial distance. -/
namespace PartVDistanceResponse
open BoundaryV2 ChallengeIV PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def spatialDistance (x q : EventPoint) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (x i.succ-q i.succ)^2)

def shell (q : EventPoint) (r : ℝ) : Set EventPoint := {x | spatialDistance x q=r}

def response (W : WindowUnitaryFamily) (n : ℕ) (a : PauliFourierAmplitude n)
    (ρ : M) (A : Word n → M) (M : Set EventPoint) : ℂ :=
  ∑ η : Word n, eventIndicator M (pauliFourierEventPosition n a η) *
    (path W n η * ρ * (path W n η)ᴴ * A η).trace

def recordObservable {n : ℕ} (A : Word n → M) : Operator (Word n × Index) :=
  fun p q => if p.1=q.1 then A p.1 p.2 q.2 else 0

theorem observable_mul_entry {n : ℕ} (C : Operator (Word n × Index))
    (A : Word n → M) (η ξ : Word n) (i j : Index) :
    (C*recordObservable A) (η,i) (ξ,j) =
      ∑ k : Index, C (η,i) (ξ,k) * A ξ k j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single ξ]
  · simp [recordObservable]
  · intro ζ _ hζ
    simp [recordObservable,hζ]
  · simp

/-- The array A is an observable, not a new interaction model. In a force
application it must be the independently derived IV.5 momentum difference. -/
theorem response_as_trace (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (ρ : M) (A : Word n → M) (M : Set EventPoint) :
    response W n a ρ A M =
      (coherent W n ρ * recordObservable A *
        PartVPropagation.eventSupport W n a M).trace := by
  simp only [response,Matrix.trace,Matrix.diag]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PartVPropagation.eventSupport,eventProjector,Matrix.mul_diagonal,
    observable_mul_entry]
  change eventIndicator M (pauliFourierEventPosition n a η) *
      (path W n η * ρ * (path W n η)ᴴ * A η) i i =
    (∑ k : Index, (path W n η * ρ * (path W n η)ᴴ) i k * A η k i) *
      eventIndicator M (pauliFourierEventPosition n a η)
  rw [Matrix.mul_apply,mul_comm]

def distances (n : ℕ) (a : PauliFourierAmplitude n) (q : EventPoint) : Finset ℝ :=
  Finset.univ.image fun η => spatialDistance (pauliFourierEventPosition n a η) q

theorem shell_indicator (q x : EventPoint) (r : ℝ) :
    eventIndicator (shell q r) x = if spatialDistance x q=r then 1 else 0 := by
  simp only [eventIndicator,shell,Set.mem_ofPred_eq]
  rfl

/-- The finite event-distance fibres exactly partition the same complete
observable response. This sums event contributions, not bare leaf counts. -/
theorem shell_decomposition (W : WindowUnitaryFamily) (n : ℕ)
    (a : PauliFourierAmplitude n) (ρ : M) (A : Word n → M) (q : EventPoint) :
    (∑ r ∈ distances n a q, response W n a ρ A (shell q r)) =
      response W n a ρ A Set.univ := by
  unfold response
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  have hm : spatialDistance (pauliFourierEventPosition n a η) q ∈ distances n a q :=
    Finset.mem_image.mpr ⟨η,Finset.mem_univ _,rfl⟩
  simp only [shell_indicator]
  rw [Finset.sum_eq_single (spatialDistance (pauliFourierEventPosition n a η) q)]
  · simp [eventIndicator]
  · intro r _ hr
    simp [Ne.symm hr]
  · exact fun hn => False.elim (hn hm)

theorem hermitian_trace_real (X A : M) (hX : X.IsHermitian) (hA : A.IsHermitian) :
    (Matrix.trace (X*A)).im=0 := by
  have hs : star (Matrix.trace (X*A)) = Matrix.trace (X*A) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hX.eq,hA.eq,
      Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hs
  change -(Matrix.trace (X*A)).im=(Matrix.trace (X*A)).im at hi
  linarith




end
end PartVDistanceResponse
