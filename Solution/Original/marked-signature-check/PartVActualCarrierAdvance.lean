module
public import PartVCarrierHistory
@[expose] public section

/-!
Apply the history/arrival identities to the actual shared-root comparison
and the actual next child window recovered in Parts II--III. No separate
carrier transition or prescribed arrival time is an input. The finite
Pauli--Fourier coefficients are those of the receiving event observable
in Part III. Statements hold for arbitrary such coefficients, so no
additional symmetry or choice of event law is required by these identities.

This is the carrier ADVANCE and incidence statement. It does not enumerate
particle sectors, derive a new source creation law, or use momentum.
-/
namespace PartVActualCarrierAdvance
open BoundaryV2 ChallengeIV PartVCarrierAdvance PartVCarrierHistory
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def sourceComparison (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) : Matrix.unitaryGroup (Index × Index) ℂ :=
  ⟨operatorFlow W k r s d ell j,operatorFlow_unitary W k r s d ell j⟩

def nextComparison (W : WindowUnitaryFamily) (k d : ℕ) (r : Word k)
    (j : Word d) (μ : Fin 4) : Matrix.unitaryGroup (Index × Index) ℂ :=
  ⟨barredUnitary (derivedChildWindow W (k+d) (futureLeaf k d r j) μ),
    barredUnitary_unitary
      (derivedChildWindow_unitary W (k+d) (futureLeaf k d r j) μ)⟩

theorem next_times_source (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4) :
    (nextComparison W k d r j μ : EndM) *
      (sourceComparison W k r s d ell j : EndM) =
        operatorFlow W k r s (d+1) ell (j,μ) := by
  change barredUnitary (derivedChildWindow W (k+d) (futureLeaf k d r j) μ) *
    barredUnitary (relative W k r s d ell j) = _
  rw [barredUnitary_mul,← relative_succ]
  rfl

theorem actual_incident_step (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d L : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4)
    (R : Operator (Fin 4 × (Word L × (Index × Index))))
    (aChild : PauliFourierAmplitude L) :
    incidentChild R (sourceComparison W k r s d ell j)
      (nextComparison W k d r j μ) μ (pauliFourierEventPosition L aChild) =
      (pauliFourierEventProjector L aChild {0} ⊗ₖ (1:EndM)) *
        adjointAction
          (liftCarrier (σ:=Word L) (operatorFlow W k r s (d+1) ell (j,μ)))
          (recordBlock R μ μ) *
        (pauliFourierEventProjector L aChild {0} ⊗ₖ (1:EndM)) := by
  rw [incidentChild_exact,next_times_source]
  rfl

theorem actual_source_endpoint (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d L : ℕ) (ell : Word s) (j : Word d) (μ : Fin 4)
    (S : Operator (Fin 4 × (Word L × (Index × Index))))
    (aChild : PauliFourierAmplitude L) :
    (incidentChild (Sᴴ*S) (sourceComparison W k r s d ell j)
      (nextComparison W k d r j μ) μ (pauliFourierEventPosition L aChild)).PosSemidef ∧
    (incidentChild (Sᴴ*S) (sourceComparison W k r s d ell j)
        (nextComparison W k d r j μ) μ (pauliFourierEventPosition L aChild)≠0 ↔
      (incidentChild (Sᴴ*S) (sourceComparison W k r s d ell j)
        (nextComparison W k d r j μ) μ (pauliFourierEventPosition L aChild)).trace≠0) :=
  source_endpoint S (sourceComparison W k r s d ell j)
    (nextComparison W k d r j μ) μ (pauliFourierEventPosition L aChild)




end
end PartVActualCarrierAdvance
