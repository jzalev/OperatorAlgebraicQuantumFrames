module
public import PartV6UnitaryFiniteFisher
public import PartV6ActualMatchedInclusions
@[expose] public section

/-!
Apply the exact finite endpoint/SLD identity to the existing recorded
source and the existing recursive record comparison. Endpoint observables
are allowed to differ, including their event projections and spectra.

This is a matched-occurrence trace identity, not an equality between two
different conditioned snapshots. It neither assumes a common scalar gauge
coupling nor proves local-plus-incident cancellation.
-/
namespace PartV6UnitaryRecordedResponse
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartVSourceInclusion PartVRecursiveInteraction PartV6ActualMatchedInclusions
open PartV6GeneratedCornerResponse PartV6CoupledCurrentResponse PartV6UnitaryFiniteFisher
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def recordComparison (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4) :
    Operator FullRecord :=
  operatorLift ((1:Operator (Fin 4)) ⊗ₖ derivedChildWindow W k j mu)

theorem recordComparison_unitary (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) : IsMatrixUnitary (recordComparison W k j mu) := by
  let B : Operator (Fin 4 × Index) := (1:Operator (Fin 4)) ⊗ₖ derivedChildWindow W k j mu
  have hb : IsMatrixUnitary B := by
    constructor <;>
      simp only [B,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,Matrix.one_mul,
        (derivedChildWindow_unitary W k j mu).1,
        (derivedChildWindow_unitary W k j mu).2,Matrix.one_kronecker_one]
  change IsMatrixUnitary (operatorLift B)
  constructor
  · exact operatorLift_gram B hb.1
  · rw [← operatorLift_star,← operatorLift_mul,hb.2,operatorLift_one]

def recordUnitary (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4) :
    Matrix.unitaryGroup FullRecord ℂ :=
  ⟨recordComparison W k j mu,Unitary.mem_iff.mpr (recordComparison_unitary W k j mu)⟩

/-- This is the previously used comparison, with the terminal Unit
coordinate written explicitly. No new scattering unitary is selected. -/
theorem comparison_is_actual_step (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) :
    actualStep W k j mu 1=recordComparison W k j mu ⊗ₖ (1:Operator Unit) := rfl

theorem actual_source_normalized_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    (normalized (fullSource W k j)).PosSemidef := by
  let C := normalized (fullSource W k j)
  have hh : Cᴴ*C=C := by
    rw [(actual_source_orthogonal W k j).1.eq]
    exact actual_source_corner W k j
  change C.PosSemidef
  rw [← hh]
  exact Matrix.posSemidef_conjTranspose_mul_self C

theorem actual_endpoint_mean_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) :
    let C := normalized (fullSource W k j)
    (endpointMean C (adjointAction (recordComparison W k j mu) C)).PosSemidef := by
  dsimp only
  apply endpointMean_positive _ _ (actual_source_normalized_positive W k j)
  exact (actual_source_normalized_positive W k j).mul_mul_conjTranspose_same _

/-- Complete finite response for the same actual source. Its trace is
the existing conditional weight, not a coupling or mass scale. -/
theorem actual_recorded_finite_fisher (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (Pm Pp : Operator FullRecord) :
    let R := fullSource W k j
    let C := normalized R
    let Cp := adjointAction (recordComparison W k j mu) C
    (adjointAction (recordComparison W k j mu) R*Pp).trace-(R*Pm).trace=
      R.trace*(sldPair (endpointMean C Cp) ((2:ℂ) • endpointChange C Cp)
          (centeredObservable (endpointMean C Cp) (observableMean Pm Pp))+
        (endpointMean C Cp*(Pp-Pm)).trace) := by
  dsimp only
  let R := fullSource W k j
  let C := normalized R
  let w := R.trace
  let U := recordUnitary W k j mu
  have hr : R=w • C := weighted_normalized R (fullSource_positive W k j)
  have hc : C*C=C := actual_source_corner W k j
  change (adjointAction (U:Operator FullRecord) R*Pp).trace-(R*Pm).trace= _
  calc
    _ = w*((adjointAction (U:Operator FullRecord) C*Pp).trace-(C*Pm).trace) := by
      conv_lhs => rw [hr]
      simp only [adjointAction,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
        smul_eq_mul]
      ring
    _ = _ := by rw [exact_unitary_fisher_response U C Pm Pp hc]; rfl

theorem actual_recorded_defect_response (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (Pm Pp : Operator FullRecord) :
    let U := recordComparison W k j mu
    let R := fullSource W k j
    (adjointAction U R*Pp).trace-(R*Pm).trace=
      (R*((U-1)ᴴ*Pp+Pp*(U-1)+(U-1)ᴴ*Pp*(U-1)+(Pp-Pm))).trace := by
  dsimp only
  rw [PartVRegionalResponse.observable_change]
  have he : adjointAction (recordComparison W k j mu)ᴴ Pp-Pm=
      ((recordComparison W k j mu)ᴴ*Pp*recordComparison W k j mu-Pp)+(Pp-Pm) := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose]
    abel
  rw [he,finite_unitary_observable]

section RectangularAction
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The exact unitary bimodule action, with the mixed term retained. -/
theorem rectangular_finite_action (Gleft : Matrix.unitaryGroup a ℂ)
    (Gright : Matrix.unitaryGroup b ℂ) (X : Matrix a b ℂ) :
    (Gleft:Operator a)*X*(Gright:Operator b)ᴴ-X=
      ((Gleft:Operator a)-1)*X+X*((Gright:Operator b)ᴴ-1)+
        ((Gleft:Operator a)-1)*X*((Gright:Operator b)ᴴ-1) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  abel

end RectangularAction








end
end PartV6UnitaryRecordedResponse
