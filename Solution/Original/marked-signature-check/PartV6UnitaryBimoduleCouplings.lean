module
public import PartV6UnitaryRecordedResponse
public import PartV6OrientedSectorForces
@[expose] public section

/-!
Consolidate the actual finite unitary response, the complete derived sector
resolution, and the Fisher identity. Coupling contractions are computed
from the actual source and unitary defect. All cross-sector and quadratic
terms are retained. This is not a scalar factorization of a logarithm.
-/
namespace PartV6UnitaryBimoduleCouplings
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6OrientedSectorForces PartV6CoupledCurrentResponse
open PartV6UnitaryRecordedResponse PartV6UnitaryFiniteFisher
open PartV6GeneratedCornerResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section FiniteContractions
variable {ι δ : Type*} [Fintype ι] [Fintype δ]

def linearCoupling (R O B : Operator ι) : ℂ := (R*(Bᴴ*O+O*B)).trace
def quadraticCoupling (R O B C : Operator ι) : ℂ := (R*(Bᴴ*O*C)).trace

theorem finite_defect_contractions (R O : Operator ι) (B : δ → Operator ι) :
    (R*((∑ a,B a)ᴴ*O+O*(∑ a,B a)+(∑ a,B a)ᴴ*O*(∑ a,B a))).trace=
      (∑ a,linearCoupling R O (B a))+
        ∑ a,∑ b,quadraticCoupling R O (B a) (B b) := by
  simp only [linearCoupling,quadraticCoupling,Matrix.conjTranspose_sum,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_add,Matrix.trace_add,Matrix.trace_sum,
    Finset.sum_add_distrib]
  exact congrArg (fun z : ℂ =>
    (∑ a,(R*((B a)ᴴ*O)).trace)+(∑ a,(R*(O*B a)).trace)+z)
      (Finset.sum_comm :
        (∑ b,∑ a,(R*((B a)ᴴ*O*B b)).trace)=
          ∑ a,∑ b,(R*((B a)ᴴ*O*B b)).trace)

theorem quadratic_conjugate (R O B C : Operator ι)
    (hR : R.IsHermitian) (hO : O.IsHermitian) :
    star (quadraticCoupling R O B C)=quadraticCoupling R O C B := by
  simp only [quadraticCoupling,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hR.eq,hO.eq]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem linear_real (R O B : Operator ι) (hR : R.IsHermitian) (hO : O.IsHermitian) :
    star (linearCoupling R O B)=linearCoupling R O B := by
  simp only [linearCoupling,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,hR.eq,hO.eq]
  rw [Matrix.trace_mul_comm]
  rw [add_comm (O*B)]

end FiniteContractions

abbrev BlockIndex (V : U4) := SectorIndex V × SectorIndex V

def defectBlock (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4)
    (p : BlockIndex (parent W k j)) : Operator FullRecord :=
  (resolution (parent W k j)).proj p.1*(recordComparison W k j mu-1)*
    (resolution (parent W k j)).proj p.2

theorem actual_defect_blocks_sum (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) :
    (∑ p : BlockIndex (parent W k j),defectBlock W k j mu p)=recordComparison W k j mu-1 := by
  rw [Fintype.sum_prod_type]
  exact resolution_blocks (resolution (parent W k j)) rfl _

/-- The full finite response on the same actual recorded source, without
discarding interference between any two defect blocks. -/
theorem actual_unitary_coupling_sum (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (Pm Pp : Operator FullRecord) :
    let R := fullSource W k j
    (adjointAction (recordComparison W k j mu) R*Pp).trace-(R*Pm).trace=
      (∑ p : BlockIndex (parent W k j),linearCoupling R Pp (defectBlock W k j mu p))+
        (∑ p : BlockIndex (parent W k j),∑ q : BlockIndex (parent W k j),
          quadraticCoupling R Pp (defectBlock W k j mu p) (defectBlock W k j mu q))+
        (R*(Pp-Pm)).trace := by
  dsimp only
  rw [actual_recorded_defect_response]
  rw [Matrix.mul_add,Matrix.trace_add,← actual_defect_blocks_sum W k j mu,
    finite_defect_contractions]

/-- The coupling sum and the SLD form are the SAME finite response.
The Fisher expression is derived after computing that response. -/
theorem actual_couplings_equal_fisher (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (Pm Pp : Operator FullRecord) :
    let R := fullSource W k j
    let C := normalized R
    let Cp := adjointAction (recordComparison W k j mu) C
    (∑ p : BlockIndex (parent W k j),linearCoupling R Pp (defectBlock W k j mu p))+
      (∑ p : BlockIndex (parent W k j),∑ q : BlockIndex (parent W k j),
        quadraticCoupling R Pp (defectBlock W k j mu p) (defectBlock W k j mu q))+
      (R*(Pp-Pm)).trace=
      R.trace*(sldPair (endpointMean C Cp) ((2:ℂ) • endpointChange C Cp)
          (centeredObservable (endpointMean C Cp) (observableMean Pm Pp))+
        (endpointMean C Cp*(Pp-Pm)).trace) := by
  dsimp only
  rw [← actual_unitary_coupling_sum W k j mu Pm Pp]
  exact actual_recorded_finite_fisher W k j mu Pm Pp

theorem actual_fixed_observable_couplings (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (P : Operator FullRecord) :
    let R := fullSource W k j
    let C := normalized R
    let Cp := adjointAction (recordComparison W k j mu) C
    (∑ p : BlockIndex (parent W k j),linearCoupling R P (defectBlock W k j mu p))+
      (∑ p : BlockIndex (parent W k j),∑ q : BlockIndex (parent W k j),
        quadraticCoupling R P (defectBlock W k j mu p) (defectBlock W k j mu q))=
      R.trace*sldPair (endpointMean C Cp) ((2:ℂ) • endpointChange C Cp)
        (centeredObservable (endpointMean C Cp) P) := by
  have hh := actual_couplings_equal_fisher W k j mu P P
  dsimp only at hh ⊢
  have hp : observableMean P P=P := by unfold observableMean; module
  simpa only [sub_self,Matrix.mul_zero,Matrix.trace_zero,add_zero,hp] using hh

/-- Substitute the existing event-selected positive-root current. Its
Fourier amplitude remains the explicit conditional event observable;
no absolute coordinate per configuration history is introduced here. -/
theorem actual_event_current_couplings (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) :
    let R := fullSource W k j
    let C := normalized R
    let Cp := adjointAction (recordComparison W k j mu) C
    let Q := eventProjection a Mregion
    let O := Q*representedCurrent (parent W k j) P v*Q
    (∑ p : BlockIndex (parent W k j),linearCoupling R O (defectBlock W k j mu p))+
      (∑ p : BlockIndex (parent W k j),∑ q : BlockIndex (parent W k j),
        quadraticCoupling R O (defectBlock W k j mu p) (defectBlock W k j mu q))=
      R.trace*sldPair (endpointMean C Cp) ((2:ℂ) • endpointChange C Cp)
        (centeredObservable (endpointMean C Cp) O) := by
  exact actual_fixed_observable_couplings W k j mu _

/-- Actual Hermitian event current: linear contractions are real and
quadratic cross terms occur in conjugate pairs. No Re operation. -/
theorem actual_event_contraction_conjugacy (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) :
    let R := fullSource W k j
    let Q := eventProjection a Mregion
    let O := Q*representedCurrent (parent W k j) P v*Q
    (∀ p : BlockIndex (parent W k j),
      star (linearCoupling R O (defectBlock W k j mu p))=
        linearCoupling R O (defectBlock W k j mu p)) ∧
    (∀ p q : BlockIndex (parent W k j),
      star (quadraticCoupling R O (defectBlock W k j mu p) (defectBlock W k j mu q))=
        quadraticCoupling R O (defectBlock W k j mu q) (defectBlock W k j mu p)) := by
  dsimp only
  constructor
  · intro p
    exact linear_real _ _ _ (fullSource_positive W k j).isHermitian
      (eventObservable_hermitian (parent W k j) P v a Mregion)
  · intro p q
    exact quadratic_conjugate _ _ _ _ (fullSource_positive W k j).isHermitian
      (eventObservable_hermitian (parent W k j) P v a Mregion)










end
end PartV6UnitaryBimoduleCouplings
