module
public import PartV6SpectralEventCurrent
public import PartV6ExistingMomentumDefinition
@[expose] public section

/-!
Match the new trace calculation to the EXISTING IV.5 momentum operator.
The full history coherences are retained in the spatial density below.
No independent spatial state or product state is assumed.

Scope: this matches the canonical spatial inclusion in the existing
general momentum construction. It is not the complete linked-occurrence
Phi representation or the still unproved source-current conservation.
-/
namespace PartV6ExistingMomentumMatch
open BoundaryV2 ChallengeIV PartVOccurrenceProducts
open BoundaryV2.V6ExistingDefinition
open PartVRegionalCount PartVRegionalResponse PartV6SpectralEventCurrent
open PartVMomentumSourceMatch
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem diagonalBlock_sandwich (R : Operator (ι × κ))
    (P : ι → Operator κ) (eta : ι) :
    diagonalBlock (recordOperator P * R * (recordOperator P)ᴴ) eta =
      P eta * diagonalBlock R eta * (P eta)ᴴ := by
  rw [record_star]
  ext i j
  simp [diagonalBlock, Matrix.mul_apply, Fintype.sum_prod_type, recordOperator]

omit [DecidableEq κ] in
theorem trace_blockDiagonal_pairing (D : Operator (κ × ι))
    (B : ι → Operator κ) :
    (D * Matrix.blockDiagonal B).trace =
      ∑ eta : ι,
        (D.submatrix (fun i => (i,eta)) (fun i => (i,eta)) * B eta).trace := by
  have he (i : κ) (eta : ι) :
      (D * Matrix.blockDiagonal B) (i,eta) (i,eta) =
        ∑ j : κ, D (i,eta) (j,eta) * B eta j i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.blockDiagonal_apply]
  change (∑ p : κ × ι, (D * Matrix.blockDiagonal B) p p) = _
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  rw [Finset.sum_comm]
  rfl

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

def uncopy (L : ℕ) (R : Operator (Word L × Copies Source 1)) :
    Operator (Word L × Source) :=
  R.submatrix (fun p => (p.1,(p.2,()))) (fun p => (p.1,(p.2,())))

def projected (L : ℕ) (R : Operator (Word L × Copies Source 1))
    (P : Word L → EndM) : Operator (Word L × Source) :=
  recordOperator P * uncopy L R * (recordOperator P)ᴴ

def spatialHistoryDensity (L : ℕ) (R : Operator (Word L × Copies Source 1))
    (P : Word L → EndM) : Operator (Index × Word L) :=
  ∑ b : Index, (projected L R P).submatrix
    (fun p : Index × Word L => (p.2,(p.1,b)))
    (fun p : Index × Word L => (p.2,(p.1,b)))

theorem spatialHistoryDensity_positive (L : ℕ)
    (R : Operator (Word L × Copies Source 1)) (hR : R.PosSemidef)
    (P : Word L → EndM) : (spatialHistoryDensity L R P).PosSemidef := by
  have hc : (uncopy L R).PosSemidef := hR.submatrix _
  have hp : (projected L R P).PosSemidef := by
    simpa only [projected, Matrix.conjTranspose_conjTranspose] using
      hc.conjTranspose_mul_mul_same (recordOperator P)ᴴ
  have hs (s : Finset Index) :
      (∑ b ∈ s, (projected L R P).submatrix
        (fun p : Index × Word L => (p.2,(p.1,b)))
        (fun p : Index × Word L => (p.2,(p.1,b)))).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using
        (Matrix.PosSemidef.zero : (0 : Operator (Index × Word L)).PosSemidef)
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]
      exact (hp.submatrix _).add ih
  exact hs Finset.univ

theorem spatialHistoryDensity_diagonal (L : ℕ)
    (R : Operator (Word L × Copies Source 1))
    (P : Word L → EndM) (eta : Word L) :
    (spatialHistoryDensity L R P).submatrix
      (fun i => (i,eta)) (fun i => (i,eta)) =
        windowMarginal
          (P eta * R.submatrix (fun s => (eta,(s,()))) (fun s => (eta,(s,()))) *
            (P eta)ᴴ) := by
  have hd := diagonalBlock_sandwich (uncopy L R) P eta
  ext i j
  simp only [spatialHistoryDensity, Matrix.submatrix_apply,
    Matrix.sum_apply, windowMarginal]
  apply Finset.sum_congr rfl
  intro b _
  exact congrFun (congrFun hd (i,b)) (j,b)

/-- Literal IV.5 construction, with its quadratic fixed by the actual
window samples and its inclusion the existing spatialPauliEmbedding. -/
def existingMomentum (L : ℕ) (V : Word L → U4) (P : Word L → EndM)
    (v : Word L → ℝ) (a : PauliFourierAmplitude L) : Operator (Index × Word L) :=
  matchedWindowMomentumComponent L a (fun eta (_ : Unit) => v eta)
    (fun eta _ => spatialQuadratic (V eta) (P eta))
    (fun eta _ => spatialQuadratic_pos (V eta) (P eta))
    (fun _ _ => spatialPauliEmbedding)

theorem existingMomentum_blocks (L : ℕ) (V : Word L → U4)
    (P : Word L → EndM) (v : Word L → ℝ) (a : PauliFourierAmplitude L) :
    existingMomentum L V P v a =
      Matrix.blockDiagonal (fun eta =>
        eventIndicator {0} (pauliFourierEventPosition L a eta) •
          ((v eta : ℂ) •
            (spatialPauliEmbedding * actualRest (V eta) (P eta) *
              spatialPauliEmbeddingᴴ))) := by
  simp only [existingMomentum, matchedWindowMomentumComponent, Finset.univ_unique,
    Finset.sum_singleton, BoundaryV2.V6ExistingDefinition.spectralRestMomentum_current,
    PartVMomentumSourceMatch.actualRest]

theorem existingMomentum_pairing (L : ℕ)
    (R : Operator (Word L × Copies Source 1)) (V : Word L → U4)
    (P : Word L → EndM) (v : Word L → ℝ) (a : PauliFourierAmplitude L) :
    (spatialHistoryDensity L R P * existingMomentum L V P v a).trace =
      value R (pauliFourierEventPosition L a)
        (fun eta => oneCopy (currentBlock (V eta) (P eta) (v eta))) {0} := by
  rw [existingMomentum_blocks, trace_blockDiagonal_pairing, value_leaf_sum]
  apply Finset.sum_congr rfl
  intro eta _
  rw [spatialHistoryDensity_diagonal, oneCopy_pairing]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [currentBlock_pairing]
  let Rc : EndM := P eta *
    R.submatrix (fun s => (eta,(s,()))) (fun s => (eta,(s,()))) * (P eta)ᴴ
  have ht :
      (windowMarginal Rc *
        (spatialPauliEmbedding * actualRest (V eta) (P eta) *
          spatialPauliEmbeddingᴴ)).trace =
        (spatialMarginal Rc * actualRest (V eta) (P eta)).trace :=
    (windowMarginal_pairing Rc _).symm.trans
      (spatialMarginal_pairing Rc (actualRest (V eta) (P eta)))
  exact congrArg (fun z : ℂ =>
    eventIndicator {0} (pauliFourierEventPosition L a eta) * ((v eta : ℂ) * z)) ht

/-- Generated density and actual window family at the selected step.
No alternate momentum observable or separately fitted density is used. -/
theorem actual_existing_momentum_match (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (P : Word L → EndM)
    (a : PauliFourierAmplitude L) (aNext : PauliFourierAmplitude (L+1))
    (alpha : Fin 4) :
    (spatialHistoryDensity L (incomingSource W k j L 1 mu) P *
      existingMomentum L (completedParent W k L j mu) P
        (fun eta => temporalDisplacement L a aNext eta alpha) a).trace =
      generatedEventCurrent W k L j mu P a aNext alpha {0} :=
  existingMomentum_pairing L _ _ _ _ _

theorem actual_spatial_density_positive (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (P : Word L → EndM) :
    (spatialHistoryDensity L (incomingSource W k j L 1 mu) P).PosSemidef :=
  spatialHistoryDensity_positive L _ (incomingSource_positive W k j L 1 mu) P







end
end PartV6ExistingMomentumMatch
