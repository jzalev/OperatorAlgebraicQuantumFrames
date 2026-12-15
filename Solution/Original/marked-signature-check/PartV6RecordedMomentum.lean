module
public import PartV6CoupledCurrentResponse
public import PartVClosedQuadraticTransport
@[expose] public section

/-!
Identify the canonical current with the quadratic constructed from the
ACTUAL complete recorded samples, in receiving Pauli coordinates. The
recorded spatial inclusion is carried by the same closed column.

This is a full-record representation identity, not momentum conservation.
It does not identify arbitrary linked composite mass problems with the
single-occurrence quadratic or derive event coefficients from W.
-/
namespace PartV6RecordedMomentum
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVSourcePauliFrame
open PartVOccurrenceProducts
open PartVActualRepresentationMatch PartVClosedQuadraticTransport
open PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual complete column, with both the receiving and Pauli basis
changes already used by the generated source. -/
def pauliColumn (V : U4) : Matrix (Fin 4 × Index) Index ℂ :=
  completeFrame * actualColumn V

theorem pauliColumn_gram (V : U4) : (pauliColumn V)ᴴ*pauliColumn V=1 := by
  simp only [pauliColumn,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc completeFrameᴴ completeFrame,completeFrame_unitary.1,
    Matrix.one_mul,actualColumn_gram]

theorem inclusion_from_column (V : U4) :
    operatorLift (pauliColumn V)=pauliInclusion V := by
  rw [pauliColumn,operatorLift_mul,pauli_inclusion_match]
  rfl

def samples (V : U4) (P : EndM) (s : SampleIndex) : Operator (Fin 4 × Index) :=
  pauliColumn V*selectedSamples V P s*(pauliColumn V)ᴴ

def spatial (V : U4) : Matrix (Fin 4 × Index) (Fin 3) ℂ :=
  pauliColumn V*spatialPauliEmbedding

theorem spatial_gram (V : U4) : (spatial V)ᴴ*spatial V=1 := by
  simp only [spatial,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliColumn V)ᴴ (pauliColumn V),pauliColumn_gram,
    Matrix.one_mul,spatialPauliEmbedding_isometry]

/-- The full recorded samples give the SAME compressed quadratic. -/
theorem actual_recorded_quadratic (V : U4) (P : EndM) :
    (spatial V)ᴴ*quadraticDefectMatrix (samples V P)*spatial V =
      spatialQuadratic V P := by
  rw [show samples V P = fun s => pauliColumn V*selectedSamples V P s*
      (pauliColumn V)ᴴ from rfl,
    quadratic_transport _ (pauliColumn_gram V)]
  exact transported_compression _ (pauliColumn_gram V) _ _

def rest (V : U4) (P : EndM) : Operator (Fin 4 × Index) :=
  spatial V*PartVMomentumSourceMatch.actualRest V P*(spatial V)ᴴ

theorem rest_as_column (V : U4) (P : EndM) :
    rest V P = pauliColumn V *
      (spatialPauliEmbedding*PartVMomentumSourceMatch.actualRest V P*
        spatialPauliEmbeddingᴴ)*(pauliColumn V)ᴴ := by
  simp only [rest,spatial,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem rest_square (V : U4) (P : EndM) :
    rest V P*rest V P = spatial V*spatialQuadratic V P*(spatial V)ᴴ := by
  unfold rest
  simp only [Matrix.mul_assoc,
    ← Matrix.mul_assoc (spatial V)ᴴ (spatial V),spatial_gram,Matrix.one_mul]
  rw [← Matrix.mul_assoc (PartVMomentumSourceMatch.actualRest V P),
    PartVMomentumSourceMatch.actualRest_square]

theorem left_current_pullback (V : U4) (P : EndM) :
    (pauliInclusion V)ᴴ*leftAction (rest V P)*pauliInclusion V =
      representedRest V P := by
  rw [rest_as_column,← inclusion_from_column]
  exact left_pullback _ (pauliColumn_gram V) _

theorem left_current_intertwines (V : U4) (P : EndM) :
    leftAction (rest V P)*pauliInclusion V =
      pauliInclusion V*representedRest V P := by
  rw [rest_as_column,← inclusion_from_column]
  exact left_intertwines _ (pauliColumn_gram V) _

def representedSector (V : U4) (P : EndM) : Operator FullRecord :=
  pauliInclusion V*P*(pauliInclusion V)ᴴ

/-- The actual full-record expression reduces to the previously checked
current. Sector projections are applied before evaluating the trace. -/
theorem recorded_sector_current (V : U4) (P : EndM) (v : ℝ) :
    (representedSector V P)ᴴ * ((v:ℂ) • leftAction (rest V P)) *
      representedSector V P = representedCurrent V P v := by
  simp only [representedSector,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul]
  have he :
      ((pauliInclusion V*P*(pauliInclusion V)ᴴ)ᴴ * leftAction (rest V P) *
        (pauliInclusion V*P*(pauliInclusion V)ᴴ)) =
      pauliInclusion V*(Pᴴ*representedRest V P*P)*(pauliInclusion V)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = pauliInclusion V*Pᴴ*
          ((pauliInclusion V)ᴴ*leftAction (rest V P)*pauliInclusion V)*P*
            (pauliInclusion V)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [left_current_pullback]; simp only [Matrix.mul_assoc]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at he
  rw [he]
  simp only [representedCurrent,currentBlock,Matrix.mul_smul,Matrix.smul_mul]

theorem generated_recorded_current (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) :
    let V := PartVPropagation.parent W k j
    let Q := eventProjection a Mregion
    (Q*fullSource W k j*Q*
      ((representedSector V P)ᴴ*((v:ℂ) • leftAction (rest V P))*
        representedSector V P)).trace =
      spectralCurrentValue V P (restrictedSource W k j a Mregion) v := by
  dsimp only
  rw [recorded_sector_current]
  exact actual_event_current_spectral W k j P v a Mregion










end
end PartV6RecordedMomentum
