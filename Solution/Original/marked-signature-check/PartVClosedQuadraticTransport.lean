module
public import PartVMomentumSourceMatch
public import PartVActualRepresentationMatch
@[expose] public section

/-! Derive the transport of the ACTUAL two-sided quadratic through the
complete closed column. Both products of each sample are retained. The
spatial inclusion is transported with that same column. No compression
to an independently selected record class or defect sector is substituted.

This supplies spectral/source representation identities, not yet the
independent local-plus-incident momentum cancellation of IV.5(iii).
-/
namespace PartVClosedQuadraticTransport
open BoundaryV2 ChallengeIV PartVSourceInclusion
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype σ]

theorem sample_products (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (X : Operator ι) :
    (C*X*Cᴴ)ᴴ*(C*X*Cᴴ)+(C*X*Cᴴ)*(C*X*Cᴴ)ᴴ=
      C*(Xᴴ*X+X*Xᴴ)*Cᴴ := by
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]

theorem quadratic_transport (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1)
    (X : σ → Operator ι) :
    quadraticDefectMatrix (fun s => C*X s*Cᴴ)=C*quadraticDefectMatrix X*Cᴴ := by
  simp only [quadraticDefectMatrix,sample_products C hC,Matrix.mul_sum,Matrix.sum_mul]

theorem transported_compression {τ : Type*} [Fintype τ]
    (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (J : Matrix ι τ ℂ) (A : Operator ι) :
    (C*J)ᴴ*(C*A*Cᴴ)*(C*J)=Jᴴ*A*J := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem left_intertwines (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (B : Operator ι) :
    leftAction (C*B*Cᴴ)*operatorLift C=operatorLift C*leftAction B := by
  simp only [leftAction,twoSided,operatorLift,Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  congr 1
  simp only [Matrix.mul_assoc,hC,Matrix.mul_one]

theorem left_pullback (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (B : Operator ι) :
    (operatorLift C)ᴴ*leftAction (C*B*Cᴴ)*operatorLift C=leftAction B := by
  rw [Matrix.mul_assoc,left_intertwines C hC,← Matrix.mul_assoc,
    operatorLift_gram C hC,Matrix.one_mul]

theorem right_intertwines (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (B : Operator ι) :
    twoSided 1 (C*B*Cᴴ)*operatorLift C=operatorLift C*twoSided 1 B := by
  have hct : Cᴴᵀ=C.map (starRingEnd ℂ) := by
    ext i j
    simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,Matrix.map_apply]
    rfl
  have ht : Cᵀ*C.map (starRingEnd ℂ)=1 := by
    have h := congrArg Matrix.transpose hC
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,hct] using h
  simp only [twoSided,operatorLift,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.transpose_mul]
  congr 1
  simp only [hct,Matrix.mul_assoc,ht,Matrix.mul_one]

theorem right_pullback (C : Matrix κ ι ℂ) (hC : Cᴴ*C=1) (B : Operator ι) :
    (operatorLift C)ᴴ*twoSided 1 (C*B*Cᴴ)*operatorLift C=twoSided 1 B := by
  rw [Matrix.mul_assoc,right_intertwines C hC,← Matrix.mul_assoc,
    operatorLift_gram C hC,Matrix.one_mul]

def actualColumn (V : U4) : Matrix (Fin 4 × Index) Index ℂ :=
  PartVActualRepresentationMatch.rawColumn V

theorem actualColumn_gram (V : U4) : (actualColumn V)ᴴ*actualColumn V=1 :=
  PartVActualRepresentationMatch.rawColumn_gram V

def recordedSamples (V : U4) (P : EndM) (s : SampleIndex) :
    Operator (Fin 4 × Index) :=
  actualColumn V*selectedSamples V P s*(actualColumn V)ᴴ

theorem actual_quadratic_transport (V : U4) (P : EndM) :
    quadraticDefectMatrix (recordedSamples V P)=
      actualColumn V*quadraticDefectMatrix (selectedSamples V P)*(actualColumn V)ᴴ :=
  quadratic_transport _ (actualColumn_gram V) _

def recordedSpatial (V : U4) : Matrix (Fin 4 × Index) (Fin 3) ℂ :=
  actualColumn V*spatialPauliEmbedding

theorem recordedSpatial_gram (V : U4) : (recordedSpatial V)ᴴ*recordedSpatial V=1 := by
  simp only [recordedSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (actualColumn V)ᴴ (actualColumn V),actualColumn_gram,
    Matrix.one_mul,spatialPauliEmbedding_isometry]

/-- The spatial quadratic of the recorded samples, using the actual
transported spatial carrier, is exactly the original sector quadratic. -/
theorem actual_spatial_quadratic (V : U4) (P : EndM) :
    (recordedSpatial V)ᴴ*quadraticDefectMatrix (recordedSamples V P)*recordedSpatial V=
      spatialQuadratic V P := by
  rw [actual_quadratic_transport]
  exact transported_compression _ (actualColumn_gram V) _ _

def recordedRest (V : U4) (P : EndM) : Operator (Fin 4 × Index) :=
  recordedSpatial V*PartVMomentumSourceMatch.actualRest V P*(recordedSpatial V)ᴴ

theorem recorded_rest_square (V : U4) (P : EndM) :
    recordedRest V P*recordedRest V P=
      recordedSpatial V*spatialQuadratic V P*(recordedSpatial V)ᴴ := by
  unfold recordedRest
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (recordedSpatial V)ᴴ (recordedSpatial V),
    recordedSpatial_gram,Matrix.one_mul]
  rw [← Matrix.mul_assoc (PartVMomentumSourceMatch.actualRest V P),
    PartVMomentumSourceMatch.actualRest_square]

theorem recorded_rest_pullback (V : U4) (P : EndM) :
    (recordedSpatial V)ᴴ*recordedRest V P*recordedSpatial V=
      PartVMomentumSourceMatch.actualRest V P := by
  unfold recordedRest
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (recordedSpatial V)ᴴ (recordedSpatial V),
    recordedSpatial_gram,Matrix.one_mul,Matrix.mul_one]

/-- An actual complete mass eigenspace remains a projector on the full
recorded spatial carrier. No sector compression is assumed multiplicative. -/
theorem recorded_spectral_projector (V : U4) (P : EndM) (lambda : ℝ) :
    let E := hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda
    let Q := recordedSpatial V*E*(recordedSpatial V)ᴴ
    Q*Q=Q := by
  intro E Q
  have he : E*E=E := hermitianSpectralProjector_idempotent _ _
  dsimp only [Q]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (recordedSpatial V)ᴴ (recordedSpatial V),
    recordedSpatial_gram,Matrix.one_mul]
  rw [← Matrix.mul_assoc E,he]

theorem actual_left_momentum_pullback (V : U4) (P : EndM) :
    (operatorLift (actualColumn V))ᴴ*leftAction (recordedRest V P)*
      operatorLift (actualColumn V)=
      leftAction (spatialPauliEmbedding*PartVMomentumSourceMatch.actualRest V P*
        spatialPauliEmbeddingᴴ) := by
  have he : recordedRest V P=actualColumn V*
      (spatialPauliEmbedding*PartVMomentumSourceMatch.actualRest V P*spatialPauliEmbeddingᴴ)*
      (actualColumn V)ᴴ := by
    simp only [recordedRest,recordedSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he]
  exact left_pullback _ (actualColumn_gram V) _

theorem actual_right_momentum_pullback (V : U4) (P : EndM) :
    (operatorLift (actualColumn V))ᴴ*twoSided 1 (recordedRest V P)*
      operatorLift (actualColumn V)=
      twoSided 1 (spatialPauliEmbedding*PartVMomentumSourceMatch.actualRest V P*
        spatialPauliEmbeddingᴴ) := by
  have he : recordedRest V P=actualColumn V*
      (spatialPauliEmbedding*PartVMomentumSourceMatch.actualRest V P*spatialPauliEmbeddingᴴ)*
      (actualColumn V)ᴴ := by
    simp only [recordedRest,recordedSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he]
  exact right_pullback _ (actualColumn_gram V) _













end
end PartVClosedQuadraticTransport
