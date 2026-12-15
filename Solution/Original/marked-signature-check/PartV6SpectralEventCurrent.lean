module
public import PartVActualSpectralForce
public import PartVParticleEventUpdate
@[expose] public section

/-!
S.V.6(iv) · Spectral event current.

This module identifies an explicitly represented, generated spectral
momentum expectation with a mass-weighted one-hop event displacement.
The mass operator is the actual quadratic from the given parent and
projected defects. The density is the existing generated incoming source.

The marginal below is a proved matrix trace contraction, not an assumed
operation performed by a frame. No independent state, interaction,
conservation premise, trajectory or mass scale is supplied.

Scope: the event Fourier arrays are upstream data. Their derivation from
the stationary frame comparisons, the completeness of this spatial
representation as the physical type representation, and its identification
with the Part-III source current are not asserted by these identities.
-/
namespace PartV6SpectralEventCurrent
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVMomentumSourceMatch PartVPropagation
open PartVRegionalCount PartVRegionalResponse PartVRegionalFourier
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Algebraic contraction of the second operator-amplitude index. -/
def windowMarginal (R : EndM) : M :=
  fun i j => ∑ b : Index, R (i,b) (j,b)

theorem windowMarginal_eq_sum (R : EndM) :
    windowMarginal R =
      ∑ b : Index, R.submatrix (fun i => (i,b)) (fun i => (i,b)) := by
  ext i j
  simp [windowMarginal, Matrix.sum_apply, Matrix.submatrix_apply]

theorem windowMarginal_positive (R : EndM) (hR : R.PosSemidef) :
    (windowMarginal R).PosSemidef := by
  rw [windowMarginal_eq_sum]
  have hs (s : Finset Index) :
      (∑ b ∈ s, R.submatrix (fun i => (i,b)) (fun i => (i,b))).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : M).PosSemidef)
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]
      exact (hR.submatrix (fun i => (i,b))).add ih
  exact hs Finset.univ

theorem windowMarginal_pairing (R : EndM) (A : M) :
    (R * leftAction A).trace = (windowMarginal R * A).trace := by
  have he (i j b c : Index) :
      leftAction A (j,c) (i,b) = if c=b then A j i else 0 := by
    by_cases h : c=b
    · simp [leftAction, twoSided, Matrix.kroneckerMap_apply, h]
    · simp [leftAction, twoSided, Matrix.kroneckerMap_apply, h]
  calc
    _ = ∑ i : Index, ∑ b : Index, ∑ j : Index,
        R (i,b) (j,b) * A j i := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [he]
      simp
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
        windowMarginal, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

def spatialMarginal (R : EndM) : Operator (Fin 3) :=
  spatialPauliEmbeddingᴴ * windowMarginal R * spatialPauliEmbedding

theorem spatialMarginal_pairing (R : EndM) (B : Operator (Fin 3)) :
    (R * leftAction (spatialPauliEmbedding * B * spatialPauliEmbeddingᴴ)).trace =
      (spatialMarginal R * B).trace := by
  rw [windowMarginal_pairing]
  calc
    _ = ((windowMarginal R * spatialPauliEmbedding * B) *
        spatialPauliEmbeddingᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (spatialPauliEmbeddingᴴ *
        (windowMarginal R * spatialPauliEmbedding * B)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [spatialMarginal, Matrix.mul_assoc]

/-- The density on these represented spatial observables is unique.
Taking a trace contraction is justified by the actual trace functional,
not by postulating a reduction channel. -/
theorem spatialMarginal_unique (R : EndM) (Q : Operator (Fin 3)) :
    (∀ B : Operator (Fin 3), (Q*B).trace =
      (R * leftAction (spatialPauliEmbedding * B * spatialPauliEmbeddingᴴ)).trace) ↔
        Q = spatialMarginal R := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro B
    exact (h B).trans (spatialMarginal_pairing R B)
  · rintro rfl
    intro B
    exact (spatialMarginal_pairing R B).symm

theorem spatialMarginal_positive (R : EndM) (hR : R.PosSemidef) :
    (spatialMarginal R).PosSemidef :=
  (windowMarginal_positive R hR).conjTranspose_mul_mul_same spatialPauliEmbedding

/-- Canonical ambient representation of the spatial spectral observable.
No multiplicative compression to a type sector is claimed. -/
def representedRest (V : U4) (P : EndM) : EndM :=
  leftAction (spatialPauliEmbedding * actualRest V P * spatialPauliEmbeddingᴴ)

theorem representedRest_hermitian (V : U4) (P : EndM) :
    (representedRest V P).IsHermitian := by
  have hS : (actualRest V P)ᴴ = actualRest V P :=
    (spectralRestMomentum_selfadjoint _ _).eq
  change (representedRest V P)ᴴ = representedRest V P
  simp only [representedRest, leftAction, twoSided, Matrix.transpose_one,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS,
    Matrix.mul_assoc]

theorem representedRest_pairing (V : U4) (P R : EndM) :
    (R * representedRest V P).trace =
      (spatialMarginal R * actualRest V P).trace := by
  rw [representedRest, windowMarginal_pairing]
  calc
    _ = ((windowMarginal R * spatialPauliEmbedding * actualRest V P) *
        spatialPauliEmbeddingᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (spatialPauliEmbeddingᴴ *
        (windowMarginal R * spatialPauliEmbedding * actualRest V P)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [spatialMarginal, Matrix.mul_assoc]

/-- The sector projection acts on the actual correlated source before
the spatial trace contraction. It is not replaced by a product state. -/
def sectorSpatial (P R : EndM) : Operator (Fin 3) :=
  spatialMarginal (P * R * Pᴴ)

theorem sectorSpatial_positive (P R : EndM) (hR : R.PosSemidef) :
    (sectorSpatial P R).PosSemidef := by
  apply spatialMarginal_positive
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hR.conjTranspose_mul_mul_same Pᴴ

theorem sector_pairing (V : U4) (P R : EndM) :
    (R * (Pᴴ * representedRest V P * P)).trace =
      (sectorSpatial P R * actualRest V P).trace := by
  calc
    _ = ((P * R * Pᴴ) * representedRest V P).trace := by
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm (R * Pᴴ * representedRest V P) P
    _ = _ := representedRest_pairing V P (P * R * Pᴴ)

theorem sectorSpatial_unique (P R : EndM) (Q : Operator (Fin 3)) :
    (∀ B : Operator (Fin 3), (Q*B).trace =
      (R * (Pᴴ * leftAction (spatialPauliEmbedding * B *
        spatialPauliEmbeddingᴴ) * P)).trace) ↔ Q = sectorSpatial P R := by
  have hB (B : Operator (Fin 3)) :
      (R * (Pᴴ * leftAction (spatialPauliEmbedding * B *
        spatialPauliEmbeddingᴴ) * P)).trace =
          (sectorSpatial P R * B).trace := by
    calc
      _ = ((P*R*Pᴴ) *
          leftAction (spatialPauliEmbedding * B * spatialPauliEmbeddingᴴ)).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
          (R * Pᴴ * leftAction (spatialPauliEmbedding * B *
            spatialPauliEmbeddingᴴ)) P
      _ = _ := spatialMarginal_pairing _ _
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro B
    exact (h B).trans (hB B)
  · rintro rfl
    intro B
    exact (hB B).symm

/-- The temporal direction of the occurrence is its own t-successor.
The selected branch of the local frame is a separate index. -/
def temporalDisplacement (L : ℕ) (a : PauliFourierAmplitude L)
    (aNext : PauliFourierAmplitude (L+1)) (eta : Word L) (alpha : Fin 4) : ℝ :=
  pauliFourierEventPosition (L+1) aNext (eta,0) alpha -
    pauliFourierEventPosition L a eta alpha

theorem temporalDisplacement_fourier (L : ℕ) (a : PauliFourierAmplitude L)
    (aNext : PauliFourierAmplitude (L+1)) (eta : Word L) (alpha : Fin 4) :
    temporalDisplacement L a aNext eta alpha =
      (∑ s : Word (L+1), aNext alpha s * pauliFourierKernel (L+1) s (eta,0)) -
        ∑ s : Word L, a alpha s * pauliFourierKernel L s eta := rfl

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

def generatedBlock (W : WindowUnitaryFamily) (k L : ℕ) (j : Word k)
    (mu : Fin 4) (eta : Word L) : EndM :=
  (incomingSource W k j L 1 mu).submatrix
    (fun s => (eta,(s,()))) (fun s => (eta,(s,())))

theorem generatedBlock_positive (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) :
    (generatedBlock W k L j mu eta).PosSemidef :=
  (incomingSource_positive W k j L 1 mu).submatrix _

def completedParent (W : WindowUnitaryFamily) (k L : ℕ) (j : Word k)
    (mu : Fin 4) (eta : Word L) : U4 :=
  parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)

def currentBlock (V : U4) (P : EndM) (v : ℝ) : EndM :=
  (v : ℂ) • (Pᴴ * representedRest V P * P)

theorem currentBlock_hermitian (V : U4) (P : EndM) (v : ℝ) :
    (currentBlock V P v).IsHermitian := by
  change (currentBlock V P v)ᴴ = currentBlock V P v
  simp only [currentBlock, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (representedRest_hermitian V P).eq,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]

theorem currentBlock_pairing (V : U4) (P R : EndM) (v : ℝ) :
    (R * currentBlock V P v).trace =
      (v : ℂ) * (sectorSpatial P R * actualRest V P).trace := by
  rw [currentBlock, Matrix.mul_smul, Matrix.trace_smul, sector_pairing]
  rfl

theorem currentBlock_spectral (V : U4) (P R : EndM) (v : ℝ) :
    (R * currentBlock V P v).trace =
      ∑ lam ∈ Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
        ((v : ℂ) * (Real.sqrt lam : ℂ)) *
          (sectorSpatial P R *
            hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace := by
  rw [currentBlock_pairing, actualRest_spectral]
  simp only [Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- This endpoint uses the actual generated density and quadratic.
The upstream Fourier arrays remain explicit data, not a realization axiom. -/
theorem generated_mass_displacement (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) (P : EndM)
    (a : PauliFourierAmplitude L) (aNext : PauliFourierAmplitude (L+1))
    (alpha : Fin 4) :
    let V := completedParent W k L j mu eta
    let R := generatedBlock W k L j mu eta
    let v := temporalDisplacement L a aNext eta alpha
    (R * currentBlock V P v).trace =
      ∑ lam ∈ Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
        ((Real.sqrt lam : ℂ) *
          ((pauliFourierEventPosition (L+1) aNext (eta,0) alpha -
            pauliFourierEventPosition L a eta alpha : ℝ) : ℂ)) *
          (sectorSpatial P R *
            hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace := by
  dsimp only
  rw [currentBlock_spectral]
  apply Finset.sum_congr rfl
  intro lam _
  congr 1
  exact mul_comm _ _

def oneCopy (A : EndM) : Operator (Copies Source 1) :=
  fun p q => A p.1 q.1

theorem oneCopy_pairing (R : Operator (Copies Source 1)) (A : EndM) :
    (R * oneCopy A).trace =
      (R.submatrix (fun s => (s,())) (fun s => (s,())) * A).trace := by
  let e : Copies Source 1 ≃ Source := {
    toFun := fun p => p.1
    invFun := fun s => (s,())
    left_inv := by rintro ⟨s,u⟩; cases u; rfl
    right_inv := fun _ => rfl
  }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  apply Fintype.sum_equiv e
  intro p
  apply Fintype.sum_equiv e
  intro q
  rcases p with ⟨s,u⟩
  rcases q with ⟨t,v⟩
  cases u
  cases v
  rfl

/-- The current uses the same event selection and the same generated
source as V.4 and V.5. P is the family of sector operators supplied by
the existing Part-IV resolution, not a new list of species. -/
def generatedEventCurrent (W : WindowUnitaryFamily) (k L : ℕ) (j : Word k)
    (mu : Fin 4) (P : Word L → EndM)
    (a : PauliFourierAmplitude L) (aNext : PauliFourierAmplitude (L+1))
    (alpha : Fin 4) (Mregion : Set EventPoint) : ℂ :=
  value (incomingSource W k j L 1 mu) (pauliFourierEventPosition L a)
    (fun eta =>
      oneCopy (currentBlock (completedParent W k L j mu eta) (P eta)
        (temporalDisplacement L a aNext eta alpha))) Mregion

def spectralCurrentValue (V : U4) (P R : EndM) (v : ℝ) : ℂ :=
  ∑ lam ∈ Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
    ((Real.sqrt lam : ℂ) * (v : ℂ)) *
      (sectorSpatial P R *
        hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace

theorem currentBlock_spectral_value (V : U4) (P R : EndM) (v : ℝ) :
    (R * currentBlock V P v).trace = spectralCurrentValue V P R v := by
  rw [currentBlock_spectral]
  unfold spectralCurrentValue
  apply Finset.sum_congr rfl
  intro lam _
  congr 1
  exact mul_comm _ _

theorem generated_event_spectral_sum (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (P : Word L → EndM)
    (a : PauliFourierAmplitude L) (aNext : PauliFourierAmplitude (L+1))
    (alpha : Fin 4) (Mregion : Set EventPoint) :
    generatedEventCurrent W k L j mu P a aNext alpha Mregion =
      ∑ eta : Word L,
        eventIndicator Mregion (pauliFourierEventPosition L a eta) *
          spectralCurrentValue (completedParent W k L j mu eta) (P eta)
            (generatedBlock W k L j mu eta)
            (temporalDisplacement L a aNext eta alpha) := by
  rw [generatedEventCurrent, value_leaf_sum]
  apply Finset.sum_congr rfl
  intro eta _
  apply congrArg (fun z : ℂ =>
    eventIndicator Mregion (pauliFourierEventPosition L a eta) * z)
  rw [oneCopy_pairing]
  change (generatedBlock W k L j mu eta *
    currentBlock (completedParent W k L j mu eta) (P eta)
      (temporalDisplacement L a aNext eta alpha)).trace = _
  exact currentBlock_spectral_value
    (completedParent W k L j mu eta) (P eta) (generatedBlock W k L j mu eta)
    (temporalDisplacement L a aNext eta alpha)

/-- Actual nonzero-defect sectors, not the old fixed signature patterns. -/
theorem retained_generated_event_current (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4)
    (c : (eta : Word L) →
      PartVTypeCounts.Sector (actualSectorAlgebra (completedParent W k L j mu eta))
        (completedParent W k L j mu eta))
    (a : PauliFourierAmplitude L) (aNext : PauliFourierAmplitude (L+1))
    (alpha : Fin 4) (Mregion : Set EventPoint) :
    generatedEventCurrent W k L j mu (fun eta => (c eta).val) a aNext alpha Mregion =
      ∑ eta : Word L, eventIndicator Mregion (pauliFourierEventPosition L a eta) *
        (temporalDisplacement L a aNext eta alpha : ℂ) *
          (sectorSpatial (c eta).val (generatedBlock W k L j mu eta) *
            actualRest (completedParent W k L j mu eta) (c eta).val).trace := by
  rw [generatedEventCurrent, value_leaf_sum]
  apply Finset.sum_congr rfl
  intro eta _
  rw [oneCopy_pairing]
  change _ * (generatedBlock W k L j mu eta * currentBlock _ _ _).trace = _
  rw [currentBlock_pairing]
  ring

/-- Both actual sample quadratics participate, not a fixed mass operator. -/
theorem representedRest_difference (Vm Vp : U4) (Pm Pp : EndM) :
    representedRest Vp Pp - representedRest Vm Pm =
      leftAction (spatialPauliEmbedding *
        (actualRest Vp Pp - actualRest Vm Pm) * spatialPauliEmbeddingᴴ) := by
  ext p q
  simp only [representedRest, leftAction, twoSided, Matrix.kroneckerMap_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_mul]

/-- Exact finite change: sector representation, spectral root and
direction all change together. The mixed finite terms remain in the
indicated incoming/outgoing factors; no differentiability is assumed. -/
theorem currentBlock_finite_change (Vm Vp : U4) (Pm Pp : EndM) (vm vp : ℝ) :
    currentBlock Vp Pp vp - currentBlock Vm Pm vm =
      (vp : ℂ) • (
        (Ppᴴ-Pmᴴ) * representedRest Vp Pp * Pp +
        Pmᴴ * (representedRest Vp Pp-representedRest Vm Pm) * Pp +
        Pmᴴ * representedRest Vm Pm * (Pp-Pm)) +
      ((vp-vm : ℝ) : ℂ) • (Pmᴴ * representedRest Vm Pm * Pm) := by
  have h : (Ppᴴ-Pmᴴ) * representedRest Vp Pp * Pp +
      Pmᴴ * (representedRest Vp Pp-representedRest Vm Pm) * Pp +
      Pmᴴ * representedRest Vm Pm * (Pp-Pm) =
      Ppᴴ * representedRest Vp Pp * Pp -
      Pmᴴ * representedRest Vm Pm * Pm := by noncomm_ring
  rw [h]
  simp only [currentBlock, Complex.ofReal_sub, smul_sub, sub_smul]
  abel

/-- A full finite source response includes the changed source weight
and correlations. It is not just the fixed-density commutator. -/
theorem currentBlock_density_change (Vm Vp : U4) (Pm Pp Rm Rp : EndM)
    (vm vp : ℝ) :
    (Rp * currentBlock Vp Pp vp).trace - (Rm * currentBlock Vm Pm vm).trace =
      ((Rp-Rm) * currentBlock Vp Pp vp).trace +
      (Rm * (currentBlock Vp Pp vp-currentBlock Vm Pm vm)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  abel



















end
end PartV6SpectralEventCurrent
