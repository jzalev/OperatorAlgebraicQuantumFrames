module
public import PartIVBranchColorV2
public import PartIVEnumerationV2
public import PartIVGeneralSectorQuadraticV2
@[expose] public section

/-! The ordered quadratic and its square root on the Bures-selected spatial
support of each realized branch. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

def stationaryBranchSpatialRestriction (μ : Fin 4) (A : BoundaryMatrix) : Operator (Fin 3) :=
  stationarySpatialRestriction
    (adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ)) A)

theorem stationaryBranchSpatialRestriction_posSemidef (μ : Fin 4) (A : BoundaryMatrix)
    (hA : A.PosSemidef) : (stationaryBranchSpatialRestriction μ A).PosSemidef :=
  (hA.mul_mul_conjTranspose_same
    (boundaryInPauliCoordinates (boundaryWindowBranch μ))).submatrix Fin.succ

private theorem spatialCorner_restriction (X : BoundaryMatrix) :
    stationarySpatialRestriction
      ((1 - rootedTemporalProjector) * X * (1 - rootedTemporalProjector)) =
      stationarySpatialRestriction X := by
  rw [← rootedTemporalProjector_add_rootedSpatialProjector, add_sub_cancel_left]
  ext i j
  change (rootedSpatialProjector * X * rootedSpatialProjector) i.succ j.succ = X i.succ j.succ
  simp [rootedSpatialProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Compression to the spatial support is performed using the final
support of the actual polar selected by the outcome. -/
theorem stationaryBranchSpatialRestriction_bures
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0)
    (A : BoundaryMatrix) :
    let T := boundaryInPauliCoordinates
      (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ))
    stationaryBranchSpatialRestriction μ ((1 - T) * A * (1 - T)) =
      stationaryBranchSpatialRestriction μ A := by
  intro T
  let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
  have hK : IsMatrixUnitary K := pauliCoordinateBranch_unitary μ
  have hT : adjointAction K T = rootedTemporalProjector :=
    pauliBures_recenteredTemporalProjector W μ hW hμ
  have hQ : adjointAction K (1 - T) = 1 - rootedTemporalProjector := by
    rw [← hT]
    simp only [adjointAction, Matrix.mul_sub, Matrix.sub_mul, mul_one, hK.2]
  change stationarySpatialRestriction (adjointAction K ((1 - T) * A * (1 - T))) = _
  rw [adjointAction_mul_of_unitary K _ _ hK, adjointAction_mul_of_unitary K _ _ hK, hQ]
  exact spatialCorner_restriction (adjointAction K A)

def stationaryBranchSpatialQuadratic (V : BoundaryMatrix) (P : BoundaryDefect) (μ : Fin 4) :
    Operator (Fin 3) :=
  stationaryBranchSpatialRestriction μ (quadraticDefectMatrix (stationaryGeneralSectorDefectSample V P))

theorem stationaryBranchSpatialQuadratic_posSemidef (V : BoundaryMatrix)
    (P : BoundaryDefect) (μ : Fin 4) :
    (stationaryBranchSpatialQuadratic V P μ).PosSemidef :=
  stationaryBranchSpatialRestriction_posSemidef μ _
    (quadraticDefectMatrix_posSemidef (stationaryGeneralSectorDefectSample V P))

theorem stationaryBranchOrderedQuadratic_bures
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect)
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    let T := boundaryInPauliCoordinates
      (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ))
    stationaryBranchSpatialRestriction μ
      ((1 - T) * quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P) * (1 - T)) =
        stationaryBranchSpatialQuadratic V P μ := by
  intro T
  change stationaryBranchSpatialRestriction μ
     ((1 - T) * quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P) * (1 - T)) =
      stationaryBranchSpatialRestriction μ (quadraticDefectMatrix (stationaryGeneralSectorDefectSample V P))
  rw [stationaryBranchSpatialRestriction_bures W μ hW hμ,
    stationaryGeneralSectorOrderedQuadratic_eq_defect V hV P]

theorem stationaryBranchOrderedRestMomentum_eq_sum
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect)
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    let T := boundaryInPauliCoordinates
      (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ))
    let A := stationaryBranchSpatialRestriction μ
      ((1 - T) * quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P) * (1 - T))
    let hA : A.PosSemidef :=
      (congrArg (fun X : Operator (Fin 3) => X.PosSemidef)
        (stationaryBranchOrderedQuadratic_bures V hV P W μ hW hμ)).mpr
        (stationaryBranchSpatialQuadratic_posSemidef V P μ)
    let hQ := (stationaryBranchSpatialQuadratic_posSemidef V P μ).isHermitian
    spectralRestMomentum A hA =
      ∑ lambda ∈ Finset.univ.image hQ.eigenvalues,
        (Real.sqrt lambda : ℂ) • hermitianSpectralProjector hQ lambda := by
  intro T A hA hQ
  have h := stationaryBranchOrderedQuadratic_bures V hV P W μ hW hμ
  change A = stationaryBranchSpatialQuadratic V P μ at h
  have hcongr {X Y : Operator (Fin 3)} (heq : X = Y) (hx : X.PosSemidef)
      (hy : Y.PosSemidef) : spectralRestMomentum X hx = spectralRestMomentum Y hy := by
    subst Y
    rfl
  exact (hcongr h hA (stationaryBranchSpatialQuadratic_posSemidef V P μ)).trans
    (spectralRestMomentum_eq_sum _ _)

private theorem pauliLabel_involutive : ∀ μ a : Fin 4,
    pauliProductLabel μ (pauliProductLabel μ a) = a := by decide

private def pauliFaceRelabel (μ : Fin 4) (p : OrientedPlaquetteIndex) : OrientedPlaquetteIndex :=
  let a := pauliProductLabel μ p.1.1
  let b := pauliProductLabel μ p.1.2
  if h : a < b then ⟨(a, b), h⟩
  else ⟨(b, a), by
    apply lt_of_le_of_ne (le_of_not_gt h)
    intro eq
    have eq' := congrArg (pauliProductLabel μ) eq
    simp only [a, b, pauliLabel_involutive] at eq'
    exact (ne_of_gt p.2) eq'⟩

private theorem pauliFaceRelabel_involutive (μ : Fin 4) (p : OrientedPlaquetteIndex) :
    pauliFaceRelabel μ (pauliFaceRelabel μ p) = p := by
  have h : ∀ μ (n : Fin 6),
      pauliFaceRelabel μ (pauliFaceRelabel μ (orientedPlaquetteOfFin n)) =
        orientedPlaquetteOfFin n := by decide
  obtain ⟨n, rfl⟩ := orientedPlaquetteOfFin_bijective.surjective p
  exact h μ n

private def pauliFacePermutation (μ : Fin 4) : Fin 6 ≃ Fin 6 :=
  (orientedPlaquetteEquiv.trans
    ⟨pauliFaceRelabel μ, pauliFaceRelabel μ, pauliFaceRelabel_involutive μ,
      pauliFaceRelabel_involutive μ⟩).trans orientedPlaquetteEquiv.symm

private def orderedFaceOperator (V : BoundaryMatrix) (P : BoundaryDefect) (a b : Fin 4) :
    BoundaryDefect :=
  let A := stationaryPauliFourWindow V a
  let B := stationaryPauliFourWindow V b
  P * (barredUnitary (A * B) - barredUnitary (B * A))

private def faceQuadratic (S : BoundaryDefect) : BoundaryMatrix :=
  quadraticDefectMatrix (fun a : Fin 4 × Fin 4 => act S (standardBoundaryMatrixUnit a))

private theorem faceQuadratic_neg (S : BoundaryDefect) : faceQuadratic (-S) = faceQuadratic S := by
  have h (X : BoundaryMatrix) : act (-S) X = -act S X := by
    ext i j
    change ((-S) *ᵥ vec X) (i, j) = -(S *ᵥ vec X) (i, j)
    rw [Matrix.neg_mulVec, Pi.neg_apply]
  simp [faceQuadratic, quadraticDefectMatrix, h, Matrix.conjTranspose_neg]

private theorem faceQuadratic_reframe (K : BoundaryMatrix) (hK : IsMatrixUnitary K)
    (S : BoundaryDefect) :
    faceQuadratic (adjointAction (barredUnitary K) S) = adjointAction K (faceQuadratic S) := by
  have hG := barredUnitary_unitary hK
  have hRight := matrixUnit_quadratic_comp_unitary (barredUnitary K * S)
    (barredUnitary K)ᴴ (isMatrixUnitary_adjoint hG)
  have hact (X : BoundaryMatrix) :
      act (barredUnitary K * S) X = adjointAction K (act S X) := by
    rw [← barredUnitary_apply]
    ext i j
    change ((barredUnitary K * S) *ᵥ vec X) (i, j) =
      (barredUnitary K *ᵥ vec (act S X)) (i, j)
    rw [vec_act, Matrix.mulVec_mulVec]
  have hstar (X : BoundaryMatrix) : (adjointAction K X)ᴴ = adjointAction K Xᴴ := by
    simp [adjointAction, Matrix.conjTranspose_mul, mul_assoc]
  calc
    _ = faceQuadratic (barredUnitary K * S) := by
      simpa only [faceQuadratic, adjointAction, standardBoundaryMatrixUnit, E] using hRight
    _ = _ := by
      simp only [faceQuadratic, quadraticDefectMatrix, hact, hstar,
        ← adjointAction_mul_of_unitary _ _ _ hK]
      simp only [adjointAction, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul]

private theorem orderedFace_reframe (V : BoundaryMatrix) (P : BoundaryDefect) (μ a b : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    let G := barredUnitary K
    adjointAction G (orderedFaceOperator V P a b) =
      orderedFaceOperator V (adjointAction G P) (pauliProductLabel μ a) (pauliProductLabel μ b) := by
  intro K G
  have hK : IsMatrixUnitary K := pauliCoordinateBranch_unitary μ
  have hG : IsMatrixUnitary G := barredUnitary_unitary hK
  have hchild (a : Fin 4) :
      adjointAction K (stationaryPauliFourWindow V a) =
        stationaryPauliFourWindow V (pauliProductLabel μ a) := by
    change adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ))
      (boundaryInPauliCoordinates (stationaryBoundaryFourWindow V a)) = _
    rw [← pauliCoordinates_action, stationaryBoundaryFourWindow_pauliConjugation]
    rfl
  have hbar (W : BoundaryMatrix) :
      adjointAction G (barredUnitary W) = barredUnitary (adjointAction K W) := by
    simp only [G, adjointAction, barredUnitary_adjoint, barredUnitary_mul]
  have hmul (X Y : BoundaryDefect) :
      adjointAction G (X * Y) = adjointAction G X * adjointAction G Y := by
    simp only [adjointAction, mul_assoc]
    rw [← mul_assoc Gᴴ G, hG.1, one_mul]
  have hsub (X Y : BoundaryDefect) :
      adjointAction G (X - Y) = adjointAction G X - adjointAction G Y := by
    simp only [adjointAction, Matrix.mul_sub, Matrix.sub_mul]
  simp only [orderedFaceOperator, hmul, hsub, hbar, adjointAction_mul_of_unitary _ _ _ hK, hchild]

private theorem orderedFaceQuadratic_relabel (V : BoundaryMatrix) (P : BoundaryDefect)
    (μ : Fin 4) (n : Fin 6) :
    let a := pauliProductLabel μ (orientedPlaquetteEquiv n).1.1
    let b := pauliProductLabel μ (orientedPlaquetteEquiv n).1.2
    let q := orientedPlaquetteEquiv (pauliFacePermutation μ n)
    faceQuadratic (orderedFaceOperator V P a b) =
      faceQuadratic (orderedFaceOperator V P q.1.1 q.1.2) := by
  intro a b q
  have hq : q = pauliFaceRelabel μ (orientedPlaquetteEquiv n) := by
    simp [q, pauliFacePermutation, Equiv.trans_apply]
  rw [hq]
  by_cases h : a < b
  · have hpair : pauliFaceRelabel μ (orientedPlaquetteEquiv n) = ⟨(a, b), h⟩ :=
      dite_eq_left h
    rw [hpair]
  · have hab : b < a := by
      apply lt_of_le_of_ne (le_of_not_gt h)
      intro eq
      have eq' := congrArg (pauliProductLabel μ) eq
      simp only [a, b, pauliLabel_involutive] at eq'
      exact (ne_of_gt (orientedPlaquetteEquiv n).2) eq'
    have hpair : pauliFaceRelabel μ (orientedPlaquetteEquiv n) = ⟨(b, a), hab⟩ :=
      dite_eq_right h
    have hneg : orderedFaceOperator V P b a = -orderedFaceOperator V P a b := by
      simp only [orderedFaceOperator, Matrix.mul_sub, neg_sub]
    rw [hpair]
    change _ = faceQuadratic (orderedFaceOperator V P b a)
    rw [hneg, faceQuadratic_neg]

private theorem stationaryOrderedQuadratic_sum (V : BoundaryMatrix) (P : BoundaryDefect) :
    quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P) =
      ∑ n : Fin 6, faceQuadratic (orderedFaceOperator V P
        (orientedPlaquetteEquiv n).1.1 (orientedPlaquetteEquiv n).1.2) := by
  rw [quadraticDefectMatrix, Fintype.sum_prod_type]
  rfl

private theorem stationaryOrderedQuadratic_recenter (V : BoundaryMatrix)
    (P : BoundaryDefect) (μ : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    let P' := adjointAction (barredUnitary K) P
    adjointAction K (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P)) =
      quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P') := by
  intro K P'
  have hK : IsMatrixUnitary K := pauliCoordinateBranch_unitary μ
  let x (n : Fin 6) := orderedFaceOperator V P
    (orientedPlaquetteEquiv n).1.1 (orientedPlaquetteEquiv n).1.2
  let y (n : Fin 6) := faceQuadratic (orderedFaceOperator V P'
    (orientedPlaquetteEquiv n).1.1 (orientedPlaquetteEquiv n).1.2)
  calc
    _ = adjointAction K (∑ n, faceQuadratic (x n)) :=
      congrArg (adjointAction K) (stationaryOrderedQuadratic_sum V P)
    _ = ∑ n, adjointAction K (faceQuadratic (x n)) := by
      simp only [adjointAction, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ n, y (pauliFacePermutation μ n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      calc
        _ = faceQuadratic (adjointAction (barredUnitary K) (x n)) :=
          (faceQuadratic_reframe K hK (x n)).symm
        _ = faceQuadratic (orderedFaceOperator V P'
            (pauliProductLabel μ (orientedPlaquetteEquiv n).1.1)
            (pauliProductLabel μ (orientedPlaquetteEquiv n).1.2)) :=
          congrArg faceQuadratic (orderedFace_reframe V P μ
            (orientedPlaquetteEquiv n).1.1 (orientedPlaquetteEquiv n).1.2)
        _ = _ := orderedFaceQuadratic_relabel V P' μ n
    _ = ∑ n, y n := Equiv.sum_comp (pauliFacePermutation μ) y
    _ = _ := (stationaryOrderedQuadratic_sum V P').symm

/-- Recentring a realized Pauli branch permutes the six faces. Reversing
one face changes the sign of its ordered sample and leaves its quadratic
contribution intact. The resulting spatial matrix is computed in the
receiving Pauli coordinates with the transported sector projector. -/
theorem stationaryBranchSpatialQuadratic_recenter (V : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (P : BoundaryDefect) (μ : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    stationaryBranchSpatialQuadratic V P μ =
      stationaryGeneralSectorSpatialQuadratic V (adjointAction (barredUnitary K) P) := by
  intro K
  let P' := adjointAction (barredUnitary K) P
  calc
    _ = stationarySpatialRestriction
        (adjointAction K (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P))) :=
      congrArg (fun A => stationarySpatialRestriction (adjointAction K A))
        (stationaryGeneralSectorOrderedQuadratic_eq_defect V hV P).symm
    _ = stationarySpatialRestriction
        (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P')) :=
      congrArg stationarySpatialRestriction (stationaryOrderedQuadratic_recenter V P μ)
    _ = _ := congrArg stationarySpatialRestriction
      (stationaryGeneralSectorOrderedQuadratic_eq_defect V hV P')

/-- The same sector has the same positive square root in the two
descriptions of the recentered window. -/
theorem stationaryBranchRestMomentum_recenter (V : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (P : BoundaryDefect) (μ : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    spectralRestMomentum (stationaryBranchSpatialQuadratic V P μ)
        (stationaryBranchSpatialQuadratic_posSemidef V P μ) =
      stationaryGeneralSectorRestMomentum V (adjointAction (barredUnitary K) P) := by
  intro K
  have hcongr {A B : Operator (Fin 3)} (hA : A.PosSemidef) (hB : B.PosSemidef)
      (h : A = B) : spectralRestMomentum A hA = spectralRestMomentum B hB := by
    subst B
    rfl
  exact hcongr _ _ (stationaryBranchSpatialQuadratic_recenter V hV P μ)

end
end BoundaryV2






