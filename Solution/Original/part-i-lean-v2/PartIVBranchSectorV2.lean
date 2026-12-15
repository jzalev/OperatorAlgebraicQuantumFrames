module
public import PartIVBranchColorV2
public import PartIVGramEnumerationV2
@[expose] public section

/-! The sector algebra of the full stationary family in each receiving basis. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Matrix

private theorem pauliCoordinateBranch_selfadjoint (μ : Fin 4) :
    (boundaryInPauliCoordinates (boundaryWindowBranch μ))ᴴ =
      boundaryInPauliCoordinates (boundaryWindowBranch μ) := by
  rw [← pauliCoordinates_adjoint, boundaryWindowBranch_selfadjoint]

/-- A branch change of coordinates carries each face to a face or its
reverse in the complete four-window family. -/
theorem stationaryPauliFace_recenter (V : BoundaryMatrix) (μ : Fin 4) (p : Fin 6) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    ∃ q : Fin 6, adjointAction K (stationaryPauliParentPlaquette V p) =
        stationaryPauliParentPlaquette V q ∨
      adjointAction K (stationaryPauliParentPlaquette V p) =
        (stationaryPauliParentPlaquette V q)ᴴ := by
  intro K
  let a := (orientedPlaquetteEquiv p).1.1
  let b := (orientedPlaquetteEquiv p).1.2
  let a' := pauliProductLabel μ a
  let b' := pauliProductLabel μ b
  have hab : a < b := (orientedPlaquetteEquiv p).2
  have hinv : ∀ μ a : Fin 4, pauliProductLabel μ (pauliProductLabel μ a) = a := by decide
  have hab' : a' ≠ b' := by
    intro h
    apply ne_of_lt hab
    simpa only [a', b', hinv] using congrArg (pauliProductLabel μ) h
  have horder (a b : Fin 4) (hab : a < b) :
      ∃ q : Fin 6, stationaryPauliParentPlaquette V q =
        boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (a, b)) := by
    let q := orientedPlaquetteEquiv.symm ⟨(a, b), hab⟩
    have hq : (orientedPlaquetteEquiv q).1 = (a, b) :=
      congrArg Subtype.val (orientedPlaquetteEquiv.apply_symm_apply ⟨(a, b), hab⟩)
    refine ⟨q, ?_⟩
    rw [stationaryPauliParentPlaquette_eq]
    change boundaryInPauliCoordinates
      (stationaryPlaquetteMatrix V (orientedPlaquetteEquiv q).1) = _
    rw [hq]
  have hface : adjointAction K (stationaryPauliParentPlaquette V p) =
      boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (a', b')) := by
    rw [stationaryPauliParentPlaquette_eq]
    change adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ))
      (boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (a, b))) = _
    rw [← pauliCoordinates_action, stationaryPlaquetteMatrix_pauliConjugation]
  rcases lt_or_gt_of_ne hab' with h | h
  · obtain ⟨q, hq⟩ := horder a' b' h
    exact ⟨q, Or.inl (hface.trans hq.symm)⟩
  · obtain ⟨q, hq⟩ := horder b' a' h
    refine ⟨q, Or.inr ?_⟩
    rw [hface, hq, ← pauliCoordinates_adjoint]
    exact congrArg boundaryInPauliCoordinates (stationaryPlaquetteMatrix_star V (b', a')).symm

def faceGramFromUnitary (W : BoundaryMatrix) : BoundaryMatrix :=
  (8 : ℂ) • (1 : BoundaryMatrix) - Matrix.trace Wᴴ • W - Matrix.trace W • Wᴴ

private theorem faceGramFromUnitary_reverse (W : BoundaryMatrix) :
    faceGramFromUnitary Wᴴ = faceGramFromUnitary W := by
  simp only [faceGramFromUnitary, Matrix.conjTranspose_conjTranspose]
  abel

theorem faceGramFromUnitary_reframe
    (F W : BoundaryMatrix) (hF : IsMatrixUnitary F) :
    adjointAction F (faceGramFromUnitary W) =
      faceGramFromUnitary (adjointAction F W) := by
  have hstar : (adjointAction F W)ᴴ = adjointAction F Wᴴ := by
    simp only [adjointAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  have htrace (X : BoundaryMatrix) : Matrix.trace (adjointAction F X) = Matrix.trace X := by
    rw [adjointAction, Matrix.trace_mul_comm (F * X) Fᴴ, ← mul_assoc, hF.1, one_mul]
  rw [faceGramFromUnitary, faceGramFromUnitary, hstar, htrace Wᴴ, htrace W]
  simp only [adjointAction, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hF.2]

private theorem signatureFrameConjugation_twoSided
    (F A B : BoundaryMatrix) (hF : IsMatrixUnitary F) :
    signatureFrameConjugation F hF (twoSided A B) =
      twoSided (adjointAction F A) (adjointAction F B) := by
  rw [signatureFrameConjugation_apply, barredUnitary_adjoint]
  simp only [barredUnitary, twoSided_mul, Matrix.conjTranspose_conjTranspose,
    adjointAction, mul_assoc]

private theorem signatureFrameConjugation_branch_involutive (μ : Fin 4) :
    Function.Involutive (signatureFrameConjugation
      (boundaryInPauliCoordinates (boundaryWindowBranch μ)) (pauliCoordinateBranch_unitary μ)) := by
  let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
  let G := barredUnitary K
  have hG : Gᴴ = G := by
    change (barredUnitary K)ᴴ = barredUnitary K
    rw [barredUnitary_adjoint, pauliCoordinateBranch_selfadjoint]
  have hunit : IsMatrixUnitary G := barredUnitary_unitary (pauliCoordinateBranch_unitary μ)
  have hGG : G * G = 1 := by
    calc
      G * G = G * Gᴴ := congrArg (fun U : BoundaryDefect => G * U) hG.symm
      _ = 1 := hunit.2
  intro X
  let φ := signatureFrameConjugation K (pauliCoordinateBranch_unitary μ)
  have hφ (Y : BoundaryDefect) : φ Y = G * Y * Gᴴ :=
    signatureFrameConjugation_apply K (pauliCoordinateBranch_unitary μ) Y
  change φ (φ X) = X
  rw [hφ, hφ]
  calc
    G * (G * X * Gᴴ) * Gᴴ = (G * G) * X * (G * G) := by
      rw [hG]
      simp only [mul_assoc]
    _ = X := by rw [hGG, one_mul, mul_one]

/-- All the actual Gram and plaquette actions are carried into the same
stationary sector algebra by every realized branch's change of basis. -/
theorem stationaryGramSectorAlgebra_recenter
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (μ : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    (stationaryGramSectorAlgebra V).map
      (signatureFrameConjugation K (pauliCoordinateBranch_unitary μ)).toStarAlgHom =
        stationaryGramSectorAlgebra V := by
  intro K
  let φ := signatureFrameConjugation K (pauliCoordinateBranch_unitary μ)
  have hgen (g : StationaryGramGenerator) :
      stationaryGramAction V g ∈ stationaryGramSectorAlgebra V :=
    StarAlgebra.mem_adjoin_of_mem ℂ ⟨g, rfl⟩
  have hgram (p : Fin 6) :
      ∃ q : Fin 6, adjointAction K (stationaryFaceGram V p) = stationaryFaceGram V q := by
    obtain ⟨q, hq⟩ := stationaryPauliFace_recenter V μ p
    refine ⟨q, ?_⟩
    rw [stationaryFaceGram_formula V hV p, stationaryFaceGram_formula V hV q]
    change adjointAction K (faceGramFromUnitary _) = faceGramFromUnitary _
    rw [faceGramFromUnitary_reframe K _ (pauliCoordinateBranch_unitary μ)]
    rcases hq with hq | hq
    · rw [hq]
    · rw [hq, faceGramFromUnitary_reverse]
  have hmem (g : StationaryGramGenerator) :
      φ (stationaryGramAction V g) ∈ stationaryGramSectorAlgebra V := by
    have h1 : adjointAction K 1 = 1 := by
      rw [adjointAction, mul_one, (pauliCoordinateBranch_unitary μ).2]
    rcases g with p | p | p
    · obtain ⟨q, hq⟩ := hgram p
      simpa only [φ, stationaryGramAction, signatureFrameConjugation_twoSided, hq, h1] using
        hgen (.inl q)
    · obtain ⟨q, hq⟩ := hgram p
      simpa only [φ, stationaryGramAction, signatureFrameConjugation_twoSided, hq, h1] using
        hgen (.inr (.inl q))
    · obtain ⟨q, hq⟩ := stationaryPauliFace_recenter V μ p
      change signatureFrameConjugation K _ (barredUnitary (stationaryPauliParentPlaquette V p)) ∈ _
      rw [signatureFrameConjugation_plaquette]
      rcases hq with hq | hq
      · rw [hq]
        exact hgen (.inr (.inr q))
      · rw [hq, ← barredUnitary_adjoint]
        have hqmem : barredUnitary (stationaryPauliParentPlaquette V q) ∈
            stationaryGramSectorAlgebra V := hgen (.inr (.inr q))
        have hs : star (barredUnitary (stationaryPauliParentPlaquette V q)) ∈
            stationaryGramSectorAlgebra V := star_mem hqmem
        simpa only [Matrix.star_eq_conjTranspose] using hs
  have hle : (stationaryGramSectorAlgebra V).map φ.toStarAlgHom ≤
      stationaryGramSectorAlgebra V := by
    change (StarAlgebra.adjoin ℂ (Set.range (stationaryGramAction V))).map φ.toStarAlgHom ≤ _
    rw [StarAlgHom.map_adjoin]
    apply StarAlgebra.adjoin_le
    rintro X ⟨_, ⟨g, rfl⟩, rfl⟩
    exact hmem g
  apply le_antisymm hle
  intro X hX
  exact ⟨φ X, hle ⟨X, hX, rfl⟩, signatureFrameConjugation_branch_involutive μ X⟩

/-- Minimal central sectors of the full family are transported by the
actual branch change of basis. -/
theorem stationaryGramMinimalSector_recenter_iff
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (μ : Fin 4) (P : BoundaryDefect) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V)
      (signatureFrameConjugation K (pauliCoordinateBranch_unitary μ) P) ↔
      IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P := by
  intro K
  let φ := signatureFrameConjugation K (pauliCoordinateBranch_unitary μ)
  let A := stationaryGramSectorAlgebra V
  have hinv : Function.Involutive φ := signatureFrameConjugation_branch_involutive μ
  have hA : A.map φ.toStarAlgHom = A := stationaryGramSectorAlgebra_recenter V hV μ
  have hmem (X : BoundaryDefect) (hX : X ∈ A) : φ X ∈ A := by
    rw [← hA]
    exact ⟨X, hX, rfl⟩
  have hcentral (Q : BoundaryDefect) (hQ : IsCentralSectorProjection A Q) :
      IsCentralSectorProjection A (φ Q) := by
    refine ⟨hmem Q hQ.mem, ?_, ?_, ?_, ?_⟩
    · have hs : φ Qᴴ = (φ Q)ᴴ := map_star φ Q
      exact hs.symm.trans (congrArg φ hQ.selfadjoint)
    · simpa only [map_mul] using congrArg φ hQ.idempotent
    · intro h
      exact hQ.nonzero (φ.injective (h.trans (map_zero φ).symm))
    · intro X hX
      change φ Q * X = X * φ Q
      simpa only [map_mul, hinv X] using congrArg φ (hQ.central (φ X) (hmem X hX)).eq
  have hminimal (Q : BoundaryDefect) (hQ : IsMinimalCentralSectorProjection A Q) :
      IsMinimalCentralSectorProjection A (φ Q) := by
    refine ⟨hcentral Q hQ.1, fun R hR hRQ => ?_⟩
    have hpre : φ R * Q = φ R := by
      simpa only [map_mul, hinv Q] using congrArg φ hRQ
    simpa only [hinv R] using congrArg φ (hQ.2 (φ R) (hcentral R hR) hpre)
  change IsMinimalCentralSectorProjection A (φ P) ↔ IsMinimalCentralSectorProjection A P
  exact ⟨fun h => hinv P ▸ hminimal (φ P) h, hminimal P⟩

theorem stationaryGramRetainedSector_recenter_iff
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (μ : Fin 4) (P : BoundaryDefect) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    let Q := signatureFrameConjugation K (pauliCoordinateBranch_unitary μ) P
    (IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) Q ∧
      ∃ p, Q * stationaryOrientedDefect V p ≠ 0) ↔
    (IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P ∧
      ∃ p, P * stationaryOrientedDefect V p ≠ 0) := by
  intro K Q
  let φ := signatureFrameConjugation K (pauliCoordinateBranch_unitary μ)
  let A := stationaryGramSectorAlgebra V
  have hinv : Function.Involutive φ := signatureFrameConjugation_branch_involutive μ
  have hminimal (P' : BoundaryDefect) :
      IsMinimalCentralSectorProjection A (φ P') ↔ IsMinimalCentralSectorProjection A P' :=
    stationaryGramMinimalSector_recenter_iff V hV μ P'
  have hmove (P' : BoundaryDefect)
      (hP : IsMinimalCentralSectorProjection A P' ∧ ∃ p, P' * stationaryOrientedDefect V p ≠ 0) :
      IsMinimalCentralSectorProjection A (φ P') ∧ ∃ q, φ P' * stationaryOrientedDefect V q ≠ 0 := by
    obtain ⟨hP, p, hp⟩ := hP
    have hQ := (hminimal P').mpr hP
    obtain ⟨q, hq⟩ := stationaryPauliFace_recenter V μ p
    refine ⟨hQ, q, fun hz => hp (φ.injective ?_)⟩
    have he : φ (stationaryOrientedDefect V p) =
        barredUnitary (adjointAction K (stationaryPauliParentPlaquette V p)) - 1 := by
      simp only [φ, stationaryOrientedDefect, map_sub, map_one,
        signatureFrameConjugation_plaquette]
    have hzero : φ (P' * stationaryOrientedDefect V p) = 0 := by
      rw [map_mul, he]
      rcases hq with hq | hq
      · rw [hq]
        exact hz
      · rw [hq, ← barredUnitary_adjoint]
        have hdef :
            (barredUnitary (stationaryPauliParentPlaquette V q))ᴴ - 1 =
              (stationaryOrientedDefect V q)ᴴ := by
          rw [stationaryOrientedDefect, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
        rw [hdef]
        have hG : barredUnitary (stationaryPauliParentPlaquette V q) ∈ A :=
          StarAlgebra.mem_adjoin_of_mem ℂ ⟨.inr (.inr q), rfl⟩
        have hD : stationaryOrientedDefect V q ∈ A := sub_mem hG A.one_mem
        have hr : stationaryOrientedDefect V q * φ P' = 0 :=
          (hQ.1.central _ hD).eq.symm.trans hz
        simpa only [Matrix.conjTranspose_mul, hQ.1.selfadjoint, Matrix.conjTranspose_zero]
          using congrArg Matrix.conjTranspose hr
    exact hzero.trans (map_zero φ).symm
  change (IsMinimalCentralSectorProjection A (φ P) ∧ _) ↔
    (IsMinimalCentralSectorProjection A P ∧ _)
  exact ⟨fun h => hinv P ▸ hmove (φ P) h, hmove P⟩

end
end BoundaryV2





