module
public import PartIVGramEnumerationV2
public import PartIVBranchColorV2
public import PartIVRank32SymmetryV2
@[expose] public section

/-! # IV.2 · The spatial–Pauli-character corner in the stationary sector algebra -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

private theorem allOrdered_plaquettes_commute_projector
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4)
    (h : ∀ p, Commute (stationaryPauliParentPlaquette V p) (E s s)) (a b : Fin 4) :
    Commute (boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (a, b))) (E s s) := by
  have hordered (a b : Fin 4) (hab : a < b) :
      Commute (boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (a, b))) (E s s) := by
    let p := orientedPlaquetteEquiv.symm ⟨(a, b), hab⟩
    have hp : (orientedPlaquetteEquiv p).1 = (a, b) :=
      congrArg Subtype.val (orientedPlaquetteEquiv.apply_symm_apply ⟨(a, b), hab⟩)
    have hW := h p
    rw [stationaryPauliParentPlaquette_eq] at hW
    change Commute (boundaryInPauliCoordinates
      (stationaryPlaquetteMatrix V (orientedPlaquetteEquiv p).1)) (E s s) at hW
    rwa [hp] at hW
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hordered a b hab
  · have hU := stationaryBoundaryFourWindow_unitary V hV a
    simp [stationaryPlaquetteMatrix, matrixPlaquette, mul_assoc, hU.2,
      boundaryInPauliCoordinates, adjointAction, windowPauliFrame_unitary.1]
  · rw [← show (stationaryPlaquetteMatrix V (b, a))ᴴ = stationaryPlaquetteMatrix V (a, b)
          from stationaryPlaquetteMatrix_star V (b, a), pauliCoordinates_adjoint]
    change _ * E s s = E s s * _
    have he := congrArg Matrix.conjTranspose (hordered b a hba).eq.symm
    simpa [Matrix.conjTranspose_mul, E] using he

/-- The Pauli permutations of the six comparisons carry any one common
branch projector to every other branch projector. -/
theorem stationaryPauliFaces_diagonal_of_commutes
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4)
    (h : ∀ p, Commute (stationaryPauliParentPlaquette V p) (E s s)) :
    ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a) := by
  intro p
  apply (commute_all_branchProjectors_iff_diagonal _).mp
  intro a
  have htransitive : ∀ s a : Fin 4, ∃ b : Fin 4, pauliProductLabel b s = a := by decide
  have hinvolutive : ∀ b c : Fin 4, pauliProductLabel b (pauliProductLabel b c) = c := by decide
  obtain ⟨b, hb⟩ := htransitive s a
  let μ := (orientedPlaquetteEquiv p).1.1
  let ν := (orientedPlaquetteEquiv p).1.2
  let K := boundaryInPauliCoordinates (boundaryWindowBranch b)
  let W := boundaryInPauliCoordinates
    (stationaryPlaquetteMatrix V (pauliProductLabel b μ, pauliProductLabel b ν))
  have hK : IsMatrixUnitary K := pauliCoordinateBranch_unitary b
  have hW : adjointAction K W = stationaryPauliParentPlaquette V p := by
    dsimp only [K, W]
    rw [← pauliCoordinates_action, stationaryPlaquetteMatrix_pauliConjugation,
      stationaryPauliParentPlaquette_eq]
    simp only [hinvolutive]
    rfl
  have he := congrArg (adjointAction K)
    (allOrdered_plaquettes_commute_projector V hV s h
      (pauliProductLabel b μ) (pauliProductLabel b ν)).eq
  change adjointAction K (W * E s s) = adjointAction K (E s s * W) at he
  rw [adjointAction_mul_of_unitary K _ _ hK, adjointAction_mul_of_unitary K _ _ hK,
    hW, show adjointAction K (E s s) = E a a by
      dsimp only [K]
      rw [pauliBranch_moves_matrixUnit, hb]] at he
  exact he

private theorem rootedRank32CornerMap_one (s : Fin 4) (hs : s ≠ 0) :
    rootedRank32CornerMap s 1 = E s s := by
  ext i j
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [rootedRank32CornerMap_apply_entry, pauliFourierCharacter,
        E, Matrix.one_apply, Matrix.single_apply]

private theorem act_identity (X : BoundaryMatrix) : act 1 X = X := by
  ext i j
  simp [act, vec]

set_option maxHeartbeats 3300000 in
/-- A minimal sector with the action of the spatial–Pauli-character
corner has zero defect on every face of a stationary unitary parent. -/
theorem stationaryGram_rootedRank32Sector_zeroDefect
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4) (hs : s ≠ 0)
    (P : BoundaryDefect) (hP : IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P)
    (hact : ∀ X, act P X = rootedRank32CornerMap s X) :
    ∀ p, P * stationaryOrientedDefect V p = 0 := by
  have hPone : act P 1 = E s s := (hact 1).trans (rootedRank32CornerMap_one s hs)
  have hcommutes (p : Fin 6) : Commute (stationaryPauliParentPlaquette V p) (E s s) := by
    let W := stationaryPauliParentPlaquette V p
    have hW : IsMatrixUnitary W := stationaryPauliFace_unitary V hV p
    have hcomm : Commute P (barredUnitary W) :=
      (stationaryGram_commutes_iff V hV P).mp hP.1.central (.inr (.inr p))
    have hact1 : act (barredUnitary W) 1 = 1 := by
      rw [barredUnitary_apply, adjointAction, mul_one, hW.2]
    have he : act (P * barredUnitary W) 1 = act (barredUnitary W * P) 1 :=
      congrArg (fun S : BoundaryDefect => act S 1) hcomm.eq
    rw [act_superoperator_mul, act_superoperator_mul, hact1, hPone,
      barredUnitary_apply, adjointAction] at he
    change W * E s s = E s s * W
    calc
      W * E s s = (W * E s s * Wᴴ) * W := by rw [mul_assoc, hW.1, mul_one]
      _ = E s s * W := congrArg (fun X : BoundaryMatrix => X * W) he.symm
  have hdiag := stationaryPauliFaces_diagonal_of_commutes V hV s hcommutes
  have hclass := hP
  rw [stationaryGramSectorAlgebra_diagonal V hV hdiag,
    diagonalTestMinimalSector_iff] at hclass
  obtain ⟨a, ha⟩ := hclass
  intro p
  have hblock := stationaryGramDiagonalDefectBlock V hV hdiag a p
  change P = stationaryGramDiagonalSector V a at ha
  rw [← ha] at hblock
  have hD : act (stationaryOrientedDefect V p) 1 = 0 := by
    have hWI : act (barredUnitary (stationaryPauliParentPlaquette V p)) 1 = 1 := by
      rw [barredUnitary_apply, adjointAction, mul_one, (stationaryPauliFace_unitary V hV p).2]
    ext i j
    have he := congrArg (fun X : BoundaryMatrix => X i j) (hWI.trans (act_identity 1).symm)
    change _ = (0 : BoundaryMatrix) i j
    simpa only [stationaryOrientedDefect, act, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.zero_apply, sub_eq_zero] using he
  have hscalar := congrArg (fun S : BoundaryDefect => act S (1 : BoundaryMatrix)) hblock
  rw [act_superoperator_mul, hD, act_smul_superoperator, hPone] at hscalar
  have hzero : act P 0 = 0 := by
    ext i j
    simp [act, show vec (0 : BoundaryMatrix) = 0 from rfl]
  rw [hzero] at hscalar
  have hs0 := congrArg (fun X : BoundaryMatrix => X s s) hscalar
  simp [E, Matrix.smul_apply] at hs0
  rw [hblock, hs0.symm, zero_smul]

theorem stationaryGram_no_retained_rootedRank32Sector
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4) (hs : s ≠ 0) :
    ¬ ∃ P : BoundaryDefect,
      IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P ∧
        (∀ X, act P X = rootedRank32CornerMap s X) ∧
        ∃ p, P * stationaryOrientedDefect V p ≠ 0 := by
  rintro ⟨P, hP, hact, p, hp⟩
  exact hp (stationaryGram_rootedRank32Sector_zeroDefect V hV s hs P hP hact p)

end
end BoundaryV2



