module
public import PartIVForcesV2
public import PartIVStationaryAlternativesV2
@[expose] public section

/-!
# IV.5 · The realized hop and its receiving frame

The comparison on the complete dilation transports record and density
support. The defect sectors computed from a receiving frame's own four
departures also depend on the direction attached to that receiving parent.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

section Occupation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem ClosedGlobalSnapshot.unitaryUpdate_globalDensity
    (s : ClosedGlobalSnapshot ι κ) (R : Operator (ι × κ)) (hR : IsMatrixUnitary R) :
    (s.unitaryUpdate R hR).globalDensity = adjointAction R s.globalDensity := by
  change Matrix.vecMulVec (R *ᵥ s.amplitude) (star (R *ᵥ s.amplitude)) =
    R * Matrix.vecMulVec s.amplitude (star s.amplitude) * Rᴴ
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- A unitary carries the range of the density matrix, including a mixed
density matrix, onto the range of its transported density matrix. -/
theorem adjointAction_densityRange
    (R rho : Operator ι) (hR : IsMatrixUnitary R) :
    LinearMap.range (adjointAction R rho).mulVecLin =
      (LinearMap.range rho.mulVecLin).map R.mulVecLin := by
  have hsurj : Function.Surjective Rᴴ.mulVecLin := by
    intro v
    refine ⟨R *ᵥ v, ?_⟩
    change Rᴴ *ᵥ (R *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec]
  have htop : LinearMap.range Rᴴ.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [adjointAction, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc,
    LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ htop]

theorem ClosedGlobalSnapshot.stationaryHop_densityRange
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k) (mu : Fin 4)
    (s : ClosedGlobalSnapshot (FrameIndex k × FrameIndex k) WindowIndex) :
    let R := actualBoundaryRelative (stationaryRefinementFrames F) k w mu
    ∃ hR : IsMatrixUnitary R,
      LinearMap.range (s.unitaryUpdate R hR).globalDensity.mulVecLin =
        (LinearMap.range s.globalDensity.mulVecLin).map R.mulVecLin := by
  intro R
  have hR : IsMatrixUnitary R := by
    dsimp only [R]
    rw [stationaryRefinement_actualRelative]
    exact boundaryPrefix_unitary (derivedChildWindow_unitary F k w mu)
  exact ⟨hR, by rw [ClosedGlobalSnapshot.unitaryUpdate_globalDensity, adjointAction_densityRange _ _ hR]⟩

end Occupation

/-- The incoming record after selecting the realized branch has precisely
the receiving suffix as its free index. -/
def realizedBranchRecord (depth : ℕ) (mu : Fin 4) :
    {record : Fin 4 × Word depth // record.1 = mu} ≃ Word depth where
  toFun record := record.1.2
  invFun eta := ⟨(mu, eta), rfl⟩
  left_inv := by rintro ⟨⟨nu, eta⟩, rfl⟩; rfl
  right_inv := fun _ => rfl

/-- On the identified suffix records, the full adjoint comparison is
unitary, fixes the event projector, and carries the range of the density
compressed to that event, even when the density is mixed. -/
theorem stationaryHop_fullEventComparison
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k) (mu : Fin 4)
    (depth : ℕ) (data : PauliFourierAmplitude depth) :
    let R := actualBoundaryRelative (stationaryRefinementFrames F) k w mu
    let U := Matrix.blockDiagonal (fun _ : Word depth => barredUnitary R)
    let P := Matrix.diagonal (fun i => eventIndicator {0}
      (pauliFourierEventPosition depth data i.2))
    IsMatrixUnitary U ∧ P * U = U * P ∧
      ∀ rho, LinearMap.range (P * adjointAction U rho * P).mulVecLin =
        (LinearMap.range (P * rho * P).mulVecLin).map U.mulVecLin := by
  intro R U P
  have hR : IsMatrixUnitary R := by
    dsimp only [R]
    rw [stationaryRefinement_actualRelative]
    exact boundaryPrefix_unitary (derivedChildWindow_unitary F k w mu)
  have hU := barredUnitary_unitary hR
  have hUunitary : IsMatrixUnitary U := by
    constructor
    · dsimp only [U]
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      simp only [hU.1]
      exact Matrix.blockDiagonal_one
    · dsimp only [U]
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      simp only [hU.2]
      exact Matrix.blockDiagonal_one
  have hPU : P * U = U * P := by
    ext ⟨i, eta⟩ ⟨j, xi⟩
    by_cases h : eta = xi
    · subst xi
      simp [P, U, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · simp [P, U, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.blockDiagonal_apply, h]
  refine ⟨hUunitary, hPU, ?_⟩
  intro rho
  have hP : Pᴴ = P := by
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : pauliFourierEventPosition depth data i.2 = 0 <;>
      simp [eventIndicator, h]
  have hUP : Uᴴ * P = P * Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hPU
  have hevent : P * adjointAction U rho * P = adjointAction U (P * rho * P) := by
    unfold adjointAction
    calc
      _ = (P * U) * rho * (Uᴴ * P) := by simp only [mul_assoc]
      _ = _ := by rw [hPU, hUP]; simp only [mul_assoc]
  rw [hevent, adjointAction_densityRange _ _ hUunitary]


/-- On each matched suffix the incoming transport includes exactly the
realized hop. The signed incident change is the difference of the two
occupation observables in their common leaf frame, represented at the
incoming root and restricted to the hop-zero event. -/
theorem stationaryHop_matchedIncident_change
    (F : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4)
    (depth : ℕ) (amplitude : PauliFourierAmplitude depth)
    (incidentMinus incidentPlus : Word depth → Superoperator ((FrameIndex k × FrameIndex k) × WindowIndex)) :
    let U := Matrix.blockDiagonal (fun _ : Word depth =>
      barredUnitary (actualBoundaryRelative (stationaryRefinementFrames F) k j mu))
    let Tminus := fun eta =>
      barredUnitary (boundaryPrefix (ι := FrameIndex k × FrameIndex k)
        (sharedRootWindowTransport F k j (1 + depth) (futureLeaf 1 depth ((), mu) eta)))
    let Tplus := fun eta =>
      barredUnitary (boundaryPrefix (ι := FrameIndex k × FrameIndex k)
        (sharedRootWindowTransport F (k + 1) (j, mu) depth eta))
    let f₀ := fun eta => eventIndicator {0} (pauliFourierEventPosition depth amplitude eta)
    transportedMomentumChange U
      (Matrix.blockDiagonal (fun eta => f₀ eta • adjointAction (Tminus eta)ᴴ (incidentMinus eta)))
      (Matrix.blockDiagonal (fun eta => f₀ eta • adjointAction (Tplus eta)ᴴ (incidentPlus eta))) =
      Matrix.blockDiagonal (fun eta => f₀ eta •
        adjointAction (Tminus eta)ᴴ (incidentPlus eta - incidentMinus eta)) := by
  intro U Tminus Tplus f₀
  have hT (eta : Word depth) : Tminus eta = Tplus eta *
      barredUnitary (actualBoundaryRelative (stationaryRefinementFrames F) k j mu) := by
    dsimp only [Tminus, Tplus]
    rw [sharedRootWindowTransport_first_step, stationaryRefinement_actualRelative,
      barredUnitary_mul, boundaryPrefix_mul]
  rw [transportedMomentumChange]
  dsimp only [U]
  simp only [adjointAction, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_sub]
  apply congrArg Matrix.blockDiagonal
  funext eta
  simp only [Pi.sub_apply]
  rw [hT eta]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, smul_sub, mul_assoc]

section ParentChoices

/-- Change only the direction at the specified parent, preserving the
unitarity requirement on every value of the family. -/
def WindowUnitaryFamily.withParent
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k)
    (V : WindowOperator) (hV : IsMatrixUnitary V) : WindowUnitaryFamily where
  value n q := if h : n = k then
    if cast (congrArg Word h) q = w then V else F.value n q
    else F.value n q
  unitary n q := by
    split
    · split
      · exact hV
      · exact F.unitary n q
    · exact F.unitary n q

@[simp] theorem WindowUnitaryFamily.withParent_same
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k)
    (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (F.withParent k w V hV).value k w = V := by
  simp [WindowUnitaryFamily.withParent]

theorem WindowUnitaryFamily.withParent_otherGrade
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k)
    (V : WindowOperator) (hV : IsMatrixUnitary V)
    (n : ℕ) (q : Word n) (h : n ≠ k) :
    (F.withParent k w V hV).value n q = F.value n q := by
  simp [WindowUnitaryFamily.withParent, h]

/-- A frame at grade k depends only on the parents used before that grade. -/
theorem stationaryRefinementFrames_eq_of_earlierParents
    (F G : WindowUnitaryFamily) (k : ℕ)
    (h : ∀ n < k, ∀ q, F.value n q = G.value n q) :
    ∀ w, stationaryRefinementFrames F k w = stationaryRefinementFrames G k w := by
  induction k with
  | zero =>
    intro w
    rfl
  | succ k ih =>
    rintro ⟨w, mu⟩
    have hframe := ih (fun n hn => h n (Nat.lt_succ_of_lt hn)) w
    have hchild : derivedChildWindow F k w mu = derivedChildWindow G k w mu := by
      simp only [derivedChildWindow, h k (Nat.lt_succ_self k) w]
    simp only [stationaryRefinementFrames, hframe, hchild]
    cases k with
    | zero => rfl
    | succ n =>
      obtain ⟨q, nu⟩ := w
      simp only [alignByPrescribedWindow, derivedChildWindow,
        h n (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) q]

/-- Updating the receiving parent's direction leaves every frame through the
realized hop and all four of that hop's window restrictions intact. -/
theorem stationaryHop_nextParent_change
    (F : WindowUnitaryFamily) (k : ℕ) (w : Word k) (mu : Fin 4)
    (V : WindowOperator) (hV : IsMatrixUnitary V) :
    let G := F.withParent (k + 1) (w, mu) V hV
    (∀ n ≤ k + 1, ∀ q,
        stationaryRefinementFrames F n q = stationaryRefinementFrames G n q) ∧
      (∀ nu, actualBoundaryRelative (stationaryRefinementFrames F) k w nu =
        actualBoundaryRelative (stationaryRefinementFrames G) k w nu) ∧
      G.value (k + 1) (w, mu) = V := by
  intro G
  have hagree (n : ℕ) (hn : n < k + 1) (q : Word n) :
      F.value n q = G.value n q :=
    (F.withParent_otherGrade _ _ _ _ _ _ (ne_of_lt hn)).symm
  refine ⟨?_, ?_, F.withParent_same _ _ _ _⟩
  · intro n hn
    exact stationaryRefinementFrames_eq_of_earlierParents F G n fun t ht =>
      hagree t (lt_of_lt_of_le ht hn)
  · intro nu
    simp only [stationaryFourWindow_actualRelative, hagree k (Nat.lt_succ_self k) w]

theorem windowToBoundary_symm_unitary (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    IsMatrixUnitary (windowToBoundary.symm V) := by
  constructor
  · simpa [windowToBoundary, Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary.symm hV.1
  · simpa [windowToBoundary, Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary.symm hV.2

theorem stationaryPauliDefect_one_eq_zero (p : Fin 4 × Fin 4) :
    stationaryPauliDefect (1 : BoundaryMatrix) p = 0 := by
  have hW (mu : Fin 4) : stationaryPauliFourWindow (1 : BoundaryMatrix) mu = 1 := by
    change adjointAction windowPauliFrameᴴ (stationaryBoundaryFourWindow 1 mu) = 1
    rw [stationaryBoundaryFourWindow_one]
    simp [adjointAction, (windowPauliFrame_unitary).1]
  simp [stationaryPauliDefect, oneWindowDefect, actionNonclosureMatrix,
    actionPlaquetteMatrix, hW, barredUnitary_one, matrixPlaquette]

theorem stationaryPauliDefect_one_bimodule :
    completeDefectBimodule (stationaryPauliDefect (1 : BoundaryMatrix)) = ⊥ := by
  have hseed : defectSeed (stationaryPauliDefect (1 : BoundaryMatrix)) = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [defectSeed, Submodule.span_le]
    rintro X ⟨p, Y, rfl⟩
    rw [stationaryPauliDefect_one_eq_zero]
    change act (0 : BoundaryDefect) Y = 0
    ext i j
    simp [BoundaryV2.act, Matrix.mulVec]
  rw [completeDefectBimodule, hseed, ternaryHull_bot]

/-- The same completed hop admits a vacuum as the next defect bimodule or an
actual full-square defect bimodule at the receiving parent. -/
theorem stationaryHop_sameArrival_differentReceivingBimodules
    (k : ℕ) (w : Word k) (mu : Fin 4) :
    ∃ F G : WindowUnitaryFamily,
      (∀ n ≤ k + 1, ∀ q,
        stationaryRefinementFrames F n q = stationaryRefinementFrames G n q) ∧
      (∀ nu, actualBoundaryRelative (stationaryRefinementFrames F) k w nu =
        actualBoundaryRelative (stationaryRefinementFrames G) k w nu) ∧
      completeDefectBimodule
        (stationaryPauliDefect (windowToBoundary (F.value (k + 1) (w, mu)))) = ⊥ ∧
      completeDefectBimodule
        (stationaryPauliDefect (windowToBoundary (G.value (k + 1) (w, mu)))) = ⊤ := by
  let F := identityWindowUnitaryFamily
  let V := windowToBoundary.symm stationaryFullParent
  have hV : IsMatrixUnitary V :=
    windowToBoundary_symm_unitary _ stationaryFullParent_unitary
  let G := F.withParent (k + 1) (w, mu) V hV
  obtain ⟨hframes, hstep, hnext⟩ := stationaryHop_nextParent_change F k w mu V hV
  refine ⟨F, G, hframes, hstep, ?_, ?_⟩
  · change completeDefectBimodule (stationaryPauliDefect (windowToBoundary 1)) = ⊥
    rw [map_one, stationaryPauliDefect_one_bimodule]
  · rw [show G.value (k + 1) (w, mu) = V from hnext]
    simpa only [V, AlgEquiv.apply_symm_apply] using
      stationaryPauliDefect_complete_eq_top _ stationaryFullParent_completeDefectBimodule_eq_top

end ParentChoices







end
end BoundaryV2
