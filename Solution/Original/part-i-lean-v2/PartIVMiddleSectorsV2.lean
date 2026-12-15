module
public import PartIVStationaryExhaustiveV2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Trace
@[expose] public section

/-!
# Part IV · forced structure of the universal middle alternative

For a unitary stationary parent whose completed defect bimodule is neither
zero nor the full boundary matrix space, this file derives the two oriented
off-diagonal sectors from the projection already forced by the universal
classification.  It proves their directness, adjoint exchange,
Hilbert--Schmidt orthogonality, the exact block-diagonal common commutant, the
three possible projection ranks, and the resulting sector dimensions.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise

def projectionLeftRight (P : BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix where
  carrier := {X | P * X * (1 - P) = X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change P * (X + Y) * (1 - P) = X + Y
    calc
      P * (X + Y) * (1 - P) =
          P * X * (1 - P) + P * Y * (1 - P) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = X + Y := by rw [hX, hY]
  smul_mem' := by
    intro c X hX
    calc
      P * (c • X) * (1 - P) = c • (P * X * (1 - P)) := by
        rw [mul_smul_comm, smul_mul_assoc]
      _ = c • X := by rw [hX]

def projectionRightLeft (P : BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix where
  carrier := {X | (1 - P) * X * P = X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change (1 - P) * (X + Y) * P = X + Y
    calc
      (1 - P) * (X + Y) * P =
          (1 - P) * X * P + (1 - P) * Y * P := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = X + Y := by rw [hX, hY]
  smul_mem' := by
    intro c X hX
    calc
      (1 - P) * (c • X) * P = c • ((1 - P) * X * P) := by
        rw [mul_smul_comm, smul_mul_assoc]
      _ = c • X := by rw [hX]

def projectionOffDiagonal (P : BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  projectionLeftRight P ⊔ projectionRightLeft P

def projectionBlockDiagonal (P : BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix where
  carrier := {X | P * X * P + (1 - P) * X * (1 - P) = X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change P * (X + Y) * P + (1 - P) * (X + Y) * (1 - P) = X + Y
    calc
      P * (X + Y) * P + (1 - P) * (X + Y) * (1 - P) =
          (P * X * P + (1 - P) * X * (1 - P)) +
          (P * Y * P + (1 - P) * Y * (1 - P)) := by
            noncomm_ring
      _ = X + Y := by rw [hX, hY]
  smul_mem' := by
    intro c X hX
    calc
      P * (c • X) * P + (1 - P) * (c • X) * (1 - P) =
          c • (P * X * P + (1 - P) * X * (1 - P)) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_mul_assoc, smul_add]
      _ = c • X := by rw [hX]

theorem orthogonalProjection_blocks
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    P * (1 - P) = 0 ∧
      (1 - P) * P = 0 ∧
      (1 - P) * (1 - P) = 1 - P := by
  constructor
  · noncomm_ring [hPidem]
  constructor <;> noncomm_ring [hPidem]

theorem projectionLeftRight_left
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionLeftRight P) :
    P * X = X := by
  change P * X * (1 - P) = X at hX
  calc
    P * X = P * (P * X * (1 - P)) := by rw [hX]
    _ = (P * P) * X * (1 - P) := by noncomm_ring
    _ = X := by rw [hPidem, hX]

theorem projectionLeftRight_right
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionLeftRight P) :
    X * (1 - P) = X := by
  change P * X * (1 - P) = X at hX
  have hQidem := (orthogonalProjection_blocks hPidem).2.2
  calc
    X * (1 - P) = (P * X * (1 - P)) * (1 - P) := by rw [hX]
    _ = P * X * ((1 - P) * (1 - P)) := by noncomm_ring
    _ = X := by rw [hQidem, hX]

theorem projectionLeftRight_complement_left
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionLeftRight P) :
    (1 - P) * X = 0 := by
  have hPX := projectionLeftRight_left hPidem hX
  calc
    (1 - P) * X = X - P * X := by noncomm_ring
    _ = 0 := by rw [hPX]; simp

theorem projectionLeftRight_projection_right
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionLeftRight P) :
    X * P = 0 := by
  have hXQ := projectionLeftRight_right hPidem hX
  calc
    X * P = X - X * (1 - P) := by noncomm_ring
    _ = 0 := by rw [hXQ]; simp

theorem projectionRightLeft_complement_left
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionRightLeft P) :
    (1 - P) * X = X := by
  change (1 - P) * X * P = X at hX
  have hQidem := (orthogonalProjection_blocks hPidem).2.2
  calc
    (1 - P) * X = (1 - P) * ((1 - P) * X * P) := by rw [hX]
    _ = ((1 - P) * (1 - P)) * X * P := by noncomm_ring
    _ = X := by rw [hQidem, hX]

theorem projectionRightLeft_projection_right
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionRightLeft P) :
    X * P = X := by
  change (1 - P) * X * P = X at hX
  calc
    X * P = ((1 - P) * X * P) * P := by rw [hX]
    _ = (1 - P) * X * (P * P) := by noncomm_ring
    _ = X := by rw [hPidem, hX]

theorem projectionRightLeft_projection_left
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionRightLeft P) :
    P * X = 0 := by
  have hQX := projectionRightLeft_complement_left hPidem hX
  calc
    P * X = X - (1 - P) * X := by noncomm_ring
    _ = 0 := by rw [hQX]; simp

theorem projectionRightLeft_complement_right
    {P X : BoundaryMatrix} (hPidem : P * P = P)
    (hX : X ∈ projectionRightLeft P) :
    X * (1 - P) = 0 := by
  have hXP := projectionRightLeft_projection_right hPidem hX
  calc
    X * (1 - P) = X - X * P := by noncomm_ring
    _ = 0 := by rw [hXP]; simp

theorem projectionLeftRight_adjoint_mem
    {P X : BoundaryMatrix} (hPstar : Pᴴ = P)
    (hX : X ∈ projectionLeftRight P) :
    Xᴴ ∈ projectionRightLeft P := by
  change P * X * (1 - P) = X at hX
  change (1 - P) * Xᴴ * P = Xᴴ
  have h := congrArg Matrix.conjTranspose hX
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hPstar,
    mul_assoc] using h

theorem projectionRightLeft_adjoint_mem
    {P X : BoundaryMatrix} (hPstar : Pᴴ = P)
    (hX : X ∈ projectionRightLeft P) :
    Xᴴ ∈ projectionLeftRight P := by
  change (1 - P) * X * P = X at hX
  change P * Xᴴ * (1 - P) = Xᴴ
  have h := congrArg Matrix.conjTranspose hX
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hPstar,
    mul_assoc] using h

theorem projectionOriented_disjoint
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    Disjoint (projectionLeftRight P) (projectionRightLeft P) := by
  rw [Submodule.disjoint_def]
  intro X hX hX'
  have hPX : P * X = X := projectionLeftRight_left hPidem hX
  have hPXzero : P * X = 0 := projectionRightLeft_projection_left hPidem hX'
  exact hPX.symm.trans hPXzero

theorem projectionOriented_hilbertSchmidt_orthogonal
    {P : BoundaryMatrix} (hPstar : Pᴴ = P) (hPidem : P * P = P)
    (X Y : BoundaryMatrix)
    (hX : X ∈ projectionLeftRight P)
    (hY : Y ∈ projectionRightLeft P) :
    hilbertSchmidtPair X Y = 0 := by
  have hXadj : (1 - P) * Xᴴ * P = Xᴴ := by
    exact projectionLeftRight_adjoint_mem hPstar hX
  have hPQ := (orthogonalProjection_blocks hPidem).1
  have hXstarY : Xᴴ * Y = 0 := by
    calc
      Xᴴ * Y = ((1 - P) * Xᴴ * P) * ((1 - P) * Y * P) := by
        rw [hXadj, show (1 - P) * Y * P = Y from hY]
      _ = (1 - P) * Xᴴ * (P * (1 - P)) * Y * P := by
        noncomm_ring
      _ = 0 := by rw [hPQ]; simp
  rw [hilbertSchmidtPair, hXstarY]
  simp

theorem projectionOffDiagonal_mem_iff
    {P X : BoundaryMatrix} (hPidem : P * P = P) :
    X ∈ projectionOffDiagonal P ↔
      X = P * X * (1 - P) + (1 - P) * X * P := by
  constructor
  · rw [projectionOffDiagonal, Submodule.mem_sup]
    rintro ⟨A, hA, B, hB, rfl⟩
    have hfirst : P * (A + B) * (1 - P) = A := by
      calc
        P * (A + B) * (1 - P) =
            P * A * (1 - P) + P * B * (1 - P) := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = A + 0 := by
          rw [show P * A * (1 - P) = A from hA,
            projectionRightLeft_projection_left hPidem hB,
            Matrix.zero_mul]
        _ = A := add_zero A
    have hsecond : (1 - P) * (A + B) * P = B := by
      calc
        (1 - P) * (A + B) * P =
            (1 - P) * A * P + (1 - P) * B * P := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = 0 + B := by
          rw [projectionLeftRight_complement_left hPidem hA,
            Matrix.zero_mul, show (1 - P) * B * P = B from hB]
        _ = B := zero_add B
    rw [hfirst, hsecond]
  · intro hX
    rw [projectionOffDiagonal, Submodule.mem_sup]
    refine ⟨P * X * (1 - P), ?_, (1 - P) * X * P, ?_, hX.symm⟩
    · change P * (P * X * (1 - P)) * (1 - P) = P * X * (1 - P)
      have hQidem := (orthogonalProjection_blocks hPidem).2.2
      calc
        P * (P * X * (1 - P)) * (1 - P) =
            (P * P) * X * ((1 - P) * (1 - P)) := by noncomm_ring
        _ = P * X * (1 - P) := by rw [hPidem, hQidem]
    · change (1 - P) * ((1 - P) * X * P) * P = (1 - P) * X * P
      have hQidem := (orthogonalProjection_blocks hPidem).2.2
      calc
        (1 - P) * ((1 - P) * X * P) * P =
            ((1 - P) * (1 - P)) * X * (P * P) := by noncomm_ring
        _ = (1 - P) * X * P := by rw [hQidem, hPidem]

theorem involutionProjection_diagonal_sum
    (R X : BoundaryMatrix) :
    involutionProjection R * X * involutionProjection R +
        (1 - involutionProjection R) * X * (1 - involutionProjection R) =
      (1 / 2 : ℂ) • (X + R * X * R) := by
  rw [one_sub_involutionProjection, involutionProjection,
    scalar_sandwich, scalar_sandwich]
  have hpoly :
      (1 + R) * X * (1 + R) + (1 - R) * X * (1 - R) =
        (2 : ℂ) • (X + R * X * R) := by
    calc
      (1 + R) * X * (1 + R) + (1 - R) * X * (1 - R) =
          (X + R * X * R) + (X + R * X * R) := by
            noncomm_ring
      _ = (2 : ℂ) • (X + R * X * R) := by module
  rw [← smul_add, hpoly, smul_smul]
  norm_num

theorem mem_starAlgebra_iff_grading_eq_self
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N))
    (X : BoundaryMatrix) :
    X ∈ N ↔ gradingStarAlgEquiv N hclosed X = X := by
  constructor
  · exact gradingLinearEquiv_apply_algebra N
  · intro heven
    obtain ⟨A, hA, B, hB, hX⟩ :=
      exists_add_mem_hilbertSchmidtOrthogonal
        N.toSubalgebra.toSubmodule X
    change gradingLinearEquiv N X = X at heven
    rw [hX, gradingLinearEquiv_apply_add N hA hB] at heven
    have htwoB : B + B = 0 := by
      calc
        B + B = (A + B) - (A - B) := by abel
        _ = 0 := by rw [heven]; abel
    have hBzero : B = 0 := by
      ext i j
      apply add_self_eq_zero.mp
      exact congrArg (fun M : BoundaryMatrix => M i j) htwoB
    rw [hX, hBzero, add_zero]
    exact hA

theorem starAlgebra_projection_block_decomposition
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      (∀ X : BoundaryMatrix,
        X ∈ N ↔ X ∈ projectionBlockDiagonal P) ∧
      (∀ X : BoundaryMatrix,
        X ∈ starComplement N ↔ X ∈ projectionOffDiagonal P) := by
  obtain ⟨R, _hRunitary, hRstar, hRsquare, hRconj⟩ :=
    exists_selfadjoint_involutive_grading_matrix N hclosed
  let P := involutionProjection R
  have hPstar : Pᴴ = P := involutionProjection_star hRstar
  have hPidem : P * P = P := involutionProjection_mul_self hRsquare
  refine ⟨P, hPstar, hPidem, ?_, ?_⟩
  · intro X
    rw [mem_starAlgebra_iff_grading_eq_self N hclosed X, hRconj X]
    change (R * X * R = X) ↔
      P * X * P + (1 - P) * X * (1 - P) = X
    constructor
    · intro heven
      rw [show P = involutionProjection R from rfl,
        involutionProjection_diagonal_sum, heven]
      module
    · intro hdiag
      rw [show P = involutionProjection R from rfl,
        involutionProjection_diagonal_sum] at hdiag
      have htwo := congrArg
        (fun Y : BoundaryMatrix => (2 : ℂ) • Y) hdiag
      norm_num [smul_smul] at htwo
      have : R * X * R = X := by
        apply add_left_cancel (a := X)
        simpa [two_smul] using htwo
      exact this
  · intro X
    rw [mem_starComplement_iff_grading_eq_neg N hclosed X, hRconj X,
      projectionOffDiagonal_mem_iff hPidem]
    change (R * X * R = -X) ↔
      X = P * X * (1 - P) + (1 - P) * X * P
    constructor
    · intro hodd
      rw [show P = involutionProjection R from rfl,
        involutionProjection_cross_sum, hodd]
      module
    · intro hcross
      rw [show P = involutionProjection R from rfl,
        involutionProjection_cross_sum] at hcross
      have htwo := congrArg
        (fun Y : BoundaryMatrix => (2 : ℂ) • Y) hcross
      norm_num [smul_smul] at htwo
      have hxneg : X = -(R * X * R) := by
        apply add_left_cancel (a := X)
        simpa [two_smul, sub_eq_add_neg] using htwo
      have hneg := congrArg (fun Z : BoundaryMatrix => -Z) hxneg
      simpa using hneg.symm

theorem projectionOffDiagonal_zero :
    projectionOffDiagonal (0 : BoundaryMatrix) = ⊥ := by
  apply le_antisymm
  · rw [projectionOffDiagonal, sup_le_iff]
    constructor
    · intro X hX
      change 0 * X * (1 - 0) = X at hX
      simp only [Matrix.zero_mul] at hX
      exact hX.symm
    · intro X hX
      change (1 - 0) * X * 0 = X at hX
      simp only [sub_zero, Matrix.mul_zero] at hX
      exact hX.symm
  · exact bot_le

theorem projectionOffDiagonal_one :
    projectionOffDiagonal (1 : BoundaryMatrix) = ⊥ := by
  apply le_antisymm
  · rw [projectionOffDiagonal, sup_le_iff]
    constructor
    · intro X hX
      change 1 * X * (1 - 1) = X at hX
      simp only [sub_self, Matrix.mul_zero] at hX
      exact hX.symm
    · intro X hX
      change (1 - 1) * X * 1 = X at hX
      simp only [sub_self, Matrix.zero_mul] at hX
      exact hX.symm
  · exact bot_le

theorem starComplementHull_middle_structure
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hbot : starComplementHull N ≠ ⊥)
    (htop : starComplementHull N ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      starComplementHull N = projectionOffDiagonal P ∧
      N.toSubalgebra.toSubmodule = projectionBlockDiagonal P ∧
      starComplementHull N = starComplement N := by
  have hself : starComplementHull N = starComplement N := by
    rcases starComplementHull_eq_self_or_top N with hself | htop'
    · exact hself
    · exact (htop htop').elim
  have hclosed : IsTernaryClosed (starComplement N) := by
    rw [← hself]
    exact ternaryHull_closed (starComplement N)
  obtain ⟨P, hPstar, hPidem, hdiag, hodd⟩ :=
    starAlgebra_projection_block_decomposition N hclosed
  have hHoff : starComplementHull N = projectionOffDiagonal P := by
    ext X
    rw [hself]
    exact hodd X
  have hNblock :
      N.toSubalgebra.toSubmodule = projectionBlockDiagonal P := by
    ext X
    exact hdiag X
  have hPzero : P ≠ 0 := by
    intro hP
    apply hbot
    rw [hHoff, hP, projectionOffDiagonal_zero]
  have hPone : P ≠ 1 := by
    intro hP
    apply hbot
    rw [hHoff, hP, projectionOffDiagonal_one]
  exact ⟨P, hPstar, hPidem, hPzero, hPone, hHoff, hNblock, hself⟩

theorem stationary_completeDefectBimodule_middle_structure
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      completeDefectBimodule (stationaryBoundaryDefect V) =
        projectionOffDiagonal P ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      defectSeed (stationaryBoundaryDefect V) =
        completeDefectBimodule (stationaryBoundaryDefect V) := by
  have hcomplete :
      completeDefectBimodule (stationaryBoundaryDefect V) =
        starComplementHull (stationaryCommonCommutant V) := by
    rw [completeDefectBimodule, starComplementHull, starComplement,
      stationary_defectSeed_eq_commutant_orthogonal V hV]
  have hbot' :
      starComplementHull (stationaryCommonCommutant V) ≠ ⊥ := by
    intro h
    apply hbot
    exact hcomplete.trans h
  have htop' :
      starComplementHull (stationaryCommonCommutant V) ≠ ⊤ := by
    intro h
    apply htop
    exact hcomplete.trans h
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hHoff, hNblock,
      hself⟩ :=
    starComplementHull_middle_structure
      (stationaryCommonCommutant V) hbot' htop'
  refine ⟨P, hPstar, hPidem, hPzero, hPone, ?_, hNblock, ?_⟩
  · exact hcomplete.trans hHoff
  · calc
      defectSeed (stationaryBoundaryDefect V) =
          starComplement (stationaryCommonCommutant V) :=
        stationary_defectSeed_eq_commutant_orthogonal V hV
      _ = starComplementHull (stationaryCommonCommutant V) := hself.symm
      _ = completeDefectBimodule (stationaryBoundaryDefect V) := hcomplete.symm

theorem stationary_middle_oriented_sectors
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      completeDefectBimodule (stationaryBoundaryDefect V) =
        projectionLeftRight P ⊔ projectionRightLeft P ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      Disjoint (projectionLeftRight P) (projectionRightLeft P) ∧
      (∀ X : BoundaryMatrix,
        X ∈ projectionLeftRight P → Xᴴ ∈ projectionRightLeft P) ∧
      (∀ X : BoundaryMatrix,
        X ∈ projectionRightLeft P → Xᴴ ∈ projectionLeftRight P) ∧
      (∀ X Y : BoundaryMatrix,
        X ∈ projectionLeftRight P →
        Y ∈ projectionRightLeft P →
        hilbertSchmidtPair X Y = 0) := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hcomplete,
      hcommutant, _hseed⟩ :=
    stationary_completeDefectBimodule_middle_structure V hV hbot htop
  refine ⟨P, hPstar, hPidem, hPzero, hPone, ?_, hcommutant,
    projectionOriented_disjoint hPidem, ?_, ?_, ?_⟩
  · simpa [projectionOffDiagonal] using hcomplete
  · intro X hX
    exact projectionLeftRight_adjoint_mem hPstar hX
  · intro X hX
    exact projectionRightLeft_adjoint_mem hPstar hX
  · intro X Y hX hY
    exact projectionOriented_hilbertSchmidt_orthogonal
      hPstar hPidem X Y hX hY

theorem boundaryMatrix_rank_eq_zero_iff (X : BoundaryMatrix) :
    X.rank = 0 ↔ X = 0 := by
  constructor
  · intro hrank
    have hrangeZero :
        LinearMap.range X.mulVecLin = ⊥ := by
      apply Submodule.subsingleton_iff_eq_bot.mp
      apply (Module.finrank_zero_iff (R := ℂ)).mp
      simpa [Matrix.rank] using hrank
    have hmapZero : X.mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp hrangeZero
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', hmapZero]
    simp
  · rintro rfl
    exact Matrix.rank_zero

theorem idempotent_rank_add_complement_rank
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    P.rank + (1 - P).rank = 4 := by
  have hPQ : P * (1 - P) = 0 :=
    (orthogonalProjection_blocks hPidem).1
  have hrangeKer :
      LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change P *ᵥ ((1 - P) *ᵥ y) = 0
      have h := congrArg (fun M : BoundaryMatrix => M *ᵥ y) hPQ
      simpa [Matrix.mulVec_mulVec] using h
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change P *ᵥ x = 0 at hx
      refine ⟨x, ?_⟩
      change (1 - P) *ᵥ x = x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]
  rw [Matrix.rank, Matrix.rank, hrangeKer]
  simpa using P.mulVecLin.finrank_range_add_finrank_ker

theorem nontrivialOrthogonalProjection_rank_cases
    {P : BoundaryMatrix}
    (hPidem : P * P = P) (hPzero : P ≠ 0) (hPone : P ≠ 1) :
    P.rank = 1 ∨ P.rank = 2 ∨ P.rank = 3 := by
  have hPrankPos : 0 < P.rank := by
    exact Nat.pos_of_ne_zero (fun h =>
      hPzero ((boundaryMatrix_rank_eq_zero_iff P).1 h))
  have hQzero : (1 - P : BoundaryMatrix) ≠ 0 := by
    intro hQ
    apply hPone
    exact (sub_eq_zero.mp hQ).symm
  have hQrankPos : 0 < (1 - P : BoundaryMatrix).rank := by
    exact Nat.pos_of_ne_zero (fun h =>
      hQzero ((boundaryMatrix_rank_eq_zero_iff (1 - P)).1 h))
  have hsum := idempotent_rank_add_complement_rank hPidem
  omega

theorem stationary_middle_projection_rank_cases
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      (P.rank = 1 ∨ P.rank = 2 ∨ P.rank = 3) ∧
      completeDefectBimodule (stationaryBoundaryDefect V) =
        projectionLeftRight P ⊔ projectionRightLeft P ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hcomplete,
      hcommutant, _hdisjoint, _hadjointLR, _hadjointRL, _horthogonal⟩ :=
    stationary_middle_oriented_sectors V hV hbot htop
  exact ⟨P, hPstar, hPidem,
    nontrivialOrthogonalProjection_rank_cases hPidem hPzero hPone,
    hcomplete, hcommutant⟩

def projectionLeftRightMap (P : BoundaryMatrix) :
    BoundaryMatrix →ₗ[ℂ] BoundaryMatrix :=
  LinearMap.mulLeftRight ℂ (P, 1 - P)

theorem projectionLeftRightMap_apply (P X : BoundaryMatrix) :
    projectionLeftRightMap P X = P * X * (1 - P) := by
  exact LinearMap.mulLeftRight_apply P (1 - P) X

theorem projectionLeftRightMap_range
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    LinearMap.range (projectionLeftRightMap P) = projectionLeftRight P := by
  have hQidem := (orthogonalProjection_blocks hPidem).2.2
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    change P * (P * Y * (1 - P)) * (1 - P) = P * Y * (1 - P)
    calc
      P * (P * Y * (1 - P)) * (1 - P) =
          (P * P) * Y * ((1 - P) * (1 - P)) := by noncomm_ring
      _ = P * Y * (1 - P) := by rw [hPidem, hQidem]
  · intro hX
    refine ⟨X, ?_⟩
    exact hX

theorem idempotent_trace_eq_rank
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    Matrix.trace P = (P.rank : ℂ) := by
  have hLinIdem : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    apply LinearMap.ext
    intro x
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    have h := congrArg (fun M : BoundaryMatrix => M *ᵥ x) hPidem
    simpa [Matrix.mulVec_mulVec] using h
  have htrace :=
    (LinearMap.IsIdempotentElem.isProj_range _ hLinIdem).trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at htrace
  change Matrix.trace P =
    (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ)
  convert htrace using 1

theorem projectionLeftRightMap_conj_vec
    (P : BoundaryMatrix) :
    boundaryVecLinearEquiv.conj (projectionLeftRightMap P) =
      Matrix.toLin' (Matrix.kronecker (1 - P).transpose P) := by
  apply LinearMap.ext
  intro v
  obtain ⟨X, rfl⟩ := boundaryVecLinearEquiv.surjective v
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  simpa [projectionLeftRightMap_apply,
    boundaryVecLinearEquiv, boundaryVecLinear,
    Matrix.toLin'_apply, Matrix.kronecker,
    Matrix.transpose_transpose] using
      (Matrix.kronecker_mulVec_vec P X (1 - P).transpose).symm

theorem projectionLeftRightMap_trace (P : BoundaryMatrix) :
    LinearMap.trace ℂ BoundaryMatrix (projectionLeftRightMap P) =
      Matrix.trace P * Matrix.trace (1 - P) := by
  have htrace := LinearMap.trace_conj'
    (projectionLeftRightMap P) boundaryVecLinearEquiv
  rw [projectionLeftRightMap_conj_vec, Matrix.trace_toLin'_eq,
    Matrix.kronecker, Matrix.trace_kronecker,
    Matrix.trace_transpose] at htrace
  simpa [mul_comm] using htrace.symm

theorem projectionLeftRight_finrank
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    Module.finrank ℂ (projectionLeftRight P) =
      P.rank * (1 - P).rank := by
  have hQidem := (orthogonalProjection_blocks hPidem).2.2
  have hMapIdem : IsIdempotentElem (projectionLeftRightMap P) := by
    change projectionLeftRightMap P * projectionLeftRightMap P =
      projectionLeftRightMap P
    apply LinearMap.ext
    intro X
    change P * (P * X * (1 - P)) * (1 - P) = P * X * (1 - P)
    calc
      P * (P * X * (1 - P)) * (1 - P) =
          (P * P) * X * ((1 - P) * (1 - P)) := by noncomm_ring
      _ = P * X * (1 - P) := by rw [hPidem, hQidem]
  have htrace :=
    (LinearMap.IsIdempotentElem.isProj_range _ hMapIdem).trace
  rw [projectionLeftRightMap_trace,
    idempotent_trace_eq_rank hPidem,
    idempotent_trace_eq_rank hQidem,
    projectionLeftRightMap_range hPidem] at htrace
  exact_mod_cast htrace.symm

theorem projectionRightLeft_finrank
    {P : BoundaryMatrix} (hPidem : P * P = P) :
    Module.finrank ℂ (projectionRightLeft P) =
      P.rank * (1 - P).rank := by
  have hQidem := (orthogonalProjection_blocks hPidem).2.2
  have hspaces : projectionRightLeft P = projectionLeftRight (1 - P) := by
    ext X
    change ((1 - P) * X * P = X) ↔
      (1 - P) * X * (1 - (1 - P)) = X
    simp
  rw [hspaces, projectionLeftRight_finrank hQidem]
  simp [mul_comm]

theorem stationary_middle_sector_dimensions
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      completeDefectBimodule (stationaryBoundaryDefect V) =
        projectionLeftRight P ⊔ projectionRightLeft P ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      ((P.rank = 1 ∧
          Module.finrank ℂ (projectionLeftRight P) = 3 ∧
          Module.finrank ℂ (projectionRightLeft P) = 3) ∨
       (P.rank = 2 ∧
          Module.finrank ℂ (projectionLeftRight P) = 4 ∧
          Module.finrank ℂ (projectionRightLeft P) = 4) ∨
       (P.rank = 3 ∧
          Module.finrank ℂ (projectionLeftRight P) = 3 ∧
          Module.finrank ℂ (projectionRightLeft P) = 3)) := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hcomplete,
      hcommutant, _hdisjoint, _hadjointLR, _hadjointRL, _horthogonal⟩ :=
    stationary_middle_oriented_sectors V hV hbot htop
  have hranks :=
    nontrivialOrthogonalProjection_rank_cases hPidem hPzero hPone
  have hsum := idempotent_rank_add_complement_rank hPidem
  have hleft := projectionLeftRight_finrank hPidem
  have hright := projectionRightLeft_finrank hPidem
  refine ⟨P, hPstar, hPidem, hcomplete, hcommutant, ?_⟩
  rcases hranks with hrank | hrank | hrank
  · left
    have hQrank : (1 - P : BoundaryMatrix).rank = 3 := by omega
    refine ⟨hrank, ?_, ?_⟩
    · rw [hleft, hrank, hQrank]
    · rw [hright, hrank, hQrank]
  · right
    left
    have hQrank : (1 - P : BoundaryMatrix).rank = 2 := by omega
    refine ⟨hrank, ?_, ?_⟩
    · rw [hleft, hrank, hQrank]
    · rw [hright, hrank, hQrank]
  · right
    right
    have hQrank : (1 - P : BoundaryMatrix).rank = 1 := by omega
    refine ⟨hrank, ?_, ?_⟩
    · rw [hleft, hrank, hQrank]
    · rw [hright, hrank, hQrank]








end
end BoundaryV2
