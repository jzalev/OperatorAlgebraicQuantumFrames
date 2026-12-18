module
public import MaskAudit
public import FutureMarginal
@[expose] public section
/-!
# The finite ordered Pauli shell

At a fixed grade the normalized words resolve the unit of the operator
space. Their projective distinction survives an arbitrary phase for
each word and a single common change of orthonormal coordinates.
-/
namespace PalomarChallenge.PauliShell
open Part9Draft FutureMarginal ObserverInduction MaskAudit
open scoped Matrix Kronecker BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem lengths (k : ℕ) (j : Word k) :
    hsLength (Q k j) = Real.sqrt (2^k) ∧
    hsLength (normalizedQ (Q k j)) = 1 := by
  constructor
  · rw [← hsLength_Q_sq k j, Real.sqrt_sq (show 0 ≤ hsLength (Q k j) from Real.sqrt_nonneg _)]
  · simp [hsLength, normalizedQ_Q_pairing]

theorem resolution (k : ℕ) :
    (∑ j : Word k, frameCorner k j) = 1 := by
  induction k with
  | zero =>
    change (∑ j : Unit, frameCorner 0 j) = 1
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [frameCorner,frameElement, Q,rawOuter,vec,Matrix.vecMulVec]
  | succ k ih =>
    change (∑ j : Word k × Fin 4, frameCorner (k+1) j) = 1
    refine (Fintype.sum_prod_type (fun j : Word k × Fin 4 => frameCorner (k+1) j)).trans ?_
    change (∑ j : Word k, boundarySupport k j) = 1
    apply (tensorCoordinates k).injective
    rw [map_sum, map_one]
    change (∑ j : Word k, tensorCoordinates k (boundarySupport k j)) = 1
    simp_rw [boundarySupport_tensor]
    have he : (1 : Operator ((FrameIndex k × FrameIndex k) × WindowIndex)) =
        (∑ i : Word k, frameCorner k i) ⊗ₖ (1 : WindowOperator) := by
      rw [ih, Matrix.one_kronecker_one]
    rw [he]
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem expansion (k : ℕ) (X : Operator (FrameIndex k)) :
    X = ∑ j : Word k, ((2 : ℂ)^k)⁻¹ • (pairing (Q k j) X • Q k j) := by
  have h := congrArg (fun F => act F X) (resolution k)
  simp only [act_sum, act_one, frameCorner_action] at h
  exact h.symm

theorem phase_and_common_basis (k : ℕ) (U : Superoperator (FrameIndex k))
    (hu : IsMatrixUnitary U) (z : Word k → ℂ) (hz : ∀ i, z i ≠ 0)
    (i j : Word k) :
    normalizedCorner (act U (z i • Q k i)) =
      normalizedCorner (act U (z j • Q k j)) ↔ i = j := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [normalizedCorner_act_unitary U hu, normalizedCorner_act_unitary U hu,
    normalizedCorner_smul _ (hz i), normalizedCorner_smul _ (hz j),
    normalizedCorner_Q, normalizedCorner_Q] at h
  apply address_injective k
  have e := congrArg (fun T => Uᴴ * T * U) h
  have inv (T : Superoperator (FrameIndex k)) : Uᴴ * adjointAction U T * U = T := by
    rw [adjointAction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu.1, Matrix.one_mul,
      Matrix.mul_assoc, hu.1, Matrix.mul_one]
  exact (inv _).symm.trans (e.trans (inv _))

theorem shell_count (k : ℕ) :
    Nat.card (Set.range (frameCorner k)) = 4^k := by
  rw [Nat.card_congr (Equiv.ofInjective _ (address_injective k)).symm,
    Nat.card_eq_fintype_card, addresses]

theorem sizes (k : ℕ) (j : Word k) :
    (frameCorner k j).rank = 1 ∧
    (piHistory k j).rank = k+1 ∧
    (boundarySupport k j).rank = 4 ∧
    Nat.card (Set.range (frameCorner k)) = 4^k ∧
    historyEntropy k j = Real.log (k+1) :=
  ⟨corner_rank k j, piHistory_rank k j, boundarySupport_rank k j,
    shell_count k, (history_entropy k j 0).1⟩

/-- A fixed-length, lossless quaternary address for every definite leaf
needs at least k symbols. A known individual leaf can have a shorter description. -/
theorem address_length {k n : ℕ} (f : Word k → Word n)
    (hf : Function.Injective f) : k ≤ n := by
  have e := Fintype.card_le_of_injective f hf
  rw [addresses, addresses] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp e

def point (k : ℕ) (j : Word k) : EuclideanSpace ℂ (Coord k) := WithLp.toLp 2 (ray k j)

theorem unit_point (k : ℕ) (j : Word k) : ‖point k j‖ = 1 := by
  have e : ⟪point k j,point k j⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (ray_inner k j j).trans (ite_eq_left rfl)
  rw [inner_self_eq_norm_sq_to_K] at e
  have h : ‖point k j‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, Complex.ofReal_pow]
    exact e
  nlinarith [norm_nonneg (point k j)]

theorem point_corner (k : ℕ) (j : Word k) :
    Matrix.vecMulVec (point k j).ofLp (star (point k j).ofLp) = frameCorner k j :=
  normalized_word k j

/-- Each leaf is a complete-unitary image of the initial corner embedded
in the same grade, with no prescribed interpolation or dynamics. -/
theorem root_to_leaf (k : ℕ) (j : Word k) :
    ∃ U : Superoperator (FrameIndex k), IsMatrixUnitary U ∧
      adjointAction U (historyCorner k j 0) = frameCorner k j := by
  obtain ⟨F,hF⟩ := BoundaryV2.exists_aligned_frame
    (historyInnovation k j 0) (point k j)
    ((historyInnovation_orthonormal k j).norm_eq_one _) (unit_point k j)
  refine ⟨unitaryMatrix F,unitaryMatrix_unitary _,?_⟩
  rw [historyCorner_eq_innovation k j 0 (by omega)]
  change adjointAction _ (Matrix.vecMulVec (historyInnovation k j 0).ofLp
    (star (historyInnovation k j 0).ofLp)) = _
  rw [unitaryMatrix_corner, hF, point_corner]

theorem transitive (k : ℕ) (i j : Word k) :
    ∃ U : Superoperator (FrameIndex k), IsMatrixUnitary U ∧
      adjointAction U (frameCorner k i) = frameCorner k j := by
  obtain ⟨F,hF⟩ := BoundaryV2.exists_aligned_frame
    (point k i) (point k j) (unit_point k i) (unit_point k j)
  refine ⟨unitaryMatrix F,unitaryMatrix_unitary _,?_⟩
  rw [← point_corner k i, unitaryMatrix_corner, hF, point_corner]

theorem first_generator (k : ℕ) (i j : Word k) :
    historyGenerator k i 0 = historyGenerator k j 0 := by
  induction k with
  | zero => have h : i = j := Subsingleton.elim (α := Unit) i j; rw [h]
  | succ k ih =>
    obtain ⟨i,μ⟩ := i
    obtain ⟨j,ν⟩ := j
    have step (w : Word k) (ρ : Fin 4) : historyGenerator (k+1) (w,ρ) 0 =
        zeroExtend (FrameIndex k) (historyGenerator k w 0) := by
      rw [historyGenerator]
      exact Fin.lastCases_castSucc
        (motive := fun _ : Fin (k+1+1) => Operator (FrameIndex (k+1)))
        (last := Q (k+1) (w,ρ))
        (cast := fun n => zeroExtend (FrameIndex k) (historyGenerator k w n))
        (0 : Fin (k+1))
    rw [step i μ, step j ν, ih i j]
theorem common_root (k : ℕ) (i j : Word k) :
    historyCorner k i 0 = historyCorner k j 0 := by
  have e : historyFlag k i 0 = historyFlag k j 0 := by
    unfold historyFlag
    congr 1
    ext X
    constructor
    · rintro ⟨r,hr,hX⟩
      have hv : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst r
      exact ⟨0,le_rfl,hX.trans (first_generator k i j)⟩
    · rintro ⟨r,hr,hX⟩
      have hv : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst r
      exact ⟨0,le_rfl,hX.trans (first_generator k j i)⟩
  rw [historyCorner, historyCorner, piFlag, piFlag, e]

theorem shared_origin (k : ℕ) (i : Word k) :
    ∀ j : Word k, ∃ U : Superoperator (FrameIndex k), IsMatrixUnitary U ∧
      adjointAction U (historyCorner k i 0) = frameCorner k j := by
  intro j
  rw [common_root k i j]
  exact root_to_leaf k j

#print axioms shared_origin
#print axioms sizes
#print axioms lengths
#print axioms expansion
#print axioms phase_and_common_basis
#print axioms address_length
#print axioms transitive
#print axioms root_to_leaf
end
end PalomarChallenge.PauliShell
