module
public import Solution.WindowGeometry
@[expose] public section


/-!
Passing from sibling resolution (C033) to a common comparison grade.
The lemma full_resolution takes the tensor identity as a hypothesis.
In this file, siblings obtains it from boundary_window and entire_shell
uses it to resolve the identity at every finite grade.
-/
namespace OAQF.Resolution
open PalomarChallenge
open scoped Matrix Kronecker BigOperators
noncomputable section

theorem unit_corner : frameCorner 0 () = 1 := by
  ext a b
  rcases a with ⟨⟨⟩,⟨⟩⟩
  rcases b with ⟨⟨⟩,⟨⟩⟩
  change ((2:ℂ)^0)⁻¹ * ((1 : Operator Unit) () () * star ((1 : Operator Unit) () ())) =
    (1 : Operator (Unit × Unit)) ((),()) ((),())
  simp

theorem tensor_sum (k : ℕ) :
    (∑ j : Word k, frameCorner k j ⊗ₖ (1 : WindowOperator)) =
    (∑ j : Word k, frameCorner k j) ⊗ₖ (1 : WindowOperator) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem full_resolution
    (step : ∀ k j, PalomarChallenge.tensorCoordinates k (boundarySupport k j) =
      frameCorner k j ⊗ₖ (1 : WindowOperator)) (K : ℕ) :
    (∑ j : Word K, frameCorner K j) = 1 := by
  induction K with
  | zero =>
    change (∑ j : Unit, frameCorner 0 j) = 1
    exact (Fintype.sum_unique (fun j : Unit => frameCorner 0 j)).trans unit_corner
  | succ k ih =>
    change (∑ j : Word k × Fin 4, frameCorner (k+1) j) = 1
    refine (Fintype.sum_prod_type (fun j : Word k × Fin 4 => frameCorner (k+1) j)).trans ?_
    change (∑ j : Word k, boundarySupport k j) = 1
    apply (tensorCoordinates k).injective
    rw [map_sum, map_one]
    refine (Finset.sum_congr rfl (fun j _ => step k j)).trans ?_
    exact (tensor_sum k).trans (by rw [ih]; exact Matrix.one_kronecker_one)

end
end OAQF.Resolution


/-!
# A Weyl-component test at the origin of a local frame

This tests the outgoing discrete array of D063 at L = 0. The two hypotheses
on the representation are exactly the displayed arc transport and the
identity basis at this local origin. No claim about a continuum limit, a
conformal boundary or a proposed join at larger depth is made here.
-/

namespace OAQF.ArcCheck
open PalomarChallenge PalomarChallenge.Part9Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The four transports in Solution/WindowGeometry.lean, transport definition,
written out to keep the check independent of the solution's proofs. -/
def transport (A B : ℝ) : Fin 4 → EventMatrix := ![1,
  !![1/A,0,0,-B/A; 0,-A,-B,0; 0,-B,A,0; B/A,0,0,-1/A],
  !![1/A,0,0,-B/A; 0,-A,B,0; 0,B,A,0; B/A,0,0,-1/A], 1]

def area (a b : Fin 4) : ℝ :=
  (if a = 1 then 1 else 0) * (if b = 2 then 1 else 0) -
  (if a = 2 then 1 else 0) * (if b = 1 then 1 else 0)

theorem commutator (A B : ℝ) (μ ν a b : Fin 4) :
    (transport A B μ * transport A B ν - transport A B ν * transport A B μ) a b =
      -(4*A*B) * area a b * area μ ν := by
  have xy : (transport A B 1 * transport A B 2 - transport A B 2 * transport A B 1) a b =
      -(4*A*B) * area a b := by
    fin_cases a <;> fin_cases b <;>
      norm_num [transport, area, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have yx := congrArg Neg.neg xy
  rw [← Matrix.neg_apply, neg_sub] at yx
  fin_cases μ <;> fin_cases ν <;>
    first
    | solve | simp [transport, area]
    | simpa [area] using xy
    | simpa [area] using yx

variable (g : EventRepresentation) (k : ℕ) (j : Word k)

theorem origin_metric (hE : eventBasis g k j 0 () = 1) :
    leafMetric g k j 0 () = minkowskiForm := by
  simp [leafMetric, hE]

theorem origin_mixed (hE : eventBasis g k j 0 () = 1) (a b μ ν : Fin 4) :
    leafRiemann g k j 0 () a b μ ν = tangentCurvature g k j μ ν a b := by
  simp [leafRiemann, hE, Matrix.one_apply, appendWord]

private theorem metric_inverse : minkowskiForm⁻¹ = minkowskiForm := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [minkowskiForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Matrix.one_apply]

/-- Standard four-dimensional Weyl decomposition, computed from the
actual lowered Riemann, Ricci, metric and scalar arrays in Challenge. -/
def weyl (L : ℕ) (η : Word L) (a b c d : Fin 4) : ℝ :=
  let m := leafMetric g k j L η
  let ric := leafRicci g k j L η
  let sc := leafScalar g k j L η
  loweredRiemann g k j L η a b c d -
    (m a c * ric b d - m a d * ric b c - m b c * ric a d + m b d * ric a c) / 2 +
    sc / 6 * (m a c * m b d - m a d * m b c)

variable {A B : ℝ} (hE : eventBasis g k j 0 () = 1) (hT : g.transport k j = transport A B)
include hE hT

theorem curvature (a b μ ν : Fin 4) :
    leafRiemann g k j 0 () a b μ ν = -(4*A*B) * area a b * area μ ν := by
  rw [origin_mixed g k j hE, tangentCurvature, hT, commutator]

theorem lowered (a b μ ν : Fin 4) :
    loweredRiemann g k j 0 () a b μ ν = 4*A*B * area a b * area μ ν := by
  simp only [loweredRiemann, origin_metric g k j hE, curvature g k j hE hT]
  fin_cases a <;> fin_cases b <;>
    norm_num [area, minkowskiForm, Matrix.diagonal_apply, Fin.sum_univ_four]

theorem ricci :
    leafRicci g k j 0 () = Matrix.diagonal ![0,-(4*A*B),-(4*A*B),0] := by
  ext a b
  simp only [leafRicci, curvature g k j hE hT]
  fin_cases a <;> fin_cases b <;>
    norm_num [area, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem scalar : leafScalar g k j 0 () = 8*A*B := by
  simp only [leafScalar, origin_metric g k j hE, metric_inverse, ricci g k j hE hT]
  norm_num [minkowskiForm, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

theorem weyl_xyxy :
    weyl g k j 0 () 1 2 1 2 = leafScalar g k j 0 () / 6 := by
  simp only [weyl, lowered g k j hE hT, origin_metric g k j hE, ricci g k j hE hT]
  norm_num [area, minkowskiForm, Matrix.diagonal_apply]

/-- Any local origin with the displayed basis and transports has a nonzero
Weyl component for A,B > 0. The computation does not need the circle law. -/
theorem weyl_positive (ha : 0 < A) (hb : 0 < B) :
    0 < weyl g k j 0 () 1 2 1 2 := by
  rw [weyl_xyxy g k j hE hT, scalar g k j hE hT]
  exact div_pos (mul_pos (mul_pos (by norm_num) ha) hb) (by norm_num)

omit hE hT in
/-- With the normalized rooted path rule at every history, the same positive
component is obtained in each local frame's own basis. This concerns L = 0
at every (k,j), not a single frame's coordinates for remote leaves. -/
theorem uniform_local_weyl (ha : 0 < A) (hb : 0 < B)
    (origin : ∀ k j, g.events k j 0 () = 0)
    (hop : ∀ k j μ, g.events k j 1 ((),μ) = Pi.single μ 1)
    (fixed : ∀ k j, g.transport k j = transport A B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k j, weyl g k j 0 () 1 2 1 2 = ε := by
  refine ⟨8*A*B/6, div_pos (mul_pos (mul_pos (by norm_num) ha) hb) (by norm_num), ?_⟩
  intro n w
  have base : eventBasis g n w 0 () = 1 := by
    ext a μ
    simp [eventBasis, hop, origin, Pi.single_apply, Matrix.one_apply]
  rw [weyl_xyxy g n w base (fixed n w), scalar g n w base (fixed n w)]

end
end OAQF.ArcCheck

#print axioms OAQF.ArcCheck.weyl_xyxy
#print axioms OAQF.ArcCheck.weyl_positive

#print axioms OAQF.ArcCheck.uniform_local_weyl

/-! Instances using the submitted solution rather than the challenge obligations. -/
namespace OAQF.Witness
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem root_history :
    (piHistory 0 ()).rank = 1 ∧ historyEntropy 0 () = 0 := by
  constructor
  · exact piHistory_rank 0 ()
  · simp [historyEntropy, piHistory_rank]

theorem step (k : ℕ) (j : Word k) (μ : Fin 4) :
    (piHistory k j).rank = k+1 ∧
    (piHistory (k+1) (j,μ)).rank = (piHistory k j).rank + 1 ∧
    0 < historyEntropy (k+1) (j,μ) - historyEntropy k j := by
  exact ⟨piHistory_rank k j, by rw [piHistory_rank,piHistory_rank],
    (history_entropy k j μ).2.2⟩

theorem siblings (k : ℕ) (j : Word k) :
    IsProjection (boundarySupport k j) ∧ (boundarySupport k j).rank = 4 ∧
    PalomarChallenge.tensorCoordinates k (boundarySupport k j) =
      frameCorner k j ⊗ₖ (1 : WindowOperator) := by
  have h := boundary_window k j
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- All Pauli history corners at any fixed grade, with no equal-weight
assumption and no claim about the number of different spacetime points. -/
theorem entire_shell (K : ℕ) :
    Fintype.card (Word K) = 4^K ∧
    (∑ j : Word K, frameCorner K j) = 1 ∧
    (∀ i j : Word K, i ≠ j → frameCorner K i * frameCorner K j = 0) := by
  refine ⟨word_card K, Resolution.full_resolution (fun k j => (siblings k j).2.2) K, ?_⟩
  intro i j h
  rw [frameCorner_product, ite_eq_right h]

theorem fourth_grade :
    Fintype.card (Word 4) = 256 ∧
    (∑ j : Word 4, frameCorner 4 j) = 1 ∧
    ∀ j : Word 4, (piHistory 4 j).rank = 5 := by
  exact ⟨(entire_shell 4).1, (entire_shell 4).2.1, piHistory_rank 4⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
variable (p : ArcFamily.Arc)

/-- Each local frame uses the actual rooted normalization. -/
theorem local_weyl (k : ℕ) (j : Word k) :
    OAQF.ArcCheck.weyl (ArcFamily.geometry p) k j 0 () 1 2 1 2 =
      leafScalar (ArcFamily.geometry p) k j 0 () / 6 ∧
    0 < OAQF.ArcCheck.weyl (ArcFamily.geometry p) k j 0 () 1 2 1 2 := by
  have he : eventBasis (ArcFamily.geometry p) k j 0 () = 1 :=
    rooted_basis_origin (fun _ _ => ArcFamily.transport p) (fun _ _ => ArcFamily.tangent p) k j
  have ht : (ArcFamily.geometry p).transport k j = OAQF.ArcCheck.transport p.A p.B := rfl
  have hw := ArcCheck.weyl_xyxy (ArcFamily.geometry p) k j (A:=p.A) (B:=p.B) he ht
  refine ⟨hw, ?_⟩
  rw [hw, ArcFamily.scalar]
  exact div_pos (mul_pos (by norm_num) (ArcFamily.rpos p)) (by norm_num)

/-- The first t and z transports in the submitted family are both identity.
Only the order of their translations changes. -/
theorem same_event (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    (ArcFamily.geometry p).events k j (n+2) (firstWord (n+1) 0 (firstWord n 3 η)) =
    (ArcFamily.geometry p).events k j (n+2) (firstWord (n+1) 3 (firstWord n 0 η)) := by
  let T : (k : ℕ) → Word k → Fin 4 → EventMatrix := fun _ _ => ArcFamily.transport p
  have independent (m b : ℕ) (u v : Word b) (x : Word m) :
      rootedEventPosition T m b u x = rootedEventPosition T m b v x := by
    induction m generalizing b with
    | zero => rfl
    | succ m ih =>
      simp only [rootedEventPosition]
      rw [ih (b+1) (u,(splitFirst m x).1) (v,(splitFirst m x).1)]
  have first (a : Fin 4) (ha : ArcFamily.transport p a = 1) (m b : ℕ) (u : Word b)
      (x : Word m) :
      rootedEventPosition T (m+1) b u (firstWord m a x) =
      Pi.single a 1 + rootedEventPosition T m (b+1) (u,a) x := by
    have e : T b u a = 1 := ha
    simp only [rootedEventPosition, splitFirst_firstWord, e, inv_one, Matrix.one_mulVec]
  change rootedEventPosition T (n+2) k j (firstWord (n+1) 0 (firstWord n 3 η)) =
    rootedEventPosition T (n+2) k j (firstWord (n+1) 3 (firstWord n 0 η))
  rw [first 0 rfl, first 3 rfl, first 3 rfl, first 0 rfl,
      independent n (k+2) ((j,0),3) ((j,3),0) η]
  exact add_left_comm _ _ _

/-- The fourth-grade shell cannot be a one-to-one enumeration of event positions. -/
theorem fourth_grade_collision (k : ℕ) (j : Word k) :
    ¬ Function.Injective ((ArcFamily.geometry p).events k j 4) := by
  intro h
  have eq := h (same_event p k j 2 (((),0),0))
  have e := congrArg (fun w => (splitFirst 3 w).1) eq
  simp only [splitFirst_firstWord] at e
  exact (by decide : (0 : Fin 4) ≠ 3) e

end
end OAQF.Witness

namespace OAQF.Witness
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
variable (p : ArcFamily.Arc)

theorem temporal_fixed (k : ℕ) (j : Word k) :
    ArcFamily.parent p k j * pauliLine 0 = pauliLine 0 := by
  have ht : markedPauliCoordinates (pauliLine 0) = BoundaryV2.boundaryMatrixUnit 0 0 :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine 0
  have hv : markedPauliCoordinates (ArcFamily.parent p k j) =
      BoundaryV2.spatialSwapInPauli (ArcFamily.phase p) := by
    change BoundaryV2.boundaryInPauliCoordinates
      (windowBoundaryCoordinates (windowBoundaryCoordinates.symm
        (BoundaryV2.spatialSwapParent (ArcFamily.phase p)))) = _
    rw [StarAlgEquiv.apply_symm_apply]
    change BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
      (BoundaryV2.adjointAction BoundaryV2.windowPauliFrame
      (BoundaryV2.spatialSwapInPauli (ArcFamily.phase p))) = _
    rw [BoundaryV2.adjointAction_comp, BoundaryV2.windowPauliFrame_unitary.1]
    simp [BoundaryV2.adjointAction]
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (ArcFamily.parent p k j * pauliLine 0) = markedPauliCoordinates (pauliLine 0)
  rw [map_mul, hv, ht]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [BoundaryV2.spatialSwapInPauli, BoundaryV2.boundaryMatrixUnit,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]

theorem recorded_t (k : ℕ) (j : Word k) (μ : Fin 4) :
    recordedBlock (ArcFamily.parent p k j) μ * pauliLine 0 =
      if μ = 0 then pauliLine 0 else 0 := by
  have h : windowLeft 0 = 1 := by
    simp [windowLeft, leftAction, twoSided, pauli]
  unfold recordedBlock
  rw [Matrix.mul_assoc,temporal_fixed,Matrix.mul_assoc,pauliLine_product]
  by_cases he : μ = 0
  · subst μ; simp [h]
  · simp [he]

def temporal : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => (temporal n,0)

theorem recorded_path (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    continuation (ArcFamily.parent p) k j n η * pauliLine 0 =
      if η = temporal n then pauliLine 0 else 0 := by
  induction n with
  | zero => cases η; simp [continuation, temporal]
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    rw [continuation,Matrix.mul_assoc,ih]
    have eq : (show Word (n+1) from (η,μ)) = temporal (n+1) ↔ η = temporal n ∧ μ = 0 :=
      Prod.mk.injEq .. |>.to_iff
    by_cases ht : η = temporal n
    · rw [ite_eq_left ht, recorded_t]
      by_cases hm : μ = 0
      · rw [ite_eq_left hm,ite_eq_left (eq.mpr ⟨ht,hm⟩)]
      · rw [ite_eq_right hm,ite_eq_right (fun a => hm (eq.mp a).2)]
    · rw [ite_eq_right ht, Matrix.mul_zero, ite_eq_right (fun a => ht (eq.mp a).1)]

/-- In D033 for this particular parent and blank window there is one
positive-weight address. No claim is made for other inputs or parents. -/
theorem actual_weights (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    historyWeight (ArcFamily.parent p) k j n η =
      if η = temporal n then 1 else 0 := by
  have hs : (pauliLine 0)ᴴ = pauliLine 0 := by
    ext a b
    simp [pauliLine, rawOuter, vec, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      mul_comm]
  have htr : Matrix.trace (pauliLine 0) = 1 := by
    norm_num [Matrix.trace, Matrix.diag_apply, pauliLine, rawOuter, vec, pauli,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  have hc := congrArg Matrix.conjTranspose (recorded_path p k j n η)
  rw [Matrix.conjTranspose_mul, hs] at hc
  unfold historyWeight omegaBlock
  rw [recorded_path]
  by_cases ht : η = temporal n
  · rw [ite_eq_left ht, hs] at hc
    rw [ite_eq_left ht, hc, htr]
    simp [ht]
  · simp [ht]

end
end OAQF.Witness

namespace OAQF.Witness
open PalomarChallenge
noncomputable section
theorem instantaneous_rank (k : ℕ) (j : Word k) :
    (frameCorner k j).rank = 1 := by
  have pos : 0 < (frameCorner k j).rank := by
    rw [linearAct_rank, Module.finrank_pos_iff]
    have member : Q k j ∈ (linearAct (frameCorner k j)).range := by
      refine ⟨Q k j,?_⟩
      change act (frameCorner k j) (Q k j) = Q k j
      simpa using frameCorner_act_Q k j j
    exact ⟨⟨⟨Q k j, member⟩,0,fun h => Q_ne_zero k j (congrArg Subtype.val h)⟩⟩
  apply le_antisymm _ pos
  unfold frameCorner frameElement rawOuter
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (inv_ne_zero (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0))))]
  exact Matrix.rank_vecMulVec_le _ _
end
end OAQF.Witness

/-!
The observer-centred interpretation. The identity-line representative of
S.I.2 is the same reference for every address. At equal grade, left Pauli
multiplication carries that line to the chosen rank-one frame. D037's
first zero-extended generator is also independent of the word. These are
different ways of comparing grades, which we keep separate.
-/
namespace OAQF.Witness
open PalomarChallenge
open scoped Matrix BigOperators Kronecker
noncomputable section

def reference (k : ℕ) : Superoperator (FrameIndex k) :=
  ((2 : ℂ)^k)⁻¹ • rawOuter (1 : Operator (FrameIndex k)) 1

theorem identity_word (k : ℕ) : Q k (temporal k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [temporal, Q, ih]
    exact Matrix.one_kronecker_one

theorem reference_rank (k : ℕ) : (reference k).rank = 1 := by
  have e := instantaneous_rank k (temporal k)
  rw [frameCorner,frameElement,identity_word] at e
  exact e

theorem common_reference (k : ℕ) (j : Word k) :
    IsMatrixUnitary (leftAction (Q k j)) ∧
    adjointAction (leftAction (Q k j)) (reference k) = frameCorner k j := by
  obtain ⟨hs,hp⟩ := Part9Draft.Q_involution k j
  constructor
  · simp only [IsMatrixUnitary, leftAction, twoSided, Matrix.transpose_one,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hs,
      ← Matrix.mul_kronecker_mul, hp, one_mul, Matrix.one_kronecker_one, and_self]
  · have h : leftAction (Q k j) *ᵥ vec (1 : Operator (FrameIndex k)) = vec (Q k j) := by
      have he : act (leftAction (Q k j)) 1 = Q k j := by
        rw [leftAction,act_twoSided,mul_one,mul_one]
      exact congrArg vec he
    unfold adjointAction reference frameCorner frameElement rawOuter
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul, ← Matrix.star_mulVec, h]

theorem first_generator_common (k : ℕ) (i j : Word k) :
    historyGenerator k i 0 = historyGenerator k j 0 := by
  induction k with
  | zero => cases i; cases j; rfl
  | succ k ih =>
    rcases i with ⟨i,μ⟩
    rcases j with ⟨j,ν⟩
    have prev (a : Word k) (b : Fin 4) :
        historyGenerator (k+1) (a,b) 0 =
          zeroExtend (FrameIndex k) (historyGenerator k a 0) := by
      rw [historyGenerator]
      exact Fin.lastCases_castSucc
        (motive := fun _ : Fin (k+1+1) => Operator (FrameIndex (k+1)))
        (last := Q (k+1) (a,b))
        (cast := fun r => zeroExtend (FrameIndex k) (historyGenerator k a r))
        (0 : Fin (k+1))
    exact (prev i μ).trans ((congrArg (zeroExtend (FrameIndex k)) (ih i j)).trans
        (prev j ν).symm)

theorem first_corner_common (k : ℕ) (i j : Word k) :
    historyCorner k i 0 = historyCorner k j 0 := by
  have h : historyFlag k i 0 = historyFlag k j 0 := by
    unfold historyFlag
    congr 1
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      have he : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst r
      exact ⟨0,le_rfl, first_generator_common k i j⟩
    · rintro ⟨r,hr,rfl⟩
      have he : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst r
      exact ⟨0,le_rfl, first_generator_common k j i⟩
  rw [historyCorner,historyCorner,piFlag,piFlag,h]

/-- The chosen local frame is at its own event origin. This equality does
not put two different frames at one location in a third observer's chart. -/
theorem own_origin (p : Part9Draft.ArcFamily.Arc) (k : ℕ) (j : Word k) :
    (Part9Draft.ArcFamily.geometry p).events k j 0 () = 0 := rfl

end
end OAQF.Witness
