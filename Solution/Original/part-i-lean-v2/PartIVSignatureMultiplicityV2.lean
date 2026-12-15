module
public import PartIVEnumerationV2
public import PartIVRank32Z6V2
public import Mathlib.Algebra.Star.Subalgebra
@[expose] public section

/-! # Joint signature multiplicities and the two-sided defect blocks

The observable pair is an explicit input to `jointSignatureResolution`.
The aligned branch assignments determine the ranks of the joint projectors,
and the full set of corner transitions generates the same star algebra as
the corner projectors with all the represented plaquette actions.
`rootedLeftResolution` and `rootedRightResolution` use the projectors already
derived from the temporal mark and a Pauli character. The results for these
rooted resolutions do not identify them with the per-plaquette observables.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

/-- The two projectors for a sign observable, with `0` denoting minus. -/
def signProjector (Z : BoundaryMatrix) (a : Fin 2) : BoundaryMatrix :=
  (1 / 2 : ℂ) • (if a = 0 then 1 - Z else 1 + Z)

private theorem signProjector_selfadjoint
    (Z : BoundaryMatrix) (hZ : Zᴴ = Z) (a : Fin 2) :
    (signProjector Z a)ᴴ = signProjector Z a := by
  fin_cases a <;>
    simp [signProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, hZ]

private theorem signProjector_product (Z : BoundaryMatrix) (hZ : Z * Z = 1)
    (a b : Fin 2) :
    signProjector Z a * signProjector Z b =
      if a = b then signProjector Z a else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [signProjector, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, hZ, smul_smul] <;> module

private theorem signProjector_sum (Z : BoundaryMatrix) :
    ∑ a : Fin 2, signProjector Z a = 1 := by
  rw [Fin.sum_univ_two]
  simp [signProjector]
  module

private theorem signProjector_commute (A B : BoundaryMatrix)
    (h : Commute A B) (a b : Fin 2) :
    Commute (signProjector A a) (signProjector B b) := by
  change signProjector A a * signProjector B b =
    signProjector B b * signProjector A a
  fin_cases a <;> fin_cases b <;>
    simp [signProjector, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, h.eq, smul_smul] <;> module

/-- The complete Equation (10) projector family for supplied commuting
Hermitian involutions. Each block's signature multiplicity is its rank. -/
def jointSignatureResolution (A B : BoundaryMatrix)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (hAA : A * A = 1) (hBB : B * B = 1)
    (hAB : Commute A B) : ProjectionResolution (Fin 2 × Fin 2) (Fin 4) where
  proj p := signProjector A p.1 * signProjector B p.2
  support := 1
  selfadjoint p := by
    rw [Matrix.conjTranspose_mul, signProjector_selfadjoint _ hA,
      signProjector_selfadjoint _ hB, (signProjector_commute A B hAB _ _).eq]
  orthogonal p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    have hreorder :
        (signProjector A a * signProjector B b) *
            (signProjector A c * signProjector B d) =
          (signProjector A a * signProjector A c) *
            (signProjector B b * signProjector B d) := by
      simp only [mul_assoc]
      rw [← mul_assoc (signProjector B b),
        ← (signProjector_commute A B hAB c b).eq, mul_assoc]
    rw [hreorder, signProjector_product _ hAA, signProjector_product _ hBB]
    by_cases hac : a = c <;> by_cases hbd : b = d <;>
      simp [hac, hbd, Prod.mk.injEq]
  sum_eq := by
    rw [Fintype.sum_prod_type]
    change (∑ a : Fin 2, ∑ b : Fin 2, signProjector A a * signProjector B b) = 1
    simp_rw [← Matrix.mul_sum, signProjector_sum, mul_one]
    exact signProjector_sum A

private theorem signProjector_diagonal_signs (f : Fin 4 → Fin 2) (a : Fin 2) :
    signProjector (Matrix.diagonal fun b => if f b = 0 then (-1 : ℂ) else 1) a =
      Matrix.diagonal (fun b => if f b = a then (1 : ℂ) else 0) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [signProjector, Matrix.smul_apply, Matrix.ite_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
    generalize f i = bitValue
    fin_cases a <;> fin_cases bitValue <;> norm_num
  · simp [signProjector, Matrix.smul_apply, Matrix.ite_apply, hij]

/-- A joint signature projector selects the branches with exactly that
pair of signs in the aligned basis. -/
theorem jointSignatureResolution_proj_eq_diagonal
    (assignment : Fin 4 → Fin 2 × Fin 2) (A B : BoundaryMatrix)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (hAA : A * A = 1) (hBB : B * B = 1)
    (hAB : Commute A B)
    (ha : A = Matrix.diagonal (fun b => if (assignment b).1 = 0 then (-1 : ℂ) else 1))
    (hb : B = Matrix.diagonal (fun b => if (assignment b).2 = 0 then (-1 : ℂ) else 1))
    (s : Fin 2 × Fin 2) :
    (jointSignatureResolution A B hA hB hAA hBB hAB).proj s =
      Matrix.diagonal (fun b => if assignment b = s then (1 : ℂ) else 0) := by
  change signProjector A s.1 * signProjector B s.2 = _
  rw [ha, hb, signProjector_diagonal_signs, signProjector_diagonal_signs,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  by_cases hfirst : (assignment b).1 = s.1 <;>
    by_cases hsecond : (assignment b).2 = s.2 <;> simp [Prod.ext_iff, hfirst, hsecond]

/-- In the aligned branch basis, the rank of a joint signature projector
counts the branches assigned that signature. -/
theorem jointSignatureResolution_rank_eq_branchCount
    (assignment : Fin 4 → Fin 2 × Fin 2) (A B : BoundaryMatrix)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (hAA : A * A = 1) (hBB : B * B = 1)
    (hAB : Commute A B)
    (ha : A = Matrix.diagonal (fun b => if (assignment b).1 = 0 then (-1 : ℂ) else 1))
    (hb : B = Matrix.diagonal (fun b => if (assignment b).2 = 0 then (-1 : ℂ) else 1))
    (s : Fin 2 × Fin 2) :
    ((jointSignatureResolution A B hA hB hAA hBB hAB).proj s).rank =
      Fintype.card {b // assignment b = s} := by
  classical
  rw [jointSignatureResolution_proj_eq_diagonal assignment A B hA hB hAA hBB hAB ha hb,
    Matrix.rank_diagonal]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro b
  by_cases h : assignment b = s <;> simp [h]

/-- Equation (10) allows entries only within the equal-signature blocks
of the aligned branch basis. This identifies which multiplicities give the
unitary factors of the one-sided signature symmetry. -/
theorem jointSignatureResolution_commute_iff
    (assignment : Fin 4 → Fin 2 × Fin 2) (A B : BoundaryMatrix)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (hAA : A * A = 1) (hBB : B * B = 1)
    (hAB : Commute A B)
    (ha : A = Matrix.diagonal (fun b => if (assignment b).1 = 0 then (-1 : ℂ) else 1))
    (hb : B = Matrix.diagonal (fun b => if (assignment b).2 = 0 then (-1 : ℂ) else 1))
    (G : BoundaryMatrix) :
    (∀ s, Commute G ((jointSignatureResolution A B hA hB hAA hBB hAB).proj s)) ↔
      ∀ a b, G a b ≠ 0 → assignment a = assignment b := by
  simp_rw [jointSignatureResolution_proj_eq_diagonal assignment A B hA hB hAA hBB hAB ha hb]
  constructor
  · intro h a b hn
    by_contra hne
    have entry := congrArg (fun M : BoundaryMatrix => M a b) (h (assignment a)).eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
    simp [Ne.symm hne] at entry
    exact hn entry.symm
  · intro h s
    change G * Matrix.diagonal _ = Matrix.diagonal _ * G
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hn : G a b = 0
    · simp [hn]
    · rw [h a b hn, mul_comm]

/-- One row per realized two-bit signature, with its branch multiplicity. -/
def signatureMultiplicityRows (assignment : Fin 4 → Fin 2 × Fin 2) :
    Finset ((Fin 2 × Fin 2) × ℕ) :=
  (Finset.univ.image assignment).image
    (fun s => (s, Fintype.card {b // assignment b = s}))

theorem signatureMultiplicityRows_iff
    (assignment : Fin 4 → Fin 2 × Fin 2) (s : Fin 2 × Fin 2) (m : ℕ) :
    (s, m) ∈ signatureMultiplicityRows assignment ↔
      m = Fintype.card {b // assignment b = s} ∧ 0 < m := by
  unfold signatureMultiplicityRows
  constructor
  · intro h
    obtain ⟨s', hs, hrow⟩ := Finset.mem_image.mp h
    have hs' : s' = s := congrArg Prod.fst hrow
    subst s'
    have hm : Fintype.card {b // assignment b = s} = m := congrArg Prod.snd hrow
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hs
    rw [← hm]
    exact ⟨rfl, Fintype.card_pos_iff.mpr ⟨⟨b, hb⟩⟩⟩
  · rintro ⟨rfl, hm⟩
    obtain ⟨⟨b, hb⟩⟩ := Fintype.card_pos_iff.mp hm
    exact Finset.mem_image.mpr ⟨s, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩, rfl⟩

private theorem reflectedProjector (P : BoundaryMatrix) (hPstar : Pᴴ = P)
    (hP : P * P = P) : (P + P - 1)ᴴ = P + P - 1 ∧
      (P + P - 1) * (P + P - 1) = 1 := by
  constructor
  · simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hPstar]
  · simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hP]

private theorem reflection_positive_jointProjector (P : BoundaryMatrix) (hP : P * P = P) :
    signProjector (P + P - 1) 1 * signProjector (P + P - 1) 1 = P := by
  have hsign : signProjector (P + P - 1) 1 = P := by
    simp [signProjector]
    module
  rw [hsign, hP]

/-- Commutation of the observables with a diagonal plaquette, even in
addition to their required mutual commutation, does not fix the ranks. -/
theorem diagonalPlaquette_distinct_signature_multiplicities (w : Fin 4 → ℂ) :
    ∃ (A B : BoundaryMatrix) (hA : Aᴴ = A) (hAA : A * A = 1)
      (hB : Bᴴ = B) (hBB : B * B = 1),
      Commute A (Matrix.diagonal w) ∧ Commute B (Matrix.diagonal w) ∧
      ((jointSignatureResolution A A hA hA hAA hAA (Commute.refl A)).proj (1, 1)).rank = 3 ∧
      ((jointSignatureResolution B B hB hB hBB hBB (Commute.refl B)).proj (1, 1)).rank = 2 := by
  let P := rootedSpatialProjector
  let Q := pauliCharacterPlusProjector 1
  have hP := reflectedProjector P rootedSpatialProjector_selfadjoint rootedSpatialProjector_idempotent
  have hQ := reflectedProjector Q (pauliCharacterPlusProjector_selfadjoint 1)
    (pauliCharacterPlusProjector_idempotent 1)
  refine ⟨P + P - 1, Q + Q - 1, hP.1, hP.2, hQ.1, hQ.2, ?_, ?_, ?_, ?_⟩
  · suffices h : Commute P (Matrix.diagonal w) from
      (h.add_left h).sub_left (Commute.one_left _)
    change Matrix.diagonal _ * Matrix.diagonal w = Matrix.diagonal w * Matrix.diagonal _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  · suffices h : Commute Q (Matrix.diagonal w) from
      (h.add_left h).sub_left (Commute.one_left _)
    change Matrix.diagonal _ * Matrix.diagonal w = Matrix.diagonal w * Matrix.diagonal _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  · change (signProjector (P + P - 1) 1 * signProjector (P + P - 1) 1).rank = 3
    rw [reflection_positive_jointProjector _ rootedSpatialProjector_idempotent]
    exact rootedSpatialProjector_rank
  · change (signProjector (Q + Q - 1) 1 * signProjector (Q + Q - 1) 1).rank = 2
    rw [reflection_positive_jointProjector _ (pauliCharacterPlusProjector_idempotent 1)]
    exact pauliCharacterPlusProjector_rank 1 (by decide)

private theorem idempotentMatrix_trace_eq_rank {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) :
    Matrix.trace P = (P.rank : ℂ) := by
  have idem : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    apply LinearMap.ext
    intro x
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    simpa [Matrix.mulVec_mulVec] using congrArg (fun M : Matrix ι ι ℂ => M *ᵥ x) hP
  have htrace := (LinearMap.IsIdempotentElem.isProj_range _ idem).trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at htrace
  exact htrace

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Generalization of the one-sided rank: the multiplicities of the two
chosen signature spaces multiply on a complete rectangular corner. -/
theorem signatureCorner_rank (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (i : L) (n : R) :
    (cornerProjection PL PR i n).rank = (PL.proj i).rank * (PR.proj n).rank := by
  have idem := idempotentMatrix_trace_eq_rank
    (by simpa using cornerProjection_product PL PR i i n n)
  have hL := idempotent_trace_eq_rank (by simpa using PL.orthogonal i i)
  have hR := idempotent_trace_eq_rank (by simpa using PR.orthogonal n n)
  rw [cornerProjection, twoSided, Matrix.trace_kronecker, Matrix.trace_transpose,
    hL, hR] at idem
  exact_mod_cast idem.symm

/-- The defect as a map from one signature corner into another. Matrix
multiplication here represents composition of superoperators. -/
def signatureDefectBlock (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (D : Superoperator (Fin 4))
    (target source : L × R) : Superoperator (Fin 4) :=
  cornerProjection PL PR target.1 target.2 * D *
    cornerProjection PL PR source.1 source.2

private theorem act_mul_eq_comp (A B : Superoperator (Fin 4)) (X : BoundaryMatrix) :
    act (A * B) X = act A (act B X) := by
  ext i j
  change ((A * B) *ᵥ vec X) (i, j) = (A *ᵥ vec (act B X)) (i, j)
  rw [vec_act, Matrix.mulVec_mulVec]

/-- A sector projector commuting with a defect sends each sample into the
range of that same defect, even when the projector is defined on the whole
window. -/
theorem projected_defect_mem_range (P D : Superoperator (Fin 4))
    (h : Commute P D) (X : BoundaryMatrix) :
    act P (act D X) ∈ Set.range (act D) := by
  refine ⟨act P X, ?_⟩
  rw [← act_mul_eq_comp, ← act_mul_eq_comp, h.eq]

theorem signatureDefectBlock_apply (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (D : Superoperator (Fin 4))
    (target source : L × R) (X : BoundaryMatrix) :
    act (signatureDefectBlock PL PR D target source) X =
      PL.proj target.1 * act D (PL.proj source.1 * X * PR.proj source.2) *
        PR.proj target.2 := by
  simp only [signatureDefectBlock, act_mul_eq_comp, cornerProjection_apply]

theorem signatureDefectBlock_sum (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (hL : PL.support = 1) (hR : PR.support = 1)
    (D : Superoperator (Fin 4)) :
    ∑ a : L × R, ∑ b : L × R, signatureDefectBlock PL PR D a b = D := by
  have hsum : ∑ a : L × R, cornerProjection PL PR a.1 a.2 = 1 := by
    rw [Fintype.sum_prod_type, cornerProjection_sum, hL, hR, twoSided,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  simp_rw [signatureDefectBlock, ← Matrix.mul_sum, ← Matrix.sum_mul, hsum,
    mul_one, one_mul]

/-- Once an operator commutes with every signature-corner projector, it
commutes with the defect precisely when it commutes with every transition
block. This tests the operator algebra generated by the transitions. -/
theorem signatureDefectBlock_commute_iff (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (hL : PL.support = 1) (hR : PR.support = 1)
    (Y D : Superoperator (Fin 4))
    (hcorner : ∀ a : L × R, Commute Y (cornerProjection PL PR a.1 a.2)) :
    (∀ a b : L × R, Commute Y (signatureDefectBlock PL PR D a b)) ↔ Commute Y D := by
  constructor
  · intro hblock
    have hsum : Commute Y (∑ a : L × R, ∑ b : L × R, signatureDefectBlock PL PR D a b) := by
      change Y * (∑ a : L × R, ∑ b : L × R, signatureDefectBlock PL PR D a b) =
        (∑ a : L × R, ∑ b : L × R, signatureDefectBlock PL PR D a b) * Y
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => (hblock a b).eq
    simpa only [signatureDefectBlock_sum PL PR hL hR] using hsum
  · intro h a b
    exact ((hcorner a).mul_right h).mul_right (hcorner b)

section TransitionAlgebra

variable {ResolutionPair Plaquette : Type*}

/-- Keep the corner projectors from every applicable pair of signature
resolutions. Zero signature spaces may use the same label types as nonzero
spaces in a different resolution. -/
def signatureCornerProjectors (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) : Set (Superoperator (Fin 4)) :=
  {P | ∃ (r : ResolutionPair) (a : L × R), P = cornerProjection (PL r) (PR r) a.1 a.2}

/-- The finite-dimensional unital star algebra generated by the corner
projectors and every represented transition between corners. `W` gives the
represented plaquette actions, so each defect is `W p - 1`. -/
def signatureTransitionAlgebra (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4)) : StarSubalgebra ℂ (Superoperator (Fin 4)) :=
  StarAlgebra.adjoin ℂ
    (signatureCornerProjectors PL PR ∪
      {T | ∃ (r : ResolutionPair) (p : Plaquette) (a b : L × R),
        T = signatureDefectBlock (PL r) (PR r) (W p - 1) a b})

/-- The transitions retain the entire action of all the plaquettes. One
complete pair suffices to recover each action, and the other pairs still
contribute their corner projectors to the generated algebra. -/
theorem signatureTransitionAlgebra_eq_adjoin
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1) :
    signatureTransitionAlgebra PL PR W =
      StarAlgebra.adjoin ℂ (signatureCornerProjectors PL PR ∪ Set.range W) := by
  classical
  let A := StarAlgebra.adjoin ℂ (signatureCornerProjectors PL PR ∪ Set.range W)
  have corner_mem (q : ResolutionPair) (a : L × R) :
      cornerProjection (PL q) (PR q) a.1 a.2 ∈ A :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨q, a, rfl⟩)
  change signatureTransitionAlgebra PL PR W = A
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    intro T hT
    rcases hT with hc | ⟨q, p, a, b, rfl⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl hc)
    · have hp : W p ∈ A := StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩)
      exact A.mul_mem (A.mul_mem (corner_mem q a) (A.sub_mem hp A.one_mem)) (corner_mem q b)
  · apply StarAlgebra.adjoin_le
    intro T hT
    rcases hT with hc | ⟨p, rfl⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl hc)
    · have hdefect : W p - 1 ∈ signatureTransitionAlgebra PL PR W := by
        rw [← signatureDefectBlock_sum (PL r) (PR r) hL hR (W p - 1)]
        apply (signatureTransitionAlgebra PL PR W).sum_mem
        intro a _
        apply (signatureTransitionAlgebra PL PR W).sum_mem
        intro b _
        exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨r, p, a, b, rfl⟩)
      have hsum : (W p - 1) + 1 ∈ signatureTransitionAlgebra PL PR W :=
        add_mem hdefect (one_mem _)
      rwa [sub_add_cancel] at hsum

end TransitionAlgebra

def complementaryResolution (P : BoundaryMatrix)
    (hPstar : Pᴴ = P) (hP : P * P = P) : ProjectionResolution (Fin 2) (Fin 4) where
  proj a := if a = 0 then 1 - P else P
  support := 1
  selfadjoint a := by
    fin_cases a <;> simp [Matrix.conjTranspose_sub, hPstar]
  orthogonal a b := by
    obtain ⟨hpq, hqp, hqq⟩ := orthogonalProjection_blocks hP
    fin_cases a <;> fin_cases b <;> simp [hP, hpq, hqp, hqq]
  sum_eq := by simp [Fin.sum_univ_two]

/-- The left signature distinguishes the rooted temporal line from its
orthogonal complement. This retains the threefold multiplicity on the left. -/
def rootedLeftResolution : ProjectionResolution (Fin 2) (Fin 4) :=
  complementaryResolution rootedSpatialProjector
    rootedSpatialProjector_selfadjoint rootedSpatialProjector_idempotent

/-- The right signature records the sign of one Pauli character. -/
def rootedRightResolution (s : Fin 4) : ProjectionResolution (Fin 2) (Fin 4) :=
  complementaryResolution (pauliCharacterPlusProjector s)
    (pauliCharacterPlusProjector_selfadjoint s) (pauliCharacterPlusProjector_idempotent s)

private theorem complementaryRank (P : BoundaryMatrix) (hP : P * P = P) :
    (1 - P).rank + P.rank = 4 := by
  have h := idempotent_trace_eq_rank (orthogonalProjection_blocks hP).2.2
  rw [Matrix.trace_sub, idempotent_trace_eq_rank hP, Matrix.trace_one,
    Fintype.card_fin, sub_eq_iff_eq_add] at h
  exact_mod_cast h.symm

theorem rootedLeftMultiplicity (i : Fin 2) :
    (rootedLeftResolution.proj i).rank = if i = 0 then 1 else 3 := by
  fin_cases i
  · change (1 - rootedSpatialProjector).rank = 1
    have h := complementaryRank _ rootedSpatialProjector_idempotent
    rw [rootedSpatialProjector_rank] at h
    omega
  · exact rootedSpatialProjector_rank

theorem rootedRightMultiplicity (s : Fin 4) (hs : s ≠ 0) (n : Fin 2) :
    ((rootedRightResolution s).proj n).rank = 2 := by
  fin_cases n
  · change (1 - pauliCharacterPlusProjector s).rank = 2
    have h := complementaryRank _ (pauliCharacterPlusProjector_idempotent s)
    rw [pauliCharacterPlusProjector_rank _ hs] at h
    omega
  · exact pauliCharacterPlusProjector_rank s hs

theorem rootedSignatureCorner_ranks (s : Fin 4) (hs : s ≠ 0) (i n : Fin 2) :
    (cornerProjection rootedLeftResolution (rootedRightResolution s) i n).rank =
      if i = 0 then 2 else 6 := by
  rw [signatureCorner_rank, rootedLeftMultiplicity, rootedRightMultiplicity _ hs]
  split <;> decide

/-- The four rooted rectangular spaces all occur as projections of the same
stationary defect hull. Invariance under the defect actions is a separate
question tested by the transition blocks. -/
theorem rootedSignatureCorners_occur_together
    (s : Fin 4) : ∃ V : BoundaryMatrix, IsMatrixUnitary V ∧
      ∀ i n : Fin 2, ∀ X : BoundaryMatrix,
        ∃ Y ∈ completeDefectBimodule (stationaryPauliDefect V),
          act (cornerProjection rootedLeftResolution (rootedRightResolution s) i n) Y =
            act (cornerProjection rootedLeftResolution (rootedRightResolution s) i n) X := by
  refine ⟨stationaryFullParent, stationaryFullParent_unitary, ?_⟩
  intro i n X
  refine ⟨X, ?_, rfl⟩
  rw [stationaryPauliDefect_complete_eq_top _ stationaryFullParent_completeDefectBimodule_eq_top]
  exact Submodule.mem_top

private theorem signature_plaquette_defect_apply (W X : BoundaryMatrix) :
    act (twoSided W Wᴴ - 1) X = adjointAction W X - X := by
  ext i j
  have h := congrArg (fun Y : BoundaryMatrix => Y i j) (act_twoSided W Wᴴ X)
  change ((twoSided W Wᴴ - 1) *ᵥ vec X) (i, j) = (W * X * Wᴴ) i j - X i j
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
  exact congrArg (fun z : ℂ => z - X i j) h

set_option maxHeartbeats 3000000 in
/-- The full-parent spatial-plus signature corner does have a nonzero
transition into the spatial-minus signature corner. -/
theorem rootedSignature_fullParent_spatial_transition :
    let W := stationaryPauliParentPlaquette stationaryFullParent 0
    act (signatureDefectBlock rootedLeftResolution (rootedRightResolution 1)
      (twoSided W Wᴴ - 1) (1, 0) (1, 1)) (E (1 : Fin 4) 0) 1 3 = (1 / 2 : ℂ) := by
  intro W
  have hsource : rootedLeftResolution.proj 1 * E (1 : Fin 4) 0 *
      (rootedRightResolution 1).proj 1 = E (1 : Fin 4) 0 := by
    change rootedRank32CornerMap 1 (E (1 : Fin 4) 0) = E (1 : Fin 4) 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rootedRank32CornerMap_apply_entry, E, Matrix.single_apply, pauliFourierCharacter]
  have htarget (Y : BoundaryMatrix) :
      (rootedLeftResolution.proj 1 * Y * (rootedRightResolution 1).proj 0) 1 3 = Y 1 3 := by
    change (rootedSpatialProjector * Y * (1 - pauliCharacterPlusProjector 1)) 1 3 = Y 1 3
    norm_num [rootedSpatialProjector, pauliCharacterPlusProjector, Matrix.mul_sub,
      Matrix.diagonal_mul, Matrix.mul_diagonal, pauliFourierCharacter]
  rw [signatureDefectBlock_apply, hsource, htarget, signature_plaquette_defect_apply]
  change adjointAction W (E (1 : Fin 4) 0) 1 3 - E (1 : Fin 4) 0 1 3 = _
  rw [stationaryFullPlaquette_markedLeakage]
  simp [E]

/-- Translating by the difference of the two branch labels exchanges the
directions of a stationary plaquette. -/
theorem stationaryPlaquette_adjoint_by_branch (V : BoundaryMatrix) (mu nu : Fin 4) :
    adjointAction (boundaryWindowBranch (pauliProductLabel mu nu))
      (stationaryPlaquetteMatrix V (mu, nu)) = (stationaryPlaquetteMatrix V (mu, nu))ᴴ := by
  have swapFirst : pauliProductLabel (pauliProductLabel mu nu) mu = nu := by
    fin_cases mu <;> fin_cases nu <;> decide
  have swapSecond : pauliProductLabel (pauliProductLabel mu nu) nu = mu := by
    fin_cases mu <;> fin_cases nu <;> decide
  rw [stationaryPlaquetteMatrix_pauliConjugation, swapFirst, swapSecond]
  exact (stationaryPlaquetteMatrix_star V (mu, nu)).symm

theorem stationaryPlaquette_det_eq_one (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (mu nu : Fin 4) : (stationaryPlaquetteMatrix V (mu, nu)).det = 1 := by
  let A := stationaryBoundaryFourWindow V mu
  let B := stationaryBoundaryFourWindow V nu
  have hA : (A * Aᴴ).det = (1 : BoundaryMatrix).det :=
    congrArg Matrix.det (stationaryBoundaryFourWindow_unitary V hV mu).2
  have hB : (B * Bᴴ).det = (1 : BoundaryMatrix).det :=
    congrArg Matrix.det (stationaryBoundaryFourWindow_unitary V hV nu).2
  simp only [Matrix.det_mul, Matrix.det_one] at hA hB
  change (A * B * Aᴴ * Bᴴ).det = 1
  simp only [Matrix.det_mul]
  calc
    A.det * B.det * Aᴴ.det * Bᴴ.det = (A.det * Aᴴ.det) * (B.det * Bᴴ.det) := by ring
    _ = 1 := by rw [hA, hB, mul_one]


















end
end BoundaryV2
