module
public import Solution.JointBase
@[expose] public section

/-!
# The local frame marginal of the coherent future record

The D062 inclusion keeps both continuation indices. Only the partial trace over
the word label turns this coherent state into the mixture of frame corners.
These proofs use the definitions of the pinned Challenge directly.
-/

namespace PalomarChallenge.Part9Draft.FutureMarginal
open Part8Draft
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- The Kronecker and vectorization calculations use the conventions of
-- Solution/JointBase.lean, Q_pairing and BoundaryV2.trace_pair.
private theorem pauli_pair (μ ν : Fin 4) :
    Matrix.trace ((pauli μ)ᴴ * pauli ν) = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    apply Complex.ext <;>
    norm_num [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, Complex.mul_re, Complex.mul_im]

private theorem word_pair (k : ℕ) (w v : Word k) :
    Matrix.trace ((Q k w)ᴴ * Q k v) = if w = v then (2 : ℂ)^k else 0 := by
  induction k with
  | zero =>
    have h : w = v := Subsingleton.elim (α := Unit) w v
    rw [h, ite_eq_left rfl, pow_zero]
    change Matrix.trace ((1 : Operator Unit)ᴴ * (1 : Operator Unit)) = (1 : ℂ)
    simp
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    obtain ⟨v,ν⟩ := v
    change Matrix.trace ((Q k w ⊗ₖ pauli μ)ᴴ * (Q k v ⊗ₖ pauli ν)) =
      if (w,μ) = (v,ν) then _ else _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, ih, pauli_pair]
    by_cases h : w = v <;> by_cases h' : μ = ν <;> simp [h,h',pow_succ]

private theorem trace_pair {ι : Type} [Fintype ι] (A B : Operator ι) :
    star (vec A) ⬝ᵥ vec B = Matrix.trace (Aᴴ * B) := by
  simp only [vec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private theorem length_sq (k : ℕ) (w : Word k) :
    (hsLength (Q k w) : ℂ)^2 = (2 : ℂ)^k := by
  have h : (pairing (Q k w) (Q k w)).re = (2 : ℝ)^k := by
    simp only [pairing, word_pair, ite_true]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hs : hsLength (Q k w) ^ 2 = (2 : ℝ)^k := by
    rw [hsLength, h, Real.sq_sqrt (by positivity)]
  exact_mod_cast hs

/-- Normalization in D062 agrees with the explicit D032 factor. -/
theorem normalized_word (k : ℕ) (w : Word k) :
    normalizedCorner (Q k w) = frameCorner k w := by
  ext a b
  simp only [normalizedCorner, rawOuter, normalizedQ, frameCorner, frameElement,
    Matrix.vecMulVec_apply, vec, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← length_sq k w, ← inv_pow]
  ring

abbrev Coord (k : ℕ) := FrameIndex k × FrameIndex k

def ray (k : ℕ) (w : Word k) := vec (normalizedQ (Q k w))

theorem ray_inner (k : ℕ) (w v : Word k) :
    star (ray k w) ⬝ᵥ ray k v = if w = v then 1 else 0 := by
  unfold ray
  rw [trace_pair]
  simp only [normalizedQ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, word_pair, Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  by_cases h : w = v
  · subst v
    have hne : (hsLength (Q k w) : ℂ) ≠ 0 := by
      intro he
      have e := length_sq k w
      rw [he, zero_pow (by decide : 2 ≠ 0)] at e
      exact (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0)) e.symm
    simp only [ite_true, ← length_sq k w]
    field_simp
  · simp [h]

theorem corner_trace (k : ℕ) (w : Word k) :
    Matrix.trace (frameCorner k w) = 1 := by
  rw [← normalized_word, normalizedCorner, rawOuter, Matrix.trace_vecMulVec,
    dotProduct_comm]
  exact (ray_inner k w w).trans (ite_eq_left rfl)

private theorem iso_rank {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : Matrix κ ι ℂ) (h : Uᴴ * U = 1) (R : Operator ι) :
    (U * R * Uᴴ).rank = R.rank := by
  have inv : Uᴴ * (U * R * Uᴴ) * U = R := by
    calc
      _ = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [h, one_mul, mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      R.rank = (Uᴴ * (U * R * Uᴴ) * U).rank := congrArg Matrix.rank inv.symm
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem corner_rank (k : ℕ) (w : Word k) : (frameCorner k w).rank = 1 := by
  let U : Matrix (Coord k) Unit ℂ := fun a _ => ray k w a
  have h : Uᴴ * U = 1 := by
    ext i j
    cases i; cases j
    rw [Matrix.one_apply_eq]
    exact (ray_inner k w w).trans (ite_eq_left rfl)
  have outer : U * (1 : Operator Unit) * Uᴴ = frameCorner k w := by
    rw [Matrix.mul_one, ← normalized_word]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  rw [← outer, iso_rank U h, Matrix.rank_one, Fintype.card_unit]

/-- Trace out the explicit continuation label. -/
def traceLabels (k L : ℕ) (Y : Operator (FutureIndex k L)) :
    Superoperator (FrameIndex (k+L)) :=
  fun a b => ∑ η : Word L, Y (a,η) (b,η)

/-- The two distinct continuation indices survive in the joint state. -/
theorem coherent_entry (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L))
    (a b : Coord (k+L)) (η ξ : Word L) :
    futureAssembly k j L R (a,η) (b,ξ) =
      ray (k+L) (appendWord j L η) a * R η ξ *
        star (ray (k+L) (appendWord j L ξ) b) := by
  simp [futureAssembly, Matrix.mul_apply, Matrix.conjTranspose_apply, futureInclusion,
    ray, apply_ite star, ite_mul, mul_ite]

/-- The frame marginal is the sum of the actual D032 corners with the
diagonal record weights, even for records that have coherences. -/
theorem marginal (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    traceLabels k L (futureAssembly k j L R) =
      ∑ η : Word L, R η η • frameCorner (k+L) (appendWord j L η) := by
  ext a b
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro η _
  rw [coherent_entry, Matrix.smul_apply, smul_eq_mul, ← normalized_word]
  rw [mul_comm (ray _ _ _), mul_assoc]
  rfl

theorem marginal_trace (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    Matrix.trace (traceLabels k L (futureAssembly k j L R)) = Matrix.trace R := by
  rw [marginal, Matrix.trace_sum]
  simp only [Matrix.trace_smul, corner_trace, smul_eq_mul, mul_one]
  rfl

private theorem append_injective (k : ℕ) (j : Word k) (L : ℕ) :
    Function.Injective (appendWord j L) := by
  induction L with
  | zero =>
    exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | succ n h =>
    rintro ⟨u,μ⟩ ⟨v,ν⟩ e
    change (appendWord j n u, μ) = (appendWord j n v, ν) at e
    exact Prod.ext (h (Prod.mk.inj e).1) (Prod.mk.inj e).2

/-- The columns are the distinct normalized Pauli vectors of the suffixes. -/
def suffixMap (k : ℕ) (j : Word k) (L : ℕ) :
    Matrix (Coord (k+L)) (Word L) ℂ :=
  fun a η => ray (k+L) (appendWord j L η) a

theorem suffix_isometry (k : ℕ) (j : Word k) (L : ℕ) :
    (suffixMap k j L)ᴴ * suffixMap k j L = 1 := by
  ext η ξ
  rw [Matrix.one_apply]
  change star (ray (k+L) (appendWord j L η)) ⬝ᵥ ray (k+L) (appendWord j L ξ) = _
  simp only [ray_inner, (append_injective k j L).eq_iff]

theorem marginal_diagonal (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    traceLabels k L (futureAssembly k j L R) =
      suffixMap k j L * Matrix.diagonal (fun η => R η η) * (suffixMap k j L)ᴴ := by
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro η _
  rw [coherent_entry, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rfl

/-- Every record weight can be read back in its own ordered suffix line. -/
theorem recover_diagonal (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    (suffixMap k j L)ᴴ * traceLabels k L (futureAssembly k j L R) * suffixMap k j L =
      Matrix.diagonal (fun η => R η η) := by
  rw [marginal_diagonal, Matrix.mul_assoc, Matrix.mul_assoc,
    suffix_isometry, Matrix.mul_one, ← Matrix.mul_assoc,
    suffix_isometry, Matrix.one_mul]

/-- The number of nonzero weights, not the cardinality of the label set,
gives the reduced rank. The joint coherent state can have a different rank. -/
theorem marginal_rank (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    (traceLabels k L (futureAssembly k j L R)).rank =
      Nat.card {η : Word L // R η η ≠ 0} := by
  classical
  rw [marginal_diagonal, iso_rank _ (suffix_isometry k j L), Matrix.rank_diagonal,
    Nat.card_eq_fintype_card]

theorem marginal_positive (k : ℕ) (j : Word k) (L : ℕ)
    {R : Operator (Word L)} (h : R.PosSemidef) :
    (traceLabels k L (futureAssembly k j L R)).PosSemidef := by
  rw [marginal_diagonal]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact Matrix.posSemidef_diagonal_iff.mpr (fun _ => h.diag_nonneg)

/-- D062 applied to the actual D055 prefix matrix. The algebraic identity
also holds at a null prefix, without interpreting it as a conditional state. -/
theorem future_state_marginal (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    traceLabels k L (futureState V k j L) =
      ∑ η : Word L, ((prefixMatrix V k j L) η η / Matrix.trace (prefixMatrix V k j L)) •
        frameCorner (k+L) (appendWord j L η) := by
  rw [futureState, marginal]
  simp only [futureRecord, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem future_state_trace (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    Matrix.trace (traceLabels k L (futureState V k j L)) = 1 := by
  rw [futureState, marginal_trace, futureRecord, Matrix.trace_smul,
    smul_eq_mul, inv_mul_cancel₀ h]

/-- Complex overlap in the ordered Pauli basis. The two factors of
√2 in the denominator come from the input and output rays. -/
def overlap (W : WindowOperator) (μ : Fin 4) : ℂ :=
  (2 : ℂ)⁻¹ * (star (vec (pauli μ)) ⬝ᵥ W *ᵥ vec (pauli 0))

private theorem unrotate (μ : Fin 4) :
    (windowLeft μ)ᴴ *ᵥ vec (pauli μ) = vec (pauli 0) := by
  funext ⟨a,b⟩
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [windowLeft, leftAction, twoSided, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, vec, pauli, Matrix.one_apply, Complex.star_def]

theorem recorded_ray (W : WindowOperator) (μ : Fin 4) :
    recordedBlock W μ *ᵥ vec (pauli 0) = overlap W μ • vec (pauli 0) := by
  rw [recordedBlock, pauliLine, rawOuter, Matrix.mul_smul, Matrix.mul_vecMulVec,
    unrotate, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext a
  change (2:ℂ)⁻¹ * (vec (pauli 0) a * (star (vec (pauli μ)) ⬝ᵥ W *ᵥ vec (pauli 0))) = _
  simp only [Pi.smul_apply, smul_eq_mul, overlap]
  ring

/-- Product of actual overlaps along the chosen continuation. -/
def amplitude (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → ℂ
  | 0, _ => 1
  | n+1, (η,μ) => amplitude V k j n η * overlap (V (k+n) (appendWord j n η)) μ

theorem continuation_ray (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    continuation V k j n η *ᵥ vec (pauli 0) = amplitude V k j n η • vec (pauli 0) := by
  induction n with
  | zero => simp [continuation, amplitude]
  | succ n ih =>
    obtain ⟨η,μ⟩ := η
    rw [continuation, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      recorded_ray, smul_smul, amplitude]

private theorem line_trace : Matrix.trace (pauliLine 0) = 1 := by
  rw [pauliLine, rawOuter, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct_comm, trace_pair, pauli_pair]
  norm_num

theorem omega_overlap (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) :
    omegaBlock V k j n η ξ =
      (amplitude V k j n η * star (amplitude V k j n ξ)) • pauliLine 0 := by
  have hra : star (vec (pauli 0)) ᵥ* (continuation V k j n ξ)ᴴ =
      star (amplitude V k j n ξ • vec (pauli 0)) := by
    rw [← continuation_ray, Matrix.star_mulVec]
  rw [omegaBlock, pauliLine, rawOuter, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, continuation_ray, hra, star_smul,
    Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  simp only [smul_smul]
  congr 1
  ring

def prefixRay (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :=
  amplitude V 0 () (k+L) (appendWord j L η)

theorem prefix_outer (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    prefixMatrix V k j L =
      Matrix.vecMulVec (prefixRay V k j L) (star (prefixRay V k j L)) := by
  ext η ξ
  unfold prefixMatrix historyMatrix
  erw [omega_overlap V 0 () (k+L) _ _, Matrix.trace_smul, line_trace, smul_eq_mul, mul_one]
  rfl

theorem prefix_positive (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    (prefixMatrix V k j L).PosSemidef := by
  rw [prefix_outer]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem prefix_rank_le (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    (prefixMatrix V k j L).rank ≤ 1 := by
  rw [prefix_outer]
  exact Matrix.rank_vecMulVec_le _ _

theorem weight_overlap (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    historyWeight V k j n η = ‖amplitude V k j n η‖ ^ 2 := by
  rw [historyWeight, omega_overlap, Matrix.trace_smul, line_trace,
    smul_eq_mul, mul_one, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem rank_one_of_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Operator ι) (h : A.rank ≤ 1) (ht : A.trace ≠ 0) :
    A.rank = 1 := by
  refine le_antisymm h (Nat.one_le_iff_ne_zero.mpr ?_)
  intro hz
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
  have hA : A = 0 := Matrix.toLin'.injective (hz.trans Matrix.mulVecLin_zero.symm)
  exact ht (by rw [hA, Matrix.trace_zero])

theorem prefix_rank (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    (prefixMatrix V k j L).rank = 1 :=
  rank_one_of_trace _ (prefix_rank_le V k j L) h

theorem future_record_rank (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    (futureRecord V k j L).rank = 1 := by
  apply rank_one_of_trace
  · rw [futureRecord, prefix_outer, ← Matrix.smul_vecMulVec]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [futureRecord, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h]
    exact one_ne_zero

theorem inclusion_isometry (k : ℕ) (j : Word k) (L : ℕ) :
    (futureInclusion k j L)ᴴ * futureInclusion k j L = 1 := by
  ext η ξ
  rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, futureInclusion, apply_ite star, star_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : η = ξ
  · subst ξ
    simp only [ite_true]
    exact (ray_inner (k+L) (appendWord j L η) (appendWord j L η)).trans (ite_eq_left rfl)
  · simp [h]

theorem assembly_rank (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    (futureAssembly k j L R).rank = R.rank :=
  iso_rank _ (inclusion_isometry k j L) _

theorem assembly_trace (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    Matrix.trace (futureAssembly k j L R) = Matrix.trace R := by
  rw [futureAssembly, Matrix.trace_mul_cycle, inclusion_isometry, one_mul]

theorem future_record_positive (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    (futureRecord V k j L).PosSemidef := by
  unfold futureRecord
  have hp := prefix_positive V k j L
  exact hp.smul (inv_nonneg.mpr hp.trace_nonneg)

/-- For a prefix of nonzero trace the D062 state is pure before the
continuation register is traced out. The marginal rank can be larger. -/
theorem coherent_pure (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    (futureState V k j L).PosSemidef ∧
    Matrix.trace (futureState V k j L) = 1 ∧
    (futureState V k j L).rank = 1 := by
  refine ⟨(future_record_positive V k j L).mul_mul_conjTranspose_same _, ?_, ?_⟩
  · rw [futureState, assembly_trace, futureRecord, Matrix.trace_smul,
      smul_eq_mul, inv_mul_cancel₀ h]
  · rw [futureState, assembly_rank, future_record_rank V k j L h]

/-- The output window corner is fixed after conditioning. This statement
concerns the window factor alone and says nothing about equality of prefixes. -/
theorem conditional_line (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (η : Word L) (h : historyWeight V k j L η ≠ 0) :
    conditionalRecord V k j L η = pauliLine 0 := by
  have hw : (historyWeight V k j L η : ℂ) =
      amplitude V k j L η * star (amplitude V k j L η) := by
    rw [weight_overlap, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [conditionalRecord, omega_overlap, ← hw, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast h), one_smul]

theorem future_diagonal (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    futureRecord V k j L η η =
      (‖prefixRay V k j L η‖ ^ 2 : ℝ) / Matrix.trace (prefixMatrix V k j L) := by
  unfold futureRecord
  rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [prefix_outer, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exactly the nonzero path amplitudes contribute to the reduced rank. -/
theorem reduced_rank (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    (traceLabels k L (futureState V k j L)).rank =
      Nat.card {η : Word L // prefixRay V k j L η ≠ 0} := by
  rw [futureState, marginal_rank]
  have he : (fun η : Word L => futureRecord V k j L η η ≠ 0) =
      (fun η => prefixRay V k j L η ≠ 0) := by
    funext η
    simp [future_diagonal, h]
  exact congrArg (fun p => Nat.card (Subtype p)) he


end
end PalomarChallenge.Part9Draft.FutureMarginal
