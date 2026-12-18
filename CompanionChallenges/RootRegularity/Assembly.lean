module
public import Solution.JointBase
@[expose] public section

/-!
Local assembly in the matrix-unit coordinates of the main solution.
Uses the definitions in D032, D055(a), D062(b.iii), without using any
of the proof obligations stated in the challenge. The equalities include
all off-diagonal entries. The compression is initially unnormalised.
-/
namespace OAQF.Assembly
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false

def join {k : ℕ} (i : FrameIndex k) : (L : ℕ) → FrameIndex L → FrameIndex (k+L)
  | 0, _ => i
  | L+1, (a,b) => (join i L a,b)

abbrev Pair (k : ℕ) := FrameIndex k × FrameIndex k

def coords {k L : ℕ} (a : Pair k) (b : Pair L) : Pair (k+L) :=
  (join a.1 L b.1, join a.2 L b.2)

theorem join_Q {k : ℕ} (j : Word k) (L : ℕ) (η : Word L)
    (a : Pair k) (b : Pair L) :
    vec (Q (k+L) (appendWord j L η)) (coords a b) =
      vec (Q k j) a * vec (Q L η) b := by
  induction L with
  | zero =>
    obtain ⟨⟨⟩, ⟨⟩⟩ := b
    change Q k j a.1 a.2 = Q k j a.1 a.2 * (1 : Operator Unit) () ()
    simp
  | succ L ih =>
    obtain ⟨η, μ⟩ := η
    obtain ⟨⟨u,v⟩,⟨w,x⟩⟩ := b
    change vec (Q (k+L) (appendWord j L η)) (coords a (u,w)) * pauli μ v x =
      vec (Q k j) a * (vec (Q L η) (u,w) * pauli μ v x)
    rw [ih, mul_assoc]

theorem Q_self (k : ℕ) (j : Word k) :
    pairing (Q k j) (Q k j) = (2 : ℂ)^k := by
  unfold pairing
  induction k with
  | zero =>
    change (Matrix.trace ((1 : Operator Unit)ᴴ * (1 : Operator Unit)) : ℂ) = (2 : ℂ)^0
    simp
  | succ k ih =>
    obtain ⟨w,μ⟩ := j
    change Matrix.trace ((Q k w ⊗ₖ pauli μ)ᴴ * (Q k w ⊗ₖ pauli μ)) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.trace_kronecker, ih, pow_succ]
    have hp : Matrix.trace ((pauli μ)ᴴ * pauli μ) = 2 := by
      fin_cases μ <;> norm_num [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def]
    rw [hp]

theorem length_Q (k : ℕ) (j : Word k) :
    hsLength (Q k j) = Real.sqrt (2^k) := by
  rw [hsLength, Q_self]
  have h : ((2:ℂ)^k).re = (2:ℝ)^k := by
    rw [show (2:ℂ)^k = ((2:ℝ)^k : ℂ) by norm_cast]
    norm_cast
  rw [h]

theorem join_normalized_Q {k : ℕ} (j : Word k) (L : ℕ) (η : Word L)
    (a : Pair k) (b : Pair L) :
    vec (normalizedQ (Q (k+L) (appendWord j L η))) (coords a b) =
      vec (normalizedQ (Q k j)) a * vec (normalizedQ (Q L η)) b := by
  have h := join_Q j L η a b
  unfold vec at h ⊢
  simp only [normalizedQ, Matrix.smul_apply, smul_eq_mul, length_Q, h, pow_add,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2^k by positivity), Complex.ofReal_mul, mul_inv]
  ring

theorem corner_entry {k : ℕ} (j : Word k) (a b : Pair k) :
    frameCorner k j a b =
      vec (normalizedQ (Q k j)) a * star (vec (normalizedQ (Q k j)) b) := by
  have sq : (hsLength (Q k j) : ℂ)^2 = (2:ℂ)^k := by
    rw [length_Q]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2^k by positivity)
  simp only [frameCorner, frameElement, rawOuter, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, normalizedQ, vec, star_mul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← sq]
  ring

theorem assembly_entry {k L : ℕ} (j : Word k) (R : Operator (Word L))
    (a b : Pair (k+L)) (η ξ : Word L) :
    futureAssembly k j L R (a,η) (b,ξ) =
      vec (normalizedQ (Q (k+L) (appendWord j L η))) a * R η ξ *
      star (vec (normalizedQ (Q (k+L) (appendWord j L ξ))) b) := by
  simp [futureAssembly, Matrix.mul_apply, Matrix.conjTranspose_apply, futureInclusion,
    ite_mul, mul_ite, apply_ite star]

def rootWord : Word 0 := ()

def rootPair : Pair 0 := ((),())

theorem root_entry : vec (normalizedQ (Q 0 rootWord)) rootPair = 1 := by
  simp only [normalizedQ, length_Q, pow_zero, Real.sqrt_one, Complex.ofReal_one,
             inv_one, one_smul]
  change (1 : Operator Unit) () () = 1
  simp

theorem root_assembly_entry {L : ℕ} (R : Operator (Word L))
    (c d : Pair L) (η ξ : Word L) :
    futureAssembly 0 rootWord L R (coords rootPair c,η) (coords rootPair d,ξ) =
      vec (normalizedQ (Q L η)) c * R η ξ * star (vec (normalizedQ (Q L ξ)) d) := by
  rw [assembly_entry, join_normalized_Q, join_normalized_Q, root_entry,
      one_mul, one_mul]

/-- D062(b.iii) local assembly after pairing the prefix and suffix coordinates.
The factor on the left in the product is precisely D032. -/
theorem assembly_factors {k L : ℕ} (j : Word k) (R : Operator (Word L))
    (a b : Pair k) (c d : Pair L) (η ξ : Word L) :
    futureAssembly k j L R (coords a c,η) (coords b d,ξ) =
      frameCorner k j a b *
        futureAssembly 0 rootWord L R (coords rootPair c,η) (coords rootPair d,ξ) := by
  rw [assembly_entry, join_normalized_Q, join_normalized_Q,
      corner_entry, root_assembly_entry, star_mul]
  ring

/-- Remove the definite prefix from the record indices, leaving its
Pauli support in the two matrix indices. No assumption on D or its trace. -/
theorem condition_assembly {k L : ℕ} (j : Word k) (D : Operator (Word (k+L)))
    (a b : Pair (k+L)) (η ξ : Word L) :
    futureAssembly 0 rootWord (k+L) D
      (coords rootPair a, appendWord j L η)
      (coords rootPair b, appendWord j L ξ) =
    futureAssembly k j L
      (fun u v => D (appendWord j L u) (appendWord j L v)) (a,η) (b,ξ) := by
  rw [root_assembly_entry]
  exact (assembly_entry j (fun u v => D (appendWord j L u) (appendWord j L v)) a b η ξ).symm

/-- D055(a) and D062(b.iii) for the same root history operator. -/
theorem condition_history (V : ParentDirections) {k L : ℕ} (j : Word k)
    (a b : Pair (k+L)) (η ξ : Word L) :
    futureAssembly 0 rootWord (k+L) (historyMatrix V (k+L))
      (coords rootPair a, appendWord j L η)
      (coords rootPair b, appendWord j L ξ) =
    futureAssembly k j L (prefixMatrix V k j L) (a,η) (b,ξ) :=
  condition_assembly j (historyMatrix V (k+L)) a b η ξ


/-- Split binary indices at the prefix length, with no choice of basis. -/
def splitAt (k : ℕ) : (L : ℕ) → FrameIndex (k+L) → FrameIndex k × FrameIndex L
  | 0, i => (i,())
  | L+1, (u,v) =>
    let p := splitAt k L u
    (p.1, (p.2,v))

theorem join_split (k L : ℕ) (i : FrameIndex (k+L)) :
    join (splitAt k L i).1 L (splitAt k L i).2 = i := by
  induction L with
  | zero => rfl
  | succ L ih =>
    obtain ⟨u,v⟩ := i
    exact congrArg (fun z => (z,v)) (ih u)

theorem split_join (k L : ℕ) (i : FrameIndex k) (u : FrameIndex L) :
    splitAt k L (join i L u) = (i,u) := by
  induction L with
  | zero => cases u; rfl
  | succ L ih =>
    obtain ⟨u,v⟩ := u
    exact congrArg (fun z : FrameIndex k × FrameIndex L => (z.1,(z.2,v))) (ih u)

/-- The factorization's entry map accounts for every matrix coordinate exactly once. -/
def coordinateEquiv (k L : ℕ) : Pair k × Pair L ≃ Pair (k+L) where
  toFun p := coords p.1 p.2
  invFun p := (((splitAt k L p.1).1, (splitAt k L p.2).1),
               ((splitAt k L p.1).2, (splitAt k L p.2).2))
  left_inv := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [coords, split_join]
  right_inv := by
    rintro ⟨a,b⟩
    simp only [coords, join_split]

theorem normalized_mass (L : ℕ) (η : Word L) :
    ∑ c : Pair L, vec (normalizedQ (Q L η)) c *
      star (vec (normalizedQ (Q L η)) c) = 1 := by
  have pair : pairing (normalizedQ (Q L η)) (normalizedQ (Q L η)) = 1 := by
    have sq : (hsLength (Q L η) : ℂ)^2 = (2:ℂ)^L := by
      rw [length_Q]
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2^L by positivity)
    have nz : (hsLength (Q L η) : ℂ) ≠ 0 := by
      intro hn
      have pos : (2:ℂ)^L ≠ 0 := pow_ne_zero L (by norm_num)
      apply pos
      rw [← sq, hn]
      norm_num
    have h := Q_self L η
    unfold pairing at h ⊢
    simp only [normalizedQ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, h, map_inv₀, Complex.star_def, Complex.conj_ofReal, ← sq]
    field_simp
  rw [← pair, Fintype.sum_prod_type]
  simp only [pairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
             Matrix.conjTranspose_apply, vec]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

def traceSuffix {k L : ℕ} (Y : Operator (FutureIndex k L)) : Superoperator (FrameIndex k) :=
  fun a b => ∑ η : Word L, ∑ c : Pair L, Y (coords a c,η) (coords b c,η)

/-- Exact matrix-unit partial trace, including nonunit trace and zero weight. -/
theorem trace_assembly {k L : ℕ} (j : Word k) (R : Operator (Word L)) :
    traceSuffix (futureAssembly k j L R) = (Matrix.trace R) • frameCorner k j := by
  ext a b
  simp only [traceSuffix, assembly_factors j R, root_assembly_entry, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro η _
  calc
    _ = ∑ c : Pair L, R η η * frameCorner k j a b *
        (vec (normalizedQ (Q L η)) c * star (vec (normalizedQ (Q L η)) c)) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by rw [← Finset.mul_sum, normalized_mass, mul_one]

theorem recover_corner {k L : ℕ} (j : Word k) (R : Operator (Word L))
    (hR : Matrix.trace R = 1) :
    traceSuffix (futureAssembly k j L R) = frameCorner k j := by
  rw [trace_assembly, hR, one_smul]

/-- In the state of D062 the normalization condition is imposed only when
the prefix has positive weight. -/
theorem recover_future_state (V : ParentDirections) {k : ℕ} (j : Word k) (L : ℕ)
    (h : 0 < (Matrix.trace (prefixMatrix V k j L)).re) :
    traceSuffix (futureState V k j L) = frameCorner k j := by
  apply recover_corner
  have hn : Matrix.trace (prefixMatrix V k j L) ≠ 0 := by
    intro he
    rw [he] at h
    exact (lt_irrefl (0:ℝ)) h
  rw [futureRecord, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hn]

theorem inclusion_isometry {k : ℕ} (j : Word k) (L : ℕ) :
    (futureInclusion k j L)ᴴ * futureInclusion k j L = 1 := by
  ext η ξ
  change (∑ a : Pair (k+L) × Word L,
    star (if a.2 = η then vec (normalizedQ (Q (k+L) (appendWord j L a.2))) a.1 else 0) *
      (if a.2 = ξ then vec (normalizedQ (Q (k+L) (appendWord j L a.2))) a.1 else 0)) =
      if η = ξ then 1 else 0
  rw [Fintype.sum_prod_type]
  by_cases h : η = ξ
  · subst ξ
    simp only [apply_ite star, star_zero, ite_mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [mul_comm (star _) _]
    exact normalized_mass _ _
  · simp [h, Ne.symm h]

theorem retraction {k L : ℕ} (j : Word k) (R : Operator (Word L)) :
    (futureInclusion k j L)ᴴ * futureAssembly k j L R * futureInclusion k j L = R := by
  let J := futureInclusion k j L
  have hJ : Jᴴ * J = 1 := inclusion_isometry _ _
  calc
    _ = (Jᴴ * J) * R * (Jᴴ * J) := by simp only [futureAssembly, J, Matrix.mul_assoc]
    _ = R := by rw [hJ, one_mul, mul_one]

open scoped ComplexOrder in
/-- Full support characterization, with JJ* the joint projection onto
the chosen prefix and agreement between the suffix and the record. -/
theorem unique_record_iff {k L : ℕ} (j : Word k) (Y : Operator (FutureIndex k L))
    (hY : Y.PosSemidef) (ht : Matrix.trace Y = 1) :
    (∃! R : Operator (Word L), R.PosSemidef ∧ Matrix.trace R = 1 ∧
      futureAssembly k j L R = Y) ↔
    let P := futureInclusion k j L * (futureInclusion k j L)ᴴ
    P * Y * P = Y := by
  let J := futureInclusion k j L
  have hJ : Jᴴ * J = 1 := inclusion_isometry _ _
  constructor
  · rintro ⟨R, ⟨_, _, rfl⟩, _⟩
    calc
      _ = J * ((Jᴴ * J) * R * (Jᴴ * J)) * Jᴴ := by
        simp only [J, futureAssembly, Matrix.mul_assoc]
      _ = _ := by rw [hJ, one_mul, mul_one]; rfl
  · intro hp
    let R := Jᴴ * Y * J
    have hR : futureAssembly k j L R = Y := by
      calc
        _ = (J * Jᴴ) * Y * (J * Jᴴ) := by simp only [futureAssembly, J, R, Matrix.mul_assoc]
        _ = Y := hp
    have trR : Matrix.trace R = 1 := by
      have h : Matrix.trace (J * R * Jᴴ) = 1 :=
        (congrArg Matrix.trace hR).trans ht
      rwa [Matrix.trace_mul_cycle, hJ, one_mul] at h
    refine ⟨R, ⟨hY.conjTranspose_mul_mul_same J, trR, hR⟩, ?_⟩
    rintro B ⟨_, _, hb⟩
    exact (retraction j B).symm.trans (by rw [hb])

open scoped ComplexOrder in
theorem unit_expectation {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Y : Operator ι) (hP : Pᴴ = P) (hid : P * P = P)
    (hY : Y.PosSemidef) (ht : Y.trace = 1) :
    P * Y * P = Y ↔ (P * Y).trace = 1 := by
  constructor
  · intro h
    have p : P * Y = Y := by
      calc
        _ = P * (P * Y * P) := by rw [h]
        _ = Y := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hid, h]
    rw [p, ht]
  intro h
  let B := 1 - P
  have bStar : Bᴴ = B := by rw [show B = 1-P from rfl, Matrix.conjTranspose_sub,
                                Matrix.conjTranspose_one, hP]
  have bId : B * B = B := by
    unfold B
    rw [Matrix.sub_mul, Matrix.mul_sub P, Matrix.mul_one, hid, sub_self, sub_zero, Matrix.one_mul]
  have z : (Bᴴ * Y * B).trace = 0 := by
    rw [Matrix.trace_mul_cycle, bStar, bId, show B = 1-P from rfl, Matrix.sub_mul, one_mul,
        Matrix.trace_sub, ht, h, sub_self]
  have right : Y * B = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace] at z
    have nonneg : ∀ i ∈ Finset.univ, 0 ≤ (Bᴴ * (Y * B)).diag i := by
      intro i _
      exact hY.dotProduct_mulVec_nonneg (fun a => B a i)
    have each := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp z
    ext i j
    have hj : Y *ᵥ (fun a => B a j) = 0 :=
      hY.dotProduct_mulVec_zero_iff.mp (each j (Finset.mem_univ j))
    exact congrFun hj i
  have left : B * Y = 0 := by
    have eq := congrArg Matrix.conjTranspose right
    rw [Matrix.conjTranspose_mul, hY.isHermitian.eq, bStar, Matrix.conjTranspose_zero] at eq
    exact eq
  unfold B at right left
  rw [Matrix.mul_sub, mul_one, sub_eq_zero] at right
  rw [Matrix.sub_mul, one_mul, sub_eq_zero] at left
  exact (congrArg (fun M => M * P) left.symm).trans right.symm

open scoped ComplexOrder in
theorem unique_record_iff_unit_expectation {k L : ℕ} (j : Word k)
    (Y : Operator (FutureIndex k L)) (hY : Y.PosSemidef) (ht : Matrix.trace Y = 1) :
    (∃! R : Operator (Word L), R.PosSemidef ∧ Matrix.trace R = 1 ∧
      futureAssembly k j L R = Y) ↔
      Matrix.trace ((futureInclusion k j L * (futureInclusion k j L)ᴴ) * Y) = 1 := by
  apply (unique_record_iff j Y hY ht).trans
  refine unit_expectation _ _ ?_ ?_ hY ht
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (futureInclusion k j L) _ (futureInclusion k j L),
        inclusion_isometry, Matrix.mul_one]

end
end OAQF.Assembly
#print axioms OAQF.Assembly.assembly_factors
#print axioms OAQF.Assembly.condition_history
#print axioms OAQF.Assembly.coordinateEquiv
#print axioms OAQF.Assembly.recover_corner
#print axioms OAQF.Assembly.recover_future_state
#print axioms OAQF.Assembly.unique_record_iff
#print axioms OAQF.Assembly.unique_record_iff_unit_expectation
