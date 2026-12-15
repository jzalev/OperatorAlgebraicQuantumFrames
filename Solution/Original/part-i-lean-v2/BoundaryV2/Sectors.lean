module
public import BoundaryV2.Coordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Order.Setoid.Basic
@[expose] public section

/-!
# §1(iv–v), §2(ii–iii,v) · Pauli lines, leaves and their parent ensemble

The two-copy coordinate is used here once it is available. An elementary
outcome of a measurement is distinct from a freely chosen unitary direction.
The quotient theorem specifies the three properties a measurement must supply.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

section Pauli

/-- I₂, σₓ, σᵧ and σ_z in the order used for the four proposed sectors. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

theorem pauli_trace_inner (i j : Fin 4) :
    Matrix.trace ((pauli i)ᴴ * pauli j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, Complex.mul_re, Complex.mul_im]

theorem pauli_linearIndependent : LinearIndependent ℂ pauli := by
  rw [linearIndependent_iff']
  intro indices coefficients hSum i hi
  have hInner := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℂ => Matrix.trace ((pauli i)ᴴ * M)) hSum
  change Matrix.trace ((pauli i)ᴴ * ∑ j ∈ indices, coefficients j • pauli j) =
    Matrix.trace ((pauli i)ᴴ * 0) at hInner
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    pauli_trace_inner, mul_zero, Matrix.trace_zero] at hInner
  rw [Finset.sum_eq_single i] at hInner
  · simpa [smul_eq_mul] using hInner
  · intro j _ hji
    simp [Ne.symm hji]
  · exact fun h => (h hi).elim

/-- The four Pauli lines span the new operator factor. This basis assertion
is independent of whether a refinement selects these lines. -/
noncomputable def pauliBasis : Module.Basis (Fin 4) ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank pauli_linearIndependent (by simp [Module.finrank_matrix])

/-- Part I.1(iv), in a sector basis the commutant of all line projections
is exactly the diagonal algebra. This gives maximality in Pauli coordinates. -/
theorem commutes_with_line_projections_iff_diagonal (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ i : Fin 4, Commute A (Matrix.diagonal (fun j => if j = i then 1 else 0))) ↔
      ∃ d : Fin 4 → ℂ, A = Matrix.diagonal d := by
  constructor
  · intro h
    refine ⟨A.diag, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · have hEntry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (h j).eq
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hij, hij]
        using hEntry
  · rintro ⟨d, rfl⟩ i
    show Matrix.diagonal d * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal d
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact mul_comm _ _

end Pauli

theorem pauli_selfadjoint (μ : Fin 4) : (pauli μ)ᴴ = pauli μ := by
  fin_cases μ <;> apply Matrix.ext <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem pauli_square (μ : Fin 4) : pauli μ * pauli μ = 1 := by
  fin_cases μ <;> apply Matrix.ext <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem pauli_resolution : (∑ μ, rawOuter (pauli μ) (pauli μ)) =
    (2 : ℂ) • (1 : Superoperator (Fin 2)) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Fin.sum_univ_four, rawOuter, vec, Matrix.vecMulVec_apply,
      Matrix.one_apply, Matrix.smul_apply]

/-- Each atom is the actual line projection in the original matrix coordinates.
The inverse factor follows from Tr(σ†σ)=2. -/
def pauliLine (μ : Fin 4) : Superoperator (Fin 2) := (2:ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)

theorem pauliLine_product (μ ν : Fin 4) :
    pauliLine μ * pauliLine ν = if μ = ν then pauliLine μ else 0 := by
  simp only [pauliLine, Matrix.smul_mul, Matrix.mul_smul, outer_mul, pauli_trace_inner]
  by_cases h : μ = ν
  · subst ν; simp [smul_smul]
  · simp [h]

theorem pauliLine_selfadjoint (μ : Fin 4) : (pauliLine μ)ᴴ = pauliLine μ := by
  simp [pauliLine,Matrix.conjTranspose_smul,outer_adjoint]

theorem pauliLine_sum : (∑ μ, pauliLine μ) = 1 := by
  simp only [pauliLine, ← Finset.smul_sum, pauli_resolution, smul_smul]
  norm_num

theorem act_rawOuter {ι : Type*} [Fintype ι] (A B X : Operator ι) :
    act (rawOuter A B) X = Matrix.trace (Bᴴ * X) • A := by
  apply Matrix.ext
  intro i j
  simp only [act,rawOuter,Matrix.vecMulVec_mulVec,trace_pair,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,vec]
  exact mul_comm _ _

theorem pauli_measurement (μ : Fin 4) (X : Operator (Fin 2)) :
    act (pauliLine μ) X = ((2 : ℂ)⁻¹ * Matrix.trace ((pauli μ)ᴴ * X)) • pauli μ := by
  have hs (a : ℂ) (S : Superoperator (Fin 2)) :
      act (a • S) X = a • act S X := by
    ext i j; simp [act,Matrix.smul_mulVec,Matrix.smul_apply]
  rw [pauliLine,hs,act_rawOuter,smul_smul]

/-- Maximality in the matrix-unit coordinates, without first changing bases.
Every commuting superoperator is a linear combination of the four actual atoms. -/
theorem pauli_masa (S : Superoperator (Fin 2)) :
    (∀ μ, S * pauliLine μ = pauliLine μ * S) ↔
    ∃ f : Fin 4 → ℂ, S = ∑ μ, f μ • pauliLine μ := by
  constructor
  · intro comm
    refine ⟨fun μ => (2:ℂ)⁻¹ * Matrix.trace ((pauli μ)ᴴ * act S (pauli μ)), ?_⟩
    calc
      S = S * ∑ μ, pauliLine μ := by rw [pauliLine_sum, mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro μ _
        have idem : pauliLine μ * pauliLine μ = pauliLine μ := by simp [pauliLine_product]
        calc
          S * pauliLine μ = pauliLine μ * S * pauliLine μ := by rw [← comm,mul_assoc,idem]
          _ = _ := by
            simp only [pauliLine,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
            rw [mul_assoc,outer_left,outer_mul,smul_smul]
            ring_nf
  · rintro ⟨f,rfl⟩ ν
    rw [Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Matrix.smul_mul,Matrix.mul_smul,pauliLine_product,pauliLine_product]
    by_cases h : μ = ν
    · subst ν; rfl
    · simp [h,Ne.symm h]

/-- Physical indices at the next grade are (old, copy). Their vectorized
coordinates regroup by ((old row, old column), (copy row, copy column)). -/
theorem parent_ensemble {ι : Type*} (Q : Operator ι) (p q : ι × ι)
    (r s : Fin 2 × Fin 2) :
    (∑ μ, rawOuter (Q ⊗ₖ pauli μ) (Q ⊗ₖ pauli μ)
      ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) =
      rawOuter Q Q p q * (((2 : ℂ) • (1 : Superoperator (Fin 2))) r s) := by
  rw [← pauli_resolution, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [rawOuter, vec, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.kroneckerMap_apply,
    star_mul]
  ring

theorem parent_line_resolution {ι : Type*} (Q : Operator ι) {d : ℂ} (hd : d ≠ 0)
    (p q : ι × ι) (r s : Fin 2 × Fin 2) :
    (∑ μ, (2*d)⁻¹ * rawOuter (Q ⊗ₖ pauli μ) (Q ⊗ₖ pauli μ)
      ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) =
      (d⁻¹ * rawOuter Q Q p q) * (1 : Superoperator (Fin 2)) r s := by
  rw [← Finset.mul_sum, parent_ensemble, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- Pauli extension on any supported, possibly zero-extended, involution. -/
theorem involution_step {ι : Type*} [Fintype ι] (Q P : Operator ι)
    (hstar : Qᴴ = Q) (hsq : Q * Q = P) (μ : Fin 4) :
    (Q ⊗ₖ pauli μ)ᴴ = Q ⊗ₖ pauli μ ∧
    (Q ⊗ₖ pauli μ) * (Q ⊗ₖ pauli μ) = P ⊗ₖ (1 : Operator (Fin 2)) := by
  constructor
  · rw [Matrix.conjTranspose_kronecker, hstar, pauli_selfadjoint]
  · rw [← Matrix.mul_kronecker_mul, hsq, pauli_square]

def FrameIndex : ℕ → Type
  | 0 => Unit
  | k+1 => FrameIndex k × Fin 2

def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Word k × Fin 4

instance frameFintype : (k : ℕ) → Fintype (FrameIndex k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))

instance wordFintype : (k : ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))

instance frameDecidable : (k : ℕ) → DecidableEq (FrameIndex k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))
instance wordDecidable : (k : ℕ) → DecidableEq (Word k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))

theorem frame_card (k : ℕ) : Fintype.card (FrameIndex k) = 2^k := by
  induction k with
  | zero => change Fintype.card Unit = 2^0; simp
  | succ k ih =>
    change Fintype.card (FrameIndex k × Fin 2) = 2^(k+1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]

theorem word_card (k : ℕ) : Fintype.card (Word k) = 4^k := by
  induction k with
  | zero => change Fintype.card Unit = 4^0; simp
  | succ k ih =>
    change Fintype.card (Word k × Fin 4) = 4^(k+1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]

def Q : (k : ℕ) → Word k → Operator (FrameIndex k)
  | 0, _ => 1
  | k+1, (w,μ) => Q k w ⊗ₖ pauli μ

/-- The leaf obtained by choosing the identity Pauli label at every grade. -/
def identityWord : (k : ℕ) → Word k
  | 0 => ()
  | k+1 => (identityWord k, 0)

@[simp] theorem identityWord_succ (k : ℕ) :
    identityWord (k+1) = (identityWord k, 0) := rfl

/-- The all-identity leaf exists at every finite grade and its involution is
the identity operator. -/
theorem Q_identityWord (k : ℕ) : Q k (identityWord k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change Q k (identityWord k) ⊗ₖ (1 : Operator (Fin 2)) = 1
      rw [ih]
      exact Matrix.one_kronecker_one

theorem Q_involution (k : ℕ) (w : Word k) :
    (Q k w)ᴴ = Q k w ∧ Q k w * Q k w = 1 := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    obtain ⟨hs,hp⟩ := ih w
    obtain ⟨a,b⟩ := involution_step _ _ hs hp μ
    exact ⟨a,b.trans Matrix.one_kronecker_one⟩

theorem Q_pairing (k : ℕ) (w v : Word k) :
    Matrix.trace ((Q k w)ᴴ * Q k v) = if w = v then ((2^k : ℕ) : ℂ) else 0 := by
  induction k with
  | zero =>
    have h : w = v := Subsingleton.elim (α := Unit) w v
    rw [h, (Q_involution 0 v).1, (Q_involution 0 v).2, Matrix.trace_one, frame_card]
    simp
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    obtain ⟨v,ν⟩ := v
    change Matrix.trace ((Q k w ⊗ₖ pauli μ)ᴴ * (Q k v ⊗ₖ pauli ν)) =
      if (w,μ) = (v,ν) then _ else _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      ih, pauli_trace_inner]
    by_cases h : w = v <;> by_cases h' : μ = ν <;> simp [h,h',pow_succ]

theorem Q_corner_scale (k : ℕ) (w : Word k) :
    rawOuter (Q k w) (Q k w) * rawOuter (Q k w) (Q k w) =
      ((2^k : ℕ) : ℂ) • rawOuter (Q k w) (Q k w) := by
  simp only [outer_mul, Q_pairing, ↓reduceIte]

theorem Q_corner_rank (k : ℕ) (w : Word k) : (rawOuter (Q k w) (Q k w)).rank = 1 := by
  have hle := Matrix.rank_vecMulVec_le (vec (Q k w)) (star (vec (Q k w)))
  change (rawOuter (Q k w) (Q k w)).rank ≤ 1 at hle
  have hpos : (rawOuter (Q k w) (Q k w)).rank ≠ 0 := by
    intro hz
    have h0 := Module.finrank_zero_iff.mp hz
    have hmap : (rawOuter (Q k w) (Q k w)).mulVecLin = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact Submodule.subsingleton_iff_eq_bot.mp h0
    have hm : rawOuter (Q k w) (Q k w) = 0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero, Matrix.toLin'_apply'] using hmap
    have htr := congrArg Matrix.trace hm
    have ht : Matrix.trace (rawOuter (Q k w) (Q k w)) =
        Matrix.trace ((Q k w)ᴴ * Q k w) := by
      rw [← trace_pair]
      simp only [Matrix.trace, Matrix.diag, rawOuter, Matrix.vecMulVec_apply, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    simp [ht, Q_pairing] at htr
  omega

/-- The rank-one support projector of the unscaled Liouville corner of a leaf. -/
def leafProjection (k : ℕ) (w : Word k) : Superoperator (FrameIndex k) :=
  ((2^k : ℕ) : ℂ)⁻¹ • rawOuter (Q k w) (Q k w)

theorem leafProjection_product (k : ℕ) (w v : Word k) :
    leafProjection k w * leafProjection k v = if w = v then leafProjection k w else 0 := by
  simp only [leafProjection,Matrix.smul_mul,Matrix.mul_smul,outer_mul,Q_pairing]
  by_cases h : w = v
  · subst v; simp [smul_smul]
  · simp [h]

theorem leafProjection_selfadjoint (k : ℕ) (w : Word k) :
    (leafProjection k w)ᴴ = leafProjection k w := by
  simp [leafProjection,Matrix.conjTranspose_smul,outer_adjoint]

/-- The actual four child line projectors sum to the lifted parent projector.
The two orderings of the four Hilbert indices are displayed explicitly. -/
theorem leaf_resolution (k : ℕ) (w : Word k) (p q : FrameIndex k × FrameIndex k)
    (r s : Fin 2 × Fin 2) :
    (∑ μ : Fin 4, leafProjection (k+1) (w,μ)
      ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) =
      leafProjection k w p q * (1 : Superoperator (Fin 2)) r s := by
  let d : ℂ := ((2^k : ℕ) : ℂ)
  have hd : d ≠ 0 := by simp [d]
  have scale : ((2^(k+1) : ℕ) : ℂ) = 2*d := by simp [d,pow_succ,mul_comm]
  change (∑ μ : Fin 4, ((2^(k+1) : ℕ) : ℂ)⁻¹ * rawOuter (Q k w ⊗ₖ pauli μ)
    (Q k w ⊗ₖ pauli μ) ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) =
    (d⁻¹ * rawOuter (Q k w) (Q k w) p q) * (1 : Superoperator (Fin 2)) r s
  rw [scale]
  exact parent_line_resolution (Q k w) hd p q r s

theorem leafProjection_injective (k : ℕ) : Function.Injective (leafProjection k) := by
  intro w v same
  by_contra diff
  have hz := leafProjection_product k w v
  rw [← same] at hz
  simp [leafProjection_product,diff] at hz
  have nonzero : rawOuter (Q k w) (Q k w) ≠ 0 := by
    intro h
    have rank := Q_corner_rank k w
    rw [h,Matrix.rank_zero] at rank
    contradiction
  simp [leafProjection,nonzero] at hz

/-- Gauge is equality of the selected corner and history projector after matching
the ordered parent coordinates. All entries here are already in those coordinates. -/
def recordGauge {O ι : Type*} (record : O → Superoperator ι × Superoperator ι) : Setoid O :=
  Setoid.ker record

/-- The selected-sector relation, coverage, and agreement with gauge are independent
hypotheses. No hypothesis here declares the cardinality of the quotient. -/
def resolvedQuotient {O ι : Type*} (record : O → Superoperator ι × Superoperator ι)
    (occurs : O → Fin 4 → Prop) (unique : ∀ o, ∃! μ, occurs o μ)
    (allFour : ∀ μ, ∃ o, occurs o μ)
    (same : ∀ x y, record x = record y ↔ ∃ μ, occurs x μ ∧ occurs y μ) :
    Quotient (recordGauge record) ≃ Fin 4 := by
  let sector (o : O) := Classical.choose (unique o)
  have occurs_sector (o : O) : occurs o (sector o) := (Classical.choose_spec (unique o)).1
  have only (o : O) {μ : Fin 4} (h : occurs o μ) : μ = sector o :=
    (Classical.choose_spec (unique o)).2 μ h
  have surj : Function.Surjective sector := by
    intro μ
    obtain ⟨o,h⟩ := allFour μ
    exact ⟨o,(only o h).symm⟩
  have heq : recordGauge record = Setoid.ker sector := by
    apply Setoid.ext
    intro x y
    change record x = record y ↔ sector x = sector y
    rw [same]
    constructor
    · rintro ⟨μ,hx,hy⟩; exact (only x hx).symm.trans (only y hy)
    · intro h; exact ⟨sector x,occurs_sector x,h ▸ occurs_sector y⟩
  rw [heq]
  exact Setoid.quotientKerEquivOfSurjective sector surj

/-- Specialize classification to the actual four child projectors of a fixed
parent. Once selection is specified, uniqueness follows from orthogonality.
Coverage and agreement of the history in the matched coordinates remain explicit. -/
def resolvedPauliChildren {O : Type*} (k : ℕ) (w : Word k)
    (record : O → Superoperator (FrameIndex (k+1)) × Superoperator (FrameIndex (k+1)))
    (selection : ∀ o, ∃ μ, (record o).1 = leafProjection (k+1) (w,μ))
    (coverage : ∀ μ, ∃ o, (record o).1 = leafProjection (k+1) (w,μ))
    (history : ∀ x y, (record x).1 = (record y).1 → (record x).2 = (record y).2) :
    Quotient (recordGauge record) ≃ Fin 4 := by
  apply resolvedQuotient record (fun o μ => (record o).1 = leafProjection (k+1) (w,μ))
  · intro o
    obtain ⟨μ,hμ⟩ := selection o
    refine ⟨μ,hμ,?_⟩
    intro ν hν
    have eq := leafProjection_injective (k+1) (hν.symm.trans hμ)
    exact congrArg Prod.snd eq
  · exact coverage
  · intro x y
    constructor
    · intro hxy
      obtain ⟨μ,hμ⟩ := selection x
      exact ⟨μ,hμ,hxy ▸ hμ⟩
    · rintro ⟨μ,hx,hy⟩
      have same := hx.trans hy.symm
      exact Prod.ext same (history x y same)

theorem frame_algebra_counts (k : ℕ) :
    Fintype.card (FrameIndex k × FrameIndex k) = 4^k ∧
    Fintype.card ((FrameIndex k × FrameIndex k) × (FrameIndex k × FrameIndex k)) = 16^k := by
  simp only [Fintype.card_prod,frame_card, ← mul_pow]
  norm_num

/-- A family of classified fibers gives a one-step parent-and-sector bijection. -/
def parentSectorEquiv {Parent Child : Type*} (parent : Child → Parent)
    (label : ∀ p, {c // parent c = p} ≃ Fin 4) : Child ≃ Parent × Fin 4 :=
  (Equiv.sigmaFiberEquiv parent).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd Parent (Fin 4)))

/-- Recursing on an actual one-step parent-and-sector bijection preserves each prefix. -/
def classifiedWords {F : ℕ → Type*} (root : F 0 ≃ Unit)
    (step : ∀ k, F (k+1) ≃ F k × Fin 4) : (k : ℕ) → F k ≃ Word k
  | 0 => root
  | k+1 => (step k).trans ((classifiedWords root step k).prodCongr (Equiv.refl _))

theorem leaf_count {F : ℕ → Type*} [∀ k, Fintype (F k)] (root : F 0 ≃ Unit)
    (step : ∀ k, F (k+1) ≃ F k × Fin 4) (k : ℕ) : Fintype.card (F k) = 4^k :=
  (Fintype.card_congr (classifiedWords root step k)).trans (word_card k)

/-- Split a concrete Pauli path into its prefix and tail, keeping all labels in order. -/
def splitWord (k : ℕ) : (n : ℕ) → Word (k+n) ≃ Word k × Word n
  | 0 => { toFun := fun w => (w,()), invFun := Prod.fst, left_inv := fun _ => rfl,
           right_inv := fun ⟨_,()⟩ => rfl }
  | n+1 => ((splitWord k n).prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc _ _ _)

def compatibleTails (k n : ℕ) (parentWord : Word k) :
    {w : Word (k+n) // (splitWord k n w).1 = parentWord} ≃ Word n where
  toFun w := (splitWord k n w.val).2
  invFun tail := ⟨(splitWord k n).symm (parentWord,tail),by simp⟩
  left_inv w := by
    apply Subtype.ext
    apply (splitWord k n).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext w.property.symm rfl
  right_inv tail := by simp

theorem compatible_prefix_count (k n : ℕ) (parentWord : Word k) :
    Nat.card {w : Word (k+n) // (splitWord k n w).1 = parentWord} = 4^n := by
  rw [Nat.card_congr (compatibleTails k n parentWord),Nat.card_eq_fintype_card,word_card]

theorem prefix_extensions (k K : ℕ) (h : k ≤ K) :
    Fintype.card (Fin (K-k) → Fin 4) = 4^(K-k) ∧ k + (K-k) = K := by simp [h]

/-- An endpoint is written in the ordered Pauli operator basis of the
generated two-copy frame. Its rank-one support is one specific Pauli line
exactly when it commutes with the four coordinate line projections. -/
theorem internal_effect_iff_sector (C : Matrix (Fin 4) (Fin 4) ℂ)
    (projector : C * C = C) (one : C.rank = 1) :
    (∀ i : Fin 4, Commute C (Matrix.diagonal (fun j => if j = i then 1 else 0))) ↔
      ∃! i : Fin 4, C = Matrix.diagonal (fun j => if j = i then 1 else 0) := by
  constructor
  · intro commutes
    obtain ⟨d,rfl⟩ := (commutes_with_line_projections_iff_diagonal C).mp commutes
    rw [Matrix.rank_diagonal] at one
    obtain ⟨i,unique⟩ := Fintype.card_eq_one_iff.mp one
    have value : d i.val = 1 := by
      have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.val i.val) projector
      have hsq : d i.val * d i.val = d i.val := by simpa [Matrix.diagonal_mul_diagonal] using h
      have hz : d i.val * (d i.val - 1) = 0 := by rw [mul_sub,hsq,mul_one,sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left i.property)
    have diagonal (j : Fin 4) : d j = if j = i.val then 1 else 0 := by
      split_ifs with h
      · simpa [h] using value
      · by_contra hj
        exact h (congrArg Subtype.val (unique ⟨j,hj⟩))
    refine ⟨i.val,congrArg Matrix.diagonal (funext diagonal),?_⟩
    intro j hj
    by_contra different
    have at_i := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i.val i.val) hj
    simp [value, Ne.symm different] at at_i
  · rintro ⟨i,hi,_⟩
    exact (commutes_with_line_projections_iff_diagonal C).mpr ⟨_,hi⟩



end
end BoundaryV2
