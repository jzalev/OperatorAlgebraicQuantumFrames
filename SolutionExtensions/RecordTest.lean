module
public import DirectStationarity
public import WindowRecordActions
@[expose] public section

namespace RecordTest
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedActiveResolution RectangleTest
open ParticleEnumeration ActualUpperSectorMatch FullSectorClosedSymmetry RetainedClosedExtension
open PartVSourceInclusion
open scoped Matrix BigOperators Classical ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

theorem left_mem (V : U4) (p : Face) (i : labels V p) :
    twoSided ((res V p).proj i) 1 ∈ actualSectorAlgebra V := by
  let E := (res V p).proj i
  have hm : (∑ j : labels V p, twoSided E ((res V p).proj j)) ∈ actualSectorAlgebra V := by
    apply Subalgebra.sum_mem (actualSectorAlgebra V).toSubalgebra
    intro j _
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p,p,i.val,j.val,rfl⟩)
  have hsum : ∀ s : Finset (labels V p), (∑ j ∈ s, twoSided E ((res V p).proj j)) =
      twoSided E (∑ j ∈ s, (res V p).proj j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [twoSided]
    | @insert e s he ih =>
      rw [Finset.sum_insert he,Finset.sum_insert he,ih]
      simp only [twoSided,Matrix.transpose_add,Matrix.kronecker_add]
  have h : (∑ j, (res V p).proj j) = 1 := (res V p).sum_eq
  rw [hsum,h] at hm
  exact hm

def block (B : Matrix Index (Fin 3) ℂ) (C : Matrix Index (Fin 2) ℂ) :=
  B ⊗ₖ C.map (starRingEnd ℂ)

theorem block_comp (B : Matrix Index (Fin 3) ℂ) (C : Matrix Index (Fin 2) ℂ)
    (hc : Cᴴ*C=1) (E : M) :
    (block B C)ᴴ * twoSided E 1 * block B C = (Bᴴ*E*B) ⊗ₖ (1:Operator (Fin 2)) := by
  have hs : (C.map (starRingEnd ℂ))ᴴ = Cᴴ.map (starRingEnd ℂ) := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.map_apply]
    rfl
  have hcc : Cᴴ.map (starRingEnd ℂ) * C.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hc, Matrix.map_one] <;> simp
  rw [block,twoSided,Matrix.conjTranspose_kronecker,hs,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.transpose_one,Matrix.mul_one,hcc]

theorem compressed_commute {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℂ) (S : Operator ι) (T : Operator κ) (A : Operator ι)
    (hs : IsMatrixUnitary S) (ht : IsMatrixUnitary T) (h : S*J=J*T) (ha : Commute S A) :
    Commute T (Jᴴ*A*J) := by
  have hj := IsometricCommutantTransfer.adjoint_intertwining J S T hs ht h
  change T*(Jᴴ*A*J)=Jᴴ*A*J*T
  calc
    _ = (T*Jᴴ)*A*J := by simp only [Matrix.mul_assoc]
    _ = Jᴴ * (S*A) * J := by rw [← hj]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha.eq]; simp only [Matrix.mul_assoc,h]

def left3 (U : Matrix.unitaryGroup (Fin 3) ℂ) := U.val ⊗ₖ (1:Operator (Fin 2))
theorem left3_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) : IsMatrixUnitary (left3 U) := by
  have hu : IsMatrixUnitary U.val := U.property
  constructor <;> simp only [left3,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,hu.1,hu.2,Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- The exact upper-column embedding used in the other enumeration. -/
def inclusion (V : U4) (B : Matrix Index (Fin 3) ℂ) (C : Matrix Index (Fin 2) ℂ) :=
  upperColumn V * block B C

theorem necessary (V : U4) (B : Matrix Index (Fin 3) ℂ) (C : Matrix Index (Fin 2) ℂ)
    (hc : Cᴴ*C=1) (U : Matrix.unitaryGroup (Fin 3) ℂ) (W : RecordMatrix)
    (hw : IsMatrixUnitary W) (hs : stationary V W)
    (h : operatorLift W * inclusion V B C = inclusion V B C * left3 U)
    (p : Face) (i : labels V p) :
    Commute U.val (Bᴴ * (res V p).proj i * B) := by
  have hu : IsMatrixUnitary (operatorLift W) := by
    constructor
    · exact operatorLift_gram W hw.1
    · rw [← operatorLift_star,← operatorLift_mul,hw.2,operatorLift_one]
  have h0 := compressed_commute _ _ _ _ hu (left3_unitary U) h (hs _ (left_mem V p i))
  have he (A : EndM) : (inclusion V B C)ᴴ * (upperColumn V * A * (upperColumn V)ᴴ) *
      inclusion V B C = (block B C)ᴴ * A * block B C := by
    rw [inclusion,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (upperColumn V)ᴴ (upperColumn V),
      upper_gram,Matrix.one_mul]
  rw [he,block_comp B C hc] at h0
  have hh := h0.eq
  unfold left3 at hh
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul, Matrix.one_mul] at hh
  change U.val * _ = _ * U.val
  ext a b
  have ht := congrArg (fun D : Operator (Fin 3 × Fin 2) => D (a,0) (b,0)) hh
  simpa [Matrix.kroneckerMap_apply] using ht

/-- No parent admits both full active support of this rectangle and the
whole left U(3) through the linked history stationarity test. -/
theorem linked_obstruction (V : U4) (P Q : M) (hp : P.rank = 3) (hq : Q.rank = 2)
    (ps : Pᴴ=P) (qs : Qᴴ=Q) (pi : P*P=P) (qi : Q*Q=Q)
    (B : Matrix Index (Fin 3) ℂ) (hb : B*Bᴴ=P)
    (C : Matrix Index (Fin 2) ℂ) (hc : Cᴴ*C=1) :
    (∃ X : M, act (activeSupport V) (P*X*Q) ≠ P*X*Q) ∨
    (∃ U : Matrix.unitaryGroup (Fin 3) ℂ, ¬ ∃ W : RecordMatrix,
        IsMatrixUnitary W ∧ stationary V W ∧
        operatorLift W * inclusion V B C = inclusion V B C * left3 U) := by
  rcases DirectStationarity.obstruction V P Q hp hq ps qs pi qi B hb with hh|⟨p,i,U,Y,hne⟩
  · exact Or.inl hh
  right
  refine ⟨U,?_⟩
  rintro ⟨W,hw,hs,hh⟩
  have hm := necessary V B C hc U W hw hs hh p i
  apply hne
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hm.eq]

theorem column_support {n : ℕ} (B : Matrix Index (Fin n) ℂ) (hb : Bᴴ*B=1) :
    (B*Bᴴ).rank = n ∧ (B*Bᴴ)ᴴ=B*Bᴴ ∧ (B*Bᴴ)*(B*Bᴴ)=B*Bᴴ := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self B,
      hb, Matrix.rank_one, Fintype.card_fin]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ B,hb,Matrix.mul_one]

/-- All parents, all ordered orthonormal embeddings, no trial support,
phase choice, event hypothesis, or supplied representation data. -/
theorem no_complete_stationary_32 (V : U4) (B : Matrix Index (Fin 3) ℂ)
    (C : Matrix Index (Fin 2) ℂ) (hb : Bᴴ*B=1) (hc : Cᴴ*C=1) :
    (∃ Y : Matrix (Fin 3) (Fin 2) ℂ, B*Y*Cᴴ ∉ RetainedTernaryHull.activeSpace V) ∨
    (∃ U : Matrix.unitaryGroup (Fin 3) ℂ, ¬ ∃ W : RecordMatrix,
        IsMatrixUnitary W ∧ stationary V W ∧
        operatorLift W * inclusion V B C = inclusion V B C * left3 U) := by
  obtain ⟨hp,hs,hi⟩ := column_support B hb
  obtain ⟨hq,ht,hj⟩ := column_support C hc
  rcases linked_obstruction V _ _ hp hq hs ht hi hj B rfl C hc with ⟨X,hx⟩|hu
  · left
    refine ⟨Bᴴ*X*C,?_⟩
    rintro ⟨Z,hz⟩
    change act (activeSupport V) Z = _ at hz
    apply hx
    have hh : (B*Bᴴ)*X*(C*Cᴴ) = B * (Bᴴ*X*C) * Cᴴ := by simp only [Matrix.mul_assoc]
    rw [hh, ← hz, ← act_composition,support_idem]
  · exact Or.inr hu



end
end RecordTest
