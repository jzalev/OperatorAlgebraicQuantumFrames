module
public import PartVMeasurementPOVM
@[expose] public section

/-! V.3(vii)(b,c): instantiate the existing Part III global-state
functional by the actual coherent Pauli refinement. Thus future weights
are not an independent fitted probability distribution. -/
namespace PartVMeasurementRecordState
open BoundaryV2 ChallengeIV PartVPropagation PartVReceivingFrame MarkedSignatures
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def outer (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (star x)

omit [Fintype ι] in
theorem outer_image (A : Matrix ι κ ℂ) (x : κ → ℂ) :
    A*outer x*Aᴴ=outer (A*ᵥx) := by
  rw [outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  ext p q
  simp only [outer,Matrix.vecMulVec_apply]
  congr 1
  change (∑ i,star (x i)*star (A q i))=star ((A*ᵥx) q)
  simp [Matrix.mulVec,dotProduct,star_mul,mul_comm]

theorem outer_trace (x : ι → ℂ) :
    (outer x).trace=((∑ i,Complex.normSq (x i):ℝ):ℂ) := by
  simp only [outer,Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,
    Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_sum]

def seed : Index → ℂ := fun p => (Real.sqrt 2:ℂ)⁻¹*(pauli 0) p.1 p.2

theorem seed_outer : outer seed=pauliLine 0 := by
  have hh : (Real.sqrt 2:ℂ)⁻¹*(Real.sqrt 2:ℂ)⁻¹=(2:ℂ)⁻¹ := by
    rw [← mul_inv,← sq]
    congr 1
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  ext p q
  simp only [outer,seed,pauliLine,rawOuter,Matrix.vecMulVec_apply,Pi.star_apply,
    vec,Matrix.smul_apply,smul_eq_mul,star_mul,star_inv₀,Complex.star_def,
    Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt 2:ℂ)⁻¹*(Real.sqrt 2:ℂ)⁻¹)*
        ((pauli 0) p.1 p.2*(starRingEnd ℂ) ((pauli 0) q.1 q.2)) := by ring
    _ = _ := by rw [hh]

def amplitude (W : WindowUnitaryFamily) (n : ℕ) : Word n × Index → ℂ :=
  column W n *ᵥ seed

theorem amplitude_density (W : WindowUnitaryFamily) (n : ℕ) :
    outer (amplitude W n)=coherent W n (pauliLine 0) := by
  rw [coherent_from_column,← seed_outer,outer_image]
  rfl

theorem amplitude_normalized (W : WindowUnitaryFamily) (n : ℕ) :
    ∑ p,Complex.normSq (amplitude W n p)=1 := by
  have he := outer_trace (amplitude W n)
  rw [amplitude_density,coherent_trace,trace_line] at he
  exact_mod_cast he.symm

def snapshot (W : WindowUnitaryFamily) (n : ℕ) : ClosedGlobalSnapshot (Word n) Index where
  amplitude := amplitude W n
  normalized := amplitude_normalized W n

theorem actual_global_density (W : WindowUnitaryFamily) (n : ℕ) :
    (snapshot W n).globalDensity=coherent W n (pauliLine 0) := amplitude_density W n

theorem actual_record_weight (W : WindowUnitaryFamily) (n : ℕ) (η : Word n) :
    ((snapshot W n).reducedWeight η:ℂ)=
      (historyBlock W n (pauliLine 0) η η).trace := by
  have he (a : Index) :
      (historyBlock W n (pauliLine 0) η η) a a=
        (Complex.normSq (amplitude W n (η,a)):ℂ) := by
    have h := congrArg (fun M => M (η,a) (η,a)) (actual_global_density W n)
    simpa only [ClosedGlobalSnapshot.globalDensity,snapshot,Complex.star_def,Complex.mul_conj,
      coherent,historyBlock] using h.symm
  simp only [ClosedGlobalSnapshot.reducedWeight,snapshot,Complex.ofReal_sum,
    Matrix.trace,Matrix.diag,he]

theorem actual_record_functional (W : WindowUnitaryFamily) (n : ℕ) (η : Word n) :
    (snapshot W n).forwardRecordExpectation (forwardRecordIndicator η)=
      (historyBlock W n (pauliLine 0) η η).trace := by
  rw [ClosedGlobalSnapshot.forwardRecordExpectation_indicator,actual_record_weight]

theorem actual_coherent_diagonal (W : WindowUnitaryFamily) (n : ℕ) (η : Word n) :
    (snapshot W n).forwardRecordExpectation (forwardRecordIndicator η)=
      PartVReceivingFrame.historyDensity W n (pauliLine 0) η η :=
  actual_record_functional W n η

theorem squared_norm_born (A : Matrix ι κ ℂ) (x : κ → ℂ) :
    (A*outer x*Aᴴ).trace=((∑ i,Complex.normSq ((A*ᵥx) i):ℝ):ℂ) := by
  rw [outer_image,outer_trace]

theorem definite_record [DecidableEq κ] (R : Operator κ) (μ ν : Fin 4) :
    (Matrix.single ν ν (1:ℂ) ⊗ₖ (1:Operator κ))*
      (Matrix.single μ μ (1:ℂ) ⊗ₖ R)*
      (Matrix.single ν ν (1:ℂ) ⊗ₖ (1:Operator κ))=
        if ν=μ then Matrix.single μ μ (1:ℂ) ⊗ₖ R else 0 := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  by_cases h : ν=μ
  · subst ν
    simp only [ite_true,Matrix.single_mul_single_same,one_mul]
  · have hz : Matrix.single ν ν (1:ℂ)*Matrix.single μ μ (1:ℂ)=0 :=
      Matrix.single_mul_single_of_ne (1:ℂ) ν ν μ h 1
    rw [hz,Matrix.zero_mul,Matrix.zero_kronecker,ite_eq_right h]

end
end PartVMeasurementRecordState
