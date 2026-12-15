module
public import PartV2TraceCoherence
public import ChallengeIV.ActualSectors
public import ChallengeIV.IV4Projection
@[expose] public section

/-! V.3(iv): compress the actual four Pauli-dilation input effects by
the central sectors derived from the actual defect algebra. No type/branch
commutation or additional projection sharpness is assumed. -/
namespace PartV3TypeEffects
open BoundaryV2 ChallengeIV RotatedRecordBaskets
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def inputEffect (V : U4) (μ : Fin 4) : EndM := leftAction (ball V μ)

theorem inputEffect_star (V : U4) (μ : Fin 4) :
    (inputEffect V μ)ᴴ=inputEffect V μ := by
  simp only [inputEffect,leftAction,twoSided,Matrix.transpose_one,
    Matrix.conjTranspose_kronecker,ball_star,Matrix.conjTranspose_one]

theorem inputEffect_idem (V : U4) (μ : Fin 4) :
    inputEffect V μ * inputEffect V μ=inputEffect V μ := by
  simp only [inputEffect,leftAction,twoSided,Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul,ball_product,ite_true,one_mul]

theorem inputEffect_sum (V : U4) : (∑ μ : Fin 4,inputEffect V μ)=1 := by
  have he : (∑ μ : Fin 4,inputEffect V μ)=(∑ μ : Fin 4,ball V μ) ⊗ₖ (1:M) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [inputEffect,leftAction,twoSided,Matrix.kroneckerMap_apply,Matrix.sum_apply,
      Finset.sum_mul]
  rw [he,ball_sum,Matrix.one_kronecker_one]

theorem inputEffect_positive (V : U4) (μ : Fin 4) :
    (inputEffect V μ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (inputEffect V μ)
  rwa [inputEffect_star,inputEffect_idem] at h

def compressed (V : U4) (P : EndM) (μ : Fin 4) : EndM :=
  P * inputEffect V μ * P

theorem compressed_sum (V : U4) (P : EndM) (hP : P*P=P) :
    (∑ μ : Fin 4,compressed V P μ)=P := by
  simp only [compressed,← Matrix.sum_mul,← Matrix.mul_sum,inputEffect_sum,mul_one,hP]

theorem compressed_positive (V : U4) (P : EndM) (hP : Pᴴ=P) (μ : Fin 4) :
    (compressed V P μ).PosSemidef := by
  simpa only [compressed,hP] using (inputEffect_positive V μ).conjTranspose_mul_mul_same P

theorem compressed_upper (V : U4) (P : EndM)
    (hP : P*P=P) (hs : Pᴴ=P) (μ : Fin 4) :
    (P-compressed V P μ).PosSemidef := by
  have h := (complement_positive (inputEffect V μ)
    (inputEffect_idem V μ) (inputEffect_star V μ)).conjTranspose_mul_mul_same P
  have he : P-compressed V P μ=P*(1-inputEffect V μ)*P := by
    rw [compressed,Matrix.mul_sub,Matrix.sub_mul,mul_one,hP]
  rw [he]
  simpa only [hs] using h

theorem actual_type_povm (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P∈sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ sectors,P)=1 ∧
      (∀ P∈sectors, ∀ Q∈sectors, P≠Q → P*Q=0) ∧
      (∀ P∈sectors,
        (∑ μ : Fin 4,compressed V P μ)=P ∧
        ∀ μ : Fin 4,(compressed V P μ).PosSemidef ∧
          (P-compressed V P μ).PosSemidef) := by
  obtain ⟨s,hs,h1,ho⟩ := actual_sector_resolution V
  refine ⟨s,hs,h1,ho,?_⟩
  intro P hp
  have hP := (hs P).mp hp
  exact ⟨compressed_sum V P hP.1.idempotent,
    fun μ => ⟨compressed_positive V P hP.1.selfadjoint μ,
      compressed_upper V P hP.1.idempotent hP.1.selfadjoint μ⟩⟩

theorem type_branch_weight (V : U4) (P R : EndM) (hP : P*P=P) :
    (∑ μ : Fin 4,(R*compressed V P μ).trace)=(R*P).trace := by
  rw [← Matrix.trace_sum,← Matrix.mul_sum,compressed_sum V P hP]

theorem type_compression_trace (P R : EndM) (hP : P*P=P) :
    (P*R*P).trace=(R*P).trace := by
  rw [Matrix.trace_mul_cycle,hP,Matrix.trace_mul_comm]

theorem actual_type_weight (V : U4) (R : EndM) :
    ∃ sectors : Finset EndM,
      (∀ P, P∈sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ sectors,(P*R*P).trace)=R.trace := by
  obtain ⟨s,hs,h1,_⟩ := actual_sector_resolution V
  refine ⟨s,hs,?_⟩
  calc
    _ = ∑ P ∈ s,(R*P).trace := by
      apply Finset.sum_congr rfl
      intro P hp
      exact type_compression_trace P R ((hs P).mp hp).1.idempotent
    _ = (R*(∑ P ∈ s,P)).trace := by
      rw [Matrix.mul_sum,Matrix.trace_sum]
    _ = R.trace := by rw [h1,mul_one]




end
end PartV3TypeEffects
