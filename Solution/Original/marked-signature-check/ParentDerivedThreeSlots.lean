module
public import ParentDerivedThreeCommutators
@[expose] public section
/-! Projection recovery and the action of each left or right Pauli
multiplication on the four slots. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem LL (a : F) : L a * L a = 1 := by
  rw [L,twoSided_mul,KK,one_mul]
  simp [twoSided]

theorem RR (a : F) : R a * R a = 1 := by
  rw [R,twoSided_mul,KK,one_mul]
  simp [twoSided]

theorem LR (a b : F) : L a * R b = twoSided (K a) (K b) := by
  rw [L,R,twoSided_mul,mul_one,mul_one]

theorem RL (a b : F) : R b * L a = twoSided (K a) (K b) := by
  rw [L,R,twoSided_mul,one_mul,one_mul]

theorem Tk (a : F) : T a = twoSided (K a) (K a) := by
  rw [ParentDerivedCycle.T,barredUnitary,branch_star]

theorem Lstar (a : F) : (L a)ᴴ=L a := by rw [L,twoSided_adjoint,Kstar,Matrix.conjTranspose_one]
theorem Rstar (a : F) : (R a)ᴴ=R a := by rw [R,twoSided_adjoint,Kstar,Matrix.conjTranspose_one]

theorem t_mem (a : F) : T a ∈ B0 := by
  have hh := B0.mul_mem (C_mem a) (C_mem a)
  rw [C,sub_mul,mul_sub,mul_sub,LL,LR,RL,RR,← Tk] at hh
  have he : T a = (1:EndM) - ((2:ℂ)⁻¹) • ((1-T a) - (T a-1)) := by module
  exact he.symm ▸ B0.sub_mem B0.one_mem (B0.smul_mem hh ((2:ℂ)⁻¹))

theorem s_mem (a : F) : S a ∈ B0 := by
  exact B0.smul_mem (B0.add_mem (B0.add_mem (B0.add_mem (t_mem 0)
    (B0.smul_mem (t_mem 1) _)) (B0.smul_mem (t_mem 2) _)) (B0.smul_mem (t_mem 3) _)) _

theorem right_slot (b a : F) : R b * S a = χ a b • (L b * S a) := by
  have he : L b * T b = R b := by rw [Tk,← LR,← mul_assoc,LL,one_mul]
  rw [← he,mul_assoc,TS,mul_smul_comm]

theorem TLC (a b : F) : T b * L a = χ a b • (L a * T b) := by
  have eq := ParentDerivedCovariance.left_move b (K a)
  have hh : adjointAction (windowBranch b) (K a) = χ a b • K a := by
    rw [adjointAction,branch_star]
    exact sign b a
  rw [ParentDerivedCovariance.move_apply,hh] at eq
  change T b * L a * (T b)ᴴ = _ at eq
  rw [T_star,show twoSided (χ a b • K a) 1 = χ a b • L a by
    simp only [L,twoSided, Matrix.smul_kronecker]] at eq
  have he := congrArg (fun X => X * T b) eq
  rwa [mul_assoc,T_mul,receiving_label_self,T_zero,mul_one,smul_mul_assoc] at he

theorem character (a i b : F) : χ i b * χ a b = χ (pauliProductLabel a i) b := by
  fin_cases a <;> fin_cases i <;> fin_cases b <;> norm_num [χ,pauliProductLabel]

theorem moved (a i : F) : S i * L a = L a * S (pauliProductLabel a i) := by
  simp only [S,add_mul,smul_mul_assoc,TLC,mul_add,mul_smul_comm,smul_smul,character]
  simp [χ]

theorem Lzero : L 0 = 1 := by simp [L,K,branch_zero,twoSided]

theorem LL_prod (a b : F) : ∃ z : ℂ, L a * L b = z • L (pauliProductLabel a b) := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, K a * K b = z • K (pauliProductLabel a b) :=
    ⟨_,branch_product a b⟩
  refine ⟨z,?_⟩
  rw [L,L,twoSided_mul,hz,one_mul,L]
  simp only [twoSided,Matrix.smul_kronecker]

theorem self_compress (a i : F) : S i * (L a * S i) ∈ ℂ ∙ S i := by
  by_cases h : a=0
  · rw [h,Lzero,one_mul,S_idem]
    exact Submodule.mem_span_singleton_self _
  have hn : pauliProductLabel a i ≠ i := by
    have hh : ∀ a i : F, a ≠ 0 → pauliProductLabel a i ≠ i := by decide
    exact hh a i h
  rw [← mul_assoc,moved,mul_assoc,S_mul,ite_eq_right hn,mul_zero]
  exact Submodule.zero_mem _




end
end ParentDerivedThree

