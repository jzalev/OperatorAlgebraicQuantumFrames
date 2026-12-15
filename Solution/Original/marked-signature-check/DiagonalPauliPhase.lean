module
public import WindowPauliAdjoints
public import ParentDerivedTemporalProof
@[expose] public section

namespace DiagonalPauliPhase
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def diag (c : Fin 4 → ℂ) : M := ∑ a : Fin 4, c a • pauliLine a

theorem diag_star (c : Fin 4 → ℂ) : (diag c)ᴴ = diag (fun a => star (c a)) := by
  simp only [diag,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,pauliLine_selfadjoint]

theorem diag_mul (c d : Fin 4 → ℂ) : diag c * diag d = diag (fun a => c a * d a) := by
  simp only [diag,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    pauliLine_product]
  simp [smul_smul,mul_comm]

theorem diag_one : diag (fun _ => (1:ℂ)) = 1 := by simp [diag,pauliLine_sum]

def coeff (d : Fin 4) (z : ℂ) (a : Fin 4) : ℂ :=
  if WindowPauliAdjoints.signs d a = 1 then 1 else z

def phase (d : Fin 4) (z : ℂ) : M := diag (coeff d z)

theorem phase_unitary (d : Fin 4) (z : ℂ) (hz : star z*z=1) :
    IsMatrixUnitary (phase d z) := by
  have h1 (a : Fin 4) : star (coeff d z a) * coeff d z a = 1 := by
    unfold coeff
    split_ifs
    · simp
    · exact hz
  have h2 (a : Fin 4) : coeff d z a * star (coeff d z a) = 1 := by
    rw [mul_comm,h1]
  change (phase d z)ᴴ * phase d z = 1 ∧ phase d z * (phase d z)ᴴ = 1
  constructor
  · rw [phase,diag_star,diag_mul]
    simpa only [h1] using diag_one
  · rw [phase,diag_star,diag_mul]
    simpa only [h2] using diag_one

def unit (d : Fin 4) (z : ℂ) (hz : star z*z=1) : U4 :=
  ⟨phase d z,phase_unitary d z hz⟩

def parent (V : U4) (d : Fin 4) (z : ℂ) (hz : star z*z=1) : U4 :=
  unit d z hz * V * star (unit d z hz)

theorem phase_square (d : Fin 4) (z : ℂ) : phase d z * phase d z = phase d (z*z) := by
  rw [phase,phase,diag_mul]
  congr 1
  funext a
  unfold coeff
  split_ifs <;> simp

theorem phase_affine (d : Fin 4) (z : ℂ) :
    phase d z = ((1+z)/2) • (1:M) + ((1-z)/2) • WindowPauliAdjoints.conjugation d := by
  rw [phase,WindowPauliAdjoints.expansion,← pauliLine_sum]
  simp only [diag,Finset.smul_sum,smul_smul,← Finset.sum_add_distrib,← add_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  fin_cases d <;> fin_cases a <;> norm_num [coeff,WindowPauliAdjoints.signs] <;> ring

theorem phase_star (d : Fin 4) (z : ℂ) : (phase d z)ᴴ = phase d (star z) := by
  rw [phase,diag_star]
  congr 1
  funext a
  unfold coeff
  split_ifs <;> simp




end
end DiagonalPauliPhase
