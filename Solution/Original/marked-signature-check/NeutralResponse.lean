module
public import ChallengeIV.IV0
public import ChallengeIV.IV2Neutral
@[expose] public section

namespace MarkedSignatures
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators

private theorem trace_outer (A B : Operator (Fin 2)) :
    Matrix.trace (rawOuter A B) = Matrix.trace (Bᴴ * A) := by
  rw [← trace_pair B A]
  simp only [Matrix.trace, Matrix.diag, rawOuter, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_line (a : Fin 4) : Matrix.trace (pauliLine a) = 1 := by
  rw [pauliLine, Matrix.trace_smul, trace_outer, pauli_trace_inner, ite_eq_left rfl, smul_eq_mul]
  norm_num

theorem line_compression (a : Fin 4) (X : M) :
    pauliLine a * X * pauliLine a = Matrix.trace (pauliLine a * X) • pauliLine a := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (pauliLine a) X]
  simp only [pauliLine, Matrix.mul_smul, Matrix.smul_mul, outer_left X,
    outer_mul, Matrix.trace_smul, trace_outer, smul_eq_mul, smul_smul]
  congr 1
  ring

/-- General test constant on the three spatial directions relative to line t = 0. -/
def neutralTest (dt ds : ℂ) : M := dt • pauliLine 0 + ds • (1 - pauliLine 0)

/-- Test in the window before changing coordinates to the Pauli record. -/
def recordInWindow (A : M4) : M :=
  windowToBoundary.symm (adjointAction windowPauliFrame A)

theorem recordInWindow_two_values (t : Fin 4) (dt ds : ℂ) :
    recordInWindow (dt • E t t + ds • (1 - E t t)) =
      dt • pauliLine t + ds • (1 - pauliLine t) := by
  apply windowToBoundary.injective
  rw [recordInWindow, AlgEquiv.apply_symm_apply, map_add, map_smul, map_smul, map_sub, map_one,
    windowToBoundary_pauliLine]
  simp only [adjointAction, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, windowPauliFrame_unitary.2]
  rfl

/-- Exact image of all neutral Pauli records for any selected branch. -/
theorem window_neutral_iff (t : Fin 4) (D : M) :
    (∃ A : M4, BranchNeutralRecord t A ∧ recordInWindow A = D) ↔
    ∃ dt ds : ℂ, D = dt • pauliLine t + ds • (1 - pauliLine t) := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨dt, ds, rfl⟩ := (branchNeutralRecord_iff t A).mp hA
    exact ⟨dt, ds, recordInWindow_two_values t dt ds⟩
  · rintro ⟨dt, ds, rfl⟩
    exact ⟨_, (branchNeutralRecord_iff t _).mpr ⟨dt, ds, rfl⟩, recordInWindow_two_values t dt ds⟩

def lineWeight (W : M) (a : Fin 4) : ℂ :=
  Matrix.trace (pauliLine a * adjointAction W (pauliLine 0))

theorem neutral_compression (W : M) (hw : IsMatrixUnitary W) (a : Fin 4) (dt ds : ℂ) :
    pauliLine a * adjointAction W (neutralTest dt ds) * pauliLine a =
      (ds + (dt - ds) * lineWeight W a) • pauliLine a := by
  have h : adjointAction W (neutralTest dt ds) =
      dt • adjointAction W (pauliLine 0) + ds • (1 - adjointAction W (pauliLine 0)) := by
    simp only [adjointAction, neutralTest, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hw.2]
  rw [h]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pauliLine_product, ↓reduceIte, line_compression]
  unfold lineWeight
  module

theorem plaquette_neutral_compression (V : U4) (μ ν a : Fin 4) (dt ds : ℂ) :
    pauliLine a * adjointAction (plaquette V μ ν) (neutralTest dt ds) * pauliLine a =
      (ds + (dt - ds) * lineWeight (plaquette V μ ν) a) • pauliLine a :=
  neutral_compression _ (plaquette_unitary V μ ν) a dt ds

theorem plaquette_neutral_tests_iff (V : U4) (μ ν a b : Fin 4) :
    (∀ dt ds : ℂ,
      Matrix.trace (pauliLine a * adjointAction (plaquette V μ ν) (neutralTest dt ds) * pauliLine a) =
      Matrix.trace (pauliLine b * adjointAction (plaquette V μ ν) (neutralTest dt ds) * pauliLine b)) ↔
    lineWeight (plaquette V μ ν) a = lineWeight (plaquette V μ ν) b := by
  simp only [plaquette_neutral_compression, Matrix.trace_smul, trace_line, smul_eq_mul, mul_one]
  constructor
  · intro h
    simpa using h 1 0
  · intro h dt ds
    rw [h]

theorem plaquette_neutral_records_iff (V : U4) (μ ν a b : Fin 4) :
    (∀ A : M4, BranchNeutralRecord 0 A →
      Matrix.trace (pauliLine a * adjointAction (plaquette V μ ν) (recordInWindow A) * pauliLine a) =
      Matrix.trace (pauliLine b * adjointAction (plaquette V μ ν) (recordInWindow A) * pauliLine b)) ↔
    lineWeight (plaquette V μ ν) a = lineWeight (plaquette V μ ν) b := by
  rw [← plaquette_neutral_tests_iff]
  constructor
  · intro h dt ds
    have he := h _ ((branchNeutralRecord_iff 0 _).mpr ⟨dt, ds, rfl⟩)
    rw [recordInWindow_two_values] at he
    exact he
  · intro h A hA
    obtain ⟨dt, ds, rfl⟩ := (branchNeutralRecord_iff 0 A).mp hA
    rw [recordInWindow_two_values]
    exact h dt ds

theorem common_coordinates_trace (B : U4) (P W Q : M) :
    Matrix.trace (coordinates B P * adjointAction (coordinates B W) (coordinates B Q)) =
    Matrix.trace (P * adjointAction W Q) := by
  unfold adjointAction
  rw [← coordinate_star, ← coordinate_mul, ← coordinate_mul, ← coordinate_mul]
  unfold coordinates adjointAction
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (unitary_eqs B).1, Matrix.one_mul]







end
end MarkedSignatures
