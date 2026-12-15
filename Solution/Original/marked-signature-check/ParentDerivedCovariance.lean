module
public import ParentDerivedRecordedProfiles
public import ParentDerivedQuadratic
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
@[expose] public section

/-! The same-parent algebra is transported as a whole when the receiving
branch changes. No independent left/right receiving choice is introduced. -/
namespace ParentDerivedCovariance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
open ParentDerivedRecordedProfiles
open scoped Matrix BigOperators

def unit (c : Fin 4) : Matrix.unitaryGroup (Index × Index) ℂ :=
  ⟨barredUnitary (windowBranch c), barredUnitary_unitary (windowBranch_unitary c)⟩

def move (c : Fin 4) : EndM ≃⋆ₐ[ℂ] EndM := Unitary.conjStarAlgAut ℂ EndM (unit c)

theorem move_apply (c : Fin 4) (X : EndM) :
    move c X = barredUnitary (windowBranch c) * X * (barredUnitary (windowBranch c))ᴴ := rfl

theorem branch_star (c : Fin 4) : (windowBranch c)ᴴ = windowBranch c := by
  simp only [windowBranch,leftAction,twoSided_adjoint,pauli_selfadjoint,Matrix.conjTranspose_one]

theorem involutive (c : Fin 4) (X : EndM) : move c (move c X) = X := by
  simp only [move_apply,barredUnitary_adjoint,branch_star]
  have hh := (barredUnitary_unitary (windowBranch_unitary c)).1
  rw [barredUnitary_adjoint,branch_star] at hh
  calc
    _ = (barredUnitary (windowBranch c) * barredUnitary (windowBranch c)) * X *
      (barredUnitary (windowBranch c) * barredUnitary (windowBranch c)) := by simp only [mul_assoc]
    _ = X := by rw [hh,one_mul,mul_one]

theorem left_move (c : Fin 4) (X : M) :
    move c (twoSided X 1) = twoSided (adjointAction (windowBranch c) X) 1 := by
  simp only [move_apply,barredUnitary, twoSided_adjoint,
    Matrix.conjTranspose_conjTranspose,twoSided_mul,adjointAction,one_mul,
    (windowBranch_unitary c).2]

theorem right_move (c : Fin 4) (X : M) :
    move c (twoSided 1 X) = twoSided 1 (adjointAction (windowBranch c) X) := by
  simp only [move_apply,barredUnitary, twoSided_adjoint,
    Matrix.conjTranspose_conjTranspose,twoSided_mul,adjointAction,mul_one,
    (windowBranch_unitary c).2,mul_assoc]

theorem action_move (c : Fin 4) (X : M) :
    move c (barredUnitary X) = barredUnitary (adjointAction (windowBranch c) X) := by
  rw [move_apply,barredUnitary_adjoint,barredUnitary_mul,barredUnitary_mul]
  rfl

theorem face_mem (V : U4) (a b : Fin 4) :
    barredUnitary (plaquette V a b) ∈ actualSectorAlgebra V := by
  rcases lt_trichotomy a b with h|h|h
  · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨⟨(a,b),h⟩,rfl⟩)
  · subst b
    have hh : plaquette V a a = 1 := by
      unfold plaquette matrixPlaquette
      simp only [mul_assoc,(child_unitary V a).2,mul_one]
    rw [hh,barredUnitary_one]
    exact (actualSectorAlgebra V).one_mem
  · rw [plaquette_reverse,← barredUnitary_adjoint]
    have hm : barredUnitary (plaquette V b a) ∈ actualSectorAlgebra V :=
      StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨⟨(b,a),h⟩,rfl⟩)
    exact (actualSectorAlgebra V).star_mem' hm

theorem mem_forward (V : U4) (c : Fin 4) (X : EndM)
    (hx : X ∈ actualSectorAlgebra V) : move c X ∈ actualSectorAlgebra V := by
  rw [← quadratic_eq_actual] at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem X h =>
    rcases h with (⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
    · obtain ⟨q,hq⟩ := closed_faces V c p
      rw [left_move,← hq,← quadratic_eq_actual]
      exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl ⟨q,rfl⟩))
    · obtain ⟨q,hq⟩ := closed_faces V c p
      rw [right_move,← hq,← quadratic_eq_actual]
      exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr ⟨q,rfl⟩))
    · rw [action_move,plaquette_receiving]
      exact face_mem V _ _
  | algebraMap z =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one]
    exact (actualSectorAlgebra V).smul_mem (actualSectorAlgebra V).one_mem z
  | add X Y _ _ hX hY =>
    rw [map_add]
    exact (actualSectorAlgebra V).add_mem hX hY
  | mul X Y _ _ hX hY =>
    rw [map_mul]
    exact (actualSectorAlgebra V).mul_mem hX hY
  | star X _ hX =>
    rw [map_star]
    exact star_mem hX

theorem mem_iff (V : U4) (c : Fin 4) (X : EndM) :
    move c X ∈ actualSectorAlgebra V ↔ X ∈ actualSectorAlgebra V := by
  constructor
  · intro h
    simpa only [involutive] using mem_forward V c _ h
  · exact mem_forward V c X

theorem rank_preserved (c : Fin 4) (X : EndM) : (move c X).rank = X.rank := by
  have leq (Y : EndM) : (move c Y).rank ≤ Y.rank := by
    rw [move_apply]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (leq X) (by simpa only [involutive] using leq (move c X))

theorem central (V : U4) (c : Fin 4) (P : EndM)
    (hp : IsCentralSectorProjection (actualSectorAlgebra V) P) :
    IsCentralSectorProjection (actualSectorAlgebra V) (move c P) := by
  refine ⟨mem_forward V c P hp.mem,?_,?_,?_,?_⟩
  · exact (map_star (move c) P).symm.trans (congrArg (move c) hp.selfadjoint)
  · rw [← map_mul,hp.idempotent]
  · intro h
    exact hp.nonzero ((move c).injective (h.trans (map_zero _).symm))
  · intro Y hY
    have h := congrArg (move c) (hp.central (move c Y) (mem_forward V c Y hY)).eq
    change move c P * Y = Y * move c P
    simpa only [map_mul,involutive] using h

theorem minimal (V : U4) (c : Fin 4) (P : EndM)
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    IsMinimalCentralSectorProjection (actualSectorAlgebra V) (move c P) := by
  refine ⟨central V c P hp.1,?_⟩
  intro Q hQ he
  have hh := congrArg (move c) he
  simp only [map_mul,involutive] at hh
  have h := hp.2 (move c Q) (central V c Q hQ) hh
  have h' := congrArg (move c) h
  simpa only [involutive] using h'

theorem distinct_receivers_orthogonal (V : U4) (c d : Fin 4) (P : EndM)
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (hne : move c P ≠ move d P) :
    move c P * move d P = 0 ∧ (move c P).rank = (move d P).rank := by
  exact ⟨distinctMinimalCentralSectors_mul_zero (minimal V c P hp) (minimal V d P hp) hne,
    (rank_preserved c P).trans (rank_preserved d P).symm⟩





end
end ParentDerivedCovariance
