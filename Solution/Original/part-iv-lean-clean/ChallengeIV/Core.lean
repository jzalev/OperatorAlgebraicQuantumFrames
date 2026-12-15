module
public import PartIIIFieldV2
public import EnsemblePartI
@[expose] public section

/-!
Fresh Part IV. The only project imports are Parts I-III. The finite matrix
coordinates below describe B(B(C^2)); their endomorphisms are one operator
level higher. No output table, numerical parent or old Part IV module is an input.
-/

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Matrix BigOperators Kronecker
open BoundaryV2

abbrev Index := WindowIndex
abbrev M := WindowOperator
abbrev EndM := Superoperator Index
abbrev U4 := Matrix.unitaryGroup Index ℂ

theorem unitary_eqs (U : U4) : IsMatrixUnitary (U : M) :=
  ⟨(Unitary.mem_iff.mp U.property).1, (Unitary.mem_iff.mp U.property).2⟩

/-- The direction at a parent is arbitrary. Its four children come from
the already established Pauli actions, not independent directions. -/
def child (V : U4) (μ : Fin 4) : M :=
  windowBranch μ * (V : M) * (windowBranch μ)ᴴ

theorem child_unitary (V : U4) (μ : Fin 4) : IsMatrixUnitary (child V μ) :=
  isMatrixUnitary_mul
    (isMatrixUnitary_mul (windowBranch_unitary μ) (unitary_eqs V))
    (isMatrixUnitary_adjoint (windowBranch_unitary μ))

/-- Coordinates of the same actual boundary operator in a unitary basis. -/
def coordinates (B : U4) (X : M) : M := adjointAction (B : M) X

def change (B₁ B₂ : U4) : M := (B₂ : M) * (B₁ : M)ᴴ

theorem change_unitary (B₁ B₂ : U4) : IsMatrixUnitary (change B₁ B₂) :=
  isMatrixUnitary_mul (unitary_eqs B₂) (isMatrixUnitary_adjoint (unitary_eqs B₁))

theorem coordinates_change (B₁ B₂ : U4) (X : M) :
    coordinates B₂ X = adjointAction (change B₁ B₂) (coordinates B₁ X) := by
  unfold coordinates
  rw [adjointAction_comp]
  simp only [change, Matrix.mul_assoc, (unitary_eqs B₁).1, Matrix.mul_one]

def plaquette (V : U4) (μ ν : Fin 4) : M := matrixPlaquette (child V μ) (child V ν)

def defect (V : U4) (μ ν : Fin 4) : EndM := barredUnitary (plaquette V μ ν) - 1

theorem plaquette_unitary (V : U4) (μ ν : Fin 4) :
    IsMatrixUnitary (plaquette V μ ν) :=
  matrixPlaquette_unitary (child_unitary V μ) (child_unitary V ν)

theorem plaquette_reverse (V : U4) (μ ν : Fin 4) :
    plaquette V ν μ = (plaquette V μ ν)ᴴ :=
  (matrixPlaquette_reverse (child V μ) (child V ν)).symm

theorem defect_reverse (V : U4) (μ ν : Fin 4) :
    defect V ν μ = (defect V μ ν)ᴴ := by
  unfold defect
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    barredUnitary_adjoint, ← plaquette_reverse]

theorem defect_apply (V : U4) (μ ν : Fin 4) (X : M) :
    act (defect V μ ν) X = adjointAction (plaquette V μ ν) X - X := by
  change act (barredUnitary (plaquette V μ ν) - 1) X = _
  calc
    act (barredUnitary (plaquette V μ ν) - 1) X =
        act (barredUnitary (plaquette V μ ν)) X - X := by
      ext i j
      change (((barredUnitary (plaquette V μ ν) - 1) *ᵥ vec X) (i,j)) = _
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    _ = _ := by rw [barredUnitary_apply]

end
end ChallengeIV
