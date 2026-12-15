module
public import PartV6SpectralEventCurrent
@[expose] public section

/-!
The matched window momentum component used in S.V.6.
-/
namespace BoundaryV2.V6ExistingDefinition
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Same definition as PartIVSectorResponseV2; the equality below
-- checks its agreement with the current clean spectral implementation.
def spectralRestMomentum (A : Operator ι) (hA : A.PosSemidef) : Operator ι :=
  adjointAction (hA.isHermitian.eigenvectorUnitary : Operator ι)
    (Matrix.diagonal fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ))

theorem spectralRestMomentum_current (A : Operator ι) (hA : A.PosSemidef) :
    spectralRestMomentum A hA = ChallengeIV.spectralRestMomentum A hA := rfl

def matchedWindowMomentumComponent {ι σ : Type*} [Fintype σ]
    (depth : ℕ) (amplitude : PauliFourierAmplitude depth)
    (coefficient : Word depth → σ → ℝ)
    (quadratic : Word depth → σ → Operator (Fin 3))
    (hpositive : ∀ eta c, (quadratic eta c).PosSemidef)
    (embed : Word depth → σ → Matrix ι (Fin 3) ℂ) : Operator (ι × Word depth) :=
  Matrix.blockDiagonal fun eta =>
    eventIndicator {0} (pauliFourierEventPosition depth amplitude eta) •
      ∑ c, (coefficient eta c : ℂ) •
        (embed eta c * spectralRestMomentum (quadratic eta c) (hpositive eta c) * (embed eta c)ᴴ)


end
end BoundaryV2.V6ExistingDefinition
