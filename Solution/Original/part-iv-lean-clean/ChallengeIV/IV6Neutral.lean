module
public import ChallengeIV.IV5Derivative
public import ChallengeIV.IV3Quadratic
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped Matrix BigOperators Kronecker ComplexOrder
attribute [local instance] matrixNormedAddCommGroup matrixAddCommGroup matrixMetricSpace
  matrixPseudoMetricSpace matrixUniformSpace matrixTopologicalSpace matrixNormedSpace
  matrixRealNormedSpace matrixModule matrixNormedRing matrixNormedAlgebra matrixRatNormedAlgebra
def representedGeneratorSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (Matrix.unitaryGroup ι ℂ)) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | ∃ G : ℝ → K, G 0 = 1 ∧
    HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ)) (Complex.I • H) 0}
  zero_mem' := by
    refine ⟨fun _ => 1, rfl, ?_⟩
    simpa using (hasDerivAt_const (0 : ℝ) (1 : Matrix ι ι ℂ))
  add_mem' := by
    rintro H J ⟨G, hG0, hG⟩ ⟨F, hF0, hF⟩
    refine ⟨fun ε => G ε * F ε, by simp [hG0, hF0], ?_⟩
    change HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ) * (F ε : Matrix ι ι ℂ))
      (Complex.I • (H + J)) 0
    convert hG.mul hF using 1
    simp [hG0, hF0, smul_add]
  smul_mem' := by
    rintro a H ⟨G, hG0, hG⟩
    refine ⟨fun ε => G (a * ε), by simpa using hG0, ?_⟩
    have ha : HasDerivAt (fun ε : ℝ => a * ε) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have hG' : HasDerivAt (fun ε => (G ε : Matrix ι ι ℂ)) (Complex.I • H) (a * 0) := by
      simpa using hG
    simpa [Function.comp_def, smul_comm a Complex.I H] using hG'.scomp 0 ha

theorem representedGeneratorSpace_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (Matrix.unitaryGroup ι ℂ)) (H : Matrix ι ι ℂ)
    (hH : H ∈ representedGeneratorSpace K) : H.IsHermitian := by
  obtain ⟨G, hG0, hG⟩ := hH
  simpa [hG0, smul_smul] using
    (unitaryPath_generator_isHermitian _ _ hG fun ε => (G ε).val.prop)


def faceLeftGram (V : U4) (p : Face) : M :=
  ∑ a : Index × Index, let X := act (defect V p.val.1 p.val.2) (E a.1 a.2); X*Xᴴ

theorem faceLeftGram_positive (V : U4) (p : Face) : (faceLeftGram V p).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a _
  exact Matrix.posSemidef_self_mul_conjTranspose _

def spectralCorner (V : U4) (p q : Face) (x y : ℝ) : EndM :=
  twoSided (hermitianSpectralProjector (faceLeftGram_positive V p).isHermitian x)
    (hermitianSpectralProjector (faceLeftGram_positive V q).isHermitian y)

def actualSectorAlgebra (V : U4) : StarSubalgebra ℂ EndM :=
  StarAlgebra.adjoin ℂ
    ({S | ∃ (p q : Face) (x y : ℝ), S = spectralCorner V p q x y} ∪
     {S | ∃ p : Face, S = barredUnitary (plaquette V p.val.1 p.val.2)})

theorem actual_neutral_generator_criterion (V : U4) (H : EndM) :
    (∀ (ε : ℝ) A, A ∈ actualSectorAlgebra V →
      Commute (NormedSpace.exp (ε • (Complex.I • H))) A) ↔
    ∀ A ∈ actualSectorAlgebra V, Commute H A :=
  neutralExponential_iff (actualSectorAlgebra V : Set EndM) H

end
end ChallengeIV
