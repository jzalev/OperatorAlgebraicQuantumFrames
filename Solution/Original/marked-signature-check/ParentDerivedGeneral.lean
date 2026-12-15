module
public import OrderedCorners
public import RestrictBimodule
public import ChallengeIV.ActualSectors
@[expose] public section

/-!
The spectral corners here are those of the actual six face observables.
No independent spectral resolutions enter the parent theorems.
-/
namespace ParentDerivedGeneral
open ChallengeIV BoundaryV2 ActualJointSpectrum RestrictBimodule
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem proper_projector (V : U4) (h1 : hull V ≠ ⊤) (p : Face) (x : ℝ) :
    hermitianSpectralProjector (faceLeftGram_positive V p).isHermitian x = 0 ∨
    hermitianSpectralProjector (faceLeftGram_positive V p).isHermitian x = 1 := by
  let H := (sample_left_positive (defect V p.val.1 p.val.2)).isHermitian
  by_cases hx : x ∈ Finset.univ.image H.eigenvalues
  · exact Or.inr (scalar_res V p h1 ⟨x,hx⟩)
  · have hn (i : Index) : H.eigenvalues i ≠ x :=
      fun he => hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    left
    change hermitianSpectralProjector H x = 0
    simp [hermitianSpectralProjector,diagonalSpectralProjector,hn]

theorem proper_corner (V : U4) (_h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (p q : Face) (x y : ℝ) :
    spectralCorner V p q x y = 0 ∨ spectralCorner V p q x y = 1 := by
  unfold spectralCorner
  rcases proper_projector V h1 p x with h|h <;>
    rcases proper_projector V h1 q y with k|k <;> simp [h,k,twoSided]



end
end ParentDerivedGeneral

