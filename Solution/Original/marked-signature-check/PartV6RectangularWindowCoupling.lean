module
public import PartV6CouplingExtraction
@[expose] public section

/-!
The two rectangular generators are compressions of ONE actual parent
direction. The hypotheses on JL and JR below merely specify orthonormal
coordinates on the two given ranges. They do not assume scalar coupling,
invariance of a range, or momentum conservation. Off-sector generator
blocks are not asserted to vanish by this compression identity.
-/
namespace PartV6RectangularWindowCoupling
open BoundaryV2 ChallengeIV PartV6CouplingExtraction
open PartV6DerivedCouplingTensors PartV6SameWindowResponse
open PartV6OrientedSectorForces PartV6CoupledCurrentResponse
open PartVSourceInclusion PartVSourcePauliFrame PartVOccurrenceProducts
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

def rectangleColumn (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ) :
    Matrix Source (α × β) ℂ := JL ⊗ₖ JR.map (starRingEnd ℂ)

omit [Fintype β] [DecidableEq β] in
theorem conjugate_adjoint (JR : Matrix Index β ℂ) :
    (JR.map (starRingEnd ℂ))ᴴ=(JRᴴ).map (starRingEnd ℂ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.map_apply]
  rfl

theorem conjugate_gram (JR : Matrix Index β ℂ) (hR : JRᴴ*JR=1) :
    (JR.map (starRingEnd ℂ))ᴴ*JR.map (starRingEnd ℂ)=1 := by
  rw [conjugate_adjoint,← conjugate_mul,hR]
  simp

omit [Fintype β] [DecidableEq β] in
theorem right_compression (JR : Matrix Index β ℂ) (T : M) :
    (JR.map (starRingEnd ℂ))ᴴ*Tᵀ*JR.map (starRingEnd ℂ)=(JRᴴ*T*JR)ᵀ := by
  have hc : (JR.map (starRingEnd ℂ))ᴴ=JRᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]
  rw [hc,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.conjTranspose_transpose]
  simp only [Matrix.mul_assoc]
  rfl

omit [Fintype α] in
theorem rectangleColumn_gram (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) :
    (rectangleColumn JL JR)ᴴ*rectangleColumn JL JR=1 := by
  rw [rectangleColumn,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    hL,conjugate_gram JR hR,Matrix.one_kronecker_one]

omit [Fintype α] in
theorem rectangular_source_generator (JL : Matrix Index α ℂ)
    (JR : Matrix Index β ℂ) (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (T : M) :
    (rectangleColumn JL JR)ᴴ*sourceGenerator T*rectangleColumn JL JR=
      rectangularGenerator (JLᴴ*T*JL) (JRᴴ*T*JR) := by
  have hg : sourceGenerator T=rectangularGenerator T T := by
    unfold sourceGenerator rectangularGenerator leftAction twoSided
    rw [Matrix.transpose_one]
  rw [hg]
  simp only [rectangleColumn,rectangularGenerator,Matrix.conjTranspose_kronecker,
    Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [hL,conjugate_gram JR hR,right_compression]

def actualRectangle (V : U4) (T : M) (JL : Matrix Index α ℂ)
    (JR : Matrix Index β ℂ) : Operator (α × β) :=
  (rectangleColumn JL JR)ᴴ*actualGenerator V T*rectangleColumn JL JR

omit [Fintype α] in
/-- Compression of the actual dilation generator; neither side supplies
an independent interaction Hamiltonian. -/
theorem actual_rectangle_generator (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) :
    actualRectangle V T JL JR=rectangularGenerator (JLᴴ*T*JL) (JRᴴ*T*JR) := by
  rw [actualRectangle,actualGenerator_eq V T hT]
  have hg : rectangularGenerator T T=sourceGenerator T := by
    unfold rectangularGenerator sourceGenerator leftAction twoSided
    rw [Matrix.transpose_one]
  rw [hg]
  exact rectangular_source_generator JL JR hL hR T

/-- The relative scalar can be nonzero on a rectangle even though the
scalar part of the full same-window commutator generator is zero. -/
theorem actual_rectangle_three_parts [Nonempty α] [Nonempty β]
    (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) :
    extractLeft (actualRectangle V T JL JR)=
        rectangularLeftGenerator (R:=β) (JLᴴ*T*JL) ∧
    extractRight (actualRectangle V T JL JR)=
        rectangularRightGenerator (L:=α) (JRᴴ*T*JR) ∧
    extractRelative (actualRectangle V T JL JR)=
        (matrixTraceMean (JLᴴ*T*JL)-matrixTraceMean (JRᴴ*T*JR)) •
          (1:Operator (α × β)) := by
  rw [actual_rectangle_generator V T hT JL JR hL hR,
    extractLeft_effective,extractRight_effective,extractRelative_effective]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_rectangle_reconstruction [Nonempty α] [Nonempty β]
    (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) :
    actualRectangle V T JL JR=extractLeft (actualRectangle V T JL JR)+
      extractRight (actualRectangle V T JL JR)+
        extractRelative (actualRectangle V T JL JR) := by
  rw [actual_rectangle_generator V T hT JL JR hL hR]
  exact effective_reconstruction _ _








end
end PartV6RectangularWindowCoupling
