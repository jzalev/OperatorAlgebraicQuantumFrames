module
public import PartVDistanceResponse
@[expose] public section

/-! The general joint-source distance response retains TWO source
indices. Summing only diagonal source-distance contributions would discard
coherence. The rectangular propagator may be instantiated by the derived
jointColumn; no radial interaction kernel is chosen here. -/
namespace PartVSourceDistanceResponse
open BoundaryV2 PartVDistanceResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

def sourceDistances (x : ι → EventPoint) : Finset ℝ :=
  Finset.univ.image fun i => spatialDistance (x i) 0

def sourceShell (x : ι → EventPoint) (r : ℝ) : Operator ι :=
  Matrix.diagonal fun i => if spatialDistance (x i) 0=r then 1 else 0

theorem sourceShell_complete (x : ι → EventPoint) :
    (∑ r ∈ sourceDistances x,sourceShell x r)=1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    have hm : spatialDistance (x i) 0 ∈ sourceDistances x :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simp only [sourceShell,Matrix.sum_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (spatialDistance (x i) 0)]
    · simp
    · intro r _ hr
      exact ite_eq_right (Ne.symm hr)
    · exact fun hn => False.elim (hn hm)
  · simp [sourceShell,Matrix.sum_apply,hij]

theorem sourceShell_star (x : ι → EventPoint) (r : ℝ) :
    (sourceShell x r)ᴴ=sourceShell x r := by
  ext i j
  by_cases hij : i=j
  · subst j; simp [sourceShell]
  · simp [sourceShell,hij,Ne.symm hij]

def transfer (C : Matrix ω ι ℂ) (P B : Operator ω) (ρ : Operator ι)
    (x : ι → EventPoint) (r s : ℝ) : ℂ :=
  (P*C*sourceShell x r*ρ*sourceShell x s*Cᴴ*P*B).trace

/-- Every source coherence contributes to the same receiving-region
observable. The projector P may be the actual receiving hop-zero projector. -/
theorem full_source_distance_response (C : Matrix ω ι ℂ) (P B : Operator ω)
    (ρ : Operator ι) (x : ι → EventPoint) :
    (∑ r ∈ sourceDistances x, ∑ s ∈ sourceDistances x, transfer C P B ρ x r s) =
      (P*C*ρ*Cᴴ*P*B).trace := by
  simp only [transfer,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    sourceShell_complete]
  simp only [Matrix.mul_one]

/-- Reality of the diagonal and conjugate pairing of the cross terms is
derived from self-adjointness; no real-part truncation is used. -/
theorem transfer_conjugate (C : Matrix ω ι ℂ) (P B : Operator ω) (ρ : Operator ι)
    (x : ι → EventPoint) (r s : ℝ)
    (hP : P.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    star (transfer C P B ρ x r s)=transfer C P B ρ x s r := by
  unfold transfer
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hP.eq,hB.eq,hρ.eq,sourceShell_star]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]




end
end PartVSourceDistanceResponse
