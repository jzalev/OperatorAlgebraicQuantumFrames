module
public import PartV6OrientedSectorForces
public import PartV6UnitaryRecordedResponse
@[expose] public section

/-!
Retained classical data and the explicit dual certificates recovered from
C0440, lines 30785--30874 and 31381--31441.

The class restriction keeps within-class operator blocks. It is not an
assumed microscopic evolution or a block-uniform replacement of the state.
The exact primal/dual result below concerns observables determined by the
retained class weights. General observables have the proved dual upper
bound; full general semidefinite strong duality is NOT claimed here.

Generic resolution premises are discharged in applications by the existing
actual complete sector resolution and generated source. No bath, spectral
gap, heat law, inflationary history, or preservation of an independently
evaluated momentum is assumed.
-/
namespace PartV6ClassicalRetainedData
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartV6OrientedSectorForces PartV6CoupledCurrentResponse PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def coarse (P : ProjectionResolution α ι) (R : Operator ι) : Operator ι :=
  ∑ c,P.proj c*R*P.proj c

def retained (P : ProjectionResolution α ι) (f : α → ℝ) : Operator ι :=
  ∑ c,(f c:ℂ) • P.proj c

def recordWeight (P : ProjectionResolution α ι) (R : Operator ι) (c : α) : ℂ :=
  (R*P.proj c).trace

theorem retained_left (P : ProjectionResolution α ι) (f : α → ℝ) (c : α) :
    P.proj c*retained P f=(f c:ℂ) • P.proj c := by
  simp only [retained,Matrix.mul_sum,Matrix.mul_smul,P.orthogonal]
  simp

theorem retained_corner (P : ProjectionResolution α ι) (f : α → ℝ) (c : α) :
    P.proj c*retained P f*P.proj c=(f c:ℂ) • P.proj c := by
  rw [retained_left,Matrix.smul_mul,P.orthogonal]
  simp

theorem retained_hermitian (P : ProjectionResolution α ι) (f : α → ℝ) :
    (retained P f).IsHermitian := by
  change (retained P f)ᴴ=retained P f
  simp only [retained,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    P.selfadjoint,Complex.star_def,Complex.conj_ofReal]

theorem coarse_retained (P : ProjectionResolution α ι) (f : α → ℝ) :
    coarse P (retained P f)=retained P f := by
  unfold coarse
  simp_rw [retained_corner]
  rfl

theorem coarse_pairing (P : ProjectionResolution α ι) (R O : Operator ι) :
    (coarse P R*O).trace=(R*coarse P O).trace := by
  simp only [coarse,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm (P.proj c) (R*P.proj c*O)

theorem retained_expectation (P : ProjectionResolution α ι) (R : Operator ι)
    (f : α → ℝ) :
    (R*retained P f).trace=∑ c,(f c:ℂ)*recordWeight P R c := by
  simp only [retained,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,recordWeight]

theorem retained_expectation_real (P : ProjectionResolution α ι) (R : Operator ι)
    (hR : R.IsHermitian) (f : α → ℝ) :
    star (R*retained P f).trace=(R*retained P f).trace := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hR.eq,
    (retained_hermitian P f).eq,Matrix.trace_mul_comm]

theorem record_weight_nonnegative (P : ProjectionResolution α ι) (R : Operator ι)
    (hR : R.PosSemidef) (c : α) : 0≤recordWeight P R c := by
  have hp : P.proj c*P.proj c=P.proj c := by simpa using P.orthogonal c c
  have he : (P.proj c)ᴴ*P.proj c=P.proj c := by rw [P.selfadjoint,hp]
  unfold recordWeight
  rw [← he]
  exact positive_pairing R _ hR (Matrix.posSemidef_conjTranspose_mul_self _)

theorem record_weight_sum (P : ProjectionResolution α ι) (hP : P.support=1)
    (R : Operator ι) : (∑ c,recordWeight P R c)=R.trace := by
  simp only [recordWeight,← Matrix.trace_sum,← Matrix.mul_sum,P.sum_eq,hP,
    Matrix.mul_one]

theorem coarse_preserves_retained (P : ProjectionResolution α ι) (R : Operator ι)
    (f : α → ℝ) : (coarse P R*retained P f).trace=(R*retained P f).trace := by
  rw [coarse_pairing,coarse_retained]

theorem coarse_positive (P : ProjectionResolution α ι) (R : Operator ι)
    (hR : R.PosSemidef) : (coarse P R).PosSemidef := by
  unfold coarse
  have each (c : α) : (P.proj c*R*P.proj c).PosSemidef := by
    simpa only [P.selfadjoint] using hR.conjTranspose_mul_mul_same (P.proj c)
  have hs (s : Finset α) : (∑ c ∈ s,P.proj c*R*P.proj c).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0:Operator ι).PosSemidef)
    | @insert c s hc ih =>
        rw [Finset.sum_insert hc]
        exact (each c).add ih
  exact hs Finset.univ

theorem coarse_one (P : ProjectionResolution α ι) : coarse P 1=P.support := by
  simp only [coarse,Matrix.mul_one,P.orthogonal,ite_true,P.sum_eq]

theorem coarse_trace (P : ProjectionResolution α ι) (hP : P.support=1)
    (R : Operator ι) : (coarse P R).trace=R.trace := by
  simpa only [Matrix.mul_one,coarse_one,hP] using coarse_pairing P R 1

theorem same_records_same_expectation (P : ProjectionResolution α ι)
    (R S : Operator ι) (f : α → ℝ)
    (h : ∀ c,recordWeight P R c=recordWeight P S c) :
    (R*retained P f).trace=(S*retained P f).trace := by
  simp only [retained_expectation]
  exact Finset.sum_congr rfl (fun c _ => congrArg (fun z : ℂ => (f c:ℂ)*z) (h c))

/-- Every real spectral function of a retained observable is again a
retained observable, so the entire finite outcome distribution is kept. -/
theorem coarse_preserves_spectral_values (P : ProjectionResolution α ι)
    (R : Operator ι) (f : α → ℝ) (phi : ℝ → ℝ) :
    (coarse P R*retained P (phi ∘ f)).trace=
      (R*retained P (phi ∘ f)).trace :=
  coarse_preserves_retained P R (phi ∘ f)

theorem coarse_preserves_record (P : ProjectionResolution α ι)
    (R : Operator ι) (c : α) : recordWeight P (coarse P R) c=recordWeight P R c := by
  let f : α → ℝ := fun d => if d=c then 1 else 0
  have hf : retained P f=P.proj c := by simp [retained,f]
  unfold recordWeight
  rw [← hf,coarse_preserves_retained]

def dualUpper (P : ProjectionResolution α ι) (f : α → ℝ) (z : ℝ) : Operator ι :=
  retained P f+(z:ℂ) • 1

def dualValue (P : ProjectionResolution α ι) (R : Operator ι)
    (f : α → ℝ) (z : ℝ) : ℂ :=
  (∑ c,(f c:ℂ)*recordWeight P R c)+(z:ℂ)*R.trace

def dualFeasible (P : ProjectionResolution α ι) (X : Operator ι)
    (f : α → ℝ) (z : ℝ) : Prop := (dualUpper P f z-X).PosSemidef

theorem dual_pairing (P : ProjectionResolution α ι) (R : Operator ι)
    (f : α → ℝ) (z : ℝ) : (R*dualUpper P f z).trace=dualValue P R f z := by
  simp only [dualUpper,Matrix.mul_add,Matrix.trace_add,retained_expectation,
    Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,dualValue]

theorem dual_bound (P : ProjectionResolution α ι) (R X : Operator ι)
    (hR : R.PosSemidef) (f : α → ℝ) (z : ℝ)
    (hf : dualFeasible P X f z) : (R*X).trace≤dualValue P R f z := by
  have hn := positive_pairing R (dualUpper P f z-X) hR hf
  rw [Matrix.mul_sub,Matrix.trace_sub,dual_pairing] at hn
  exact sub_nonneg.mp hn

theorem retained_dual_certificate (P : ProjectionResolution α ι)
    (R : Operator ι) (f : α → ℝ) :
    dualFeasible P (retained P f) f 0 ∧
      dualValue P R f 0=(R*retained P f).trace := by
  constructor
  · simpa only [dualFeasible,dualUpper,Complex.ofReal_zero,zero_smul,add_zero,
      sub_self] using (Matrix.PosSemidef.zero : (0:Operator ι).PosSemidef)
  · simp only [dualValue,Complex.ofReal_zero,zero_mul,add_zero,retained_expectation]

def primalFeasible (P : ProjectionResolution α ι) (R S : Operator ι) : Prop :=
  S.PosSemidef ∧ S.trace=R.trace ∧ ∀ c,recordWeight P S c=recordWeight P R c

/-- Exact primal optimum for the retained observable. No assertion that
all these compatible positive matrices are physically realized histories. -/
theorem retained_primal_maximum (P : ProjectionResolution α ι)
    (R : Operator ι) (hR : R.PosSemidef) (f : α → ℝ) :
    IsGreatest {v : ℂ | ∃ S : Operator ι,primalFeasible P R S ∧
        v=(S*retained P f).trace} (R*retained P f).trace := by
  constructor
  · exact ⟨R,⟨hR,rfl,fun _ => rfl⟩,rfl⟩
  · rintro v ⟨S,hS,rfl⟩
    rw [same_records_same_expectation P S R f hS.2.2]

/-- The same value is the attained dual minimum for the retained
observable. This is not a claim of full strong duality for arbitrary X. -/
theorem retained_dual_minimum (P : ProjectionResolution α ι)
    (R : Operator ι) (hR : R.PosSemidef) (f : α → ℝ) :
    IsLeast {v : ℂ | ∃ g : α → ℝ, ∃ z : ℝ,dualFeasible P (retained P f) g z ∧
        v=dualValue P R g z} (R*retained P f).trace := by
  constructor
  · exact ⟨f,0,(retained_dual_certificate P R f).1,
      (retained_dual_certificate P R f).2.symm⟩
  · rintro v ⟨g,z,hg,rfl⟩
    exact dual_bound P R (retained P f) hR g z hg

theorem actual_retained_expectation (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (f : SectorIndex (parent W k j) → ℝ) :
    (coarse (resolution (parent W k j)) (fullSource W k j)*
      retained (resolution (parent W k j)) f).trace=
      ∑ c,(f c:ℂ)*recordWeight (resolution (parent W k j)) (fullSource W k j) c := by
  rw [coarse_preserves_retained,retained_expectation]

theorem actual_coarse_source (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    (coarse (resolution (parent W k j)) (fullSource W k j)).PosSemidef ∧
      (coarse (resolution (parent W k j)) (fullSource W k j)).trace=
        (fullSource W k j).trace :=
  ⟨coarse_positive _ _ (fullSource_positive W k j),coarse_trace _ rfl _⟩

theorem actual_classical_dual (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (f : SectorIndex (parent W k j) → ℝ) :
    IsLeast {v : ℂ | ∃ g : SectorIndex (parent W k j) → ℝ, ∃ z : ℝ,
      dualFeasible (resolution (parent W k j))
        (retained (resolution (parent W k j)) f) g z ∧
      v=dualValue (resolution (parent W k j)) (fullSource W k j) g z}
      (fullSource W k j*retained (resolution (parent W k j)) f).trace :=
  retained_dual_minimum _ _ (fullSource_positive W k j) f

/-- Before and after restrictions retain the FULL finite response of
the same generated source. The two class resolutions may differ. This
does not assume that a future classical update depends only on earlier
class probabilities, or equate this state with a different source. -/
theorem actual_classical_step (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (mu : Fin 4) (fm : SectorIndex (parent W k j) → ℝ)
    (fp : SectorIndex (parent W (k+1) (j,mu)) → ℝ) :
    let R := fullSource W k j
    let U := PartV6UnitaryRecordedResponse.recordComparison W k j mu
    let Pm := resolution (parent W k j)
    let Pp := resolution (parent W (k+1) (j,mu))
    (coarse Pp (adjointAction U R)*retained Pp fp).trace-
      (coarse Pm R*retained Pm fm).trace=
      (R*(adjointAction Uᴴ (retained Pp fp)-retained Pm fm)).trace := by
  dsimp only
  rw [coarse_preserves_retained,coarse_preserves_retained]
  exact PartVRegionalResponse.observable_change _ _ _ _


























end
end PartV6ClassicalRetainedData
