module
public import ParentDerivedProductAlgebra
@[expose] public section
/-! The fixed character occurs on the exact physical commutant.
There is no additional inactive sector. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open ParentDerivedScalar ParentDerivedActiveResolution
variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)
theorem on_fixed :
    ∀ X ∈ actualSectorAlgebra (direction hu hv), ScalarAction (ParentDerivedScalar.T (direction hu hv)) X := by
  intro X hx
  rw [induced] at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨p,rfl⟩ := hX
    exact ⟨1,by rw [one_smul]; exact (invariant (direction hu hv) p).1,
      by rw [one_smul]; exact (invariant (direction hu hv) p).2⟩
  | algebraMap r =>
    exact ⟨r,by simp [Algebra.algebraMap_eq_smul_one],by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z+w,by rw [Matrix.add_mul,hz,hw,add_smul],by rw [Matrix.mul_add,hz',hw',add_smul]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z*w,by rw [Matrix.mul_assoc,hw,Matrix.mul_smul,hz,smul_smul,mul_comm z w],
      by rw [← Matrix.mul_assoc,hz',Matrix.smul_mul,hw',smul_smul]⟩
  | star X _ hX =>
    obtain ⟨z,hz,hz'⟩ := hX
    have aux (A B : EndM) (he : A*B = z • ParentDerivedScalar.T (direction hu hv)) : Bᴴ*Aᴴ = star z • ParentDerivedScalar.T (direction hu hv) := by
      rw [← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_smul,adj]
    exact ⟨star z,by change Xᴴ * ParentDerivedScalar.T (direction hu hv) = _; simpa only [adj] using aux _ _ hz',
      by change ParentDerivedScalar.T (direction hu hv) * Xᴴ = _; simpa only [adj] using aux _ _ hz⟩

theorem minimal :
    IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) (ParentDerivedScalar.T (direction hu hv)) :=
  scalar_minimal (mem (direction hu hv)) (adj (direction hu hv)) (ParentDerivedScalar.idem (direction hu hv)) (nonzero (direction hu hv)) (on_fixed hu hv)


theorem complement :
    activeSupport (direction hu hv) + ParentDerivedScalar.T (direction hu hv) = 1 := by
  classical
  let V := direction hu hv
  let T₀ := ParentDerivedScalar.T V
  have hT : IsMinimalCentralSectorProjection (actualSectorAlgebra V) T₀ := minimal hu hv
  have ht : T₀ ∈ sectors V := (mem_sectors V T₀).mpr hT
  have he : activeSectors V = (sectors V).erase T₀ := by
    ext P
    rw [mem_active,Finset.mem_erase,mem_sectors]
    constructor
    · rintro ⟨hp,p,hp'⟩
      exact ⟨fun h => hp' (h.symm ▸ vanish_right V p),hp⟩
    · rintro ⟨hne,hp⟩
      refine ⟨hp,?_⟩
      by_contra! hh
      have hb : T₀ * P = P := ParentDerivedScalar.contains V P fun p =>
        (hp.1.central _ (faceD_mem V p)).eq.symm.trans (hh p)
      exact hne (hT.2 _ hp.1 (((hp.1.central _ hT.1.mem).eq).trans hb))
  change activeSupport V + T₀ = 1
  rw [activeSupport,he,Finset.sum_erase_add _ _ ht,sum_sectors]

theorem sizes :
    (activeSupport (direction hu hv)).rank +
      Module.finrank ℂ (commonCommutantSpace (direction hu hv)) = 16 := by
  have he := congrArg Matrix.trace (complement hu hv)
  rw [Matrix.trace_add,idempotent_trace_rank (support_idem _),
    idempotent_trace_rank (ParentDerivedScalar.idem _),rank_fixed,
    show Matrix.trace (1:EndM) = 16 by norm_num [Matrix.trace_one,Index,WindowIndex]] at he
  exact_mod_cast he

theorem size_bound : (activeSupport (direction hu hv)).rank ≤ 12 := by
  have h := sizes hu hv
  rw [← rank_fixed] at h
  have hp := ParentDerivedScalar.pos (direction hu hv)
  have hd := rank_divides hu hv (ParentDerivedScalar.mem _) (ParentDerivedScalar.idem _)
  omega






end
end ParentDerivedProduct

