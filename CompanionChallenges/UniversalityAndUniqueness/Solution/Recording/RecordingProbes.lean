module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.FourInputs
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.RayRigidity
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.StateChannels
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- The ordered four-block column is the blank-input restriction of the unitary dilation. -/
theorem closedColumn_isometry (V : WindowOperator) (hv : IsMatrixUnitary V) :
    (closedColumn V)ᴴ * closedColumn V = 1 := by
  have h : closedColumn V = (closedDilation V).submatrix id (fun i => (0,i)) := rfl
  rw [h, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, (closed_dilation V hv).1.1]
  ext a b
  simp [Matrix.submatrix_apply,Matrix.one_apply]

private theorem scaled_column (c : ℂ) (V : WindowOperator) :
    closedColumn (c • V) = c • closedColumn V := by
  ext ⟨μ,a⟩ b
  simp only [closedColumn, closedDilation, Matrix.mul_smul, Matrix.smul_apply]

private theorem scaled_decode (c : ℂ) (C : Column) :
    decode (c • C) = c • decode C := by
  have h : block (c • C) = fun μ => c • block C μ := rfl
  simp only [decode,assemble,h,Matrix.mul_smul,Finset.smul_sum]

/-- Compare the complete joint outputs of the four normalized input corners, retaining
off-diagonal entries between different recording labels. -/
def SameProbes (V W : WindowOperator) : Prop :=
  ∀ μ, closedColumn V * normalizedCorner (probeInput μ) * (closedColumn V)ᴴ =
    closedColumn W * normalizedCorner (probeInput μ) * (closedColumn W)ᴴ

private theorem phase_channel (V W : WindowOperator)
    (h : ∃ c : ℂ, star c * c = 1 ∧ V = c • W) (ρ : WindowOperator) :
    closedColumn V * ρ * (closedColumn V)ᴴ = closedColumn W * ρ * (closedColumn W)ᴴ := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [scaled_column, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_comm c, hc,one_smul]

/-- On unitary windows the four output states determine exactly one common scalar phase
relating the two operators. The four branches remain part of a single column. -/
theorem probe_phase_iff (V W : WindowOperator) (hv : IsMatrixUnitary V)
    (hw : IsMatrixUnitary W) : SameProbes V W ↔ ∃ c : ℂ, star c * c = 1 ∧ V = c • W := by
  refine ⟨fun h => ?_,fun h μ => phase_channel V W h _⟩
  have hh := shared_phase _ _ (closedColumn_isometry V hv) (closedColumn_isometry W hw)
    (fun μ => vec (probeInput μ)) probeInput_overlap
  obtain ⟨c,hc,eq⟩ := hh (by
    intro μ
    have hn : pairing (probeInput μ) (probeInput μ) ≠ 0 := by
      rw [pairing,(probeInput_unitary μ).1,Matrix.trace_one]
      norm_num
    have a := h μ
    rw [normalizedCorner_eq_line,rawOuter] at a
    simp only [Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at a
    exact smul_right_injective _ (inv_ne_zero hn) a)
  have he : closedColumn V = c • closedColumn W := by
    apply probeInput_ext
    exact fun μ => by rw [Matrix.smul_mulVec,eq μ]
  refine ⟨c,hc,?_⟩
  have e := congrArg decode he
  rwa [decode_closedColumn V hv,scaled_decode,decode_closedColumn W hw] at e

/-- Four coherent inputs are equivalent to testing the joint recording against
every normalized positive functional on the input algebra and every output observable. -/
theorem probe_states_iff (V W : WindowOperator) (hv : IsMatrixUnitary V)
    (hw : IsMatrixUnitary W) : SameProbes V W ↔
    ∀ (ω : QState (Operator WindowIndex)) (X : Operator (Fin 4 × WindowIndex)),
      ω.val ((closedColumn V)ᴴ * X * closedColumn V) =
      ω.val ((closedColumn W)ᴴ * X * closedColumn W) := by
  rw [← state_channel_iff]
  exact ⟨fun h => phase_channel V W ((probe_phase_iff V W hv hw).mp h),fun h μ => h _⟩

/-- The temporal entry supplies the phase correction on the orbit of an original parent. -/
def alignedParent (V : WindowOperator) : WindowOperator :=
  star (markedPauliCoordinates V 0 0) • V

private theorem parent_anchor (p : Arc) : markedPauliCoordinates (parent p 0 ()) 0 0 = 1 := by
  rw [ColumnBridge.parent_pauli]
  rfl

/-- Comparison with an original parent recovers its representative. The competing
window has no supplied phase, signs or arc parameter. -/
theorem probe_recovery (p : Arc) (V : WindowOperator) (hv : IsMatrixUnitary V) :
    SameProbes V (parent p 0 ()) ↔ alignedParent V = parent p 0 () := by
  rw [probe_phase_iff _ _ hv (parent_unitary p 0 ())]
  constructor
  · rintro ⟨c,hc,rfl⟩
    rw [alignedParent,map_smul,Matrix.smul_apply,parent_anchor,smul_eq_mul,
      mul_one,smul_smul,hc,one_smul]
  · intro h
    have e := congrArg (fun U => markedPauliCoordinates U 0 0) h
    dsimp only [alignedParent] at e
    rw [map_smul,Matrix.smul_apply,smul_eq_mul,parent_anchor] at e
    refine ⟨markedPauliCoordinates V 0 0,e,?_⟩
    rw [← h,alignedParent,smul_smul,mul_comm,e,one_smul]

/-- The phase correction is invariant under replacement by any unitary representative
of the same recording channel, including before the ordered entries are checked. -/
theorem aligned_invariant (V W : WindowOperator) (hv : IsMatrixUnitary V)
    (hw : IsMatrixUnitary W) (h : SameProbes V W) : alignedParent V = alignedParent W := by
  obtain ⟨c,hc,rfl⟩ := (probe_phase_iff V W hv hw).mp h
  rw [alignedParent,alignedParent,map_smul,Matrix.smul_apply,smul_eq_mul,star_mul,
    smul_smul,mul_assoc,hc,mul_one]

/-- These products compare recording amplitudes with the temporal amplitude. They
can be tested on any representative, without specifying a parent parameter. -/
def RecordingPattern (V : WindowOperator) : Prop :=
  let M := markedPauliCoordinates V
  let r := fun i j => star (M 0 0) * M i j
  (r 0 0).re = 1 ∧ (r 1 2).re = 1 ∧ (r 3 3).re = 1 ∧
  0 < (r 2 1).re ∧ 0 < (r 2 1).im

/-- Relative products recover the original entry criterion after the temporal correction. -/
theorem pattern_iff (V : WindowOperator) : RecordingPattern V ↔ MarkedTest (alignedParent V) := by
  simp only [RecordingPattern,MarkedTest,alignedParent,map_smul,Matrix.smul_apply,smul_eq_mul]

private theorem aligned_unitary (V : WindowOperator) (hv : IsMatrixUnitary V)
    (h : RecordingPattern V) : IsMatrixUnitary (alignedParent V) := by
  have hn : star (markedPauliCoordinates V 0 0) * markedPauliCoordinates V 0 0 = 1 := by
    refine Complex.ext h.1 ?_
    simp [Complex.mul_im,mul_comm]
  constructor
  · rw [alignedParent, Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,mul_comm,hn,one_smul,hv.1]
  · rw [alignedParent, Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hn,one_smul,hv.2]

/-- Relative entry data characterize the recording channels of the original parents.
Existence and uniqueness of the parameter follow together. -/
theorem recording_pattern_iff (V : WindowOperator) (hv : IsMatrixUnitary V) :
    RecordingPattern V ↔ ∃! p : Arc, SameProbes V (parent p 0 ()) := by
  constructor
  · intro h
    have hu := aligned_unitary V hv h
    obtain ⟨p,hp,u⟩ := (marked_test_iff _ hu).mp ((pattern_iff V).mp h)
    refine ⟨p,(probe_recovery p V hv).mpr (parent_unique hu (parent_unitary p 0 ()) hp),?_⟩
    intro q hq
    exact u q (congrArg closedColumn ((probe_recovery q V hv).mp hq))
  · rintro ⟨p,hp,_⟩
    rw [pattern_iff,(probe_recovery p V hv).mp hp,marked_test_iff _ (parent_unitary p 0 ())]
    exact ⟨p,rfl,fun _ e => parameter_unique e.symm⟩

private theorem aligned_probes (V : WindowOperator) (hv : IsMatrixUnitary V)
    (hu : IsMatrixUnitary (alignedParent V)) : SameProbes (alignedParent V) V := by
  rw [probe_phase_iff _ _ hu hv]
  have h := hu.1
  rw [alignedParent,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hv.1] at h
  have z := congrArg (fun M => M (0,0) (0,0)) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,mul_one] at z
  exact ⟨_,z,rfl⟩

/-- When the ordered representative is unitary, its equality is a complete comparison
of the recording channels. No entry or quadrant condition is needed for this step. -/
theorem aligned_complete (V W : WindowOperator) (hv : IsMatrixUnitary V)
    (hw : IsMatrixUnitary W) (hu : IsMatrixUnitary (alignedParent V))
    (e : alignedParent V = alignedParent W) : SameProbes V W := by
  have h := aligned_probes V hv hu
  rw [e] at h hu
  exact fun μ => (h μ).symm.trans (aligned_probes W hw hu μ)

/-- Linear reconstruction commutes with the temporal correction before any entry test. -/
theorem decode_aligned (V : WindowOperator) (hv : IsMatrixUnitary V) :
    decode (closedColumn (alignedParent V)) = alignedParent V := by
  rw [alignedParent,scaled_column,scaled_decode,decode_closedColumn V hv]

end
end PalomarChallenge.Uniqueness.Joint
