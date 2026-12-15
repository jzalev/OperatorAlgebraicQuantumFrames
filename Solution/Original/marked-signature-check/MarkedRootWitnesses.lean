module
public import CommonParentOuterProducts
@[expose] public section

namespace MarkedRootWitnesses
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal
open FaceSignatureImageProbe FaceSignatureCertificates FaceSignatureBridge FaceRootWitness
open DiagonalPauliPhase FaceSignatureSurjectivity
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def rootOfActual (j : Part) (d0 d : Line) : U4 :=
  DiagonalPauliPhase.parent (actualParent j d0 0) d rootPhase rootPhase_unit

theorem core_actual_raw (j : Part) (d0 d q : Line) :
    core (actualParent j d0 0) d q Complex.I =
      (32768:ℂ)⁻¹ • eval (rootCore (actualRaw j d0 0) d q (0,1) 1) := by
  have hg : phase d Complex.I = (2:ℂ)⁻¹ • eval (rawTurn d (0,1) 1) := by
    simpa [zvalue,phaseValue,phaseDenom,val] using phase_from_raw d 0
  unfold core
  rw [hg,scaled_child _ _ _ (actualParent_eq j d0 0)]
  rw [actualParent_eq j d0 0]
  simp only [rootCore,ParentDerivedTemporal.em,es,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num [parentScale,phaseDenom]

theorem root_data :
    pairs (fun a => rawWeight (rawFace (actualRaw 4 1 0) 0 1) a) = pairs (row 4) ∧
    pairs (fun a => rawWeight (rootCore (actualRaw 4 1 0) 1 2 (0,1) 1) a) = pairs (row 12) ∧
    pairs (fun a => rawWeight (rawFace (actualRaw 6 1 0) 0 2) a) = pairs (row 10) ∧
    pairs (fun a => rawWeight (rootCore (actualRaw 6 1 0) 2 1 (0,1) 1) a) = pairs (row 13) := by
  decide +kernel

theorem preserved (j : Part) (d0 d : Line) (p : Part)
    (hp : pairs (fun a => rawWeight (rawFace (actualRaw j d0 0) 0 d) a) = pairs (row p)) :
    HasPattern (rootOfActual j d0 d) 0 d p := by
  intro i n
  rw [rootOfActual,same_face_weights,same_face_weights]
  exact actual_pattern j d0 0 0 d p hp i n

theorem changed (j : Part) (d0 d q : Line) (hd : d ≠ 0) (hq : q ≠ 0) (hqd : q ≠ d)
    (p : Part)
    (hp : pairs (fun a => rawWeight (rootCore (actualRaw j d0 0) d q (0,1) 1) a) = pairs (row p)) :
    HasPattern (rootOfActual j d0 d) 0 q p := by
  intro i n
  rw [rootOfActual,other_face_weights _ d q i hq hd hqd,
    other_face_weights _ d q n hq hd hqd,rootPhase_square,core_actual_raw]
  rw [raw_operator_equalities _ _ (by norm_num)]
  exact (pairs_iff _ _).mp hp i n

theorem first_pair : HasPattern (rootOfActual 4 1 1) 0 1 4 ∧
    HasPattern (rootOfActual 4 1 1) 0 2 12 := by
  exact ⟨preserved 4 1 1 4 root_data.1,
    changed 4 1 1 2 (by decide) (by decide) (by decide) 12 root_data.2.1⟩

theorem second_pair : HasPattern (rootOfActual 6 1 2) 0 2 10 ∧
    HasPattern (rootOfActual 6 1 2) 0 1 13 := by
  exact ⟨preserved 6 1 2 10 root_data.2.2.1,
    changed 6 1 2 1 (by decide) (by decide) (by decide) 13 root_data.2.2.2⟩



end
end MarkedRootWitnesses
