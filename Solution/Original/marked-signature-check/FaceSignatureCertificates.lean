module
public import FaceSignatureImageProbe
@[expose] public section

namespace FaceSignatureCertificates
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal FaceSignatureImageProbe
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! These are indices of actual parent/face witnesses, NOT signature
inputs to a construction. Every claimed equality is checked below. -/
def cert : Fin 25 → Descriptor := ![
  (0,1,0,(0,1),(0,1),0,0), (1,3,0,(0,2),(0,1),0,2),
  (4,1,0,(0,2),(0,1),0,4), (0,1,0,(0,1),(0,2),0,8),
  (0,1,1,(0,1),(0,2),0,14), (1,3,0,(0,1),(0,2),2,0),
  (1,2,0,(0,2),(0,2),1,1), (6,1,0,(0,2),(0,1),10,6),
  (7,1,0,(0,1),(0,2),2,13), (1,2,0,(0,2),(0,1),1,14),
  (4,1,0,(0,1),(0,2),4,0), (6,1,0,(0,1),(0,2),6,10),
  (4,1,0,(0,1),(0,1),4,4), (0,1,0,(0,1),(0,1),0,0),
  (4,1,1,(0,1),(0,2),4,14), (0,1,0,(0,2),(0,1),8,0),
  (7,1,0,(0,2),(0,1),13,2), (0,1,0,(0,1),(0,1),0,0),
  (0,1,0,(0,2),(0,2),8,8), (6,2,1,(0,1),(0,3),13,14),
  (0,1,1,(0,2),(0,1),14,0), (1,2,0,(0,1),(0,2),14,1),
  (4,1,1,(0,2),(0,1),14,4), (6,2,1,(0,3),(0,1),14,13),
  (0,1,1,(0,2),(0,2),14,14)]

def valid (k : Fin 25) (c : Descriptor) : Prop :=
  let (j,d,s,p,q,l,r) := c
  let X := actualRaw j d s
  pairs (fun a => rawWeight (rawFace X p.1 p.2) a) = pairs (row l) ∧
  pairs (fun a => rawWeight (rawFace X q.1 q.2) a) = pairs (row r) ∧
  unmarkedShape l = ⟨k.val/5,by omega⟩ ∧
  unmarkedShape r = ⟨k.val%5,by omega⟩

instance (k : Fin 25) (c : Descriptor) : Decidable (valid k c) := by
  unfold valid
  infer_instance

theorem checked (k : Fin 25) (h13 : k ≠ 13) (h17 : k ≠ 17) : valid k (cert k) := by
  fin_cases k <;> first | contradiction | decide +kernel

theorem root_checked :
    pairs (fun a => rawWeight (rawFace (rawParent 5) 0 1) a) = pairs (row 5) ∧
    pairs (fun a => rawWeight (rootCore (rawParent 5) 1 2 (0,1) 1) a) = pairs (row 7) := by
  decide +kernel



end FaceSignatureCertificates
