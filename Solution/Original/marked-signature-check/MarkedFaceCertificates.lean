module
public import FaceSignatureCertificates
@[expose] public section

namespace MarkedFaceCertificates
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal FaceSignatureImageProbe
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/- Indices of parent witnesses and their actual faces. Entries17,19,23,
33,37,39 are placeholders discharged by the separate root witnesses. -/
def cert : Fin 49 → Descriptor := ![
  (0,1,0,(0,1),(0,1),0,0), (1,3,0,(0,2),(0,1),0,2),
  (4,1,0,(0,2),(0,1),0,4), (0,1,0,(0,1),(0,2),0,8),
  (6,2,0,(0,2),(0,1),0,10), (0,1,0,(0,1),(0,3),0,11),
  (0,1,1,(0,1),(0,2),0,14),
  (1,3,0,(0,1),(0,2),2,0), (1,2,0,(0,2),(0,2),1,1),
  (6,1,0,(0,3),(0,1),3,6), (7,1,0,(0,1),(0,3),2,9),
  (6,1,0,(0,3),(0,2),3,10), (7,1,0,(0,1),(0,2),2,13),
  (1,2,0,(0,2),(0,1),1,14),
  (4,1,0,(0,1),(0,2),4,0), (6,1,0,(0,1),(0,3),6,3),
  (4,1,0,(0,1),(0,1),4,4), (0,1,0,(0,1),(0,1),0,0),
  (6,1,0,(0,1),(0,2),6,10), (0,1,0,(0,1),(0,1),0,0),
  (4,1,1,(0,1),(0,2),4,14),
  (0,1,0,(0,2),(0,1),8,0), (7,1,0,(0,3),(0,1),9,2),
  (0,1,0,(0,1),(0,1),0,0), (0,1,0,(0,2),(0,2),8,8),
  (11,3,1,(0,1),(0,3),9,10), (0,1,0,(0,2),(0,3),8,11),
  (14,1,1,(0,1),(0,2),8,14),
  (6,2,0,(0,1),(0,2),10,0), (6,1,0,(0,2),(0,3),10,3),
  (6,1,0,(0,2),(0,1),10,6), (11,3,1,(0,3),(0,1),10,9),
  (6,1,0,(0,2),(0,2),10,10), (0,1,0,(0,1),(0,1),0,0),
  (13,1,1,(0,1),(0,2),10,14),
  (0,1,0,(0,3),(0,1),11,0), (7,1,0,(0,2),(0,1),13,2),
  (0,1,0,(0,1),(0,1),0,0), (0,1,0,(0,3),(0,2),11,8),
  (0,1,0,(0,1),(0,1),0,0), (0,1,0,(0,3),(0,3),11,11),
  (6,2,1,(0,1),(0,3),13,14),
  (0,1,1,(0,2),(0,1),14,0), (1,2,0,(0,1),(0,2),14,1),
  (4,1,1,(0,2),(0,1),14,4), (14,1,1,(0,2),(0,1),14,8),
  (13,1,1,(0,2),(0,1),14,10), (6,2,1,(0,3),(0,1),14,13),
  (0,1,1,(0,2),(0,2),14,14)]

def valid (k : Fin 49) (c : Descriptor) : Prop :=
  let (j,d,s,p,q,l,r) := c
  let X := actualRaw j d s
  pairs (fun a => rawWeight (rawFace X p.1 p.2) a) = pairs (row l) ∧
  pairs (fun a => rawWeight (rawFace X q.1 q.2) a) = pairs (row r) ∧
  shape l = ⟨k.val/7,by omega⟩ ∧ shape r = ⟨k.val%7,by omega⟩

instance (k : Fin 49) (c : Descriptor) : Decidable (valid k c) := by
  unfold valid
  infer_instance

theorem checked (k : Fin 49)
    (h : k ≠ 17 ∧ k ≠ 19 ∧ k ≠ 23 ∧ k ≠ 33 ∧ k ≠ 37 ∧ k ≠ 39) :
    valid k (cert k) := by
  rcases h with ⟨_,_,_,_,_,_⟩
  fin_cases k <;> first | contradiction | decide +kernel

theorem cert_faces (k : Fin 49) :
    (cert k).2.2.2.1.1 < (cert k).2.2.2.1.2 ∧
    (cert k).2.2.2.2.1.1 < (cert k).2.2.2.2.1.2 := by
  fin_cases k <;> decide +kernel


end MarkedFaceCertificates
