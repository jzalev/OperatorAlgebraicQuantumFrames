module
public import Std
@[expose] public section

/- Exact phase arithmetic for θ = kπ/12, k = 2, 3, 6.
   (i,p) denotes e^(π i p/48) times the i-th basis vector, ordered
   00,01,10,11. The Pauli labels are t,x,y,z = 0,1,2,3.
   This is an independent finite check of the calculation in IV.4(viii).
   The identification with complex operators is explained in the proof. -/
namespace BoundaryPhase
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
abbrev Ket := Nat × Nat
def phase (v : Ket) (angle : Nat) (flip : Bool) : Ket :=
  let signAngle := if v.1 < 2 then angle else 96 - angle
  let dest := if flip then (v.1+2)%4 else v.1
  (dest, (v.2+signAngle)%96)
def pauli (a : Nat) (v : Ket) : Ket :=
  match a with
  | 0 => v
  | 1 => phase v 0 true
  | 2 => phase v 24 true
  | _ => (v.1, (v.2 + if v.1 < 2 then 0 else 48)%96)
def parent (k : Nat) (v : Ket) : Ket :=
  phase v (if v.1%2 = 0 then k else 12-k) true
def child (k a : Nat) (v : Ket) := pauli a (parent k (pauli a v))
def face (k a b : Nat) (v : Ket) :=
  child k a (child k b (child k a (child k b v)))
def diag (k : Nat) : List Nat := [(96-4*k)%96,48+4*k,4*k,48-4*k]
def conjugate (w : List Nat) := w.map fun p => (96-p)%96
def faces := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def vectors (w : List Nat) := w.zipIdx.map fun e => (e.2,e.1)
def allFaces (k : Nat) := faces.map fun ab =>
  (List.range 4).map fun i => face k ab.1 ab.2 (i,0)
def required (k : Nat) :=
  let w := vectors (diag k)
  let v := vectors (conjugate (diag k))
  let id4 := vectors [0,0,0,0]
  [w,w,id4,id4,v,v]
theorem plaquettes : ∀ k : Fin 7, allFaces k.val = required k.val := by decide +kernel

def exps (k : Nat) := (diag k).map fun p => p/4
def diff (a b : Nat) : Nat := (a+24-b)%24
def pairs (k : Nat) := (exps k).flatMap fun p => (exps k).map fun q => diff p q
def sectorData (k : Nat) := ((List.range 24).filter fun r => (pairs k).contains r).map fun r =>
  let count := ((pairs k).filter (· == r)).length
  let degree := (exps k).map fun p =>
    ((exps k).filter fun q => diff p q == r).length +
    ((exps k).filter fun q => diff q p == r).length
  (r,count,degree)
def uniform (r d : Nat) := (r,d,[d/2,d/2,d/2,d/2])
theorem sixth : sectorData 2 =
  [uniform 0 4, uniform 4 2, uniform 8 2, uniform 12 4, uniform 16 2, uniform 20 2] := by
  decide +kernel
theorem quarter : sectorData 3 = [uniform 0 4, uniform 6 4, uniform 12 4, uniform 18 4] := by
  decide +kernel
theorem half : sectorData 6 = [uniform 0 8, uniform 12 8] := by decide +kernel

end BoundaryPhase
