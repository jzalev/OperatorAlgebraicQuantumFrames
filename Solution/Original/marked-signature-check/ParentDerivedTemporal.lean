module
public import NeutralResponse
public import BranchPartitions
public import ChallengeIV.IV4SignatureProfiles
@[expose] public section

/-!
The temporal input line is held fixed. Compare four output slots simultaneously
on the same six ordered faces. Integer certificates below describe parents only.
No spectral labels or trial response values enter the six-face map.
-/
namespace ParentDerivedTemporal
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 4096

abbrev G := ℤ × ℤ
abbrev Four (α : Type) := α × α × α × α
abbrev Mat := Four (Four G)
def slot {α : Type} (v : Four α) (i : Index) : α :=
  if i.1 = 0 then (if i.2 = 0 then v.1 else v.2.1) else
    (if i.2 = 0 then v.2.2.1 else v.2.2.2)
def tab {α : Type} (f : Index → α) : Four α := (f (0,0),f (0,1),f (1,0),f (1,1))
def table (f : Index → Index → G) : Mat := tab fun i => tab (f i)
def atIJ (X : Mat) (a b : Index) : G := slot (slot X a) b
def ga (x y : G) : G := (x.1+y.1,x.2+y.2)
def gm (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def gc (x : G) : G := (x.1,-x.2)
def gs (f : Index → G) : G := ga (ga (f (0,0)) (f (0,1))) (ga (f (1,0)) (f (1,1)))
def mul (X Y : Mat) : Mat := table fun i j => gs fun k => gm (atIJ X i k) (atIJ Y k j)
def adj (X : Mat) : Mat := table fun i j => gc (atIJ X j i)
def tr (X : Mat) := gs fun i => atIJ X i i
def eye4 := table fun i j => if i = j then (4,0) else (0,0)

def pv (a : Line) : Four G := ![
  ((1,0),(0,0),(0,0),(1,0)), ((0,0),(1,0),(1,0),(0,0)),
  ((0,0),(0,-1),(0,1),(0,0)), ((1,0),(0,0),(0,0),(-1,0))] a
def branch (a : Line) : Mat := table fun i j =>
  if i.2 = j.2 then slot (pv a) (i.1,j.1) else (0,0)
def line (a : Line) : Mat := table fun i j => gm (slot (pv a) i) (gc (slot (pv a) j))
def kids (X : Mat) (a : Line) : Mat := mul (mul (branch a) X) (adj (branch a))
def rawFace (X : Mat) (a b : Line) : Mat :=
  mul (mul (kids X a) (kids X b)) (adj (mul (kids X b) (kids X a)))
def rawWeight (Y : Mat) (i : Line) : G := tr (mul (line i) (mul (mul Y (line 0)) (adj Y)))
def data (X : Mat) (i : Line) : G × G × G × G × G × G :=
  let w := fun a b => rawWeight (rawFace X a b) i
  (w 0 1,w 0 2,w 0 3,w 1 2,w 1 3,w 2 3)

/-- Witness matrices in row-major tensor order. Each is divided by two. -/
def rawParent : Part → Mat := ![
  (((1,0),(0,0),(1,0),(1,1)),((0,0),(0,-2),(0,0),(0,0)),((-1,0),(0,0),(-1,0),(1,1)),((-1,-1),(0,0),(1,1),(0,0))),
  (((-2,0),(0,0),(0,0),(0,0)),((0,0),(1,0),(-1,-1),(0,-1)),((0,0),(-1,-1),(0,0),(1,-1)),((0,0),(0,-1),(1,-1),(-1,0))),
  (((-1,0),(0,0),(1,0),(-1,1)),((0,0),(2,0),(0,0),(0,0)),((-1,0),(0,0),(1,0),(1,-1)),((-1,1),(0,0),(-1,1),(0,0))),
  (((-1,-1),(0,0),(1,1),(0,0)),((0,0),(0,0),(0,0),(2,0)),((0,0),(2,0),(0,0),(0,0)),((1,-1),(0,0),(1,-1),(0,0))),
  (((0,0),(2,0),(0,0),(0,0)),((0,0),(0,0),(1,1),(1,-1)),((-1,1),(0,0),(-1,0),(0,-1)),((-1,-1),(0,0),(0,1),(-1,0))),
  (((-1,0),(1,0),(1,-1),(0,0)),((1,0),(-1,0),(1,-1),(0,0)),((0,0),(0,0),(0,0),(0,-2)),((1,-1),(1,-1),(0,0),(0,0))),
  (((0,0),(0,0),(-2,0),(0,0)),((0,0),(-1,-1),(0,0),(-1,-1)),((2,0),(0,0),(0,0),(0,0)),((0,0),(1,-1),(0,0),(-1,1))),
  (((0,0),(-1,1),(0,0),(-1,1)),((0,0),(0,0),(-2,0),(0,0)),((0,0),(1,1),(0,0),(-1,-1)),((-2,0),(0,0),(0,0),(0,0))),
  (((0,0),(0,0),(0,0),(-2,0)),((-1,1),(0,0),(1,1),(0,0)),((0,0),(2,0),(0,0),(0,0)),((-1,1),(0,0),(-1,-1),(0,0))),
  (((-1,0),(0,0),(1,0),(1,1)),((-1,-1),(0,0),(-1,-1),(0,0)),((1,0),(0,0),(-1,0),(1,1)),((0,0),(2,0),(0,0),(0,0))),
  (((2,0),(0,0),(0,0),(0,0)),((0,0),(-2,0),(0,0),(0,0)),((0,0),(0,0),(2,0),(0,0)),((0,0),(0,0),(0,0),(-2,0))),
  (((2,0),(0,0),(0,0),(0,0)),((0,0),(0,0),(-2,0),(0,0)),((0,0),(0,0),(0,0),(-2,0)),((0,0),(2,0),(0,0),(0,0))),
  (((2,0),(0,0),(0,0),(0,0)),((0,0),(0,0),(2,0),(0,0)),((0,0),(0,0),(0,0),(0,-2)),((0,0),(2,0),(0,0),(0,0))),
  (((0,0),(0,0),(-2,0),(0,0)),((0,0),(-2,0),(0,0),(0,0)),((0,0),(0,0),(0,0),(-2,0)),((2,0),(0,0),(0,0),(0,0))),
  (((0,0),(0,0),(-2,0),(0,0)),((-1,1),(-1,1),(0,0),(0,0)),((0,0),(0,0),(0,0),(-2,0)),((1,-1),(-1,1),(0,0),(0,0)))]

theorem unit_test (j : Part) :
    mul (adj (rawParent j)) (rawParent j) = eye4 ∧
    mul (rawParent j) (adj (rawParent j)) = eye4 := by
  fin_cases j <;> decide +kernel

theorem responses_test (j : Part) : pairs (data (rawParent j)) = pairs (row j) := by
  fin_cases j <;> decide +kernel



end ParentDerivedTemporal
