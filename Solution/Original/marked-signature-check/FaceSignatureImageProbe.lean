module
public import ParentDerivedTemporalProof
public import FiveSeven
@[expose] public section

/-! Exact Lean discovery calculation, not an attainment proof by itself.
Use the old branch-compression signature test on TWO ACTUAL FACES of
the SAME parent. No chosen Hermitian observables or spectra are inputs.
The fixed-input all-face partition and a single-face partition differ.
-/
namespace FaceSignatureImageProbe
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal
set_option autoImplicit false
set_option maxRecDepth 20000

def weightCode (Y : Mat) : Part :=
  let values := (rawWeight Y 0,rawWeight Y 1,rawWeight Y 2,rawWeight Y 3)
  let f : Line → G := fun i => if i=0 then values.1 else
    if i=1 then values.2.1 else if i=2 then values.2.2.1 else values.2.2.2
  let comparisons := pairs f
  ((List.finRange 15).find? fun p => comparisons == pairs (row p)).getD 0

def code (X : Mat) (a b : Line) : Part := weightCode (rawFace X a b)

def oldParents : List Mat := (List.finRange 15).map rawParent

def fixedPairs : Finset (Part × Part) :=
  (oldParents.map fun X => (code X 0 1,code X 0 2)).toFinset

def allFaces : List (Line × Line) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def allPairs : Finset (Part × Part) :=
  (oldParents.flatMap fun X =>
    let codes := allFaces.map fun p => code X p.1 p.2
    codes.flatMap fun p => codes.map fun q => (p,q)).toFinset

def coarse (p : Part × Part) : Fin 5 × Fin 5 :=
  (unmarkedShape p.1,unmarkedShape p.2)

def rawAdjoint (d : Line) : Mat := table fun i j =>
  gm (slot (pv d) (i.1,j.1)) (gc (slot (pv d) (i.2,j.2)))

/-- Exact numerator of a phase rotation in the two eigenspaces of the
Pauli adjoint d. The denominator is 2q, with |z|=q. -/
def rawTurn (d : Line) (z : G) (q : ℤ) : Mat := table fun i j =>
  ga (if i=j then (q+z.1,z.2) else (0,0))
    (gm (q-z.1,-z.2) (atIJ (rawAdjoint d) i j))

def turned (X : Mat) (d : Line) (z : G) (q : ℤ) : Mat :=
  let F := rawTurn d z q
  mul (mul F X) (adj F)

def moreParents : List Mat := oldParents.flatMap fun X =>
  [1,2,3].flatMap fun d => [turned X d (0,1) 1,turned X d (3,4) 5]

def phaseValue (s : Fin 2) : G := if s=0 then (0,1) else (3,4)
def phaseDenom (s : Fin 2) : ℤ := if s=0 then 1 else 5

def actualRaw (j : Part) (d : Line) (s : Fin 2) : Mat :=
  turned (rawParent j) d (phaseValue s) (phaseDenom s)

abbrev Descriptor := Part × Line × Fin 2 × (Line × Line) × (Line × Line) × Part × Part

def descriptors : List Descriptor :=
  (List.finRange 15).flatMap fun j => [1,2,3].flatMap fun d =>
    (List.finRange 2).flatMap fun s =>
      let X := actualRaw j d s
      let codes := allFaces.map fun p => (p,code X p.1 p.2)
      codes.flatMap fun p => codes.map fun q => (j,d,s,p.1,q.1,p.2,q.2)

def pairWitness (l r : Fin 5) : Option Descriptor :=
  descriptors.find? fun x =>
    unmarkedShape x.2.2.2.2.2.1 = l && unmarkedShape x.2.2.2.2.2.2 = r

def morePairs : Finset (Part × Part) :=
  (moreParents.flatMap fun X =>
    let codes := allFaces.map fun p => code X p.1 p.2
    codes.flatMap fun p => codes.map fun q => (p,q)).toFinset

/-- Strip the harmless outer diagonal phase factors in the q-face
after a parent conjugation by F with F^2=G. All data here are exact
Gaussian integer numerators; this is still discovery, not certification. -/
def rootCore (X : Mat) (d q : Line) (w : G) (n : ℤ) : Mat :=
  let Gm := rawTurn d w n
  let B := kids X q
  mul (mul (mul (mul (mul (mul X (adj Gm)) B) Gm) (adj X)) (adj Gm)) (adj B)

def rootProbes : List (Nat × Nat × Nat × Part × Part) :=
  (List.finRange 15).flatMap fun j => [1,2,3].flatMap fun d =>
    [1,2,3].filterMap fun q =>
      if d=q then none else
      let l := code (rawParent j) 0 d
      let r := weightCode (rootCore (rawParent j) d q (0,1) 1)
      if unmarkedShape l = 2 ∧ unmarkedShape r = 3 then
        some (j.val,d.val,q.val,l,r) else none
























end FaceSignatureImageProbe
