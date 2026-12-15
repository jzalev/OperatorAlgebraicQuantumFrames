module
public import JointClasses
@[expose] public section
namespace MarkedSignatures
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def listing : List Key :=
  (List.finRange 7).flatMap fun l =>
    (List.finRange 7).flatMap fun r =>
      [(l,r,false)] ++ (if different (place l 0) (place r 1) then [(l,r,true)] else [])
theorem complete_list : listing.toFinset = keys ∧ listing.Nodup ∧ listing.length = 65 := by
  decide +kernel
def lines4 := List.finRange 4
def m (s : Part) (a : Line) : Nat := (lines4.filter fun b => row s b == row s a).length
def rankPair (p : PairCode) (a : Line) : Nat × Nat := (m p.1 a,m p.2 a)
def ranks (p : PairCode) : Nat × Nat × Nat × Nat :=
  let f := fun a => 5 * m p.1 a + m p.2 a
  let lo := min (f 1) (min (f 2) (f 3))
  let hi := max (f 1) (max (f 2) (f 3))
  (f 0, lo, f 1 + f 2 + f 3 - lo - hi, hi)
def joint (p : PairCode) (a : Line) := (row p.1 a,row p.2 a)
def number (p : PairCode) := (lines4.map (joint p)).eraseDups.length
def histogram := [1,2,3,4].map fun n =>
  (listing.filter fun k => number (representative k) == n).length
theorem count_histogram : histogram = [1,9,25,30] := by decide +kernel
theorem ranks_count : (listing.map (ranks ∘ representative)).eraseDups.length = 58 := by
  decide +kernel

def fourSlots := (listing.map representative).filter distinctCells
theorem ten_types :
    (fourSlots.flatMap fun p => lines4.map (rankPair p)).eraseDups.length = 10 := by
  decide +kernel

def letters (i : Shape) : String := !["A","B","C","D","E","F","G"] i
def names (i : Line) : String := !["t","x","y","z"] i
def classes (p : Part) := (lines4.map (row p)).eraseDups
def members (p : Part) (i : Line) := lines4.filter fun a => row p a == i
def partName (p : Part) := String.intercalate " / " ((classes p).map fun i =>
  String.join ((members p i).map names))
def matrixText (p : PairCode) (f : Line → Line → String) : String :=
  String.intercalate " ; " ((classes p.1).map fun i =>
    String.intercalate " " ((classes p.2).map (f i)))
def matrixN (p : PairCode) := matrixText p fun i n =>
  toString ((members p.1 i).filter fun a => row p.2 a == n).length
def matrixD (p : PairCode) := matrixText p fun i n =>
  toString ((members p.1 i).length * (members p.2 n).length)
def rankName (p : PairCode) := String.intercalate " " (lines4.map fun a =>
  "(" ++ toString (m p.1 a) ++ "," ++ toString (m p.2 a) ++ ")")
def render (k : Key) (id : Nat) : String :=
  let p := representative k
  String.intercalate "|" [toString (id+1),letters k.1,letters k.2.1,partName p.1,partName p.2,
    matrixN p,matrixD p,rankName p,toString (number p)]






end MarkedSignatures
