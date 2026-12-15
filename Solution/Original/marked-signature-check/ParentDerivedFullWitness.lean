module
public import ParentDerivedTemporalProof
public import ParentDerivedFullSectors
@[expose] public section

/-!
Full carrier realized by the one parent previously used for temporal
partition 3. Only the four actual quadratic faces 01,23,03,12 are needed.
All equalities between Gaussian integer matrices use kernel reduction.
-/
namespace ParentDerivedFullWitness
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedTemporal
  ParentDerivedFullCarrier MarkedSignatures
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 4096

def plus (X Y : Mat) : Mat := table fun i j => ga (atIJ X i j) (atIJ Y i j)
def sc (g : G) (X : Mat) : Mat := table fun i j => gm g (atIJ X i j)
def diff (X Y : Mat) := plus X (sc (-1,0) Y)
def I4 : Mat := table fun i j => if i=j then (1,0) else (0,0)
def tensor (a b : Line) : Mat := table fun i j =>
  gm (slot (pv a) (i.1,j.1)) (slot (pv b) (i.2,j.2))
def raw (a b : Line) : Mat :=
  let w := rawFace (rawParent 3) a b
  diff (diff (sc (2048,0) I4) (sc (tr (adj w)) w)) (sc (tr w) (adj w))

def A := diff (tensor 0 3) (tensor 0 2)
def B := sc (-1,0) (plus (plus (tensor 0 1) (tensor 0 2)) (sc (2,0) (tensor 0 3)))
def C := sc (0,-1) (plus (mul A B) I4)
def D := diff (tensor 0 1) (plus (tensor 0 2) (tensor 0 3))
def F := diff (tensor 0 3) (plus (tensor 0 1) (tensor 0 2))

theorem A_check : diff (plus (raw 0 1) (raw 2 3)) (sc (3840,0) I4) = sc (256,0) A :=
  by decide +kernel
theorem B_check : diff (plus (raw 0 3) (raw 1 2)) (sc (3840,0) I4) = sc (256,0) B :=
  by decide +kernel
theorem X_check : plus (plus (sc (-1,0) A) (sc (-2,0) B)) (sc (3,0) C) =
    sc (11,0) (tensor 0 1) := by decide +kernel
theorem Y_check : diff (plus (sc (-7,0) A) (sc (-3,0) B)) C =
    sc (11,0) (tensor 0 2) := by decide +kernel
theorem Z_check : diff (plus (sc (4,0) A) (sc (-3,0) B)) C =
    sc (11,0) (tensor 0 3) := by decide +kernel
theorem leftX_check : mul (diff (raw 0 1) (raw 2 3)) D =
    sc (768,0) (tensor 1 0) := by decide +kernel
theorem leftZ_check : mul (diff (raw 0 3) (raw 1 2)) F =
    sc (768,0) (tensor 3 0) := by decide +kernel

def spot := mul (plus I4 (tensor 3 0)) (plus I4 (tensor 0 3))
def shift (i : Index) :=
  mul (if i.1 = 0 then I4 else tensor 1 0) (if i.2 = 0 then I4 else tensor 0 1)
def spotAt (i j : Index) := table fun a b => if (a,b)=(i,j) then (1,0) else (0,0)
theorem spot_check (i j : Index) :
    mul (mul (shift i) spot) (shift j) = sc (4,0) (spotAt i j) := by
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

noncomputable section
def V := witness 3
def inside (X : Mat) := eval X ∈ carrier V

theorem eplus (X Y : Mat) : eval (plus X Y) = eval X + eval Y := by
  ext i j
  rw [plus,eval_table,vg]
  rfl
theorem esc (z : G) (X : Mat) : eval (sc z X) = val z • eval X := by
  ext i j
  rw [sc,eval_table,vm]
  rfl
theorem ediff (X Y : Mat) : eval (diff X Y) = eval X - eval Y := by
  rw [diff,eplus,esc]
  simp [val,sub_eq_add_neg]
theorem eI : eval I4 = 1 := by
  ext i j
  rw [I4,eval_table]
  by_cases h : i=j <;> simp [h,val,Matrix.one_apply]
theorem eE (i j : Index) : eval (spotAt i j) = E i j := by
  ext a b
  rw [spotAt,eval_table]
  by_cases h : i=a <;> by_cases g : j=b <;> simp [E,val,eq_comm,h,g]

theorem actual_gram (a b : Line) :
    eval (raw a b) = (256:ℂ) • sampleLeftGram (defect V a b) := by
  rw [gram_formula,V,actual_face]
  simp only [raw,ediff,esc,et,es,eI,Matrix.conjTranspose_smul,Matrix.trace_smul,
    smul_eq_mul,smul_smul,smul_sub]
  norm_num [val]
  module

theorem gram_inside (a b : Line) (hab : a < b) : inside (raw a b) := by
  rw [inside,actual_gram]
  exact (carrier V).smul_mem (show faceLeftGram V ⟨(a,b),hab⟩ ∈ carrier V from Generated.gram _) _

theorem unit_inside : inside I4 := by rw [inside,eI]; exact one_mem _

variable {X Y : Mat}
theorem add (hX : inside X) (hY : inside Y) : inside (plus X Y) := by
  rw [inside,eplus]; exact (carrier V).add_mem hX hY
theorem sub (hX : inside X) (hY : inside Y) : inside (diff X Y) := by
  rw [inside,ediff]; exact (carrier V).sub_mem hX hY
theorem times (hX : inside X) (hY : inside Y) : inside (mul X Y) := by
  rw [inside,ParentDerivedTemporal.em]; exact (carrier V).mul_mem hX hY
theorem scale (z : G) (hX : inside X) : inside (sc z X) := by
  rw [inside,esc]; exact (carrier V).smul_mem hX _
theorem cancel (hX : inside X) {z : G} (he : X = sc z Y) (hne : val z ≠ 0) :
    inside Y := by
  rw [inside,he,esc] at hX
  have hm := (carrier V).smul_mem hX (val z)⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hm

theorem a : inside A := cancel
  (sub (add (gram_inside 0 1 (by decide)) (gram_inside 2 3 (by decide))) (scale _ unit_inside))
  A_check (by norm_num [val])
theorem b : inside B := cancel
  (sub (add (gram_inside 0 3 (by decide)) (gram_inside 1 2 (by decide))) (scale _ unit_inside))
  B_check (by norm_num [val])
theorem c : inside C := scale _ (add (times a b) unit_inside)
theorem x : inside (tensor 0 1) := cancel
  (add (add (scale _ a) (scale _ b)) (scale _ c)) X_check (by norm_num [val])
theorem y : inside (tensor 0 2) := cancel
  (sub (add (scale _ a) (scale _ b)) c) Y_check (by norm_num [val])
theorem z : inside (tensor 0 3) := cancel
  (sub (add (scale _ a) (scale _ b)) c) Z_check (by norm_num [val])
theorem leftX : inside (tensor 1 0) := cancel
  (times (sub (gram_inside 0 1 (by decide)) (gram_inside 2 3 (by decide))) (sub x (add y z)))
  leftX_check (by norm_num [val])
theorem leftZ : inside (tensor 3 0) := cancel
  (times (sub (gram_inside 0 3 (by decide)) (gram_inside 1 2 (by decide))) (sub z (add x y)))
  leftZ_check (by norm_num [val])
theorem shifts (i : Index) : inside (shift i) := by
  apply times
  · split <;> first | exact unit_inside | exact leftX
  · split <;> first | exact unit_inside | exact x

theorem matrix_unit (i j : Index) : E i j ∈ carrier V := by
  rw [← eE]
  exact cancel (times (times (shifts i) (times (add unit_inside leftZ)
    (add unit_inside z))) (shifts j)) (spot_check i j) (by norm_num [val])

theorem full : carrier V = ⊤ := by
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply sum_mem
  intro i _
  apply sum_mem
  intro j _
  have h := (carrier V).smul_mem (matrix_unit i j) (X i j)
  simpa [E,Matrix.smul_single] using h

theorem full_actual : actualSectorAlgebra V = ⊤ := (carrier_full_iff V).mp full
theorem attained : ∃ W : U4, carrier W = ⊤ ∧ actualSectorAlgebra W = ⊤ :=
  ⟨V,full,full_actual⟩





end
end ParentDerivedFullWitness

