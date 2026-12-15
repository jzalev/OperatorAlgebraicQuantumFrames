module
public import PartV6TokenMassIntertwining
public import PartV6ActualMatchedInclusions
@[expose] public section

/-!
Use the actual recursive record step, not the different finite source
variation. Its two occurrence columns already factor the existing active
support. Substitute the intrinsic mass-root current itself and derive
intertwining and unequal-level selection for the same occurrence.

This preserves the one source mode. The equality between an independently
specified sum of local/incident endpoint currents and this same total is
not assumed or concluded here.
-/
namespace PartV6RecursiveMassExchange
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6SpectralEventCurrent PartV6ActualMatchedInclusions
open PartVMomentumSpectralApplication PartV6TokenMassIntertwining
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n
local instance recordCopyEq (n : ℕ) : DecidableEq (Copies FullRecord n) := copiesDecidableEq _ n

theorem recursive_algebra_intertwines (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ) (A : Operator (Copies Source n)) :
    representedAt W h ell (k+1) (j,mu) n A*actualStep W k j mu n=
      actualStep W k j mu n*representedAt W h ell k j n A := by
  have ht := congrArg Matrix.conjTranspose
    (actual_step_inverse_column W h ell k j mu n)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at ht
  calc
    _ = occurrenceColumn W h ell (k+1) (j,mu) n*A*
        ((occurrenceColumn W h ell (k+1) (j,mu) n)ᴴ*actualStep W k j mu n) := by
      simp only [representedAt,Matrix.mul_assoc]
    _ = occurrenceColumn W h ell (k+1) (j,mu) n*A*
        (occurrenceColumn W h ell k j n)ᴴ := by rw [ht]
    _ = _ := by
      rw [← actual_step_column W h ell k j mu n]
      simp only [representedAt,Matrix.mul_assoc]

theorem represented_hermitian (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (A : Operator (Copies Source n))
    (hA : A.IsHermitian) : (representedAt W h ell k j n A).IsHermitian := by
  change (representedAt W h ell k j n A)ᴴ=representedAt W h ell k j n A
  simp only [representedAt,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hA.eq,Matrix.mul_assoc]

def currentAt (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (P : EndM) (v : ℝ) : Operator (Copies FullRecord 1) :=
  representedAt W h ell k j 1 (oneCopy (currentBlock (parent W h ell) P v))

theorem currentAt_hermitian (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (P : EndM) (v : ℝ) :
    (currentAt W h ell k j P v).IsHermitian := by
  apply represented_hermitian
  change (oneCopy (currentBlock (parent W h ell) P v))ᴴ=
    oneCopy (currentBlock (parent W h ell) P v)
  ext a b
  exact congrArg (fun X : EndM => X a.1 b.1) (currentBlock_hermitian (parent W h ell) P v).eq

theorem actual_recursive_mass_intertwines (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (mu : Fin 4) (P : EndM) (v : ℝ) :
    currentAt W h ell (k+1) (j,mu) P v*actualStep W k j mu 1=
      actualStep W k j mu 1*currentAt W h ell k j P v :=
  recursive_algebra_intertwines W h ell k j mu 1 _

theorem currentAt_component (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (P : EndM) (v : ℝ) :
    currentAt W h ell k j P v=(v : ℂ) • currentAt W h ell k j P 1 := by
  have hc : currentBlock (parent W h ell) P v=
      (v : ℂ) • currentBlock (parent W h ell) P 1 := by
    simp only [currentBlock,Complex.ofReal_one,one_smul]
  have hf : oneCopy (currentBlock (parent W h ell) P v)=
      (v : ℂ) • oneCopy (currentBlock (parent W h ell) P 1) := by
    ext a b
    exact congrArg (fun X : EndM => X a.1 b.1) hc
  change representedAt W h ell k j 1 (oneCopy (currentBlock (parent W h ell) P v))=
    (v : ℂ) • representedAt W h ell k j 1 (oneCopy (currentBlock (parent W h ell) P 1))
  rw [hf]
  simp only [representedAt,Matrix.mul_smul,Matrix.smul_mul]

/-- The intrinsic mass is preserved but its actual temporal components
need not be equal. This term must not be discarded as zero recoil. -/
theorem actual_recursive_component_change (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (mu : Fin 4) (P : EndM)
    (vm vp : ℝ) :
    adjointAction (actualStep W k j mu 1)ᴴ
        (currentAt W h ell (k+1) (j,mu) P vp)-currentAt W h ell k j P vm=
      ((vp-vm : ℝ) : ℂ) • currentAt W h ell k j P 1 := by
  have he := actual_fixed_observable_transport W h ell k j mu 1
    (oneCopy (currentBlock (parent W h ell) P vp))
  change adjointAction (actualStep W k j mu 1)ᴴ
      (currentAt W h ell (k+1) (j,mu) P vp)=currentAt W h ell k j P vp at he
  rw [he,currentAt_component W h ell k j P vp,currentAt_component W h ell k j P vm]
  simp only [Complex.ofReal_sub,sub_smul]

theorem actual_recursive_unequal_levels_zero (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (mu : Fin 4) (P : EndM) (v : ℝ)
    (u : Level (currentAt_hermitian W h ell k j P v))
    (w : Level (currentAt_hermitian W h ell (k+1) (j,mu) P v)) (hne : w.val≠u.val) :
    (resolution (currentAt_hermitian W h ell (k+1) (j,mu) P v)).proj w*
        actualStep W k j mu 1*(resolution (currentAt_hermitian W h ell k j P v)).proj u=0 := by
  have he := rectangular_level_block (currentAt W h ell k j P v)
    (currentAt W h ell (k+1) (j,mu) P v)
    (currentAt_hermitian W h ell k j P v)
    (currentAt_hermitian W h ell (k+1) (j,mu) P v) (actualStep W k j mu 1) u w
  rw [actual_recursive_mass_intertwines,sub_self,Matrix.mul_zero,Matrix.zero_mul] at he
  have hn : (w.val : ℂ)-(u.val : ℂ)≠0 := by
    intro hz
    exact hne (Complex.ofReal_injective (sub_eq_zero.mp hz))
  exact (smul_eq_zero.mp he.symm).resolve_left hn








end
end PartV6RecursiveMassExchange
