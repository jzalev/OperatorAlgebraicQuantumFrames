module
public import PassiveInduction
@[expose] public section

/-!
# The present corner recovered by the ordinary partial trace

Trace the explicit D062 label first. Then trace L operator factors,
from last to first in the actual interleaved frame coordinates.
Only k and L enter that second map. The address j is recovered in
the output. It is not an argument of the map.
-/
namespace PalomarChallenge.SelfTrace
open Part8Draft Part9Draft Part9Draft.FutureMarginal ObserverInduction
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

abbrev Grade (k : ℕ) := Superoperator (FrameIndex k)

/-- Ordinary partial trace of one suffix factor in the D032 coordinates. -/
def lastTrace (k : ℕ) : Grade (k+1) →ₗ[ℂ] Grade k where
  toFun := forgetLast k
  map_add' := by
    intro X Y
    ext a b : 1
    simp [forgetLast,Finset.sum_add_distrib]
  map_smul' := by
    intro z X
    ext a b : 1
    simp [forgetLast,mul_add]

/-- No label, weight, gate or feedback choice enters this reduction. -/
def reduce (k : ℕ) : (L : ℕ) → Grade (k+L) →ₗ[ℂ] Grade k
  | 0 => LinearMap.id
  | L+1 => (reduce k L).comp (lastTrace (k+L))

theorem descendant (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    reduce k L (frameCorner (k+L) (appendWord j L η)) = frameCorner k j := by
  induction L with
  | zero => rfl
  | succ L ih =>
    obtain ⟨η,μ⟩ := η
    change reduce k L (forgetLast (k+L)
      (frameCorner ((k+L)+1) (appendWord j L η,μ))) = _
    rw [forget_child,ih]

/-- The sum of the weights is the only scalar left by the reduction. -/
theorem weighted (k : ℕ) (j : Word k) (L : ℕ) (w : Word L → ℂ) :
    reduce k L (∑ η, w η • frameCorner (k+L) (appendWord j L η)) =
      (∑ η, w η) • frameCorner k j := by
  simp only [map_sum,map_smul,descendant,Finset.sum_smul]

/-- All matrices are allowed, including nondiagonal records. No
probability interpretation is attached to an arbitrary matrix. -/
theorem record_trace (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    reduce k L (traceLabels k L (futureAssembly k j L R)) =
      R.trace • frameCorner k j := by
  rw [marginal,weighted]
  rfl

/-- The precise condition for recovery in the given assembly is trace one. -/
theorem exact_iff (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    reduce k L (traceLabels k L (futureAssembly k j L R)) = frameCorner k j ↔
    R.trace = 1 := by
  rw [record_trace]
  constructor
  · intro e
    have eq := congrArg Matrix.trace e
    rwa [Matrix.trace_smul,leaf_trace,smul_eq_mul,mul_one] at eq
  · intro h
    rw [h,one_smul]

/-- The same reduction reads the prefix for every normalized record.
A common cut is fixed when comparing two records. -/
theorem identifies (k L : ℕ) (i j : Word k) (R S : Operator (Word L))
    (hr : R.trace = 1) (hs : S.trace = 1) :
    reduce k L (traceLabels k L (futureAssembly k i L R)) =
      reduce k L (traceLabels k L (futureAssembly k j L S)) ↔ i = j := by
  rw [(exact_iff k i L R).mpr hr,(exact_iff k j L S).mpr hs]
  exact (MaskAudit.address_injective k).eq_iff

/-- At its own grade the empty word is the unit. -/
theorem root_corner : frameCorner 0 () = 1 := by
  have he := PauliShell.resolution 0
  change (∑ j : Unit, frameCorner 0 j) = 1 at he
  simpa only [Fintype.sum_unique] using he

def rootView (A : Grade 0) := Matrix.trace (frameCorner 0 () * A)

/-- Every intrinsic root observable is scalar. The functional on it
is normalized. An absence of distinguishable addresses at k=0 does
not make the root a zero operator or its functional the nil map. -/
theorem unit_and_nil :
    frameCorner 0 () ≠ 0 ∧ rootView 1 = 1 ∧ rootView 0 = 0 ∧
    (∀ A : Grade 0, A = rootView A • (1 : Grade 0)) ∧
    (∀ i j : Word 0, i = j) := by
  have ht := leaf_trace 0 ()
  refine ⟨?_,?_,?_,?_,fun i j => Subsingleton.elim (α := Unit) i j⟩
  · intro he
    rw [he,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  · rwa [rootView,Matrix.mul_one]
  · rw [rootView,Matrix.mul_zero,Matrix.trace_zero]
  · intro A
    rw [rootView,root_corner,Matrix.one_mul]
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ : 1
    change A ((),()) ((),()) =
      (∑ p : Unit × Unit, A p p) * (1 : Operator (Unit × Unit)) ((),()) ((),())
    rw [Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_unique,Matrix.one_apply_eq,mul_one]

end
end PalomarChallenge.SelfTrace

/-!
# The ensemble at the boundary of a passive frame

For any label j the local conditional unitary has a prescribed temporal
input. This gives its own normalized record. Agreement with conditioning
the global preparation on j requires positive global prefix mass, as in
PassiveInduction.marginal_eq. No root probability is divided out here.
-/
namespace PalomarChallenge.BoundaryEnsemble
open Part8Draft Part9Draft Part9Draft.FutureMarginal BranchNetwork
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L : ℕ)

/- Both continuation indices are retained in the local record. -/
include hV in
theorem local_record :
    PassiveInduction.record L (PassiveInduction.throughHistory V k j L) =
      CoherentRestriction.rho V k j L := by
  rw [PassiveInduction.local_circuit V hV]
  have he : network V k j L * PassiveCircuit.start L * (network V k j L)ᴴ =
      Omega V k j L := by
    rw [PassiveCircuit.start,← joint_state]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext η ξ : 1
  simp only [PassiveInduction.record,he]
  rfl

theorem diagonal (η : Word L) :
    CoherentRestriction.rho V k j L η η = (historyWeight V k j L η : ℂ) := by
  rw [CoherentRestriction.rho_outer,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,weight_overlap]

include hV

theorem probability_sum : (∑ η : Word L, (historyWeight V k j L η : ℂ)) = 1 := by
  simp_rw [← diagonal]
  exact CoherentRestriction.trace_one V hV k j L

/-- Tracing the explicit labels gives the ensemble in the matched Pauli frame. -/
theorem mixture :
    PassiveInduction.marginal V k j L =
      ∑ η : Word L, (historyWeight V k j L η : ℂ) •
        frameCorner (k+L) (appendWord j L η) := by
  rw [PassiveInduction.marginal, PassiveInduction.coherent,local_record V hV,
    marginal]
  simp_rw [diagonal]

/-- The four effects give exactly the one-hop boundary ensemble. -/
theorem one_step :
    PassiveInduction.marginal V k j 1 = ∑ μ : Fin 4,
      (historyWeight V k j 1 ((),μ) : ℂ) • frameCorner (k+1) (j,μ) := by
  rw [mixture V hV]
  change (∑ η : Unit × Fin 4, (historyWeight V k j 1 η : ℂ) •
    frameCorner (k+1) (appendWord j 1 η)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_unique]
  rfl

/-- The coherent assembly is pure. Its label-traced marginal has
rank equal to the number of strictly positive path weights. -/
theorem ranks :
    (PassiveInduction.coherent V k j L).rank = 1 ∧
    (PassiveInduction.marginal V k j L).rank =
      Nat.card {η : Word L // 0 < historyWeight V k j L η} := by
  rw [PassiveInduction.marginal, PassiveInduction.coherent,local_record V hV,
    assembly_rank,CoherentRestriction.rank_one V hV,marginal_rank]
  have he : (fun η : Word L => CoherentRestriction.rho V k j L η η ≠ 0) =
      (fun η => 0 < historyWeight V k j L η) := by
    funext η
    rw [diagonal, ne_eq,Complex.ofReal_eq_zero,weight_overlap]
    exact propext ⟨fun h => lt_of_le_of_ne (sq_nonneg _) (Ne.symm h),fun h => h.ne'⟩
  exact ⟨rfl,congrArg (fun p => Nat.card (Subtype p)) he⟩

theorem mixed_paths_iff :
    1 < (PassiveInduction.marginal V k j L).rank ↔
      ∃ η ξ : Word L, η ≠ ξ ∧ 0 < historyWeight V k j L η ∧
        0 < historyWeight V k j L ξ := by
  classical
  rw [(ranks V hV k j L).2,Nat.card_eq_fintype_card,Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨η,ξ,h⟩
    exact ⟨η,ξ,fun e => h (Subtype.ext e),η.property,ξ.property⟩
  · rintro ⟨η,ξ,h,hη,hξ⟩
    exact ⟨⟨η,hη⟩,⟨ξ,hξ⟩,fun e => h (congrArg Subtype.val e)⟩

/-- Four available labels permit a mixed state. Exactly two or more
positive components make the boundary marginal mixed. -/
theorem mixed_iff :
    1 < (PassiveInduction.marginal V k j 1).rank ↔
      ∃ μ ν : Fin 4, μ ≠ ν ∧ 0 < historyWeight V k j 1 ((),μ) ∧
        0 < historyWeight V k j 1 ((),ν) := by
  rw [mixed_paths_iff V hV]
  constructor
  · rintro ⟨⟨⟨⟩,μ⟩,⟨⟨⟩,ν⟩,h,hμ,hν⟩
    exact ⟨μ,ν,fun e => h (Prod.ext rfl e),hμ,hν⟩
  · rintro ⟨μ,ν,h,hμ,hν⟩
    exact ⟨((),μ),((),ν),fun e => h (Prod.mk.inj e).2,hμ,hν⟩

end
end PalomarChallenge.BoundaryEnsemble

/-!
# Tensor split at a definite Pauli prefix

The split is just a permutation of the existing coordinates. At a fixed
cut the prefix is a definite rank-one factor, while all variation of
the label-traced conditional state is in the suffix. No distribution
on the suffix is chosen in forming this split.
-/
namespace PalomarChallenge.SuffixTensor
open Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Concatenate the binary indices which label the rows of the Pauli
matrices, keeping the existing tensor order. -/
def join (k : ℕ) : (L : ℕ) → FrameIndex k × FrameIndex L ≃ FrameIndex (k+L)
  | 0 =>
    { toFun := Prod.fst
      invFun := fun a => (a,())
      left_inv := by rintro ⟨a,⟨⟩⟩; rfl
      right_inv := fun _ => rfl }
  | L+1 =>
    (Equiv.prodAssoc (FrameIndex k) (FrameIndex L) (Fin 2)).symm.trans
      (Equiv.prodCongr (join k L) (Equiv.refl (Fin 2)))

def coordinates (k L : ℕ) : Coord k × Coord L ≃ Coord (k+L) where
  toFun p := (join k L (p.1.1,p.2.1),join k L (p.1.2,p.2.2))
  invFun q := (((join k L).symm q.1 |>.1, (join k L).symm q.2 |>.1),
               ((join k L).symm q.1 |>.2, (join k L).symm q.2 |>.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def split (k L : ℕ) (M : Superoperator (FrameIndex (k+L))) :=
  M.submatrix (coordinates k L) (coordinates k L)

theorem word (k : ℕ) (j : Word k) (L : ℕ) (η : Word L)
    (a b : FrameIndex k) (x y : FrameIndex L) :
    Q (k+L) (appendWord j L η) (join k L (a,x)) (join k L (b,y)) =
      Q k j a b * Q L η x y := by
  induction L with
  | zero => cases η; cases x; cases y; simp [Q,appendWord,join]
  | succ L ih =>
    obtain ⟨η,μ⟩ := η
    obtain ⟨x,r⟩ := x
    obtain ⟨y,s⟩ := y
    change Q (k+L) (appendWord j L η) (join k L (a,x)) (join k L (b,y)) *
      pauli μ r s = Q k j a b * (Q L η x y * pauli μ r s)
    rw [ih,mul_assoc]

/-- In the matched coordinates a longer leaf has its original prefix
as a tensor factor, including the normalization of each corner. -/
theorem corner (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    split k L (frameCorner (k+L) (appendWord j L η)) =
      frameCorner k j ⊗ₖ frameCorner L η := by
  ext ⟨⟨a,b⟩,⟨x,y⟩⟩ ⟨⟨c,d⟩,⟨z,t⟩⟩ : 1
  simp only [split,Matrix.submatrix_apply,coordinates,Equiv.coe_fn_mk,
    frameCorner,frameElement,rawOuter,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    Pi.star_apply,vec,word,Matrix.kroneckerMap_apply,star_mul,pow_add,mul_inv_rev]
  ring

/-- In the matched basis every coefficient belongs to the suffix, even
before imposing positivity or normalization on the weights. -/
theorem weighted (k : ℕ) (j : Word k) (L : ℕ) (w : Word L → ℂ) :
    split k L (∑ η : Word L, w η • frameCorner (k+L) (appendWord j L η)) =
      frameCorner k j ⊗ₖ (∑ η : Word L, w η • frameCorner L η) := by
  ext a b : 1
  simp only [split,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.kroneckerMap_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  have hc := congrArg (fun M : Operator (Coord k × Coord L) => M a b) (corner k j L η)
  simp only [split,Matrix.submatrix_apply,Matrix.kroneckerMap_apply] at hc
  rw [hc]
  ring

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (L : ℕ)

def suffix : Superoperator (FrameIndex L) :=
  ∑ η : Word L, (historyWeight V k j L η : ℂ) • frameCorner L η

include hV

/-- The actual suffix is normalized even for a local input at a label
whose probability in the root preparation is zero. -/
theorem normalized : Matrix.trace (suffix V k j L) = 1 := by
  rw [suffix,Matrix.trace_sum]
  simp only [Matrix.trace_smul,corner_trace,smul_eq_mul,mul_one]
  exact BoundaryEnsemble.probability_sum V hV k j L

/-- Every local marginal factors. Identifying this operator with a
conditional state of the root preparation requires a positive prefix. -/
theorem factor :
    split k L (PassiveInduction.marginal V k j L) =
      frameCorner k j ⊗ₖ suffix V k j L := by
  rw [BoundaryEnsemble.mixture V hV,weighted]
  rfl

end
end PalomarChallenge.SuffixTensor

/-!
# The unit corner, the first split, and arbitrary refinements

The present frame participates passively. Its address is already in
the ensemble of compatible extensions. The unresolved alternatives are
at the boundary. No decision rule or observer input occurs in the proof.
-/

namespace PalomarChallenge.PassiveRoot
open Part8Draft Part9Draft Part9Draft.FutureMarginal ObserverInduction
open PassiveInduction (throughHistory)
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "M" => PassiveInduction.marginal
variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (L : ℕ)

/-- Factor the last weight using the previous word. The new window
is the one selected by that word. -/
theorem weight_step (η : Word L) (μ : Fin 4) :
    historyWeight V k j (L+1) (η,μ) = historyWeight V k j L η *
      historyWeight V (k+L) (appendWord j L η) 1 ((),μ) := by
  simp only [weight_overlap, amplitude, appendWord, Nat.add_zero, one_mul, norm_mul, mul_pow]

include hV

/-- All labels have a local unitary and its own normalized input.
Only positive prefixes can also be obtained by conditioning the
original root preparation. -/
theorem self_recovery :
    SelfTrace.reduce k L (M V k j L) = frameCorner k j := by
  rw [BoundaryEnsemble.mixture V hV,SelfTrace.weighted,
    BoundaryEnsemble.probability_sum V hV,one_smul]

theorem conditional_recovery (hp : 0 < historyWeight V 0 () k j) :
    SelfTrace.reduce k L (traceLabels k L (futureState V k j L)) =
      frameCorner k j := by
  rw [← PassiveInduction.coherent_eq V hV k j L hp]
  exact self_recovery V hV k j L

/-- At the same cut, the state recovers a unique present address.
The reconstruction uses no knowledge of the particular suffix law. -/
theorem definite :
    ∃! i : Word k, SelfTrace.reduce k L (M V k j L) = frameCorner k i := by
  rw [self_recovery V hV]
  exact ⟨j,rfl,fun i e => MaskAudit.address_injective k e.symm⟩

/-- The parent at horizon L+1 is the weighted assembly of the one-hop
ensembles at the compatible length-L continuations. -/
theorem boundary :
    M V k j (L+1) =
      ∑ η : Word L, (historyWeight V k j L η : ℂ) •
        M V (k+L) (appendWord j L η) 1 := by
  rw [BoundaryEnsemble.mixture V hV]
  change (∑ a : Word L × Fin 4,
    (historyWeight V k j (L+1) a : ℂ) •
      frameCorner (k+L+1) (appendWord j (L+1) a)) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  rw [BoundaryEnsemble.one_step V hV,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [weight_step,Complex.ofReal_mul,smul_smul]
  rfl

/-- Adding a register and then ignoring just that register preserves
the old ensemble exactly. This statement holds at every finite cut. -/
theorem consistent :
    SelfTrace.lastTrace (k+L) (M V k j (L+1)) = M V k j L := by
  rw [boundary V hV,map_sum,BoundaryEnsemble.mixture V hV]
  apply Finset.sum_congr rfl
  intro η _
  rw [map_smul]
  exact congrArg ((historyWeight V k j L η : ℂ) • ·)
    (self_recovery V hV (k+L) (appendWord j L η) 1)

/-- The same assertion at k = 0, 1 and 2. At each grade the
address has one fewer symbol after the last factor is traced. -/
theorem first_two :
    M V 0 () 0 = 1 ∧
    M V 0 () 2 = ∑ μ : Fin 4, (historyWeight V 0 () 1 ((),μ) : ℂ) •
      M V 1 ((),μ) 1 ∧
    SelfTrace.lastTrace 1 (M V 0 () 2) = M V 0 () 1 ∧
    SelfTrace.lastTrace 0 (M V 0 () 1) = 1 ∧
    ∀ μ : Fin 4, SelfTrace.lastTrace 1 (M V 1 ((),μ) 1) = frameCorner 1 ((),μ) := by
  have h0 : M V 0 () 0 = 1 := (self_recovery V hV 0 () 0).trans SelfTrace.root_corner
  refine ⟨h0,?_,consistent V hV 0 () 1,(consistent V hV 0 () 0).trans h0,
    fun μ => self_recovery V hV 1 ((),μ) 1⟩
  rw [boundary V hV 0 () 1]
  change (∑ η : Unit × Fin 4, (historyWeight V 0 () 1 η : ℂ) •
    M V 1 (appendWord (k:=0) () 1 η) 1) = _
  rw [Fintype.sum_prod_type,Fintype.sum_unique]
  rfl

end
end PalomarChallenge.PassiveRoot

/-!
# The witness argument

## How a rank-one frame identifies its retained history

At grade k the 4^k histories j index two corresponding families (D032,
C027, G007 and D062(b.i)). The Pauli words Q_k^{(j)} form an orthogonal
basis of the operator space B(H_k). Each normalized corner C_k^{(j)}
projects onto the line spanned by the corresponding word. In Lean,
Q k j is the word, frameElement k j is its unscaled outer product,
and frameCorner k j is the normalized projection

    C_k^{(j)} = |Q_k^{(j)})(Q_k^{(j)}| / 2^k,
    (Q_k^{(i)} | Q_k^{(j)}) = 2^k δ_ij,     ∑_j C_k^{(j)} = I.

Thus Tr(C_k^{(i)} C_k^{(j)}) = δ_ij. Within this ordered family the
projection identifies j, even though a projection onto a line loses
the phase of its spanning vector. The address j determines all its
prefixes. LeafHistory.recover_leaf recovers the projector π_k^{(j)}
onto the span of the corresponding zero-extended prefix words (D035).

At the root Q_0 = 1 and C_0 = π_0 = 1. Each new outcome μ gives
Q_{k+1}^{(j,μ)} = Q_k^{(j)} ⊗ σ_μ. The child corner still has rank one.
Its prefix recovers the preceding history, and the new word adds one
dimension to that history (LeafHistory.retained_advance). Hence the
instantaneous frame has rank one at every grade while the history it
identifies has rank k+1 (LeafHistory.leaf_and_history).

## The cogito bootstrap

The capacity E below concerns the corner. Its recorded content can
vary with j and k. Given one witness and invariance under the ordered
comparisons at each grade, one parent-child pair agreeing on E across
each successive pair of grades suffices to carry E back to the unit
corner and then to every finite history (criterion, witness_corollary).
The counterexample grade_check shows why the links between grades matter.

The mathematical property of admitting the passive construction is
proved separately. Here E is any proposed capacity of a graded corner.
A witness of experience and its invariances are explicit hypotheses
whenever E is read as an experiential predicate. No axiom about E
is added to the theory.
-/
namespace PalomarChallenge.PassiveWitness
open Part8Draft Part9Draft AlignedShell
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Capacity := (k : ℕ) → Superoperator (FrameIndex k) → Prop

def witnessed (E : Capacity) := ∃ k, ∃ j : Word k, E k (frameCorner k j)
def everywhere (E : Capacity) := ∀ k, ∀ j : Word k, E k (frameCorner k j)

/-- At fixed grade use just the ordered comparisons already in the
construction. This condition concerns capacity, not equality of content. -/
def invariant (V : ParentDirections) (E : Capacity) : Prop :=
  ∀ k (i j : Word k),
    let U := aligned V k j * (aligned V k i)ᴴ
    E k (frameCorner k i) ↔ E k (adjointAction U (frameCorner k i))

/-- A single link across each pair of successive grades suffices.
The link uses the actual parent-child relation. It is not a unitary
between spaces of unequal dimension. -/
def linked (E : Capacity) : Prop :=
  ∀ k, ∃ i : Word k, ∃ μ : Fin 4,
    E k (frameCorner k i) ↔ E (k+1) (frameCorner (k+1) (i,μ))

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (E : Capacity) (hi : invariant V E)
include hV hi

theorem one_grade (k : ℕ) (i j : Word k) :
    E k (frameCorner k i) ↔ E k (frameCorner k j) := by
  have he := hi k i j
  dsimp only at he
  rw [(relative V hV k j i).2] at he
  exact he

/-- Induction first back to the normalized unit corner and then
out to any specified history. The link may change with the grade. -/
theorem to_root (hl : linked E) (k : ℕ) (j : Word k) :
    E k (frameCorner k j) ↔ E 0 1 := by
  induction k with
  | zero =>
    cases j
    rw [SelfTrace.root_corner]
  | succ k ih =>
    obtain ⟨i,μ,he⟩ := hl k
    exact (one_grade V hV E hi (k+1) j (i,μ)).trans (he.symm.trans (ih i))

theorem witness_to_unit (hl : linked E) (hw : witnessed E) : E 0 1 := by
  obtain ⟨k,j,he⟩ := hw
  exact (to_root V hV E hi hl k j).mp he

/-- Given one witness and same-grade invariance, this is an exact
necessary and sufficient condition for passage to all finite grades. -/
theorem criterion (hw : witnessed E) : everywhere E ↔ linked E := by
  constructor
  · intro he k
    exact ⟨BranchNetwork.blank k,0,iff_of_true (he k _) (he (k+1) _)⟩
  · intro hl k j
    exact (to_root V hV E hi hl k j).mpr (witness_to_unit V hV E hi hl hw)

theorem witness_corollary (hl : linked E) (hw : witnessed E) :
    E 0 1 ∧ everywhere E :=
  ⟨witness_to_unit V hV E hi hl hw,(criterion V hV E hi hw).mpr hl⟩

omit hV hi in
/-- A check on the logical scope. Positive grade is invariant under
every within-grade change of coordinates and has a witness at grade
one, yet fails at the unit. No new dynamical model is introduced. -/
theorem grade_check :
    let P : Capacity := fun k _ => 0 < k
    invariant V P ∧ witnessed P ∧ ¬P 0 1 ∧ ¬linked P := by
  dsimp only
  refine ⟨fun _ _ _ => Iff.rfl,⟨1,((),0),Nat.zero_lt_succ _⟩,Nat.lt_irrefl 0,?_⟩
  intro hl
  obtain ⟨_,_,e⟩ := hl 0
  exact Nat.lt_irrefl 0 (e.mpr (Nat.zero_lt_succ 0))

end
end PalomarChallenge.PassiveWitness
