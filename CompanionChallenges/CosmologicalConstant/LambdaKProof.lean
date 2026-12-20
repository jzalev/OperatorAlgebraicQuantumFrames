module
public import CompanionChallenges.CosmologicalConstant.LambdaKChallenge
@[expose] public section

/-!
# Proof of the completed frame history challenge

The proofs of the common line and of the two-sided support test below
are adapted from CommonHistory and LeafResponse. Their only mathematical
import here is Solution.JointBase through the problem statement.
No event geometry or field equation enters the computation of Λ_K.
-/
namespace LambdaK
open PalomarChallenge PalomarChallenge.Part9Draft PalomarChallenge.Part8Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Intersect the actual D035 history spaces of all 4^k leaves in the same frame. -/
def common (k : ℕ) := ⨅ j : Word k, prefixHistory k j

private def blank : (k : ℕ) → Word k
  | 0 => ()
  | k+1 => (blank k, 0)

private theorem separate (k : ℕ) (j : Word k) (A : Operator (FrameIndex (k+1)))
    (ht : A ∈ prefixHistory (k+1) (j,0))
    (hx : A ∈ prefixHistory (k+1) (j,1)) :
    ∃ B ∈ prefixHistory k j, zeroExtend (FrameIndex k) B = A := by
  rw [prefixHistory] at ht hx
  obtain ⟨_,⟨B,hB,rfl⟩,_,hc,he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨_,⟨D,_,rfl⟩,_,hd,he'⟩ := Submodule.mem_sup.mp hx
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hd
  have hz : c • Q k j = 0 := by
    ext i l
    have eq := congrArg (fun X : Operator (FrameIndex k × Fin 2) => X (i,1) (l,1))
      (he.trans he'.symm)
    change B i l * (E (0 : Fin 2) 0) 1 1 + c * (Q k j i l * pauli 0 1 1) =
      D i l * (E (0 : Fin 2) 0) 1 1 + d * (Q k j i l * pauli 1 1 1) at eq
    simpa [E, pauli] using eq
  have h0 := (smul_eq_zero.mp hz).resolve_right (Q_ne_zero k j)
  rw [h0, zero_smul, add_zero] at he
  exact ⟨B,hB,he⟩

/-- Each step leaves the common subspace exactly equal to the
zero extension of the preceding common subspace. -/
theorem common_step (k : ℕ) :
    common (k+1) = (common k).map (zeroExtend (FrameIndex k)) := by
  ext A
  simp only [common, Submodule.mem_iInf, Submodule.mem_map]
  constructor
  · intro h
    have ex (j : Word k) := separate k j A (h (j,0)) (h (j,1))
    obtain ⟨B,_,he⟩ := ex (blank k)
    refine ⟨B, ?_, he⟩
    intro j
    obtain ⟨D,hd,he'⟩ := ex j
    rw [zeroExtend_injective _ (he.trans he'.symm)]
    exact hd
  · rintro ⟨B,hB,rfl⟩ ⟨j,μ⟩
    rw [prefixHistory]
    exact Submodule.mem_sup_left ⟨B,hB j,rfl⟩

/-- The common line is determined by the intersection. Its generator is
the empty word carried by zero extension through every refinement. -/
theorem common_line (k : ℕ) :
    common k = ℂ ∙ E (origin k) (origin k) := by
  induction k with
  | zero =>
    have hu : E (origin 0) (origin 0) = Q 0 () := by
      ext ⟨⟩ ⟨⟩
      simp [E, origin, Q]
    rw [hu]
    ext X
    simp only [common, Submodule.mem_iInf]
    exact ⟨fun h => h (), fun h j => by cases j; exact h⟩
  | succ k ih =>
    have he : zeroExtend (FrameIndex k) (E (origin k) (origin k)) =
        E (origin (k+1)) (origin (k+1)) := by
      change E (origin k) (origin k) ⊗ₖ E (0 : Fin 2) 0 =
        E (origin k, (0 : Fin 2)) (origin k, (0 : Fin 2))
      simp only [E, Matrix.single_kronecker_single, one_mul]
    rw [common_step, ih, Submodule.map_span, Set.image_singleton, he]

theorem common_dimension (k : ℕ) : Module.finrank ℂ (common k) = 1 := by
  rw [common_line]
  apply finrank_span_singleton
  intro he
  have h := congrArg (fun X : Operator (FrameIndex k) => X (origin k) (origin k)) he
  simp [E] at h


/-- Same projector as the original D037 flag at position zero. -/
theorem common_corner (k : ℕ) (j : Word k) :
    historyCorner k j 0 = opProjection (common k) := by
  have h0 (n : ℕ) (w : Word n) : historyGenerator n w 0 = E (origin n) (origin n) := by
    induction n with
    | zero =>
      cases w
      ext ⟨⟩ ⟨⟩
      simp [historyGenerator, Q, E, origin]
    | succ n ih =>
      obtain ⟨w,μ⟩ := w
      rw [historyGenerator, show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl,
        Fin.lastCases_castSucc, ih]
      change E (origin n) (origin n) ⊗ₖ E (0 : Fin 2) 0 =
        E (origin n, (0 : Fin 2)) (origin n, (0 : Fin 2))
      simp only [E, Matrix.single_kronecker_single, one_mul]
  rw [historyCorner, piFlag, common_line, historyFlag]
  apply congrArg (opProjection (ι := FrameIndex k))
  apply congrArg (Submodule.span ℂ)
  ext X
  constructor
  · rintro ⟨r,hr,he⟩
    have hz : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
    rw [hz,h0] at he
    exact he
  · intro he
    exact ⟨0,le_rfl, by rw [h0]; exact he⟩

private theorem trace_projector {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Operator ι) (hp : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  have h := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq] at h
  exact h

/-- Left and right multiplication keep the full matrix algebra on a
subspace. Its superoperator trace counts all ordered pairs of directions. -/
theorem compression_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (Operator ι)) :
    (twoSided (opProjection S) (opProjection S)).trace =
      (Module.finrank ℂ S : ℂ)^2 := by
  obtain ⟨⟨_,he⟩,hr⟩ := opProjection_spec S
  rw [twoSided, Matrix.trace_kronecker, Matrix.trace_transpose,
      trace_projector _ he, linearAct_rank, hr, pow_two]

private theorem on_left {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (Operator ι)) (A : Superoperator ι) :
    opProjection S * A = A ↔ ∀ X, act A X ∈ S := by
  have hf := ((projection_fixed_spec S _).mp (opProjection_spec S)).2
  constructor
  · intro he X
    rw [← hf,← PalomarChallenge.act_mul,he]
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have he := (hf _).mpr (h (fun i j => v (i,j)))
    rw [← PalomarChallenge.act_mul] at he
    funext ⟨i,j⟩
    exact congrArg (fun Y : Operator ι => Y i j) he

private theorem on_both {ι : Type} [Fintype ι] [DecidableEq ι]
    (P A : Operator ι) (hp : IsProjection P) :
    P * A * P = A ↔ P * A = A ∧ P * Aᴴ = Aᴴ := by
  constructor
  · intro he
    have hl : P * A = A := by
      calc
        _ = P * (P * A * P) := by rw [he]
        _ = A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hp.2,he]
    rw [hl] at he
    have hr := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul,hp.1] at hr
    exact ⟨hl,hr⟩
  · rintro ⟨hl,hr⟩
    have h := congrArg Matrix.conjTranspose hr
    rw [Matrix.conjTranspose_mul,hp.1,Matrix.conjTranspose_conjTranspose] at h
    rwa [hl]

/-- Literal intersection of the supported operator algebras. This tests
both sides for every history, including off-diagonal operators. -/
theorem common_algebra (k : ℕ) (A : Superoperator (FrameIndex k)) :
    (∀ j : Word k, piHistory k j * A * piHistory k j = A) ↔
    opProjection (common k) * A * opProjection (common k) = A := by
  simp only [piHistory, fun S => on_both (opProjection S) A (opProjection_spec S).1,
    on_left, common, Submodule.mem_iInf]
  exact ⟨fun h => ⟨fun X j => (h j).1 X,fun X j => (h j).2 X⟩,
    fun h j => ⟨fun X => h.1 X j,fun X => h.2 X j⟩⟩


/-- An operator retains both indices precisely when π X π = X. -/
theorem mem_retained (K : ℕ) (ℓ : Word K) (X : Superoperator (FrameIndex K)) :
    X ∈ retained K ℓ ↔ piHistory K ℓ * X * piHistory K ℓ = X := by
  rw [retained, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact (congrArg (· = X) (act_twoSided _ _ X)).to_iff

private theorem compression_is_projection {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Operator ι) (h : IsProjection P) : IsProjection (twoSided P P) := by
  constructor
  · rw [twoSided_adjoint, h.1]
  · rw [twoSided, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, h.2]

theorem retained_projection (K : ℕ) (ℓ : Word K) :
    opProjection (retained K ℓ) = twoSided (piHistory K ℓ) (piHistory K ℓ) := by
  apply opProjection_eq
  apply (projection_fixed_spec _ _).mpr
  refine ⟨compression_is_projection _ (opProjection_spec _).1, ?_⟩
  intro X
  rw [act_twoSided, mem_retained]

/-- The orthogonal projection onto the common operator space is itself
a two-sided compression. The intersection uses all 4^K words. -/
theorem shared_projection (K : ℕ) :
    opProjection (shared K) = twoSided (opProjection (common K)) (opProjection (common K)) := by
  apply opProjection_eq
  apply (projection_fixed_spec _ _).mpr
  refine ⟨compression_is_projection _ (opProjection_spec _).1, ?_⟩
  intro X
  simp only [act_twoSided, shared, Submodule.mem_iInf, mem_retained]
  exact (common_algebra K X).symm

theorem ray_projection (K : ℕ) (ℓ : Word K) :
    opProjection (shared K) = twoSided (historyCorner K ℓ 0) (historyCorner K ℓ 0) := by
  rw [common_corner,shared_projection]

private theorem trace_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (Operator ι)) :
    (opProjection S).trace = (Module.finrank ℂ S : ℂ) := by
  rw [trace_projector _ (opProjection_spec S).1.2, linearAct_rank, (opProjection_spec S).2]

theorem dimensions (K : ℕ) (ℓ : Word K) :
    Module.finrank ℂ (shared K) = 1 ∧ Module.finrank ℂ (retained K ℓ) = (K+1)^2 := by
  constructor
  · apply Nat.cast_injective (R := ℂ)
    rw [← trace_rank,shared_projection,compression_trace,common_dimension,Nat.cast_one,one_pow]
  · apply Nat.cast_injective (R := ℂ)
    rw [← trace_rank,retained_projection,piHistory,compression_trace,prefixHistory_dimension,
      Nat.cast_pow]

/-- The common operators are exactly the multiples of the empty-history
corner carried to K, independently of the completed path sequence. -/
theorem common_operators (K : ℕ) (ℓ : Word K) :
    shared K = ℂ ∙ historyCorner K ℓ 0 := by
  rw [common_corner]
  have hn : opProjection (common K) ≠ 0 := by
    intro hz
    have ht := trace_rank (common K)
    rw [hz,Matrix.trace_zero,common_dimension,Nat.cast_one] at ht
    exact zero_ne_one ht
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem]
    rw [← ((projection_fixed_spec _ _).mp (opProjection_spec (shared K))).2,
      shared_projection,act_twoSided,(opProjection_spec (common K)).1.2,
      (opProjection_spec (common K)).1.2]
  · rw [finrank_span_singleton hn,(dimensions K ℓ).1]

/-- Existence and uniqueness at any completed frame. -/
theorem solve (K : ℕ) (ℓ : Word K) (a : ℝ) :
    IsCoefficient K ℓ a ↔ a = 1 / ((K:ℝ)+1)^2 := by
  rw [IsCoefficient, Matrix.trace_sub, Matrix.trace_smul, trace_rank, trace_rank,
    (dimensions K ℓ).1,(dimensions K ℓ).2, smul_eq_mul, sub_eq_zero, eq_comm,
    ← eq_div_iff (by exact_mod_cast (show (K+1)^2 ≠ 0 from pow_ne_zero _ (Nat.succ_ne_zero K)))]
  rw [← Complex.ofReal_inj (z := a)]
  simp

theorem uniform_unique (K : ℕ) : ∃! a : ℝ, ∀ ℓ : Word K, IsCoefficient K ℓ a := by
  refine ⟨_, fun ℓ => (solve K ℓ _).mpr rfl, fun a ha => ?_⟩
  exact (solve K (blank K) a).mp (ha _)

/-- Name the unique coefficient only after proving that it exists. -/
def Lambda (K : ℕ) : ℝ := Classical.choose (uniform_unique K).exists

theorem lambda_spec (K : ℕ) (ℓ : Word K) : IsCoefficient K ℓ (Lambda K) :=
  Classical.choose_spec (uniform_unique K).exists ℓ

theorem lambda_value (K : ℕ) : Lambda K = 1 / ((K:ℝ)+1)^2 :=
  (solve K (blank K) _).mp (lambda_spec K _)

/-- C031 from the Challenge gives an equivalent entropy formula. -/
theorem lambda_entropy (K : ℕ) (ℓ : Word K) :
    Lambda K = Real.exp (-2 * historyEntropy K ℓ) := by
  rw [lambda_value, (history_entropy K ℓ 0).1,
    show -2 * Real.log ((K:ℝ)+1) =
      -(Real.log ((K:ℝ)+1) + Real.log ((K:ℝ)+1)) by ring,
    Real.exp_neg,Real.exp_add, Real.exp_log (by positivity)]
  simp [pow_two]

/-- Solve the same trace problem using only the continuations of j.
The global common projection has already been formed at grade k+L. -/
theorem local_unique {k : ℕ} (j : Word k) (L : ℕ) :
    ∃! a : ℝ, ∀ η : Word L, IsCoefficient (k+L) (appendWord j L η) a := by
  refine ⟨Lambda (k+L), fun η => lambda_spec _ _, ?_⟩
  intro b hb
  rw [lambda_value]
  exact (solve _ _ _).mp (hb (blank L))

/-- The local coefficient is determined by the trace test on the
completed histories that extend j. Its value is derived below. -/
def localValue {k : ℕ} (j : Word k) (L : ℕ) : ℝ := (local_unique j L).choose

theorem local_value {k : ℕ} (j : Word k) (L : ℕ) :
    localValue j L = Lambda (k+L) ∧ localValue j L = 1 / (((k+L:ℕ):ℝ)+1)^2 := by
  have h : localValue j L = Lambda (k+L) :=
    (local_unique j L).unique (local_unique j L).choose_spec.left (fun η => lambda_spec _ _)
  exact ⟨h,h.trans (lambda_value _)⟩

/-- At completed depth K, any frame ℓ reads Λ_K with zero steps remaining. -/
theorem endpoint (K : ℕ) (ℓ : Word K) :
    Lambda K = localValue ℓ 0 :=
  (local_value ℓ 0).1.symm

theorem conditioning (k : ℕ) (j : Word k) (μ : Fin 4) (L : ℕ) :
    localValue j (L+1) = localValue (k := k+1) (j,μ) L := by
  rw [(local_value j (L+1)).1, (local_value (k := k+1) (j,μ) L).1,
    show k+(L+1) = k+1+L by omega]

/-- A passive change of coordinates carries both projectors together. -/
theorem frame_invariance (K : ℕ) (ℓ : Word K)
    (F : Superoperator (FrameIndex K)) (hF : IsMatrixUnitary F) (a : ℝ) :
    let C := adjointAction F (historyCorner K ℓ 0)
    let H := adjointAction F (piHistory K ℓ)
    (twoSided C C - (a:ℂ) • twoSided H H).trace = 0 ↔ a = Lambda K := by
  have h (P : Superoperator (FrameIndex K)) :
      (twoSided (adjointAction F P) (adjointAction F P)).trace =
        (twoSided P P).trace := by
    have ht : (adjointAction F P).trace = P.trace := by
      rw [adjointAction, Matrix.trace_mul_comm,← Matrix.mul_assoc,hF.1, Matrix.one_mul]
    rw [twoSided, twoSided,Matrix.trace_kronecker,Matrix.trace_kronecker,
      Matrix.trace_transpose,Matrix.trace_transpose,ht]
  dsimp only
  rw [Matrix.trace_sub,Matrix.trace_smul,h,h,← Matrix.trace_smul,← Matrix.trace_sub,
    ← ray_projection,← retained_projection,← IsCoefficient,solve,lambda_value]

/-- On the original record the scalar survives event conditioning. This uses
positive event weight but no assumptions on the shape of the event fibre. -/
theorem event_value (k : ℕ) (j : Word k) (L m : ℕ)
    (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L)
    (p : EventPoint) (r : Word L → ℝ)
    (hr : ∀ η, IsCoefficient (k+L) (appendWord j L η) (r η))
    (hp : 0 < (eventWeight L m ρ x {p}).re) :
    snapshotValue L m ρ x (fun η => (r η : ℂ)) p = (Lambda (k+L) : ℂ) := by
  have he : r = fun _ => Lambda (k+L) := by
    funext η
    rw [lambda_value]
    exact (solve _ _ _).mp (hr η)
  rw [he]
  exact snapshot_const L m ρ x _ p (positive_weight_nonzero L m ρ x p hp)

theorem completed_frame_challenge : Challenge := by
  refine ⟨fun K ℓ => ⟨ray_projection K ℓ, (dimensions K ℓ).1,
    (dimensions K ℓ).2, solve K ℓ⟩, ⟨Lambda,lambda_spec,?_⟩, ?_⟩
  · intro f hf
    funext K
    exact (uniform_unique K).unique (hf K) (lambda_spec K)
  · intro k j L m ρ x p r hr hp
    rw [event_value k j L m ρ x p r hr hp, lambda_value]

#print axioms common_line
#print axioms common_algebra
#print axioms ray_projection
#print axioms dimensions
#print axioms common_operators
#print axioms solve
#print axioms uniform_unique
#print axioms lambda_value
#print axioms lambda_entropy
#print axioms local_value
#print axioms endpoint
#print axioms conditioning
#print axioms frame_invariance
#print axioms event_value
#print axioms completed_frame_challenge

end
end LambdaK
