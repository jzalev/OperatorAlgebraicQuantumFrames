module
public import Init
@[expose] public section

/-!
# The local frame in its own description

For two frame histories of the same length, PrefixView compares the
common prefix and the two remaining suffixes. Cut characterizes which
partitions survive passage to event coordinates. Assembly recovers
the local corner of the joint state. Witness supplies the matrix
identities on the ordered family, and SpatialSection and TemporalSection
compare labelled displacements. JuliaShell and JuliaPrefix give a
separate representation of the prefix relation under iteration.

The coordinate statement uses the normalized Pauli *word* basis of D032.
The row ((i, eta), xi) carries Pauli word (i, eta) and record xi.
In this basis J_j sends the record basis vector eta to ((j, eta), eta).
Conjugation by this injection extends a matrix by zero outside its image.

These proofs concern entries, including off-diagonal entries, with arbitrary
coefficient type and distinguished zero. No trace, positivity or choice of
probability distribution is required. They do not prove the change from
matrix-unit coordinates to the normalized Pauli basis, nor the implication
from marginal purity to support. Conditioning here is unnormalized.
-/

namespace OAQF.LocalFrame

abbrev Mat (I S : Type) := I → I → S
abbrev Row (A B : Type) := (A × B) × B

variable {A B S : Type}

/-- The basis image of a continuation under the local inclusion. -/
def includeRow (j : A) (eta : B) : Row A B := ((j, eta), eta)

/-- Entrywise compression by the local inclusion. -/
def recover (j : A) (Y : Mat (Row A B) S) : Mat B S :=
  fun eta xi => Y (includeRow j eta) (includeRow j xi)

/-- Keeping the specified prefix in both record indices, as in D055(a). -/
def block (j : A) (D : Mat (A × B) S) : Mat B S :=
  fun eta xi => D (j, eta) (j, xi)

/-- Remove the fixed record prefix. Keep the entire Pauli word. -/
def restrictRecord (j : A) (Y : Mat ((A × B) × (A × B)) S) : Mat (Row A B) S :=
  fun u v => Y (u.1, (j, u.2)) (v.1, (j, v.2))

/-- A nonzero entry requires the correct prefix and agreement between
the Pauli suffix and the record on each side of the entry. -/
def SupportedAt (z : S) (j : A) (Y : Mat (Row A B) S) : Prop :=
  ∀ u v, ¬ (u.1 = (j, u.2) ∧ v.1 = (j, v.2)) → Y u v = z

variable [DecidableEq A] [DecidableEq B]

/-- S_L R S_L* on a suffix with its record. -/
def paired (z : S) (R : Mat B S) : Mat (B × B) S :=
  fun u v => if u.1 = u.2 ∧ v.1 = v.2 then R u.2 v.2 else z

/-- D062(b.iii) in the word coordinates specified above. -/
def assemble (z : S) (j : A) (R : Mat B S) : Mat (Row A B) S :=
  fun u v => if u.1 = (j, u.2) ∧ v.1 = (j, v.2) then R u.2 v.2 else z

/-- C_j tensor Y, written with the Pauli factors grouped together. -/
def atCorner (z : S) (j : A) (Y : Mat (B × B) S) : Mat (Row A B) S :=
  fun u v =>
    if u.1.1 = j ∧ v.1.1 = j then Y (u.1.2, u.2) (v.1.2, v.2) else z

/-- The factorization holds for arbitrary entries of R. -/
theorem local_factorization (z : S) (j : A) (R : Mat B S) :
    assemble z j R = atCorner z j (paired z R) := by
  funext u v
  rcases u with ⟨⟨a,b⟩,c⟩
  rcases v with ⟨⟨d,e⟩,f⟩
  by_cases ha : a = j <;> by_cases hd : d = j <;>
    simp [assemble, atCorner, paired, ha, hd]

/-- The local corner projector on the full representation. -/
def testCorner (z one : S) (i : A) : Mat (Row A B) S :=
  fun u v => if u = v ∧ u.1.1 = i then one else z

/-- The projection of frame i, pulled back to frame j, is delta_ij times I. -/
theorem own_frame (z one : S) (i j : A) (eta xi : B) :
    recover j (testCorner z one i) eta xi =
      if j = i then (if eta = xi then one else z) else z := by
  by_cases h : j = i <;> simp [recover, testCorner, includeRow, h]

/-- Pullback preserves all coherences, even if eta and xi differ. -/
theorem recover_assemble (z : S) (j : A) (R : Mat B S) :
    recover j (assemble z j R) = R := by
  funext eta xi
  simp [recover, assemble, includeRow]

theorem assembly_injective (z : S) (j : A) (R T : Mat B S)
    (h : assemble z j R = assemble z j T) : R = T := by
  have e := congrArg (recover j) h
  simpa only [recover_assemble] using e

/-- Exact algebraic converse. No normalization or distribution is needed. -/
theorem reassemble_iff (z : S) (j : A) (Y : Mat (Row A B) S) :
    assemble z j (recover j Y) = Y ↔ SupportedAt z j Y := by
  constructor
  · intro h u v bad
    rw [← h]
    simp [assemble, bad]
  · intro hs
    funext u v
    by_cases h : u.1 = (j, u.2) ∧ v.1 = (j, v.2)
    · unfold assemble
      rw [ite_eq_left h]
      change Y ((j, u.2), u.2) ((j, v.2), v.2) = Y u v
      rw [← h.1, ← h.2]
    · simp [assemble, h, hs u v h]

theorem supported_iff_unique (z : S) (j : A) (Y : Mat (Row A B) S) :
    SupportedAt z j Y ↔
      ∃ R : Mat B S, assemble z j R = Y ∧
        ∀ T : Mat B S, assemble z j T = Y → T = R := by
  constructor
  · intro hs
    have h := (reassemble_iff z j Y).mpr hs
    exact ⟨recover j Y, h, fun T ht => assembly_injective z j T _ (ht.trans h.symm)⟩
  · rintro ⟨R, h, _⟩
    rw [← h]
    apply (reassemble_iff z j _).mp
    rw [recover_assemble]

/-- Restricting the full assembly to a record prefix equals
assembling that prefix block in the corresponding local frame. -/
theorem conditioning_commutes (z : S) (j : A) (D : Mat (A × B) S) :
    restrictRecord j (paired z D) = assemble z j (block j D) := by
  rfl

/-- Move the first continuation symbol into the Pauli prefix and fix it
on the record. This leaves the total Pauli grade unchanged. -/
def advance (mu : Fin 4) (Y : Mat (Row A (Fin 4 × B)) S) :
    Mat (Row (A × Fin 4) B) S :=
  let f : Row (A × Fin 4) B → Row A (Fin 4 × B) :=
    fun u => ((u.1.1.1, (u.1.1.2, u.1.2)), (mu, u.2))
  fun u v => Y (f u) (f v)

/-- One step for any parent, suffix, and coefficient matrix. -/
theorem advance_assembly (z : S) (j : A) (mu : Fin 4) (R : Mat (Fin 4 × B) S) :
    advance mu (assemble z j R) = assemble z (j, mu) (block mu R) := by
  funext u v
  rcases u with ⟨⟨⟨a,m⟩,b⟩,c⟩
  rcases v with ⟨⟨⟨d,n⟩,e⟩,f⟩
  simp [advance, assemble, block, and_assoc]


section Marginal

/-- A finite sum, using the caller's scalar addition. The trace calculation
only needs both identities for zero, so the module stays independent of
any particular construction of the complex numbers. -/
def total (z : S) (add : S → S → S) : List B → (B → S) → S
  | [], _ => z
  | a :: rest, f => add (f a) (total z add rest f)

variable (z : S) (add : S → S → S)
variable (left : ∀ x, add z x = x) (right : ∀ x, add x z = x)

omit [DecidableEq B] in
include left in
private theorem total_zero (xs : List B) :
    total z add xs (fun _ => z) = z := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total, left, ih]

include left right in
private theorem total_delta (xs : List B) (nd : xs.Nodup) (a : B) (v : S) :
    total z add xs (fun b => if b = a then v else z) =
      if a ∈ xs then v else z := by
  induction xs with
  | nil => simp [total]
  | cons b xs ih =>
    have h := List.nodup_cons.mp nd
    rw [total, ih h.2]
    by_cases e : b = a
    · subst b
      simp [h.1, right]
    · simp [e, Ne.symm e, left]

/-- Trace out both suffix factors. Each index runs over its whole basis,
including the Pauli and record indices that do not agree. -/
def localMarginal (xs : List B) (Y : Mat (Row A B) S) : Mat A S :=
  fun a d => total z add xs fun eta =>
    total z add xs fun b => Y ((a,b),eta) ((d,b),eta)

include left right in
/-- The exact marginal equals trace(R) times the local corner.
This specializes to the corner itself when the diagonal sum is one. -/
theorem marginal_assembly (xs : List B) (nd : xs.Nodup) (complete : ∀ b, b ∈ xs)
    (j : A) (R : Mat B S) (a d : A) :
    localMarginal z add xs (assemble z j R) a d =
      if a = j ∧ d = j then total z add xs (fun b => R b b) else z := by
  by_cases ha : a = j <;> by_cases hd : d = j <;>
    simp [localMarginal, assemble, ha, hd, total_zero z add left,
          total_delta z add left right xs nd, complete]

end Marginal

end OAQF.LocalFrame
