module
public import PartVSourcePauliFrame
public import PartVGeneratedState
public import PartVRetainedSource
@[expose] public section

/-! The source state is an explicit restriction of the existing generated
history operator at the specified source prefix. No input density operator
or source isometry is supplied. The coordinate equivalence below only
groups the already ordered Pauli indices; it is not a new state choice. -/
namespace PartVActualSourceState
open BoundaryV2 ChallengeIV PartVPropagation PartVHistoryConsistency
open PartVGeneratedState PartVOccurrenceProducts PartVRepresentedSource
open PartVReceivingFrame
open PartVSourcePauliFrame
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def fullRecordWord : FullRecord ≃ Word 4 where
  toFun p := (((((),p.1.1),windowIndexEquiv p.1.2),p.2.1),windowIndexEquiv p.2.2)
  invFun w := ((w.1.1.1.2,windowIndexEquiv.symm w.1.1.2),
    (w.1.2,windowIndexEquiv.symm w.2))
  left_inv := by intro ⟨⟨a,i⟩,⟨b,j⟩⟩; simp
  right_inv := by intro ⟨⟨⟨⟨u,a⟩,i⟩,b⟩,j⟩; cases u; simp; rfl

def orderedWord : (m : ℕ) → Copies FullRecord m ≃ Word (4*m)
  | 0 => Equiv.refl Unit
  | m+1 =>
      ((Equiv.prodCongr fullRecordWord (orderedWord m)).trans (splitWord 4 (4*m)).symm).trans
        (Equiv.cast (congrArg Word (by omega : 4+4*m=4*(m+1))))

def sourceRecord (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h) (m : ℕ) :
    Operator (Copies FullRecord m) :=
  (selectedSuffix W h (4*m) ell).submatrix (orderedWord m) (orderedWord m)

theorem sourceRecord_closed (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (m : ℕ) (p q : Copies FullRecord m) :
    sourceRecord W h ell m p q=
      historyDensity (rooted W h ell) (4*m) (historyBlock W h (pauliLine 0) ell ell)
        (orderedWord m p) (orderedWord m q) := by
  change historyDensity W (h+4*m) (pauliLine 0)
    (append h (4*m) ell (orderedWord m p))
    (append h (4*m) ell (orderedWord m q)) = _
  exact conditional_suffix_density W h (4*m) ell _ _ _

theorem sourceRecord_positive (W : WindowUnitaryFamily) (h : ℕ)
    (ell : Word h) (m : ℕ) : (sourceRecord W h ell m).PosSemidef :=
  (selected_positive W h (4*m) ell).submatrix _

def sourceCarrier (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h) (m : ℕ) :
    Operator (Copies Source m) :=
  restriction (pauliOccurrenceInclusion (parent W h ell) m) (sourceRecord W h ell m)

theorem sourceCarrier_positive (W : WindowUnitaryFamily) (h : ℕ)
    (ell : Word h) (m : ℕ) : (sourceCarrier W h ell m).PosSemidef :=
  restriction_positive _ _ (sourceRecord_positive W h ell m)

theorem sourceCarrier_unique (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (m : ℕ) (Q : Operator (Copies Source m)) :
    (∀ A : Operator (Copies Source m),(Q*A).trace=
      (sourceRecord W h ell m*
        (pauliOccurrenceInclusion (parent W h ell) m*A*
          (pauliOccurrenceInclusion (parent W h ell) m)ᴴ)).trace) ↔
      Q=sourceCarrier W h ell m :=
  restriction_unique _ _ Q

theorem sourceCarrier_weight (W : WindowUnitaryFamily) (h : ℕ)
    (ell : Word h) (m : ℕ) :
    (sourceCarrier W h ell m).trace=
      (sourceRecord W h ell m*
        (pauliOccurrenceInclusion (parent W h ell) m*
          (pauliOccurrenceInclusion (parent W h ell) m)ᴴ)).trace :=
  restriction_weight _ _

def futureCoordinates (L m : ℕ) : Word L × Copies FullRecord m ≃ Word (L+4*m) :=
  (Equiv.prodCongr (Equiv.refl (Word L)) (orderedWord m)).trans (splitWord L (4*m)).symm

def jointSourceRecord (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (L m : ℕ) :
    Operator (Word L × Copies FullRecord m) :=
  (selectedSuffix W k (L+4*m) j).submatrix (futureCoordinates L m) (futureCoordinates L m)

theorem jointSourceRecord_positive (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) : (jointSourceRecord W k j L m).PosSemidef :=
  (selected_positive W k (L+4*m) j).submatrix _

def firstWord (L : ℕ) : Fin 4 × Word L ≃ Word (1+L) :=
  (Equiv.prodCongr
    { toFun := fun μ => ((),μ), invFun := Prod.snd,
      left_inv := fun _ => rfl,
      right_inv := by intro ⟨u,μ⟩; cases u; rfl }
    (Equiv.refl (Word L))).trans (splitWord 1 L).symm

def firstJointRecord (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (L m : ℕ) :
    Operator (Fin 4 × (Word L × Copies FullRecord m)) :=
  (jointSourceRecord W k j (1+L) m).submatrix
    (fun p => (firstWord L (p.1,p.2.1),p.2.2))
    (fun p => (firstWord L (p.1,p.2.1),p.2.2))

theorem firstJointRecord_positive (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) : (firstJointRecord W k j L m).PosSemidef :=
  (jointSourceRecord_positive W k j (1+L) m).submatrix _

def sourceSupport (V : U4) (m : ℕ) : Operator (Copies FullRecord m) :=
  pauliOccurrenceInclusion V m*(pauliOccurrenceInclusion V m)ᴴ

theorem sourceSupport_star (V : U4) (m : ℕ) : (sourceSupport V m)ᴴ=sourceSupport V m := by
  simp only [sourceSupport,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

/-- F and G are the complete source and local frame representatives in
the common finite space of V.2(i). They are members of its unitary group,
not extra source states or matching hypotheses. -/
def currentSourceSupport (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  adjointAction ((G:Operator (Copies FullRecord m))*(F:Operator (Copies FullRecord m))ᴴ)
    (sourceSupport V m)

theorem currentSourceSupport_star (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (currentSourceSupport V m F G)ᴴ=currentSourceSupport V m F G := by
  simp only [currentSourceSupport,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,sourceSupport_star,Matrix.mul_assoc]

def sourceContribution (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ currentSourceSupport (parent W h ell) m F G)
  Q*firstJointRecord W k j L m*Q

theorem sourceContribution_positive (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (sourceContribution W h ell k j L m F G).PosSemidef := by
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ currentSourceSupport (parent W h ell) m F G)
  have hs : Qᴴ=Q := by
    simp only [Q,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      currentSourceSupport_star]
  simpa only [sourceContribution,hs] using
    (firstJointRecord_positive W k j L m).conjTranspose_mul_mul_same Q

/-- The Part-IV source algebra determines the retained support. The full
window expression above is only a supporting identity; this expression
uses the entire derived defect bimodule in its retention test. -/
def retainedCurrentSupport (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  adjointAction ((G:Operator (Copies FullRecord m))*(F:Operator (Copies FullRecord m))ᴴ)
    (PartVRetainedSource.occurrenceSupport A V m)

theorem retainedCurrentSupport_star (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (retainedCurrentSupport A V m F G)ᴴ=retainedCurrentSupport A V m F G := by
  simp only [retainedCurrentSupport,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,PartVRetainedSource.occurrenceSupport_star,Matrix.mul_assoc]

def retainedContribution (A : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ retainedCurrentSupport A (parent W h ell) m F G)
  Q*firstJointRecord W k j L m*Q

theorem retainedContribution_positive (A : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (retainedContribution A W h ell k j L m F G).PosSemidef := by
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ retainedCurrentSupport A (parent W h ell) m F G)
  have hs : Qᴴ=Q := by
    simp only [Q,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      retainedCurrentSupport_star]
  simpa only [retainedContribution,hs] using
    (firstJointRecord_positive W k j L m).conjTranspose_mul_mul_same Q







end
end PartVActualSourceState
