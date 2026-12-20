module
public import CompanionChallenges.RecursiveBoundary.SupportChart
public import CompanionChallenges.RecursiveBoundary.ClosedRefinement
@[expose] public section

/-!
# One closed measurement on the actual enlarged support

G003 constructs the least support containing the old space and its image.
D019 and G008 give the closed measurement, with its inherited operator
factor. In the coordinates of support_chart, read both the selected
operator and the aligned G012 action from that single measurement.

There are two input conventions. Zero extension uses E₀₀, so the incoming
operator is supported on the old space alone. N003(a) instead represents
the predecessor on both copies using the identity. The measurement
result below applies to both. History growth concerns nonzero outcomes.

The boundary factor is relative to the fixed Pauli readout. The argument
does not equate the D016 left action on Hilbert–Schmidt operators with
an arbitrary four-dimensional operator unitary. A choice of the complete
measurement is part of the realization, as in S.II.2(iii).
-/
namespace PalomarChallenge.MeasurementAdvance
open Part8Draft Part9Draft
open scoped InnerProductSpace Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- D019 amplified by the identity on the inherited operators, with
the receiving basis change removed on the selected block. -/
def selectedBlock (k : ℕ) (D : Dilation) (μ : Fin 4) :=
  liftWindow k (windowLeft μ * dilationBlock D μ 0)

theorem lift_on_input (k : ℕ) (A : Operator (FrameIndex k)) (X : Operator (Fin 2))
    (W : WindowOperator) :
    act (liftWindow k W) (A ⊗ₖ X) = A ⊗ₖ act W X := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change (∑ p : (FrameIndex k × Fin 2) × (FrameIndex k × Fin 2),
    ((1 : Superoperator (FrameIndex k)) (i,j) (p.1.1,p.2.1) *
      W (r,s) (p.1.2,p.2.2)) * (A p.1.1 p.2.1 * X p.1.2 p.2.2)) =
      A i j * ∑ q : Fin 2 × Fin 2, W (r,s) q * X q.1 q.2
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_and, ite_mul, mul_add,
    mul_left_comm]

/-- This is the actual recorded operator on the incoming physical matrix.
No window is passed to the block extractor. -/
theorem selectedBlock_action (k : ℕ) (j : Word k) (D : Dilation)
    (X : Operator (Fin 2)) (μ : Fin 4) :
    act (selectedBlock k D μ) (Q k j ⊗ₖ X) = resolve k j D X μ :=
  lift_on_input _ _ _ _

/-- The four evaluations of the companion, on the whole Pauli extension
of Q. The equation in fact holds on every input X. -/
theorem window_test (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (X : Operator (Fin 2)) :
    act (alignedChild V k j μ) (Q k j ⊗ₖ X) =
      Q k j ⊗ₖ act (branchOf (closedDilation (V k j)) μ) X := by
  rw [(same_factor V hv k j μ).2.1, lift_on_input]

/-- The selected line spans the entire new physical support as an
operator range. As a vector in operator space it adds precisely one
history direction. -/
theorem selected_support {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (j : Word k) (B : WindowOperator) (hB : IsMatrixUnitary B)
    (v : FrameIndex (k+1) → H) (X : Operator (Fin 2)) (μ : Fin 4)
    (hn : resolve k j (closedDilation B) X μ ≠ 0) :
    let Y := resolve k j (closedDilation B) X μ
    physicalRange v Y = Submodule.span ℂ (Set.range v) ∧
    ((prefixHistory k j).map (zeroExtend (FrameIndex k)) ⊔ ℂ ∙ Y) =
      prefixHistory (k+1) (j,μ) ∧
    Module.finrank ℂ (prefixHistory (k+1) (j,μ)) =
      Module.finrank ℂ (prefixHistory k j) + 1 ∧
    0 < historyEntropy (k+1) (j,μ) - historyEntropy k j := by
  obtain ⟨a,ha⟩ := resolve_line B hB k j X μ
  have hne : a ≠ 0 := by
    intro h
    exact hn (by rw [ha,h,zero_smul])
  dsimp only
  rw [ha]
  refine ⟨?_,?_,?_,(history_entropy k j μ).2.2⟩
  · apply full_range v _ (a⁻¹ • Q (k+1) (j,μ))
    rw [Matrix.smul_mul, Matrix.mul_smul, (Q_involution (k+1) (j,μ)).2,
      smul_smul, mul_inv_cancel₀ hne, one_smul]
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hne),prefixHistory]
  · rw [prefixHistory_dimension,prefixHistory_dimension]

/-- The raw register block already has the full range before the
outcome-dependent Pauli change of coordinates. Thus the change of
basis is not responsible for creating the extra support. -/
theorem raw_support {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (j : Word k) (B : WindowOperator) (hB : IsMatrixUnitary B)
    (v : FrameIndex (k+1) → H) (X : Operator (Fin 2)) (μ : Fin 4)
    (hn : resolve k j (closedDilation B) X μ ≠ 0) :
    physicalRange v (act (liftWindow k (dilationBlock (closedDilation B) μ 0))
      (Q k j ⊗ₖ X)) = Submodule.span ℂ (Set.range v) := by
  let a := (2 : ℂ)⁻¹ * pairing (pauli μ) (act B X)
  have hp : act (pauliLine μ) (act B X) = a • pauli μ :=
    BoundaryV2.pauli_measurement μ (act B X)
  have ha : a ≠ 0 := by
    intro h
    apply hn
    rw [resolve_eq B hB, hp, h, zero_smul, map_zero]
  have hu : (pauli μ)ᴴ * pauli μ = 1 := by
    rw [show (pauli μ)ᴴ = pauli μ from BoundaryV2.pauli_selfadjoint μ]
    exact BoundaryV2.pauli_square μ
  have hraw : act (dilationBlock (closedDilation B) μ 0) X = a • pauli 0 := by
    rw [(closed_dilation B hB).2 μ, recordedBlock, act_mul, act_mul,
      hp, windowLeft_adjoint_apply, Matrix.mul_smul, hu]
    rfl
  rw [lift_on_input, hraw, Matrix.kronecker_smul]
  change physicalRange v (a • Q (k+1) (j,0)) = _
  apply full_range v _ (a⁻¹ • Q (k+1) (j,0))
  rw [Matrix.smul_mul, Matrix.mul_smul, (Q_involution (k+1) (j,0)).2,
    smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Every nonzero branch measured in this one chart has precisely the
new support in the original ambient space. Each nonzero input has at
least one such branch. -/
def OutputLaw {I : Type} (k : ℕ) (j : Word k)
    (v : FrameIndex (k+1) → positionHilbert I) (D : Dilation)
    (T : Submodule ℂ (positionHilbert I)) : Prop :=
  ∀ X : Operator (Fin 2), X ≠ 0 →
    let Y := fun μ => act (selectedBlock k D μ) (Q k j ⊗ₖ X)
    (∃ μ, Y μ ≠ 0) ∧ ∀ μ, Y μ ≠ 0 →
      physicalRange v (act (liftWindow k (dilationBlock D μ 0)) (Q k j ⊗ₖ X)) = T ∧
      physicalRange v (Y μ) = T ∧
      ((prefixHistory k j).map (zeroExtend (FrameIndex k)) ⊔ ℂ ∙ Y μ) =
        prefixHistory (k+1) (j,μ) ∧
      Module.finrank ℂ (prefixHistory (k+1) (j,μ)) =
        Module.finrank ℂ (prefixHistory k j) + 1 ∧
      0 < historyEntropy (k+1) (j,μ) - historyEntropy k j

/-- The identification to check at an actual support step. The incoming
basis is arbitrary. Its extension is fixed by the old vectors and the
innovation of r, and is shared by all parents and outcomes at this depth.
The recording blocks and the window comparison both read the same D. -/
def SameMeasurement {I : Type} (S : ℕ → FiniteSupport I)
    (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) : Prop :=
  ∀ k (b : OrthonormalBasis (FrameIndex k) ℂ (S k).space),
  ∃ (c : ℝ) (v : FrameIndex (k+1) → positionHilbert I),
    0 < c ∧ Orthonormal ℂ v ∧
    Submodule.span ℂ (Set.range v) = (S (k+1)).space ∧
    (∀ i, v (i,0) = (b i : positionHilbert I)) ∧
    (∀ i, v (i,1) = ((Real.sqrt c : ℂ)⁻¹) •
      innovation (S k).space (r k).direction (b i)) ∧
    InheritedOn (r k) b v ∧
    ∀ j : Word k, ∃ D : Dilation, D = closedDilation (V k j) ∧
      IsMatrixUnitary D ∧
      physicalRange v (zeroExtend (FrameIndex k) (Q k j)) = (S k).space ∧
      OutputLaw k j v D (forwardSupport (S k).space (r k).direction) ∧
      relative D = (1 : Operator (Fin 4)) ⊗ₖ V k j ∧
      ∀ μ, endpointFromColumn k (boundaryAlignment V k j * boundaryEndpoint V k j) D μ =
          boundaryEndpoint V (k+1) (j,μ) ∧
        branchOf D μ = childWindow V k j μ ∧
        alignedChild V k j μ = liftWindow k (branchOf D μ) ∧
        WindowExhaustion.Preserves k (alignedChild V k j μ) ∧
        (∀ X : Operator (Fin 2), act (alignedChild V k j μ) (Q k j ⊗ₖ X) =
          Q k j ⊗ₖ act (branchOf D μ) X) ∧
        (∀ ν, curvature (branchOf D μ) (branchOf D ν) = windowCurvature V k j μ ν ∧
          plaquetteDefect (branchOf D μ) (branchOf D ν) = windowDefect V k j μ ν)

/-- Direct consequence of the submitted starting rules. We use only
their actual support recursion and unitarity of their same V. In
particular no complementary embedding from G029 is used to implement
the measurement, and no equality to the G012 factor is assumed. -/
theorem same_measurement {I : Type} [Infinite I] {S : ℕ → FiniteSupport I}
    {r : ∀ k, SupportAdvance (S k)} {V : ParentDirections} {g : EventRepresentation}
    (hr : RealizesStartingRules I S r V g) : SameMeasurement S r V := by
  have hv : UnitaryDirections V := hr.2.2.2.1
  intro k b
  obtain ⟨c,v,hc,orth,span,left,right⟩ := support_chart (r k) b
  refine ⟨c,v,hc,orth,span.trans (hr.2.1 k).symm,left,right,
    inherited_on (r k) b v c left right,?_⟩
  intro j
  refine ⟨closedDilation (V k j),rfl,(closed_dilation _ (hv k j)).1,
    incoming_range b v left j,?_,full_relative _,?_⟩
  · intro X hx
    dsimp only
    simp only [selectedBlock_action]
    refine ⟨some_outcome _ (hv k j) k j X hx,?_⟩
    intro μ hn
    obtain ⟨hfull,rest⟩ := selected_support k j _ (hv k j) v X μ hn
    exact ⟨(raw_support k j _ (hv k j) v X μ hn).trans span,hfull.trans span,rest⟩
  · intro μ
    obtain ⟨hw,he,hp,_⟩ := same_factor V hv k j μ
    exact ⟨endpoint_agrees V hv k j μ,hw,he,hp,window_test V hv k j μ,curvature_and_defect V k j μ⟩

/-- Use the very joint realization giving the prescribed curvature,
rather than starting with an unspecified set of starting-rule witnesses. -/
theorem realized_measurement (p : ArcFamily.Arc) (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      RealizesStartingRules I S r (ArcFamily.parent p) (ArcFamily.geometry p) ∧
      SameMeasurement S r (ArcFamily.parent p) := by
  obtain ⟨S,r,V,g,rflV,rflG,hr,_⟩ := (GaugeStatements.phase_challenge p I).2
  subst V
  subst g
  exact ⟨S,r,hr,same_measurement hr⟩

/-- D019 in the tensor order (inherited operator, register, window). -/
def amplified (k : ℕ) (D : Dilation) :=
  (1 : Superoperator (FrameIndex k)) ⊗ₖ D

theorem amplified_relative (k : ℕ) (B : WindowOperator) (hu : IsMatrixUnitary B) :
    IsMatrixUnitary (amplified k (closedDilation B)) ∧
    (amplified k (closedDilation 1))ᴴ * amplified k (closedDilation B) =
      (1 : Superoperator (FrameIndex k)) ⊗ₖ ((1 : Operator (Fin 4)) ⊗ₖ B) := by
  constructor
  · exact BoundaryV2.boundaryPrefix_unitary (closed_dilation _ hu).1
  · rw [amplified, amplified, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul, ← full_relative B]
    rfl

/-- Reading a register block of the amplified comparison agrees with
lifting the corresponding block on the boundary. Indices i,j each
label an inherited matrix unit, while a,b label new operator entries. -/
theorem amplified_block (k : ℕ) (D : Dilation) (μ ν : Fin 4)
    (i j : FrameIndex k × FrameIndex k) (a b : WindowIndex) :
    amplified k D (i,μ,a) (j,ν,b) =
      tensorCoordinates k (liftWindow k (dilationBlock D μ ν)) (i,a) (j,b) := by
  rw [liftWindow, StarAlgEquiv.apply_symm_apply]
  rfl

/-- D016 alone transports the old range to its image. That image has
smaller dimension than the join in D005. This prevents identifying the
image of the old operator alone with the whole new support. -/
theorem transported_range_smaller {I : Type} [Infinite I]
    {S : ℕ → FiniteSupport I} {r : ∀ k, SupportAdvance (S k)}
    {V : ParentDirections} {g : EventRepresentation}
    (hr : RealizesStartingRules I S r V g) (k : ℕ) :
    Module.finrank ℂ ((S k).space.map ((r k).direction :
        positionHilbert I →ₗ[ℂ] positionHilbert I)) <
      Module.finrank ℂ (forwardSupport (S k).space (r k).direction) := by
  rw [realized_advance_doubles (r k)]
  apply lt_of_le_of_lt (Submodule.finrank_map_le _ _)
  rw [(AdmissionAudit.every_admitted_chain I S r hr.1 hr.2.1 k).1]
  have h : 0 < (2:ℕ)^k := by positivity
  omega

/-- Exhibit a basis at each step, and check the output law on both
the original zero extension and the temporal input of the Solution.
The same proof supplies the factor identification on all four branches,
including branches of zero weight. -/
theorem support_and_factor {I : Type} [Infinite I]
    {S : ℕ → FiniteSupport I} {r : ∀ k, SupportAdvance (S k)}
    {V : ParentDirections} {g : EventRepresentation}
    (hr : RealizesStartingRules I S r V g) (k : ℕ) :
    ∃ v : FrameIndex (k+1) → positionHilbert I, Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = (S (k+1)).space ∧
      ∀ j : Word k, let D := closedDilation (V k j)
      physicalRange v (zeroExtend (FrameIndex k) (Q k j)) = (S k).space ∧
      OutputLaw k j v D (S (k+1)).space ∧
      IsMatrixUnitary (amplified k D) ∧
      (amplified k (closedDilation 1))ᴴ * amplified k D =
        (1 : Superoperator (FrameIndex k)) ⊗ₖ ((1 : Operator (Fin 4)) ⊗ₖ V k j) ∧
      ∀ μ, alignedChild V k j μ = liftWindow k (branchOf D μ) ∧
        branchOf D μ = childWindow V k j μ := by
  obtain ⟨e⟩ := hr.2.2.1 k
  let b := (EuclideanSpace.basisFun (FrameIndex k) ℂ).map e
  obtain ⟨_,v,_,ho,hs,_,_,_,hall⟩ := same_measurement hr k b
  refine ⟨v,ho,hs,?_⟩
  intro j
  obtain ⟨D,hD,_,hin,hout,_,readout⟩ := hall j
  subst D
  rw [← hr.2.1 k] at hout
  have hu := amplified_relative k _ (hr.2.2.2.1 k j)
  exact ⟨hin,hout,hu.1,hu.2,fun μ => ⟨(readout μ).2.2.1,(readout μ).2.1⟩⟩

#print axioms amplified_relative
#print axioms amplified_block
#print axioms transported_range_smaller
#print axioms support_and_factor
#print axioms same_measurement
#print axioms realized_measurement
#print axioms lift_on_input
#print axioms selectedBlock_action
#print axioms window_test
#print axioms selected_support
#print axioms raw_support
end
end PalomarChallenge.MeasurementAdvance
end
