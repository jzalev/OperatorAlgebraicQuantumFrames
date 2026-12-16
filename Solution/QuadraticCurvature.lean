module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# Quadratic curvature of the adjoint action

S.II.4(iii) defines the linear trace sum and the quadratic Hilbert–Schmidt
sum over the six faces of one boundary window. Here the same four children
that realize the field identity give a strictly positive quadratic sum.
Its positivity comes from the spatial face (x,y). The sum of the traces
of the commutators is zero even on these examples.

The final statement averages the six-face sum over a selected event region
using scalar conditional weights. A trace over the window against a general
joint density would require a separate reduction argument.
-/
namespace PalomarChallenge.QuadraticCurvature
open Part9Draft ArcFamily
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The fixed order t < x < y < z counts each face once. -/
abbrev Face := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- MD D042. On the boundary the two compositions act on window operators. -/
def faces (V : ParentDirections) (k : ℕ) (j : Word k) (f : Face) :=
  windowCurvature V k j f.val.1 f.val.2

/-- S.II.4(iii). Sum of Tr(RᴴR) over the six faces at one history. -/
def quadratic (V : ParentDirections) (k : ℕ) (j : Word k) : ℝ :=
  BoundaryV2.totalQuadratic (faces V k j)

/-- MD D021 and D042. The barred matrix acts by conjugation. The trace
of the commutator of two such matrices vanishes on every face.
See S.II.4(iii) and J. Zalev, Technical Review §3, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem adjoint_trace (U V X : WindowOperator) :
    act (barred U) X = adjointAction U X ∧ Matrix.trace (curvature U V) = 0 := by
  exact ⟨act_twoSided U Uᴴ X, BoundaryV2.trace_actionCurvatureMatrix U V⟩

/-- S.II.4(iii). The quadratic vanishes precisely when all six actions commute.
A common unitary change of basis on operator space preserves its value. -/
theorem quadratic_test (V : ParentDirections) (k : ℕ) (j : Word k)
    (T : Superoperator WindowIndex) (hT : IsMatrixUnitary T) :
    (quadratic V k j = 0 ↔ ∀ f, faces V k j f = 0) ∧
    BoundaryV2.totalQuadratic (fun f => adjointAction T (faces V k j f)) = quadratic V k j := by
  refine ⟨BoundaryV2.totalQuadratic_eq_zero_iff _, ?_⟩
  unfold quadratic BoundaryV2.totalQuadratic
  exact Finset.sum_congr rfl fun f _ =>
    BoundaryV2.hilbertSchmidtQuadratic_adjoint_invariant (A := faces V k j f) (U := T) hT

/-- The field-equation family realizes the strict case of S.II.4(iii).
The measured t-to-z amplitude of the (x,y) defect is R/2 in magnitude.
The factorization in S.IV.3(i) therefore excludes zero curvature on that face. -/
theorem realization (c : Level) (k : ℕ) (j : Word k) :
    let V := parent (atLevel c)
    FieldIdentity V (geometry (atLevel c)) ∧
    BoundaryV2.degreeOneCurvature (childWindow V k j) = 0 ∧
    0 < quadratic V k j := by
  let p := atLevel c
  refine ⟨field p, BoundaryV2.degreeOneCurvature_eq_zero _, ?_⟩
  apply lt_of_le_of_ne (BoundaryV2.totalQuadratic_nonneg _)
  intro hz
  have hall := (BoundaryV2.totalQuadratic_eq_zero_iff (faces (parent p) k j)).mp hz.symm
  have hc : windowCurvature (parent p) k j 1 2 = 0 := hall ⟨(1, 2), by decide⟩
  have hd : windowDefect (parent p) k j 1 2 = 0 := by
    rw [window_defect_factor _ (parent_unitary p), hc, zero_mul, zero_mul]
  have h := plane_amplitudes p k j 0
  change ‖SpatialDefectSource.defectAmplitude (windowDefect (parent p) k j) 1 2 3‖ = r p at h
  apply (rpos p).ne
  rw [← h]
  have z (X : WindowOperator) : act (0 : Superoperator WindowIndex) X = 0 :=
    BoundaryV2.act_zero_superoperator X
  simp [SpatialDefectSource.defectAmplitude, hd, z]

/-- With nonnegative conditional weights of sum one, event reduction keeps
each face traceless and preserves strict positivity of the expected local
quadratic. Squaring the mean operator is a different operation.
Scalar-weight case of J. Zalev, Technical Review §14, https://doi.org/10.6084/m9.figshare.32900999.v2 -/
theorem event_reduction (c : Level) (k : ℕ) (w : Word k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (f : Face)
    (T : Word k → Superoperator WindowIndex) (ht : ∀ j, IsMatrixUnitary (T j)) :
    let V := parent (atLevel c)
    Matrix.trace (∑ j, (w j : ℂ) • adjointAction (T j) (faces V k j f)) = 0 ∧
    0 < ∑ j, w j * quadratic V k j := by
  let V := parent (atLevel c)
  constructor
  · rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro j _
    have h : Matrix.trace (adjointAction (T j) (faces V k j f)) =
        Matrix.trace (faces V k j f) :=
      BoundaryV2.trace_adjointAction (X := faces V k j f) (ht j).1
    have h0 : Matrix.trace (faces V k j f) = 0 :=
      BoundaryV2.trace_actionCurvatureMatrix (childWindow V k j f.val.1) (childWindow V k j f.val.2)
    rw [Matrix.trace_smul, h, h0, smul_zero]
  · have hex : ∃ j, 0 < w j := by
      by_contra hn
      have h := Finset.sum_nonpos (s := Finset.univ) (f := w) fun j _ =>
        le_of_not_gt (fun hj => hn ⟨j, hj⟩)
      rw [hs] at h
      exact one_pos.not_ge h
    obtain ⟨j, hj⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (realization c k i).2.2.le)
      ⟨j, Finset.mem_univ _, mul_pos hj (realization c k j).2.2⟩

end
end PalomarChallenge.QuadraticCurvature
