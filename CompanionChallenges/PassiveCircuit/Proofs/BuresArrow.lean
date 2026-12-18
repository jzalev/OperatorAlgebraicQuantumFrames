module
public import Solution.JointBase
@[expose] public section

/-!
# Positive measurement overlap and the direction of the polar comparison

The predecessor and the normalized selected component live in one comparison
grade. We use the spectral square root and polar factor of D062. Reversing
the two rays gives the adjoint arrow on their supports. No inversion of a
dephased ensemble is used.
-/

namespace PalomarChallenge.BuresArrow
open Part9Draft
open scoped BigOperators Matrix ComplexOrder
open Unitary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]

section Spectral
variable [DecidableEq ι]
-- Reuse the elementary spectral proofs from Solution/JointBase.lean,
-- under this namespace, so the file also builds against Challenge alone.
/-- A quadratic identity forces every Hermitian eigenvalue to be one of its two roots. -/
theorem eigenvalues_of_quadratic (H : Operator ι) (hH : H.IsHermitian) (c : ℝ)
    (hquad : H * H = (c : ℂ) • H) (i : ι) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = c := by
  let Φ := conjStarAlgAut ℂ (Operator ι) (star hH.eigenvectorUnitary)
  have hd := congrArg Φ hquad
  have hdiag : Φ H = Matrix.diagonal (fun q => (hH.eigenvalues q : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  simp only [map_mul, map_smul, hdiag] at hd
  have hi := congrArg (fun M : Operator ι => M i i) hd
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, smul_eq_mul] at hi
  have hr : hH.eigenvalues i * hH.eigenvalues i = c * hH.eigenvalues i := by
    exact_mod_cast hi
  have hz : hH.eigenvalues i * (hH.eigenvalues i - c) = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp

/-- The challenge's spectral square root fixes every orthogonal projection. -/
theorem positiveSqrt_projection (P : Operator ι) (hP : IsProjection P) :
    positiveSqrt P = P := by
  have hH : P.IsHermitian := hP.1
  have hquad : P * P = (1 : ℂ) • P := by simpa using hP.2
  have hf : (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) =
      (fun i => (hH.eigenvalues i : ℂ)) := by
    funext i
    rcases eigenvalues_of_quadratic P hH 1 hquad i with h | h <;> simp [h]
  rw [positiveSqrt, dite_eq_left hH]
  change (hH.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
      (hH.eigenvectorUnitary : Operator ι)ᴴ = P
  rw [hf]
  exact hH.spectral_theorem.symm

/-- Spectral inverse square root for a positive multiple of a projection. -/
theorem spectral_inverseSqrt_of_scaled_projection
    (H P : Operator ι) (hH : H.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hP : P * P = P) (hHP : H = (c : ℂ) • P) :
    (hH.eigenvectorUnitary : Operator ι) *
        Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
          (hH.eigenvectorUnitary : Operator ι)ᴴ =
      ((Real.sqrt c : ℂ)⁻¹) • P := by
  have hquad : H * H = (c : ℂ) • H := by
    rw [hHP, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
  let t : ℂ := (Real.sqrt c : ℂ)⁻¹ / (c : ℂ)
  have hf : (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) =
      (fun i => t * (hH.eigenvalues i : ℂ)) := by
    funext i
    rcases eigenvalues_of_quadratic H hH c hquad i with h | h
    · simp [h]
    · simp only [h]
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      dsimp [t]
      field_simp
  have hspectral : (hH.eigenvectorUnitary : Operator ι) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Operator ι)ᴴ = H := hH.spectral_theorem.symm
  rw [hf]
  change (hH.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal (t • (fun i => (hH.eigenvalues i : ℂ))) *
      (hH.eigenvectorUnitary : Operator ι)ᴴ = _
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, hspectral, hHP, smul_smul]
  congr 1
  dsimp [t]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact div_mul_cancel₀ _ hcC

/-- The exact spectral polar definition for a matrix with one positive singular value. -/
theorem Pol_of_scaled_projection (A P : Operator ι) (c : ℝ) (hc : 0 < c)
    (hP : P * P = P) (hAP : A * P = A) (hAHA : Aᴴ * A = (c : ℂ) • P) :
    Pol A = ((Real.sqrt c : ℂ)⁻¹) • A := by
  have hinv := spectral_inverseSqrt_of_scaled_projection (Aᴴ * A) P
    (Matrix.isHermitian_conjTranspose_mul_self A) c hc hP hAHA
  let U : Operator ι := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let D : Operator ι := Matrix.diagonal (fun i =>
    ((Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i))⁻¹ : ℂ))
  change A * U * D * Uᴴ = _
  calc
    A * U * D * Uᴴ = A * (U * D * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hinv, Matrix.mul_smul, hAP]

/-- Positive square root on a nonnegative multiple of a projection. -/
theorem sqrt_scaled (P : Operator ι) (hp : IsProjection P) (c : ℝ) (hc : 0 < c) :
    positiveSqrt (((c^2 : ℝ) : ℂ) • P) = (c : ℂ) • P := by
  let H := ((c^2 : ℝ) : ℂ) • P
  have herm : H.IsHermitian := by
    change Hᴴ = H
    simp [H, Matrix.conjTranspose_smul, hp.1]
  have quad : H * H = ((c^2 : ℝ) : ℂ) • H := by
    dsimp [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, hp.2]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hf : (fun i => (Real.sqrt (herm.eigenvalues i) : ℂ)) =
      (fun i => (c : ℂ)⁻¹ * (herm.eigenvalues i : ℂ)) := by
    funext i
    rcases eigenvalues_of_quadratic H herm (c^2) quad i with h | h
    · simp [h]
    · rw [h,Real.sqrt_sq hc.le,Complex.ofReal_pow]
      field_simp
  have spec : (herm.eigenvectorUnitary : Operator ι) *
      Matrix.diagonal (fun i => (herm.eigenvalues i : ℂ)) *
      (herm.eigenvectorUnitary : Operator ι)ᴴ = H := herm.spectral_theorem.symm
  change positiveSqrt H = _
  rw [positiveSqrt, dite_eq_left herm]
  change (herm.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal (fun i => (Real.sqrt (herm.eigenvalues i) : ℂ)) *
      (herm.eigenvectorUnitary : Operator ι)ᴴ = _
  rw [hf]
  change (herm.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal ((c : ℂ)⁻¹ • fun i => (herm.eigenvalues i : ℂ)) *
    (herm.eigenvectorUnitary : Operator ι)ᴴ = _
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, spec]
  change (c : ℂ)⁻¹ • (((c^2 : ℝ) : ℂ) • P) = (c : ℂ) • P
  rw [smul_smul,Complex.ofReal_pow]
  congr 1
  field_simp

end Spectral

/-- The rank-one map sending the normalized source to the normalized target. -/
def arrow (u v : ι → ℂ) : Operator ι := Matrix.vecMulVec v (star u)

/-- A frame ray in normalized vector coordinates. -/
def ray (u : ι → ℂ) : Operator ι := arrow u u

omit [Fintype ι] in
theorem arrow_adjoint (u v : ι → ℂ) : (arrow u v)ᴴ = arrow v u := by
  rw [arrow,Matrix.conjTranspose_vecMulVec,star_star]
  rfl

theorem arrow_comp (u v w x : ι → ℂ) :
    arrow w x * arrow u v = (star w ⬝ᵥ v) • arrow u x := by
  rw [arrow,arrow,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
  rfl

theorem arrow_trace (u v : ι → ℂ) : (arrow u v).trace = star u ⬝ᵥ v := by
  rw [arrow,Matrix.trace_vecMulVec,dotProduct_comm]

theorem ray_projection {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) : IsProjection (ray u) := by
  exact ⟨arrow_adjoint u u, by rw [ray,arrow_comp,hu,one_smul]⟩

omit [Fintype ι] in
theorem ray_positive (u : ι → ℂ) : (ray u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u

theorem arrow_supports {u v : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (arrow u v)ᴴ * arrow u v = ray u ∧ arrow u v * (arrow u v)ᴴ = ray v := by
  rw [arrow_adjoint,arrow_comp,arrow_comp,hu,hv,one_smul,one_smul]
  exact ⟨rfl,rfl⟩

/-- The probability expressed by the trace of two rays is the squared overlap. -/
theorem trace_overlap (u v : ι → ℂ) :
    (ray v * ray u).trace = (Complex.normSq (star v ⬝ᵥ u) : ℂ) := by
  rw [ray,ray,arrow_comp,Matrix.trace_smul,arrow_trace,smul_eq_mul,
      Matrix.star_dotProduct u v,Complex.star_def,Complex.mul_conj]

theorem overlap_reverse {u v : ι → ℂ} {c : ℝ} (h : star v ⬝ᵥ u = (c : ℂ)) :
    star u ⬝ᵥ v = (c : ℂ) := by
  rw [Matrix.star_dotProduct u v,h,Complex.star_def,Complex.conj_ofReal]

theorem trace_overlap_real {u v : ι → ℂ} {c : ℝ} (h : star v ⬝ᵥ u = (c : ℂ)) :
    (ray v * ray u).trace = ((c^2 : ℝ) : ℂ) := by
  rw [ray,ray,arrow_comp,h,Matrix.trace_smul,arrow_trace,overlap_reverse h,
      smul_eq_mul,Complex.ofReal_pow,pow_two]

/-- The Born trace of an orthogonal selection is the squared length of its component. -/
theorem selection_trace (P : Operator ι) (hp : IsProjection P) (u : ι → ℂ) :
    (P * ray u).trace = star (P *ᵥ u) ⬝ᵥ (P *ᵥ u) := by
  rw [ray,arrow,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm,
      Matrix.star_mulVec,hp.1,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hp.2]

/-- For the normalized selected component v, the overlap with the incoming
unit vector is positive without making an independent choice of phase. -/
theorem selection_overlap (P : Operator ι) (hp : IsProjection P)
    {u v : ι → ℂ} {c : ℝ} (hv : star v ⬝ᵥ v = 1) (hc : 0 < c)
    (h : P *ᵥ u = (c : ℂ) • v) :
    star v ⬝ᵥ u = (c : ℂ) ∧ (P * ray u).trace = ((c^2 : ℝ) : ℂ) := by
  have ht : (P * ray u).trace = ((c^2 : ℝ) : ℂ) := by
    rw [selection_trace P hp,h,star_smul,smul_dotProduct,dotProduct_smul,hv,
        Complex.star_def,Complex.conj_ofReal,smul_eq_mul,smul_eq_mul,mul_one,
        Complex.ofReal_pow,pow_two]
  refine ⟨overlap_reverse (u := v) (v := u) ?_,ht⟩
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [ray,arrow,Matrix.mul_vecMulVec,h,Matrix.smul_vecMulVec,Matrix.trace_smul,
      Matrix.trace_vecMulVec,dotProduct_comm,smul_eq_mul,Complex.ofReal_pow,pow_two] at ht
  exact mul_left_cancel₀ hne ht

section Polar
variable [DecidableEq ι] {u v : ι → ℂ} {c : ℝ}

/-- The ordered product used by the submitted Bures convention. -/
def product (u v : ι → ℂ) : Operator ι :=
  positiveSqrt (ray v) * positiveSqrt (ray u)

theorem product_formula (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : star v ⬝ᵥ u = (c : ℂ)) :
    product u v = (c : ℂ) • arrow u v := by
  rw [product,positiveSqrt_projection _ (ray_projection hv),
      positiveSqrt_projection _ (ray_projection hu),ray,ray,arrow_comp,h]

theorem product_gram (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : star v ⬝ᵥ u = (c : ℂ)) :
    (product u v)ᴴ * product u v = ((c^2 : ℝ) : ℂ) • ray u := by
  rw [product_formula hu hv h, Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, (arrow_supports hu hv).1,smul_smul,
      Complex.ofReal_pow,pow_two]

theorem product_supported (hu : star u ⬝ᵥ u = 1) (v : ι → ℂ) :
    product u v * ray u = product u v := by
  rw [product,positiveSqrt_projection _ (ray_projection hu),Matrix.mul_assoc,(ray_projection hu).2]

/-- G024(b) with the ordered spectral polar in arbitrary finite comparison coordinates. -/
theorem polar_formula (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hc : 0 < c) (h : star v ⬝ᵥ u = (c : ℂ)) :
    Pol (product u v) = arrow u v := by
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Pol_of_scaled_projection _ _ (c^2) (sq_pos_of_pos hc) (ray_projection hu).2
    (product_supported hu v) (product_gram hu hv h),product_formula hu hv h,
     Real.sqrt_sq hc.le,smul_smul,inv_mul_cancel₀ hne,one_smul]

/-- Both spectral factors, two supports, positivity, and their product. -/
theorem positive_polar_factorization (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hc : 0 < c) (h : star v ⬝ᵥ u = (c : ℂ)) :
    let A := product u v
    let T := Pol A
    let B := positiveSqrt (Aᴴ * A)
    T = arrow u v ∧ Tᴴ * T = ray u ∧ T * Tᴴ = ray v ∧
    B = (c : ℂ) • ray u ∧ B.PosSemidef ∧ B * B = Aᴴ * A ∧ A = T * B := by
  dsimp only
  rw [polar_formula hu hv hc h,product_gram hu hv h,sqrt_scaled _ (ray_projection hu) c hc]
  refine ⟨rfl,(arrow_supports hu hv).1,(arrow_supports hu hv).2,rfl,?_,?_,?_⟩
  · exact (ray_positive u).smul (show 0 ≤ (c : ℂ) from ⟨hc.le,by simp⟩)
  · rw [Matrix.smul_mul, Matrix.mul_smul, (ray_projection hu).2,smul_smul,
      Complex.ofReal_pow,pow_two]
  · rw [Matrix.mul_smul,product_formula hu hv h,ray,arrow_comp,hu,one_smul]

/-- Reversing the ordered rays adjoints the arrow. Going back and then
forward acts as the identity on the child line and vanishes on its complement. -/
theorem reverse_arrow (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hc : 0 < c) (h : star v ⬝ᵥ u = (c : ℂ)) :
    Pol (product v u) = (Pol (product u v))ᴴ ∧
    Pol (product v u) * Pol (product u v) = ray u ∧
    Pol (product u v) * Pol (product v u) = ray v := by
  rw [polar_formula hu hv hc h,polar_formula hv hu hc (overlap_reverse h),← arrow_adjoint u v]
  exact ⟨rfl,arrow_supports hu hv⟩

/-- No arrow is selected by a zero-overlap ordered pair. -/
theorem polar_orthogonal (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : star v ⬝ᵥ u = 0) : Pol (product u v) = 0 := by
  have h0 : product u v = 0 := by
    rw [product,positiveSqrt_projection _ (ray_projection hv),
        positiveSqrt_projection _ (ray_projection hu),ray,ray,arrow_comp,h,zero_smul]
  rw [h0]
  simp [Pol]

end Polar

theorem arrow_applied {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (v : ι → ℂ) :
    arrow u v *ᵥ u = v := by
  rw [arrow,Matrix.vecMulVec_mulVec,hu]
  simp

theorem arrow_rank {u v : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (arrow u v).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le v (star u))
  change 0 < (arrow u v).rank
  rw [Matrix.rank,Module.finrank_pos_iff_exists_ne_zero]
  have hm : v ∈ LinearMap.range (arrow u v).mulVecLin :=
    ⟨u, by rw [Matrix.mulVecLin_apply,arrow_applied hu]⟩
  refine ⟨⟨v,hm⟩,fun he => ?_⟩
  have hz : v = 0 := congrArg Subtype.val he
  simp [hz] at hv

omit [Fintype ι] in
/-- A common unit phase cancels from the arrow as well as from the rays. -/
theorem phase_invariant (u v : ι → ℂ) (a : ℂ) (ha : a * star a = 1) :
    arrow (a • u) (a • v) = arrow u v := by
  rw [arrow,star_smul,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,ha,one_smul]
  rfl

/-- The same change of coordinates transports both factors of the arrow. -/
theorem arrow_change_basis (M : Operator ι) (u v : ι → ℂ) :
    arrow (M *ᵥ u) (M *ᵥ v) = adjointAction M (arrow u v) := by
  rw [arrow,Matrix.star_mulVec,adjointAction,arrow,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

/-- A passive unitary coordinate change preserves the transition probability. -/
theorem gauge_preserves_weight [DecidableEq ι] (M : Operator ι) (hm : IsMatrixUnitary M)
    (u v : ι → ℂ) :
    (ray (M *ᵥ v) * ray (M *ᵥ u)).trace = (ray v * ray u).trace := by
  rw [trace_overlap,trace_overlap,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec,hm.1,Matrix.one_mulVec]

/-- Nonzero orthogonal selection constructs the adjusted child and its
positive overlap from the Born trace, without any independent phase data. -/
theorem selected_polar [DecidableEq ι] (P : Operator ι) (hp : IsProjection P)
    (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) (h : P *ᵥ u ≠ 0) :
    let p := (P * ray u).trace.re
    let c := Real.sqrt p
    let v := ((c : ℂ)⁻¹) • (P *ᵥ u)
    0 < p ∧ star v ⬝ᵥ v = 1 ∧ star v ⬝ᵥ u = (c : ℂ) ∧
      (ray v * ray u).trace = (p : ℂ) ∧
      Pol (product u v) = arrow u v ∧ Pol (product v u) = (Pol (product u v))ᴴ ∧
      (Pol (product u v)).rank = 1 := by
  let x := P *ᵥ u
  let p := (P * ray u).trace.re
  let c := Real.sqrt p
  let v := ((c : ℂ)⁻¹) • x
  have he : (P * ray u).trace = star x ⬝ᵥ x := selection_trace P hp u
  have hx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr h
  have hp' : star x ⬝ᵥ x = (p : ℂ) := by
    dsimp only [p]
    rw [he]
    exact Complex.eq_re_of_ofReal_le hx.le
  have hp0 : 0 < p := by
    rw [hp'] at hx
    exact_mod_cast hx
  have hc : 0 < c := Real.sqrt_pos.mpr hp0
  have hc2 : c ^ 2 = p := Real.sq_sqrt hp0.le
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hv : star v ⬝ᵥ v = 1 := by
    dsimp only [v]
    rw [star_smul,smul_dotProduct,dotProduct_smul,hp',← hc2,
        Complex.ofReal_pow,Complex.star_def,map_inv₀,Complex.conj_ofReal,
        smul_eq_mul,smul_eq_mul]
    field_simp
  have hcomp : P *ᵥ u = (c : ℂ) • v := by
    dsimp only [v]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  have hsel := (selection_overlap P hp hv hc hcomp).1
  refine ⟨hp0,hv,hsel,?_,polar_formula hu hv hc hsel,(reverse_arrow hu hv hc hsel).1,?_⟩
  · exact (trace_overlap_real hsel).trans (congrArg Complex.ofReal hc2)
  · change (Pol (product u v)).rank = 1
    rw [polar_formula hu hv hc hsel,arrow_rank hu hv]

end
end PalomarChallenge.BuresArrow
