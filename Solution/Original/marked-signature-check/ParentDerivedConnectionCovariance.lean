module
public import ParentDerivedRecordedProfiles
@[expose] public section

/-! The same receiver change carries every spectral corner and every
complex connection between corners, including reversed face orientation. -/
namespace ParentDerivedConnectionCovariance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedAlgebra
open ParentDerivedRecordedProfiles
open scoped Matrix BigOperators Kronecker ComplexOrder

private theorem diagonal_transfer (u v : Index → ℝ) (X : M)
    (h : diagonalEigenvalueMatrix u * X = X * diagonalEigenvalueMatrix v) (x : ℝ) :
    diagonalSpectralProjector u x * X = X * diagonalSpectralProjector v x := by
  ext i j
  simp only [diagonalSpectralProjector,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases he : u i = v j
  · rw [he,mul_comm]
  · have hk := congrArg (fun T : M => T i j) h
    change (Matrix.diagonal (fun n => (u n:ℂ)) * X) i j =
      (X * Matrix.diagonal (fun n => (v n:ℂ))) i j at hk
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at hk
    have hprod : ((u i:ℂ) - (v j:ℂ)) * X i j = 0 := by
      rw [sub_mul,hk,mul_comm (v j:ℂ),sub_self]
    have hf : (u i:ℂ) - (v j:ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun H => he (Complex.ofReal_injective H)
    simp [(mul_eq_zero.mp hprod).resolve_left hf]

private theorem transform_iff (U V : U4) (A B K : M) :
    ((U:M) * A * (U:M)ᴴ) * K = K * ((V:M) * B * (V:M)ᴴ) ↔
      A * ((U:M)ᴴ * K * (V:M)) = ((U:M)ᴴ * K * (V:M)) * B := by
  constructor
  · intro h
    have he := congrArg (fun T : M => (U:M)ᴴ * T * (V:M)) h
    change (U:M)ᴴ * ((U:M)*A*(U:M)ᴴ*K) * (V:M) =
      (U:M)ᴴ * (K*((V:M)*B*(V:M)ᴴ)) * (V:M) at he
    have hu (X : M) : (U:M)ᴴ * ((U:M) * X) = X := by
      rw [← Matrix.mul_assoc,(unitary_eqs U).1,one_mul]
    simpa only [Matrix.mul_assoc,hu,(unitary_eqs V).1,mul_one] using he
  · intro h
    have he := congrArg (fun T : M => (U:M) * T * (V:M)ᴴ) h
    change (U:M)*(A*((U:M)ᴴ*K*(V:M)))*(V:M)ᴴ =
      (U:M)*(((U:M)ᴴ*K*(V:M))*B)*(V:M)ᴴ at he
    have hu (X : M) : (U:M) * ((U:M)ᴴ * X) = X := by
      rw [← Matrix.mul_assoc,(unitary_eqs U).2,one_mul]
    simpa only [Matrix.mul_assoc,hu,(unitary_eqs V).2,mul_one] using he

theorem spectral_transfer {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (K : M) (h : A*K = K*B) (x : ℝ) :
    hermitianSpectralProjector hA x * K = K * hermitianSpectralProjector hB x := by
  let U : U4 := hA.eigenvectorUnitary
  let V : U4 := hB.eigenvectorUnitary
  have hu : (U:M) * diagonalEigenvalueMatrix hA.eigenvalues * (U:M)ᴴ = A :=
    hA.spectral_theorem.symm
  have hv : (V:M) * diagonalEigenvalueMatrix hB.eigenvalues * (V:M)ᴴ = B :=
    hB.spectral_theorem.symm
  refine (transform_iff U V (diagonalSpectralProjector hA.eigenvalues x)
    (diagonalSpectralProjector hB.eigenvalues x) K).mpr ?_
  refine diagonal_transfer hA.eigenvalues hB.eigenvalues _ ?_ x
  refine (transform_iff U V (diagonalEigenvalueMatrix hA.eigenvalues)
    (diagonalEigenvalueMatrix hB.eigenvalues) K).mp ?_
  exact (congrArg (· * K) hu).trans (h.trans (congrArg (K * ·) hv.symm))

def forward (c : Fin 4) (p : Face) : Prop :=
  pauliProductLabel c p.val.1 < pauliProductLabel c p.val.2
instance (c : Fin 4) (p : Face) : Decidable (forward c p) := by unfold forward; infer_instance

def turn (c : Fin 4) (p : Face) : Face :=
  let a := pauliProductLabel c p.val.1
  let b := pauliProductLabel c p.val.2
  if h : forward c p then ⟨(a,b),h⟩ else ⟨(b,a),by
    have hn : a ≠ b := by
      intro he
      have hh := congrArg (pauliProductLabel c) he
      exact (ne_of_lt p.property) (by simpa only [a,b,receiving_label_inverse] using hh)
    exact lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩

theorem turn_gram (V : U4) (c : Fin 4) (p : Face) :
    faceLeftGram V (turn c p) = adjointAction (windowBranch c) (faceLeftGram V p) := by
  rw [actual_face_leftGram,actual_face_leftGram,gram_covariant]
  by_cases h : forward c p
  · simp only [turn,dite_eq_left h]
  · simp only [turn,dite_eq_right h]
    exact reverse_G V (pauliProductLabel c p.val.1) (pauliProductLabel c p.val.2)

def proj (V : U4) (p : Face) (x : ℝ) :=
  hermitianSpectralProjector (faceLeftGram_positive V p).isHermitian x

theorem turn_projector (V : U4) (c : Fin 4) (p : Face) (x : ℝ) :
    proj V (turn c p) x = adjointAction (windowBranch c) (proj V p x) := by
  have h : faceLeftGram V (turn c p) * windowBranch c = windowBranch c * faceLeftGram V p := by
    rw [turn_gram,adjointAction,Matrix.mul_assoc _ (windowBranch c)ᴴ,
      (windowBranch_unitary c).1,mul_one]
  have h' := spectral_transfer (faceLeftGram_positive V (turn c p)).isHermitian
    (faceLeftGram_positive V p).isHermitian (windowBranch c) h x
  change proj V (turn c p) x * windowBranch c = windowBranch c * proj V p x at h'
  rw [adjointAction,← h',Matrix.mul_assoc,(windowBranch_unitary c).2,mul_one]

def shift (c : Fin 4) : EndM := barredUnitary (windowBranch c)

theorem turn_corner (V : U4) (c : Fin 4) (p q : Face) (x y : ℝ) :
    adjointAction (shift c) (spectralCorner V p q x y) =
      spectralCorner V (turn c p) (turn c q) x y := by
  change adjointAction (shift c) (twoSided (proj V p x) (proj V q y)) =
    twoSided (proj V (turn c p) x) (proj V (turn c q) y)
  rw [turn_projector,turn_projector]
  simp only [shift,adjointAction,barredUnitary,twoSided_adjoint,twoSided_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem turn_defect (V : U4) (c : Fin 4) (r : Face) :
    adjointAction (shift c) (defect V r.val.1 r.val.2) =
      let r' := turn c r
      if forward c r then defect V r'.val.1 r'.val.2 else (defect V r'.val.1 r'.val.2)ᴴ := by
  have hm : adjointAction (shift c) (defect V r.val.1 r.val.2) =
      defect V (pauliProductLabel c r.val.1) (pauliProductLabel c r.val.2) := by
    rw [defect,adjointAction,Matrix.mul_sub,Matrix.sub_mul,mul_one,
      show shift c * (shift c)ᴴ = 1 from (barredUnitary_unitary (windowBranch_unitary c)).2,
      defect,← plaquette_receiving]
    rw [shift,barredUnitary_adjoint,barredUnitary_mul,barredUnitary_mul]
    rfl
  rw [hm]
  by_cases h : forward c r
  · simp only [turn,dite_eq_left h,ite_eq_left h]
  · simp only [turn,dite_eq_right h,ite_eq_right h]
    exact defect_reverse V (pauliProductLabel c r.val.2) (pauliProductLabel c r.val.1)

theorem corner_star (V : U4) (p q : Face) (x y : ℝ) :
    (spectralCorner V p q x y)ᴴ = spectralCorner V p q x y := by
  rw [spectralCorner,twoSided_adjoint,hermitianSpectralProjector_selfadjoint,
    hermitianSpectralProjector_selfadjoint]

theorem shift_mul (c : Fin 4) (X Y : EndM) :
    adjointAction (shift c) (X*Y) =
      adjointAction (shift c) X * adjointAction (shift c) Y := by
  have h : (shift c)ᴴ * shift c = 1 := (barredUnitary_unitary (windowBranch_unitary c)).1
  have hu (Z : EndM) : (shift c)ᴴ * (shift c * Z) = Z := by
    rw [← Matrix.mul_assoc,h,one_mul]
  simp only [adjointAction,Matrix.mul_assoc,hu]

/-- Reversal of an ordered face exchanges the source and target before
taking the adjoint. The two spectral labels on each side move together. -/
theorem turn_connection (V : U4) (c : Fin 4) (p q r : Face) (x y x' y' : ℝ) :
    adjointAction (shift c) (connection V p q r x y x' y') =
    if forward c r then
      connection V (turn c p) (turn c q) (turn c r) x y x' y'
    else (connection V (turn c p) (turn c q) (turn c r) x' y' x y)ᴴ := by
  rw [connection,shift_mul,shift_mul,turn_corner,turn_corner,turn_defect]
  by_cases h : forward c r
  · simp only [h,ite_true,connection]
  · simp only [h,ite_false,connection,Matrix.conjTranspose_mul,corner_star,Matrix.mul_assoc]





end
end ParentDerivedConnectionCovariance
