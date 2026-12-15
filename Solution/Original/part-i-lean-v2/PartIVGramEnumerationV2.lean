module
public import PartIVGramSectorsV2
@[expose] public section

/-! # IV.2(i) · Enumerating sectors from the actual quadratic resolutions -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open scoped BigOperators Matrix Kronecker ComplexOrder

private theorem commute_adjoint_of_unitary (T U : BoundaryDefect)
    (hU : IsMatrixUnitary U) (h : Commute T U) : Commute T Uᴴ := by
  change T * Uᴴ = Uᴴ * T
  calc
    T * Uᴴ = (Uᴴ * U) * (T * Uᴴ) := by rw [hU.1, one_mul]
    _ = Uᴴ * (U * T) * Uᴴ := by simp only [mul_assoc]
    _ = Uᴴ * T := by rw [← h.eq, mul_assoc, mul_assoc T, hU.2, mul_one]

/-- The commutant of the complete transition algebra is determined by
eighteen finite linear tests on the boundary superoperator. -/
theorem stationaryGram_commutes_iff (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (T : BoundaryDefect) :
    (∀ S ∈ stationaryGramSectorAlgebra V, Commute T S) ↔
      ∀ g, Commute T (stationaryGramAction V g) := by
  constructor
  · intro h g
    exact h _ (StarAlgebra.mem_adjoin_of_mem ℂ ⟨g, rfl⟩)
  · intro h
    have hAdj (g : StationaryGramGenerator) : Commute T (stationaryGramAction V g)ᴴ := by
      rcases g with p | p | p
      · change Commute T (twoSided (stationaryFaceGram V p) 1)ᴴ
        have hG : (stationaryFaceGram V p)ᴴ = stationaryFaceGram V p :=
          stationaryFaceHermitian V p
        rw [twoSided_adjoint, Matrix.conjTranspose_one, hG]
        exact h (.inl p)
      · change Commute T (twoSided 1 (stationaryFaceGram V p))ᴴ
        have hG : (stationaryFaceGram V p)ᴴ = stationaryFaceGram V p :=
          stationaryFaceHermitian V p
        rw [twoSided_adjoint, Matrix.conjTranspose_one, hG]
        exact h (.inr (.inl p))
      · exact commute_adjoint_of_unitary T _
          (barredUnitary_unitary (stationaryPauliFace_unitary V hV p)) (h (.inr (.inr p)))
    have hle : stationaryGramSectorAlgebra V ≤ StarSubalgebra.centralizer ℂ {T} := by
      apply StarAlgebra.adjoin_le
      rintro _ ⟨g, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).2
      intro Z hZ
      rw [Set.mem_singleton_iff.mp hZ]
      refine ⟨(h g).eq, ?_⟩
      have hadj := congrArg Matrix.conjTranspose (hAdj g).eq.symm
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.star_eq_conjTranspose] using hadj
    intro S hS
    exact ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).1 (hle hS) T
      (Set.mem_singleton T)).1

def stationaryGramCommutatorMap (V : BoundaryMatrix) :
    BoundaryDefect →ₗ[ℂ] (StationaryGramGenerator → BoundaryDefect) where
  toFun T g := T * stationaryGramAction V g - stationaryGramAction V g * T
  map_add' T S := by
    funext g
    simp only [Matrix.add_mul, Matrix.mul_add, Pi.add_apply]
    abel
  map_smul' r T := by
    funext g
    simp only [Matrix.smul_mul, Matrix.mul_smul, Pi.smul_apply, smul_sub, RingHom.id_apply]

def stationaryGramCenter (V : BoundaryMatrix) : Submodule ℂ BoundaryDefect :=
  (stationaryGramSectorAlgebra V).toSubalgebra.toSubmodule ⊓ (stationaryGramCommutatorMap V).ker

theorem stationaryGramCenter_mem_iff (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (T : BoundaryDefect) :
    T ∈ stationaryGramCenter V ↔
      T ∈ stationaryGramSectorAlgebra V ∧ ∀ S ∈ stationaryGramSectorAlgebra V, Commute T S := by
  change (_ ∧ T ∈ (stationaryGramCommutatorMap V).ker) ↔ _
  rw [LinearMap.mem_ker, stationaryGram_commutes_iff V hV T]
  have h : stationaryGramCommutatorMap V T = 0 ↔ ∀ g, Commute T (stationaryGramAction V g) := by
    constructor
    · intro hz g
      exact sub_eq_zero.mp (congrFun hz g)
    · intro hm
      funext g
      exact sub_eq_zero.mpr (hm g).eq
  exact and_congr_right fun _ => h

section CentralSectorResolution

private theorem sectorProjection_rank_lt {P Q : BoundaryDefect}
    (hQ : Q * Q = Q) (hQP : Q * P = Q) (hPQ : P * Q = Q) (hne : Q ≠ P) :
    Q.rank < P.rank := by
  have hle : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Q.mulVecLin x, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hPQ]
  have hproper : LinearMap.range Q.mulVecLin ≠ LinearMap.range P.mulVecLin := by
    intro heq
    apply hne
    have hmap : Q.mulVecLin = P.mulVecLin := by
      apply LinearMap.ext
      intro x
      have hx : P.mulVecLin x ∈ LinearMap.range Q.mulVecLin :=
        heq.symm ▸ LinearMap.mem_range_self _ x
      obtain ⟨y, hy⟩ := hx
      calc
        Q.mulVecLin x = Q.mulVecLin (P.mulVecLin x) := by
          rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hQP]
        _ = P.mulVecLin x := by
          rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hQ]
    exact Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply'] using hmap)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hproper)

private theorem centralSector_mul {A : StarSubalgebra ℂ BoundaryDefect}
    {P Q : BoundaryDefect} (hP : IsCentralSectorProjection A P)
    (hQ : IsCentralSectorProjection A Q) (hne : P * Q ≠ 0) :
    IsCentralSectorProjection A (P * Q) := by
  have hc := hP.central Q hQ.mem
  refine ⟨A.mul_mem hP.mem hQ.mem, ?_, ?_, hne, ?_⟩
  · rw [Matrix.conjTranspose_mul, hP.selfadjoint, hQ.selfadjoint, ← hc.eq]
  · calc
      _ = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [← hc.eq]
      _ = P * Q := by rw [← mul_assoc P P Q, hP.idempotent, mul_assoc, hQ.idempotent]
  · intro X hX
    exact (hP.central X hX).mul_left (hQ.central X hX)

theorem distinctMinimalCentralSectors_mul_zero {A : StarSubalgebra ℂ BoundaryDefect}
    {P Q : BoundaryDefect} (hP : IsMinimalCentralSectorProjection A P)
    (hQ : IsMinimalCentralSectorProjection A Q) (hne : P ≠ Q) : P * Q = 0 := by
  by_contra hn
  have h := centralSector_mul hP.1 hQ.1 hn
  have hc := hP.1.central Q hQ.1.mem
  have hp : (P * Q) * P = P * Q := by rw [hc.eq, mul_assoc, hP.1.idempotent]
  have hq : (P * Q) * Q = P * Q := by rw [mul_assoc, hQ.1.idempotent]
  exact hne ((hP.2 _ h hp).symm.trans (hQ.2 _ h hq))

private theorem exists_minimalCentralSector_below (A : StarSubalgebra ℂ BoundaryDefect)
    (P : BoundaryDefect) (hP : IsCentralSectorProjection A P) :
    ∃ Q : BoundaryDefect, IsMinimalCentralSectorProjection A Q ∧ Q * P = Q := by
  classical
  have H : ∃ n : ℕ, ∃ Q : BoundaryDefect,
      IsCentralSectorProjection A Q ∧ Q * P = Q ∧ Q.rank = n :=
    ⟨P.rank, P, hP, hP.idempotent, rfl⟩
  obtain ⟨Q, hQ, hQP, hRank⟩ := Nat.find_spec H
  refine ⟨Q, ⟨hQ, ?_⟩, hQP⟩
  intro T hT hTQ
  by_contra hne
  have hTP : T * P = T := by
    calc
      T * P = (T * Q) * P := by rw [hTQ]
      _ = T := by rw [mul_assoc, hQP, hTQ]
  have hlower : T.rank < Q.rank :=
    sectorProjection_rank_lt hT.idempotent hTQ
      ((hQ.central T hT.mem).eq.trans hTQ) hne
  have hmin : Nat.find H ≤ T.rank :=
    Nat.find_min' H ⟨T, hT, hTP, rfl⟩
  omega

private theorem centralProjection_decomposes (A : StarSubalgebra ℂ BoundaryDefect)
    (P : BoundaryDefect) (hmem : P ∈ A) (hself : Pᴴ = P) (hidem : P * P = P)
    (hcentral : ∀ X ∈ A, Commute P X) :
    ∃ sectors : Finset BoundaryDefect,
      (∀ Q ∈ sectors, IsMinimalCentralSectorProjection A Q ∧ Q * P = Q) ∧
      ∑ Q ∈ sectors, Q = P := by
  classical
  generalize hn : P.rank = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hz : P = 0
    · exact ⟨∅, by simp, by simp [hz]⟩
    obtain ⟨Q, hQ, hQP⟩ := exists_minimalCentralSector_below A P
      ⟨hmem, hself, hidem, hz, hcentral⟩
    let R := P - Q
    have hPQ := (hcentral Q hQ.1.mem).eq.trans hQP
    have hRP : R * P = R := by simp only [R, sub_mul, hidem, hQP]
    have hPR : P * R = R := by simp only [R, mul_sub, hidem, hPQ]
    have hRR : R * R = R := by
      simp only [R, sub_mul, mul_sub, hidem, hPQ, hQP, hQ.1.idempotent, sub_self, sub_zero]
    have hQR : Q * R = 0 := by simp only [R, mul_sub, hQP, hQ.1.idempotent, sub_self]
    have hne : R ≠ P := by
      intro h
      apply hQ.1.nonzero
      change P - Q = P at h
      exact sub_eq_self.mp h
    have hlt : R.rank < n := hn ▸ sectorProjection_rank_lt hRR hRP hPR hne
    obtain ⟨sectors, hs, hsum⟩ := ih R.rank hlt R (sub_mem hmem hQ.1.mem)
      (by simp only [R, Matrix.conjTranspose_sub, hself, hQ.1.selfadjoint])
      hRR (fun X hX => (hcentral X hX).sub_left (hQ.1.central X hX)) rfl
    have hnew : Q ∉ sectors := by
      intro h
      have hq := (hs Q h).2
      rw [hQR] at hq
      exact hQ.1.nonzero hq.symm
    refine ⟨insert Q sectors, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hQ, hQP⟩
      · obtain ⟨ht, hTR⟩ := hs T hT
        refine ⟨ht, ?_⟩
        calc
          T * P = (T * R) * P := by rw [hTR]
          _ = T := by rw [mul_assoc, hRP, hTR]
    · rw [Finset.sum_insert hnew, hsum]
      dsimp only [R]
      abel

/-- Every parent has a finite complete sector resolution. The membership
condition gives exhaustiveness independently of diagonal plaquettes. -/
theorem stationaryGramSectorResolution (V : BoundaryMatrix) :
    ∃ sectors : Finset BoundaryDefect,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P * Q = 0) := by
  classical
  let A := stationaryGramSectorAlgebra V
  obtain ⟨sectors, hs, hsum⟩ := centralProjection_decomposes A 1 A.one_mem
    Matrix.conjTranspose_one (by simp) (fun X _ => Commute.one_left X)
  refine ⟨sectors, ?_, hsum, fun P hP Q hQ hne =>
    distinctMinimalCentralSectors_mul_zero (hs P hP).1 (hs Q hQ).1 hne⟩
  intro P
  refine ⟨fun h => (hs P h).1, fun h => ?_⟩
  by_contra hn
  have hzero : (∑ Q ∈ sectors, P * Q) = 0 := by
    apply Finset.sum_eq_zero
    intro Q hQ
    exact distinctMinimalCentralSectors_mul_zero h (hs Q hQ).1 (by
      intro he
      apply hn
      exact he.symm ▸ hQ)
  rw [← Finset.mul_sum, hsum, mul_one] at hzero
  exact h.1.nonzero hzero

theorem stationaryGram_retainedSector_exists_iff (V : BoundaryMatrix) :
    (∃ P, IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P ∧
      ∃ p, P * stationaryOrientedDefect V p ≠ 0) ↔
      ∃ p, stationaryOrientedDefect V p ≠ 0 := by
  constructor
  · rintro ⟨P, _, p, hp⟩
    exact ⟨p, fun hz => hp (by rw [hz, mul_zero])⟩
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, hsum, _⟩ := stationaryGramSectorResolution V
    by_contra! h
    have hz : (∑ P ∈ s, P * stationaryOrientedDefect V p) = 0 :=
      Finset.sum_eq_zero (fun P hP => h P ((hs P).1 hP) p)
    rw [← Finset.sum_mul, hsum, one_mul] at hz
    exact hp hz

end CentralSectorResolution

/-- In the diagonal case the array used for enumeration consists of the
actual left and right Gram entries and the actual relative plaquette phases. -/
def stationaryGramDiagonalTest (V : BoundaryMatrix) :
    StationaryGramGenerator → (Fin 4 × Fin 4) → ℂ
  | .inl p, a => stationaryFaceGram V p a.1 a.1
  | .inr (.inl p), a => stationaryFaceGram V p a.2 a.2
  | .inr (.inr p), a =>
      stationaryPauliParentPlaquette V p a.1 a.1 *
        star (stationaryPauliParentPlaquette V p a.2 a.2)

theorem stationaryFaceGram_diagonal (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (p : Fin 6) (hW : stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a)) :
    stationaryFaceGram V p = Matrix.diagonal (fun a => stationaryFaceGram V p a a) := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp
  · rw [Matrix.diagonal_apply_ne _ hab, stationaryFaceGram_formula V hV p]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hab,
      Matrix.conjTranspose_apply]
    have hz := congrArg (fun W : BoundaryMatrix => W a b) hW
    have hz' := congrArg (fun W : BoundaryMatrix => W b a) hW
    simp only [Matrix.diagonal_apply_ne _ hab] at hz
    simp only [Matrix.diagonal_apply_ne _ (Ne.symm hab)] at hz'
    simp [hz, hz']

theorem stationaryGramAction_diagonal (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (g : StationaryGramGenerator) :
    stationaryGramAction V g = Matrix.diagonal (stationaryGramDiagonalTest V g) := by
  have hone : (1 : BoundaryMatrix) = Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) :=
    Matrix.diagonal_one'.symm
  rcases g with p | p | p
  · change twoSided (stationaryFaceGram V p) 1 = _
    conv_lhs => rw [stationaryFaceGram_diagonal V hV p (hW p), hone]
    rw [twoSided, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
    simp [stationaryGramDiagonalTest]
  · change twoSided 1 (stationaryFaceGram V p) = _
    conv_lhs => rw [stationaryFaceGram_diagonal V hV p (hW p), hone]
    rw [twoSided, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
    simp [stationaryGramDiagonalTest]
  · change barredUnitary (stationaryPauliParentPlaquette V p) = _
    conv_lhs => rw [hW p]
    simp [barredUnitary, twoSided, Matrix.diagonal_conjTranspose, Matrix.diagonal_transpose,
      Matrix.diagonal_kronecker_diagonal, stationaryGramDiagonalTest]

theorem stationaryGramSectorAlgebra_diagonal (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a)) :
    stationaryGramSectorAlgebra V = diagonalTestAlgebra (stationaryGramDiagonalTest V) := by
  simp only [stationaryGramSectorAlgebra, diagonalTestAlgebra]
  exact congrArg (fun f : StationaryGramGenerator → BoundaryDefect =>
    StarAlgebra.adjoin ℂ (Set.range f)) (funext (stationaryGramAction_diagonal V hV hW))

def stationaryGramDiagonalSector (V : BoundaryMatrix) (a : Fin 4 × Fin 4) : BoundaryDefect :=
  diagonalJointSector (stationaryGramDiagonalTest V) a

/-- The simple action on a diagonal sector is scalar. Its represented
multiplicity is the rank of the joint projector. -/
theorem stationaryGramDiagonalSector_action (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (a : Fin 4 × Fin 4) (T : BoundaryDefect) (hT : T ∈ stationaryGramSectorAlgebra V) :
    stationaryGramDiagonalSector V a * T = T a a • stationaryGramDiagonalSector V a := by
  classical
  rw [stationaryGramSectorAlgebra_diagonal V hV hW] at hT
  obtain ⟨d, rfl, hclass⟩ := diagonalTestAlgebra_entries _ hT
  rw [stationaryGramDiagonalSector, diagonalJointSector, Matrix.diagonal_mul_diagonal',
    Matrix.diagonal_apply_eq, ← Matrix.diagonal_smul]
  congr 1
  funext b
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simpa only [one_mul, mul_one] using hclass b a h
  · simp only [zero_mul, mul_zero]

private theorem diagonalClass_defectBlock
    (f : StationaryGramGenerator → (Fin 4 × Fin 4) → ℂ)
    (a : Fin 4 × Fin 4) (g : StationaryGramGenerator) :
    diagonalJointSector f a * (Matrix.diagonal (f g) - 1) =
      (f g a - 1) • diagonalJointSector f a := by
  classical
  rw [diagonalJointSector, ← Matrix.diagonal_one' (n := Fin 4 × Fin 4) (α := ℂ),
    Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_smul]
  congr 1
  funext b
  simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp only [one_mul, mul_one, h g]
  · simp only [zero_mul, mul_zero]

theorem stationaryGramDiagonalDefectBlock (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (a : Fin 4 × Fin 4) (p : Fin 6) :
    stationaryGramDiagonalSector V a * stationaryOrientedDefect V p =
      (stationaryGramDiagonalTest V (.inr (.inr p)) a - 1) • stationaryGramDiagonalSector V a := by
  let g : StationaryGramGenerator := .inr (.inr p)
  have hD : stationaryOrientedDefect V p = Matrix.diagonal (stationaryGramDiagonalTest V g) - 1 :=
    congrArg (fun A : BoundaryDefect => A - 1) (stationaryGramAction_diagonal V hV hW g)
  calc
    _ = stationaryGramDiagonalSector V a * (Matrix.diagonal (stationaryGramDiagonalTest V g) - 1) :=
      congrArg (fun A : BoundaryDefect => stationaryGramDiagonalSector V a * A) hD
    _ = _ := diagonalClass_defectBlock (stationaryGramDiagonalTest V) a g

def stationaryGramDiagonalDefectSectors (V : BoundaryMatrix) : Finset BoundaryDefect := by
  classical
  exact (Finset.univ.filter (fun a : Fin 4 × Fin 4 =>
    ∃ p : Fin 6, stationaryGramDiagonalTest V (.inr (.inr p)) a ≠ 1)).image
      (stationaryGramDiagonalSector V)

/-- Exhaustive enumeration for every diagonal stationary parent, including
degeneracies. Each distinct projector appears once in the finite set. -/
theorem stationaryGramDiagonalDefectSectors_exhaustive (V : BoundaryMatrix)
    (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (P : BoundaryDefect) :
    P ∈ stationaryGramDiagonalDefectSectors V ↔
      IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra V) P ∧
        ∃ p, P * stationaryOrientedDefect V p ≠ 0 := by
  classical
  have hretained (a : Fin 4 × Fin 4) :
      (∃ p, stationaryGramDiagonalSector V a * stationaryOrientedDefect V p ≠ 0) ↔
        ∃ p, stationaryGramDiagonalTest V (.inr (.inr p)) a ≠ 1 := by
    simp only [stationaryGramDiagonalDefectBlock V hV hW]
    have hne := (diagonalJointSector_isCentral (stationaryGramDiagonalTest V) a).nonzero
    simp [stationaryGramDiagonalSector, smul_eq_zero, hne, sub_eq_zero]
  rw [stationaryGramSectorAlgebra_diagonal V hV hW, diagonalTestMinimalSector_iff]
  simp only [stationaryGramDiagonalDefectSectors, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, (hretained a).2 ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, (hretained a).1 ha, rfl⟩

theorem stationaryGramDiagonalSpectrum (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hW : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (a : Fin 4 × Fin 4) :
    stationaryGeneralSectorSpatialQuadratic V (stationaryGramDiagonalSector V a) =
      Matrix.diagonal (fun i : Fin 3 =>
        ((∑ p : Fin 6, Complex.normSq (stationaryGramDiagonalTest V (.inr (.inr p)) a - 1)) : ℂ) *
          diagonalSectorIncidence (stationaryGramDiagonalTest V) a i.succ) := by
  classical
  let f := stationaryGramDiagonalTest V
  let P := stationaryGramDiagonalSector V a
  let c (p : Fin 6) := f (.inr (.inr p)) a - 1
  let S (p : Fin 6) := P * stationaryOrientedDefect V p
  have hP := diagonalJointSector_isCentral f a
  have hSS (p : Fin 6) : S p * (S p)ᴴ = (Complex.normSq (c p) : ℂ) • P := by
    have hS : S p = c p • P := stationaryGramDiagonalDefectBlock V hV hW a p
    rw [hS, Matrix.conjTranspose_smul, show Pᴴ = P from hP.selfadjoint,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, show P * P = P from hP.idempotent,
      Complex.normSq_eq_conj_mul_self, mul_comm (c p)]
    rfl
  have count (m : Fin 4 → Prop) :
      (∑ b : Fin 4, if m b then (1 : ℂ) else 0) = ↑(Finset.univ.filter m).card := by
    rw [← Finset.sum_filter]
    simp
  have hpoint (p : Fin 6) (i j : Fin 4) :
      (∑ b : Fin 4 × Fin 4,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i j =
        (Complex.normSq (c p) : ℂ) *
          (if i = j then (diagonalSectorIncidence f a i : ℂ) else 0) := by
    rw [Finset.sum_add_distrib, Matrix.add_apply, matrixUnit_rightGram_eq,
      matrixUnit_leftGram_eq, hSS p]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    by_cases hij : i = j
    · subst j
      simp only [P, stationaryGramDiagonalSector, diagonalJointSector,
        Matrix.diagonal_apply_eq, diagonalSectorIncidence, ite_true, Nat.cast_add]
      rw [count (fun x => ∀ g, f g (x, i) = f g a), count (fun x => ∀ g, f g (i, x) = f g a)]
      exact add_comm _ _
    · simp [P, stationaryGramDiagonalSector, diagonalJointSector, hij, Ne.symm hij]
  ext i j
  calc
    _ = ∑ p : Fin 6, (∑ b : Fin 4 × Fin 4,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i.succ j.succ := by
      simp only [stationaryGeneralSectorSpatialQuadratic, stationarySpatialRestriction,
        quadraticDefectMatrix, Fintype.sum_prod_type,
        Matrix.sum_apply, stationaryGeneralSectorDefectSample, standardBoundaryMatrixUnit, E, S, P]
    _ = _ := by
      simp_rw [hpoint]
      by_cases h : i = j
      · subst j
        simp [c, f, ← Finset.sum_mul]
      · simp [h]








end
end BoundaryV2
