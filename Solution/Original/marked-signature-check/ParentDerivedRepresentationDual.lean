module
public import ParentDerivedRepresentationUnits
@[expose] public section

/-! The full space of matrices on a minimal summand is transported
to the commutant in its central sector. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 12000

variable {A : StarSubalgebra ℂ EndM} {P : EndM}

abbrev Slots := Index × Index
def vectorize : EndM ≃ₗ[ℂ] ((Slots × Slots) → ℂ) where
  toFun := vec
  invFun x := fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sandwich (X Y : EndM) : EndM →ₗ[ℂ] EndM :=
  (LinearMap.mulRight ℂ Y).comp (LinearMap.mulLeft ℂ X)

theorem sandwich_apply (X Y Z : EndM) : sandwich X Y Z = X*Z*Y := rfl

theorem corner_dim (O : EndM) (ho : O*O=O) :
    Module.finrank ℂ (LinearMap.range (sandwich O O)) = O.rank ^ 2 := by
  have hm : Submodule.map vectorize.toLinearMap (LinearMap.range (sandwich O O)) =
      LinearMap.range (twoSided O O).mulVecLin := by
    ext x
    constructor
    · rintro ⟨_,⟨X,rfl⟩,rfl⟩
      refine ⟨vectorize X,?_⟩
      change vectorize (act (twoSided O O) X) = vectorize (O*X*O)
      rw [act_twoSided]
    · rintro ⟨y,rfl⟩
      obtain ⟨X,rfl⟩ := vectorize.surjective y
      refine ⟨sandwich O O X,⟨X,rfl⟩,?_⟩
      change vectorize (O*X*O) = vectorize (act (twoSided O O) X)
      rw [act_twoSided]
  rw [← vectorize.finrank_map_eq (LinearMap.range (sandwich O O)),hm]
  change (twoSided O O).rank = _
  have h := idempotent_trace_rank (show twoSided O O * twoSided O O = twoSided O O by
    rw [twoSided_mul,ho])
  rw [twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,idempotent_trace_rank ho] at h
  rw [sq]
  exact_mod_cast h.symm

namespace Units
variable (s : Units A P)

def extend : EndM →ₗ[ℂ] EndM := ∑ i : s.s, sandwich (s.U i) (s.U i)ᴴ

theorem extend_eq (X : EndM) : s.extend X = ∑ i : s.s, s.U i * X * (s.U i)ᴴ := by
  rw [extend,LinearMap.sum_apply]
  rfl

theorem evaluate (i : s.s) (X : EndM) :
    (s.U i)ᴴ * (s.extend X) * s.U i = s.O*X*s.O := by
  classical
  rw [s.extend_eq,Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [← mul_assoc,← mul_assoc,s.back,mul_assoc,s.back]
  · intro j _ hji
    rw [← mul_assoc,← mul_assoc,s.zero_cross i j (Ne.symm hji),zero_mul,zero_mul,zero_mul]
  · simp

theorem support (hp : IsMinimalCentralSectorProjection A P) (X : EndM) :
    s.extend X * P = s.extend X ∧ P * s.extend X = s.extend X := by
  have hu (i : s.s) : P*s.U i=s.U i := by
    calc
      _ = P*(i.val*s.U i) := by rw [s.left]
      _ = _ := by rw [← mul_assoc,rev (s.atom i).1.selfadjoint hp.1.selfadjoint (s.le i),s.left]
  have hv (i : s.s) : (s.U i)ᴴ*P=(s.U i)ᴴ := by
    have he := congrArg Matrix.conjTranspose (hu i)
    rwa [Matrix.conjTranspose_mul,hp.1.selfadjoint] at he
  rw [s.extend_eq,Finset.sum_mul,Finset.mul_sum]
  constructor
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,hv]
  · exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,← mul_assoc,hu]

theorem commute_unit (X : EndM) (i j : s.s) : Commute (s.extend X) (s.e i j) := by
  classical
  change s.extend X * s.e i j = s.e i j * s.extend X
  rw [s.extend_eq,Finset.sum_mul,Finset.mul_sum,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [e,mul_assoc]
      rw [← mul_assoc (s.U i)ᴴ (s.U i),s.back,s.right_adj,
          ← mul_assoc (s.U j)ᴴ (s.U j),s.back,← mul_assoc (s.U i) s.O,s.right]
    · intro k _ hkj
      simp only [e,mul_assoc]
      rw [← mul_assoc (s.U j)ᴴ (s.U k),s.zero_cross _ _ (Ne.symm hkj),zero_mul,mul_zero]
    · simp
  · intro k _ hki
    simp only [e,mul_assoc]
    rw [← mul_assoc (s.U k)ᴴ (s.U i),s.zero_cross _ _ hki,zero_mul,mul_zero,mul_zero]
  · simp

theorem in_commutant (hp : IsMinimalCentralSectorProjection A P) (X Y : EndM) (hy : Y ∈ A) :
    Commute (s.extend X) Y := by
  have hh (Z : EndM) (hz : Z ∈ block A P) : Commute (s.extend X) Z := by
    rw [← s.span hp] at hz
    induction hz using Submodule.span_induction with
    | mem Z hz =>
      obtain ⟨a,rfl⟩ := hz
      exact s.commute_unit X _ _
    | zero => exact Commute.zero_right _
    | add _ _ _ _ h k => exact h.add_right k
    | smul z _ _ h => exact h.smul_right z
  have hc := (hh (Y*P) ⟨Y,hy,rfl⟩).eq
  rw [mul_assoc Y P,(s.support hp X).2,← (hp.1.central _ hy).eq,
    ← mul_assoc,(s.support hp X).1] at hc
  exact hc

theorem recover (i : s.s) (Z : EndM) (hz : ∀ Y ∈ A, Commute Z Y) :
    s.extend ((s.U i)ᴴ * Z * s.U i) = Z * P := by
  rw [s.extend_eq]
  have hh (j : s.s) : s.U j * ((s.U i)ᴴ * Z * s.U i) * (s.U j)ᴴ = Z * j.val := by
    calc
      _ = s.e j i * Z * s.e i j := by simp only [e,mul_assoc]
      _ = Z * (s.e j i * s.e i j) := by rw [← (hz _ (s.e_mem j i)).eq,mul_assoc]
      _ = _ := by
        classical
        rw [s.e_mul,ite_eq_left rfl,s.e_diag]
  simp_rw [hh,← Finset.mul_sum,s.total]

end Units

def dualBlock (V : U4) (P : EndM) : Submodule ℂ EndM :=
  (LinearMap.ker (commutators V)).map (LinearMap.mulRight ℂ P)

theorem dual_size {V : U4} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (s : Units (actualSectorAlgebra V) P) :
    Module.finrank ℂ (dualBlock V P) = s.O.rank ^ 2 := by
  let i : s.s := ⟨s.O,s.origin⟩
  rw [← corner_dim s.O s.base.1.idempotent]
  apply le_antisymm
  · refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le s.extend _)
    rintro _ ⟨Z,hz,rfl⟩
    refine ⟨(s.U i)ᴴ * Z * s.U i,⟨(s.U i)ᴴ * Z * s.U i,?_⟩,
      s.recover i Z ((commutant V Z).mp hz)⟩
    rw [sandwich_apply,← mul_assoc,← mul_assoc,s.right_adj,mul_assoc,s.right]
  · refine le_trans (Submodule.finrank_mono ?_)
      (Submodule.finrank_map_le (sandwich (s.U i)ᴴ (s.U i)) _)
    rintro _ ⟨Z,rfl⟩
    exact ⟨s.extend Z,⟨s.extend Z,(commutant V _).mpr (s.in_commutant hp Z),
      (s.support hp Z).1⟩,s.evaluate i Z⟩



end
end ParentDerivedRepresentation

