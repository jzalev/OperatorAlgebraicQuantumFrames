module
public import ParentDerivedFullWords
@[expose] public section

/-!
The centre for one parent, obtained by a finite span and the kernel of
a linear map. The commutant test applies to every matrix, so both
orientations of the generator actions are included.
-/
namespace ParentDerivedFullCommutant
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCarrier ParentDerivedFullWords ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

def generator (V : U4) (p : Face) (i : Fin 3) : EndM :=
  if i = 0 then twoSided (faceLeftGram V p) 1
  else if i = 1 then twoSided 1 (faceLeftGram V p)
  else barredUnitary (W V p)

def letter (V : U4) (p : Face) (i : Fin 3) (adj : Bool) : EndM :=
  if adj then (generator V p i)ᴴ else generator V p i

theorem letter_iff (V : U4) (Y : EndM) :
    Y ∈ letters V ↔ ∃ p i adj, Y = letter V p i adj := by
  constructor
  · rintro (h|⟨T,h,rfl⟩)
    · rcases h with ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩)
      · exact ⟨p,0,false,rfl⟩
      · exact ⟨p,1,false,rfl⟩
      · exact ⟨p,2,false,rfl⟩
    · rcases h with ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩)
      · exact ⟨p,0,true,rfl⟩
      · exact ⟨p,1,true,rfl⟩
      · exact ⟨p,2,true,rfl⟩
  · rintro ⟨p,i,adj,rfl⟩
    have hg : generator V p i ∈ generators V := by
      fin_cases i
      · exact Or.inl (Or.inl ⟨p,rfl⟩)
      · exact Or.inl (Or.inr ⟨p,rfl⟩)
      · exact Or.inr ⟨p,rfl⟩
    cases adj
    · exact Or.inl hg
    · exact Or.inr ⟨_,hg,rfl⟩

def commutators (V : U4) : EndM →ₗ[ℂ] (Face → Fin 3 → Bool → EndM) where
  toFun X p i adj := X * letter V p i adj - letter V p i adj * X
  map_add' X Y := by
    funext p i adj
    simp only [Pi.add_apply,add_mul,mul_add]
    abel
  map_smul' z X := by
    funext p i adj
    simp only [RingHom.id_apply,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem finite_test (V : U4) (X : EndM) :
    X ∈ LinearMap.ker (commutators V) ↔ ∀ Y ∈ letters V, Commute X Y := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h Y hy
    obtain ⟨p,i,adj,rfl⟩ := (letter_iff V Y).mp hy
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun h p) i) adj)
  · intro h
    funext p i adj
    exact sub_eq_zero.mpr (h _ ((letter_iff V _).mpr ⟨p,i,adj,rfl⟩)).eq

theorem commutant (V : U4) (X : EndM) :
    X ∈ LinearMap.ker (commutators V) ↔ ∀ Y ∈ actualSectorAlgebra V, Commute X Y := by
  rw [finite_test]
  constructor
  · intro h Y hy
    rw [← quadratic_eq_actual] at hy
    change Y ∈ StarAlgebra.adjoin ℂ (generators V) at hy
    have hem : Commute X Y ∧ Commute X Yᴴ := by
      induction hy using StarAlgebra.adjoin_induction with
      | mem S hs => exact ⟨h _ (Or.inl hs),h _ (Or.inr ⟨S,hs,rfl⟩)⟩
      | algebraMap z =>
        rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
        exact ⟨(Commute.one_right X).smul_right _,(Commute.one_right X).smul_right _⟩
      | add S T _ _ hS hT =>
        rw [Matrix.conjTranspose_add]
        exact ⟨hS.1.add_right hT.1,hS.2.add_right hT.2⟩
      | mul S T _ _ hS hT =>
        rw [Matrix.conjTranspose_mul]
        exact ⟨hS.1.mul_right hT.1,hT.2.mul_right hS.2⟩
      | star S _ hS =>
        rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
        exact hS.symm
    exact hem.1
  · exact fun h Y hy => h _ (letter_mem V Y hy)

def centre (V : U4) : Submodule ℂ EndM :=
  words V onAlgebra 1 255 ⊓ LinearMap.ker (commutators V)

theorem exact_centre (V : U4) (X : EndM) :
    X ∈ centre V ↔ X ∈ actualSectorAlgebra V ∧
      ∀ Y ∈ actualSectorAlgebra V, Commute X Y := by
  rw [centre,Submodule.mem_inf,algebra_bound,commutant]

def projection (V : U4) (P : EndM) : Prop :=
  P ∈ centre V ∧ Pᴴ = P ∧ P * P = P ∧ P ≠ 0

theorem projection_iff (V : U4) (P : EndM) :
    projection V P ↔ IsCentralSectorProjection (actualSectorAlgebra V) P := by
  rw [projection,exact_centre]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.2.2.1,h.2.2.2,h.1.2⟩,
    fun h => ⟨⟨h.mem,h.central⟩,h.selfadjoint,h.idempotent,h.nonzero⟩⟩

theorem active_iff (V : U4) (P : EndM) :
    Active V P ↔ projection V P ∧
      (∀ Q, projection V Q → Q * P = Q → Q = P) ∧
      ∃ p : Face, P * faceD V p ≠ 0 := by
  simp only [Active,IsMinimalCentralSectorProjection,projection_iff,and_assoc]




end
end ParentDerivedFullCommutant

