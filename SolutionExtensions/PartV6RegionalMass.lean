module
public import PartVMomentumSourceMatch
public import PartVRegionalResponse
public import ChallengeIV.IV3Mass
@[expose] public section

/-! V.6(iii)(a). The regional mass operator is the finite sum of the
existing positive quadratic square roots in their occurrence representations.
The embeddings are the occurrence maps quantified in the solution; neither
a mass table nor an extra scale nor conservation is supplied as input. -/
namespace PartV6RegionalMass
open BoundaryV2 ChallengeIV PartVMomentumSourceMatch PartVRegionalCount
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {i a kappa : Type*} [Fintype i] [DecidableEq i]
  [Fintype a] [Fintype kappa] [DecidableEq kappa]

theorem actualRest_positive (V : U4) (P : EndM) :
    (actualRest V P).PosSemidef := by
  have hd : (Matrix.diagonal (fun g =>
      (Real.sqrt ((spatialQuadratic_pos V P).isHermitian.eigenvalues g):ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun g => by exact_mod_cast Real.sqrt_nonneg _)
  simpa only [actualRest,spectralRestMomentum,adjointAction,
    Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same
      ((spatialQuadratic_pos V P).isHermitian.eigenvectorUnitary : Operator (Fin 3))ᴴ

def representedMass (J : Matrix kappa (Fin 3) ℂ) (V : U4) (P : EndM) : Operator kappa :=
  J*actualRest V P*Jᴴ

omit [Fintype kappa] [DecidableEq kappa] in
theorem representedMass_spectral (J : Matrix kappa (Fin 3) ℂ) (V : U4) (P : EndM) :
    representedMass J V P=
      ∑ lambda∈Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
        (Real.sqrt lambda:ℂ) •
          (J*hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lambda*Jᴴ) := by
  classical
  simp only [representedMass,actualRest_spectral,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype kappa] [DecidableEq kappa] in
theorem representedMass_positive (J : Matrix kappa (Fin 3) ℂ) (V : U4) (P : EndM) :
    (representedMass J V P).PosSemidef := by
  simpa only [representedMass,Matrix.conjTranspose_conjTranspose] using
    (actualRest_positive V P).conjTranspose_mul_mul_same Jᴴ

def massField (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (eta : i) : Operator kappa :=
  ∑ b,representedMass (J eta b) (V eta b) (P eta b)

omit [Fintype i] [DecidableEq i] [Fintype kappa] [DecidableEq kappa] in
theorem massField_positive (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (eta : i) :
    (massField J V P eta).PosSemidef :=
  Matrix.posSemidef_sum _ (fun b _ => representedMass_positive (J eta b) (V eta b) (P eta b))

def regionalMass (x : i → EventPoint) (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (M : Set EventPoint) : Operator (i × kappa) :=
  regional x (massField J V P) M

theorem regionalMass_positive (x : i → EventPoint) (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (M : Set EventPoint) :
    (regionalMass x J V P M).PosSemidef :=
  regional_positive _ _ (massField_positive J V P) _

theorem massValue_nonnegative (R : Operator (i × kappa)) (hR : R.PosSemidef)
    (x : i → EventPoint) (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (M : Set EventPoint) :
    0≤(R*regionalMass x J V P M).trace :=
  positive_pairing _ _ hR (regionalMass_positive x J V P M)

theorem massValue_additive (R : Operator (i × kappa))
    (x : i → EventPoint) (J : i → a → Matrix kappa (Fin 3) ℂ)
    (V : i → a → U4) (P : i → a → EndM) (M N : Set EventPoint)
    (h : Disjoint M N) :
    (R*regionalMass x J V P (M∪N)).trace=
      (R*regionalMass x J V P M).trace+(R*regionalMass x J V P N).trace :=
  value_additive _ _ _ _ _ h

theorem massValue_update (R U : Operator (i × kappa))
    (xm xp : i → EventPoint) (Jm Jp : i → a → Matrix kappa (Fin 3) ℂ)
    (Vm Vp : i → a → U4) (Pm Pp : i → a → EndM) (M : Set EventPoint) :
    (adjointAction U R*regionalMass xp Jp Vp Pp M).trace-
        (R*regionalMass xm Jm Vm Pm M).trace=
      (R*(adjointAction Uᴴ (regionalMass xp Jp Vp Pp M)-regionalMass xm Jm Vm Pm M)).trace :=
  PartVRegionalResponse.observable_change _ _ _ _

/-- The conditional mass query is exactly the normalized selected trace;
the mass operator commutes with event selection, as proved in V.4. -/
theorem conditional_point_mass (R : Operator (i × kappa)) (x : i → EventPoint)
    (J : i → a → Matrix kappa (Fin 3) ℂ) (V : i → a → U4)
    (P : i → a → EndM) (p : EventPoint) :
    let E := eventProjector x {p} ⊗ₖ (1:Operator kappa)
    (R*(E*recordOperator (massField J V P))).trace/(R*E).trace=
      (R*regionalMass x J V P {p}).trace/(R*E).trace := by
  dsimp only
  rw [← regional_as_event_selection]
  rfl

local instance sourceCopyEq (m : ℕ) : DecidableEq (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

theorem generated_mass_nonnegative (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (mu : Fin 4) (x : Word L → EventPoint)
    (J : Word L → a → Matrix (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) (Fin 3) ℂ)
    (V : Word L → a → U4) (P : Word L → a → EndM) (M : Set EventPoint) :
    0≤(PartVRegionalResponse.incomingSource W k j L m mu*regionalMass x J V P M).trace :=
  massValue_nonnegative _ (PartVRegionalResponse.incomingSource_positive W k j L m mu) _ _ _ _ _

theorem generated_mass_update (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (mu : Fin 4) (xm xp : Word L → EventPoint)
    (Jm Jp : Word L → a → Matrix (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) (Fin 3) ℂ)
    (Vm Vp : Word L → a → U4) (Pm Pp : Word L → a → EndM) (M : Set EventPoint) :
    let R := PartVRegionalResponse.incomingSource W k j L m mu
    let U : Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
      PartVRegionalResponse.childComparison W k j L m mu
    (adjointAction U R*regionalMass xp Jp Vp Pp M).trace-
        (R*regionalMass xm Jm Vm Pm M).trace=
      (R*(adjointAction Uᴴ (regionalMass xp Jp Vp Pp M)-regionalMass xm Jm Vm Pm M)).trace :=
  massValue_update _ _ _ _ _ _ _ _ _ _ _

end
end PartV6RegionalMass
