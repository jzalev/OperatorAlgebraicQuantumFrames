module
public import R1672Connections
public import ChallengeIV.IV1Fixed
public import DefectDimension
@[expose] public section

/-!
The connecting maps between the joint spectral spaces are the actual defect maps, restricted to
the generated defect bimodule. Every image lies there by the defining
span and closure. Recording a restricted state is still faithful.
-/
namespace R1672ActualActions
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def E (V : U4) : Submodule ℂ M := completeDefectBimodule (allDefects V)

theorem image_mem (V : U4) (μ ν : Fin 4) (X : M) :
    act (defect V μ ν) X ∈ E V :=
  defectSeed_le_completeDefectBimodule (allDefects V)
    (Submodule.subset_span ⟨(μ,ν),X,rfl⟩)

def asLinear (S : EndM) : M →ₗ[ℂ] M :=
  ActualJointSpectrum.rowVec.symm.toLinearMap.comp
    (S.mulVecLin.comp ActualJointSpectrum.rowVec.toLinearMap)

theorem asLinear_apply (S : EndM) (X : M) : asLinear S X = act S X := rfl

/-- Work with an arbitrary map first so its restriction does not require
unfolding a parent, its four endpoints, or the generated ternary hull. -/
def onSubspace (H : Submodule ℂ M) (S : EndM) (h : ∀ X : M, act S X ∈ H) :
    H →ₗ[ℂ] H :=
  ((asLinear S).codRestrict H (fun X => (asLinear_apply S X).symm ▸ h X)).domRestrict H

theorem onSubspace_apply (H : Submodule ℂ M) (S : EndM) (h : ∀ X : M, act S X ∈ H)
    (X : H) : ((onSubspace H S h) X : M) = act S (X : M) :=
  asLinear_apply S X

def restricted (V : U4) (μ ν : Fin 4) : E V →ₗ[ℂ] E V :=
  onSubspace (E V) (defect V μ ν) (image_mem V μ ν)

theorem restricted_apply (V : U4) (μ ν : Fin 4) (X : E V) :
    ((restricted V μ ν) X : M) = act (defect V μ ν) (X : M) :=
  onSubspace_apply (E V) (defect V μ ν) (image_mem V μ ν) X

theorem restricted_action (V : U4) (μ ν : Fin 4) (X : E V) :
    ((restricted V μ ν) X : M) =
      adjointAction (plaquette V μ ν) (X : M) - X :=
  (restricted_apply V μ ν X).trans (defect_apply V μ ν X)

def record (V : U4) (X : E V) : ClosedBimoduleRecord.Record :=
  ClosedBimoduleRecord.record (X : M)

theorem record_faithful (V : U4) : Function.Injective (record V) := by
  intro X Y h
  apply Subtype.ext
  exact ClosedBimoduleRecord.faithful h

theorem record_recover (V : U4) (X : E V) :
    (∑ a : Fin 4, ∑ b : Fin 4, record V X a b) = (X : M) :=
  ClosedBimoduleRecord.recover X

theorem action_record_recover (V : U4) (μ ν : Fin 4) (X : E V) :
    (∑ a : Fin 4, ∑ b : Fin 4, record V ((restricted V μ ν) X) a b) =
      act (defect V μ ν) (X : M) :=
  (record_recover V (restricted V μ ν X)).trans (restricted_apply V μ ν X)








end
end R1672ActualActions
