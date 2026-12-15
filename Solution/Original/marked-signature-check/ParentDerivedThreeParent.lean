module
public import ParentDerivedCycle
public import ParentDerivedTypeSupport
public import ParentDerivedCovariance
@[expose] public section
/-! An exact parent witness. The six ordered face directions follow
from its four Pauli children. Only the parent matrix is supplied. -/
namespace ParentDerivedThree
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def u : B := !![2/3,(2+Complex.I)/3;(-2+Complex.I)/3,2/3]

theorem hu : IsMatrixUnitary u := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [u,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

def V : U4 := parent hu hu
abbrev B0 := actualSectorAlgebra V
def b (i : F) : B := ![(1:B),
    ((49:ℂ)/81) • (1:B) + (Complex.I*32/81) • pauli 2 + (Complex.I*56/81) • pauli 3,
    ((49:ℂ)/81) • (1:B) + (Complex.I*64/81) • pauli 1 - (Complex.I*8/81) • pauli 3,
    (1:B)] i

theorem faces (d : F) : smallFace u d = b d := by
  fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [smallFace,matrixPlaquette,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> norm_num [b,u,pauli,Matrix.one_apply,Complex.div_re,Complex.div_im,
      Complex.normSq_apply]

theorem base (d : F) : plaquette V 0 d = blocks (b d) (b d) := by
  rw [V,blocks_face,faces]

theorem cosines (d : F) : HasCos (b d) (![1,49/81,49/81,1] d) := by
  fin_cases d <;> constructor
  all_goals first
    | (apply Complex.ext <;> norm_num [b,pauli,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply,
         Complex.div_re,Complex.div_im,Complex.normSq_apply])
    | (ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [b,pauli,Matrix.one_apply,Complex.div_re,Complex.div_im,Complex.normSq_apply])

theorem scalar_gram (p : Face) : Scalar (faceLeftGram V p) := by
  rw [actual_face_leftGram,translate_scalar]
  exact (blocks_test (base _) (cosines _) (cosines _)).mpr rfl

theorem induced : B0 =
    StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (W V p)) := by
  let A := StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (W V p))
  apply le_antisymm
  · change actualSectorAlgebra V ≤ A
    rw [← quadratic_eq_actual]
    apply StarAlgebra.adjoin_le
    rintro Y ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩)
    · obtain ⟨z,hz⟩ := scalar_gram p
      rw [hz,show twoSided (z • (1:M)) (1:M) = z • (1:EndM) by
        simp [twoSided,Matrix.smul_kronecker]]
      exact A.smul_mem A.one_mem z
    · obtain ⟨z,hz⟩ := scalar_gram p
      rw [hz,show twoSided (1:M) (z • (1:M)) = z • (1:EndM) by
        simp [twoSided,Matrix.kronecker_smul]]
      exact A.smul_mem A.one_mem z
    · exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨p,rfl⟩
  · apply StarAlgebra.adjoin_le
    rintro Y ⟨p,rfl⟩
    exact w_mem V p




end
end ParentDerivedThree

