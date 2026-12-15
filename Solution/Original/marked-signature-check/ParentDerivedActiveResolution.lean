module
public import ParentDerivedRepresentationTypes
public import ParentDerivedReduction
@[expose] public section

/-! The full represented defect bimodule algebra.
The sector set is unique. Its active part and represented size are outputs
of the actual parent, never an independently supplied pattern or spectrum. -/
namespace ParentDerivedActiveResolution
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedGeneral
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

def sectors (V : U4) : Finset EndM := (actual_sector_resolution V).choose

theorem mem_sectors (V : U4) (P : EndM) :
    P ∈ sectors V ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P :=
  (actual_sector_resolution V).choose_spec.1 P

theorem sum_sectors (V : U4) : (∑ P ∈ sectors V, P) = 1 :=
  (actual_sector_resolution V).choose_spec.2.1

theorem orthogonal (V : U4) {P Q : EndM} (hp : P ∈ sectors V)
    (hq : Q ∈ sectors V) (hne : P ≠ Q) : P*Q=0 :=
  (actual_sector_resolution V).choose_spec.2.2 P hp Q hq hne

theorem unique (V : U4) (s : Finset EndM)
    (hs : ∀ P, P ∈ s ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) :
    s = sectors V := Finset.ext fun P => (hs P).trans (mem_sectors V P).symm

def activeSectors (V : U4) : Finset EndM := by
  classical
  exact (sectors V).filter (Active V)

theorem mem_active (V : U4) (P : EndM) : P ∈ activeSectors V ↔ Active V P := by
  classical
  simp only [activeSectors,Finset.mem_filter,mem_sectors]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def activeSupport (V : U4) : EndM := ∑ P ∈ activeSectors V, P

theorem support_mem (V : U4) : activeSupport V ∈ centre V := by
  apply Submodule.sum_mem
  intro P hp
  exact ((projection_iff V P).mpr ((mem_active V P).mp hp).1.1).1

theorem support_selfadj (V : U4) : (activeSupport V)ᴴ = activeSupport V := by
  unfold activeSupport
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun P hp => ((mem_active V P).mp hp).1.1.selfadjoint

theorem select (V : U4) (P : EndM) (hp : P ∈ sectors V) :
    activeSupport V * P = @ite EndM (Active V P) (Classical.propDecidable _) P 0 := by
  classical
  rw [activeSupport,Finset.sum_mul]
  by_cases h : Active V P
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single_of_mem P ((mem_active V P).mpr h)]
    · exact ((mem_sectors V P).mp hp).1.idempotent
    · intro Q hq hne
      exact orthogonal V ((mem_sectors V Q).mpr ((mem_active V Q).mp hq).1) hp hne
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro Q hq
    apply orthogonal V ((mem_sectors V Q).mpr ((mem_active V Q).mp hq).1) hp
    intro he
    exact h (he ▸ (mem_active V Q).mp hq)

theorem support_idem (V : U4) : activeSupport V * activeSupport V = activeSupport V := by
  classical
  conv_lhs => rhs; unfold activeSupport
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hp
  rw [select V P ((mem_sectors V P).mpr ((mem_active V P).mp hp).1),
    ite_eq_left ((mem_active V P).mp hp)]

theorem reconstruction (V : U4) (p : Face) :
    (∑ P ∈ activeSectors V, P * faceD V p) = faceD V p := by
  classical
  have ha : (∑ P ∈ sectors V, P * faceD V p) = faceD V p := by
    rw [← Finset.sum_mul,sum_sectors,one_mul]
  rw [activeSectors,Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) ha
  intro P hp
  by_cases h : Active V P
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    symm
    by_contra hd
    exact h ⟨(mem_sectors V P).mp hp,p,hd⟩

theorem support_defect (V : U4) (p : Face) :
    activeSupport V * faceD V p = faceD V p ∧
      faceD V p * activeSupport V = faceD V p := by
  have h : activeSupport V * faceD V p = faceD V p := by
    rw [activeSupport,Finset.sum_mul,reconstruction]
  exact ⟨h,((exact_centre V _).mp (support_mem V)).2 _ (faceD_mem V p) |>.eq.symm.trans h⟩

theorem supported_type (V : U4) (P : EndM) :
    P ∈ activeSectors V ↔
      IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
      activeSupport V * P = P := by
  classical
  rw [mem_active]
  constructor
  · intro hp
    exact ⟨hp.1,by rw [select V P ((mem_sectors V P).mpr hp.1),ite_eq_left hp]⟩
  · rintro ⟨hp,hs⟩
    by_contra hn
    rw [select V P ((mem_sectors V P).mpr hp),ite_eq_right hn] at hs
    exact hp.1.nonzero hs.symm

theorem active_dimension (V : U4) :
    (activeSupport V).rank =
      ∑ P ∈ activeSectors V, degree V P * multiplicity V P := by
  have h := congrArg Matrix.trace (show activeSupport V = ∑ P ∈ activeSectors V, P from rfl)
  rw [idempotent_trace_rank (support_idem V),Matrix.trace_sum] at h
  have hh (P : EndM) (hp : P ∈ activeSectors V) :
      Matrix.trace P = ((degree V P * multiplicity V P : ℕ) : ℂ) := by
    have hP := ((mem_active V P).mp hp).1
    rw [idempotent_trace_rank hP.1.idempotent,
      ((determined hP _ _).mpr ⟨rfl,rfl⟩).2.2.1]
  rw [Finset.sum_congr rfl hh] at h
  exact_mod_cast h

theorem active_count (V : U4) :
    (activeSectors V).card =
      Module.finrank ℂ ((centre V).map (evaluateDefects V)) := by
  have he : {P | Active V P} = (activeSectors V : Set EndM) :=
    Set.ext fun P => (mem_active V P).symm
  have h := ParentDerivedFullRank.active_count V
  rwa [he,Set.ncard_coe_finset] at h

theorem hull_projection (V : U4) :
    ∃ T : EndM, Represents V T ∧ T ∈ centre V := by
  by_cases h0 : hull V = ⊥
  · exact ⟨0,by simp [Represents,h0],zero_mem _⟩
  by_cases h1 : hull V = ⊤
  · refine ⟨1,?_,(exact_centre V 1).mpr ⟨one_mem _,fun _ _ => Commute.one_left _⟩⟩
    simp [Represents,h1,Submodule.map_top,LinearMap.range_eq_top.mpr rowVec.surjective]
  obtain ⟨s⟩ := RestrictBimodule.actual_split V h0 h1
  have ht := represents_of_split s
  refine ⟨s.D,ht,(exact_centre V _).mpr ⟨Orientation.support_mem s h0 h1,?_⟩⟩
  apply commutes_with_algebra V s.D s.selfadj
  · intro p q x y
    rcases proper_corner V h0 h1 p q x y with hz|hi
    · rw [hz]; exact Commute.zero_right _
    · rw [hi]; exact Commute.one_right _
  · intro p
    obtain ⟨hl,hr⟩ := defect_supported ht p.val.1 p.val.2
    have hc : Commute s.D (defect V p.val.1 p.val.2) := hl.trans hr.symm
    simpa only [defect,sub_add_cancel] using hc.add_right (Commute.one_right s.D)

theorem active_inside {V : U4} {T P : EndM} (ht : Represents V T)
    (hc : T ∈ centre V) (hp : Active V P) : T*P=P ∧ P*T=P := by
  obtain ⟨hm,hcom⟩ := (exact_centre V T).mp hc
  have hPT := (hp.1.1.central T hm).eq
  have hn : P*T ≠ 0 := by
    obtain ⟨p,hpD⟩ := hp.2
    intro hz
    apply hpD
    change P * defect V p.val.1 p.val.2 = 0
    rw [← (defect_supported ht p.val.1 p.val.2).1,← mul_assoc,hz,zero_mul]
  have hQ : IsCentralSectorProjection (actualSectorAlgebra V) (P*T) := by
    refine ⟨mul_mem hp.1.1.mem hm,?_,?_,hn,?_⟩
    · rw [Matrix.conjTranspose_mul,ht.1,hp.1.1.selfadjoint,← hPT]
    · calc
        (P*T)*(P*T) = P*(T*P)*T := by simp only [mul_assoc]
        _ = P*(P*T)*T := by rw [← hPT]
        _ = P*T := by rw [← mul_assoc P P T,hp.1.1.idempotent,mul_assoc,ht.2.1]
    · intro X hx
      exact (hp.1.1.central X hx).mul_left (hcom X hx)
  have hle : (P*T)*P=P*T := by rw [mul_assoc,← hPT,← mul_assoc,hp.1.1.idempotent]
  have he := hp.1.2 (P*T) hQ hle
  exact ⟨hPT.symm.trans he,he⟩

theorem support_inside_hull (V : U4) :
    ∃ T : EndM, Represents V T ∧ T ∈ centre V ∧
      T * activeSupport V = activeSupport V ∧ activeSupport V * T = activeSupport V := by
  obtain ⟨T,ht,hc⟩ := hull_projection V
  refine ⟨T,ht,hc,?_,?_⟩
  · rw [activeSupport,Finset.mul_sum]
    exact Finset.sum_congr rfl fun P hp => (active_inside ht hc ((mem_active V P).mp hp)).1
  · rw [activeSupport,Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hp => (active_inside ht hc ((mem_active V P).mp hp)).2






end
end ParentDerivedActiveResolution
