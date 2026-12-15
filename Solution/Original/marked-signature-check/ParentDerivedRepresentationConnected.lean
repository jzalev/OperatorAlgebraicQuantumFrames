module
public import ParentDerivedRepresentationLinks
@[expose] public section

/-! All minimal projections in a decomposition of the same minimal
central projection are linked inside the actual algebra. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

variable {A : StarSubalgebra ℂ EndM} {P O : EndM} {s : Finset EndM}

theorem connected (hp : IsMinimalCentralSectorProjection A P)
    (hs : ∀ Q ∈ s, Atom A Q ∧ Q*P=Q)
    (he : (∑ Q ∈ s, Q) = P)
    (ho : ∀ Q ∈ s, ∀ T ∈ s, Q ≠ T → Q*T=0)
    (hO : O ∈ s) : ∀ Q ∈ s, Related A Q O := by
  classical
  let t := s.filter fun Q => Related A Q O
  let R := ∑ Q ∈ t, Q
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have mt (Q : EndM) (hQ : Q ∈ s) : Q ∈ t ↔ Related A Q O := by
    simp [t,hQ]
  have hQt (Q : EndM) (hQ : Q ∈ t) : Q*R=Q := by
    unfold R
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem Q hQ]
    · exact (hs _ (hsub hQ)).1.1.idempotent
    · intro T hT ht
      exact ho Q (hsub hQ) T (hsub hT) (Ne.symm ht)
  have hr : Rᴴ = R := by
    unfold R
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hs _ (hsub hi)).1.1.selfadjoint
  have hrr : R*R=R := by
    change (∑ Q ∈ t, Q)*R=R
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hQt
  have hRP : R*P=R := by
    unfold R
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Q hQ => (hs _ (hsub hQ)).2
  have hn : R ≠ 0 := by
    intro hz
    have h := hQt O ((mt _ hO).mpr (refle (hs _ hO).1))
    rw [hz,mul_zero] at h
    exact (hs _ hO).1.1.nonzero h.symm
  have hh (X : EndM) (hx : X ∈ A) : X*R=R*(X*R) := by
    have hi : P*(X*R)=X*R := by
      rw [← mul_assoc,(hp.1.central _ hx).eq,mul_assoc,rev hr hp.1.selfadjoint hRP]
    apply hi.symm.trans
    conv_lhs => rw [← he]
    rw [Finset.sum_mul,show R*(X*R)=(∑ Q ∈ t, Q)*(X*R) from rfl,Finset.sum_mul]
    symm
    apply Finset.sum_subset hsub
    intro Q hQ hqt
    rw [← mul_assoc]
    unfold R
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro S hS
    by_contra hnz
    have hc := related_of_corner (hs _ hQ).1 (hs _ (hsub hS)).1 hx hnz
    exact hqt ((mt _ hQ).mpr (hc.trans ((mt _ (hsub hS)).mp hS)))
  have hc : IsCentralSectorProjection A R := by
    refine ⟨A.sum_mem fun Q hQ => (hs _ (hsub hQ)).1.1.mem,hr,hrr,hn,?_⟩
    intro X hx
    have h := congrArg Matrix.conjTranspose (hh Xᴴ (star_mem hx))
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hr,mul_assoc] at h
    exact h.trans (hh X hx).symm
  have hrp := hp.2 R hc hRP
  intro Q hQ
  apply (mt Q hQ).mp
  by_contra hqt
  have hz : Q*R=0 := by
    unfold R
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun T hT => ho Q hQ T (hsub hT) (fun h => hqt (h ▸ hT))
  rw [hrp,(hs _ hQ).2] at hz
  exact (hs _ hQ).1.1.nonzero hz

structure Units (A : StarSubalgebra ℂ EndM) (P : EndM) where
  s : Finset EndM
  O : EndM
  origin : O ∈ s
  atom : ∀ i : s, Atom A i.val
  le : ∀ i : s, i.val * P = i.val
  total : ∑ i : s, i.val = P
  orth : ∀ i j : s, i ≠ j → i.val * j.val = 0
  U : s → EndM
  mem : ∀ i, U i ∈ A
  left : ∀ i, i.val * U i = U i
  right : ∀ i, U i * O = U i
  front : ∀ i, U i * (U i)ᴴ = i.val
  back : ∀ i, (U i)ᴴ * U i = O

theorem units (hp : IsMinimalCentralSectorProjection A P) : Nonempty (Units A P) := by
  classical
  obtain ⟨t,hs,he,ho⟩ := decompose A P hp.1.mem hp.1.selfadjoint hp.1.idempotent
  obtain ⟨O,hO,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.1.nonzero)
  have h (i : t) := connected hp hs he ho hO i.val i.property
  unfold Related at h
  choose U hU using h
  refine ⟨⟨t,O,hO,fun i => (hs _ i.property).1,fun i => (hs _ i.property).2,?_,
    fun i j hne => ho _ i.property _ j.property (fun h => hne (Subtype.ext h)),
    U,fun i => (hU i).1,fun i => (hU i).2.1,fun i => (hU i).2.2.1,
    fun i => (hU i).2.2.2.1,fun i => (hU i).2.2.2.2⟩⟩
  exact (Finset.sum_attach t id).trans he



end
end ParentDerivedRepresentation

