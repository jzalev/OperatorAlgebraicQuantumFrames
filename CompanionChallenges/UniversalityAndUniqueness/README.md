# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions

**Jason Zalev · December 2026**

**Do quantum-state transitions uniquely determine the laws of particles and gravity?**

## Abstract

In earlier work, we proved that a single family of relational quantum frames can realize the gauge symmetry of the Standard Model and satisfy the Einstein gravitational field equation. Both results were obtained from the same algebraic construction. Is this construction unique? Could a different system of physical laws describe the same quantum-state transitions?

We first consider the general problem of representing quantum-state transitions. A quantum state is defined as a normalized positive linear functional on a complex algebra with an involution. We allow arbitrary sequences of transitions, including those for which the subsequent evolution depends on the history of the system. We prove that every such history admits a representation by successive state updates. When states that agree on every possible continuation are identified, the reachable representation is unique up to relabelling.

We then investigate what the algebraic structure of these transitions determines about particles and gravity. In the relational-frame construction, each successive measurement produces four orthogonal child frames. The resulting operator space grows by a factor of four at each step. We establish conditions under which the action on these four children uniquely determines the operators from which both the particle sectors and the geometry of spacetime are derived.

We compare competing physical laws through the predictions of their solutions, allowing arbitrary systems of equations, including partial differential equations. For the same complete measurement data satisfying the conditions of the construction, we show that every admissible realization yields the same coupled gravitational and particle description. We examine the freedom associated with changes of coordinates and reciprocal parameterization, and establish how a differing tensor prediction can be distinguished by a measurement in event space.

## Relation to Operator Algebraic Quantum Frames

The [original challenge](../../Challenge.md) asks whether one family of frames can satisfy the particle and gravitational requirements simultaneously. Its [solution](../../Solution.md) constructs such a family. The [open question in that work](../../README.md#L92-L94) concerns the converse. To what extent do the interactions available to a local frame determine the dynamics?

## Statement of the challenge

**Does every algebraically representable quantum-state transition history of a closed stationary system force the four-way relational-frame refinement and, after reduction to events, the same Einstein-form law coupled to the same Standard Model sector construction, up to gauge and a consistent reciprocal change of coordinates?**

To compare all realizations of a history, we first need a representation that can accommodate arbitrary dependence on the past. We prove that such a representation always exists and characterize its uniqueness. We then give necessary and sufficient conditions for all realizations to yield the same coupled construction. Whether the starting principles alone imply these conditions for every closed history remains open.

## Universality and uniqueness of the algebraic representation of quantum-state transitions

In the usual density-matrix description, a state assigns to each observable $X$ the expectation $\operatorname{Tr}(\rho X)$. The algebraic definition of a quantum state generalizes this assignment to an algebra of observables. It allows us to consider the problem before specifying a Hilbert space or a matrix dimension. See [Fewster and Rejzner, §2.2, p. 6](https://arxiv.org/pdf/1904.04051#page=6).

Let $B$ be a complex algebra with identity $1$ and an involution $b\mapsto b^*$. This operation is conjugate-linear, reverses products and satisfies $(b^*)^*=b$. For matrices it is the conjugate transpose. A state is a complex-linear functional $\omega:B\to\mathbb C$ such that

$$
\omega(1)=1,\qquad \omega(b^*b)\geq 0\quad\text{for every }b\in B.
$$

Write $\mathcal S(B)$ for the set of these states. A transition may depend on the past as well as on the present quantum state. With $A$ the set of possible inputs and $H$ any set of memory states, allow an arbitrary update

$$
T:H\times\mathcal S(B)\times A\longrightarrow H\times\mathcal S(B).
$$

Starting from a fixed pair $(h_0,\omega_0)$, successive updates determine a history $f:A^*\to\mathcal S(B)$, where $A^*$ consists of all finite input sequences. The empty sequence has value $\omega_0$. Conversely, [every history with that initial value](Solution/Foundations/StateInput.lean#L26) can be realized in this way. Taking $H=A^*$ and retaining the entire past suffices. How much of that past must be retained?

**Representation theorem.** Every such history can be reproduced by a system with an initial internal state, an update for each input and a map from internal states to quantum states. If every internal state is reachable from the initial state and some continuation distinguishes each pair of distinct internal states, any two such representations are related by a unique relabelling preserving the initial state, updates and quantum states.

**Approach.** Two sequences $j$ and $j'$ may end in the same quantum state, yet the next input $a$ may give $f(ja)\ne f(j'a)$. A rule acting on the present quantum state alone would then have to assign two different answers to the same input. The distinction between the two pasts must survive somewhere in the internal state.

For each $j$, take as internal state the function of the continuation $\eta$ given by

$$
f_j(\eta)=f(j\eta).
$$

The empty continuation gives the present quantum state. After input $a$ the new internal state is $f_{ja}$, since $f_{ja}(\eta)=f_j(a\eta)$. Thus two pasts can be identified precisely when their continuation functions agree. In a reachable representation every internal state has such a function. If continuations distinguish the internal states, each function occurs exactly once.

This argument uses only equality of the answers to each continuation. The [original representation theorem](Solution/PriorResults.lean#L27) therefore applies to histories with values in **any set**. Its [quantum-state specialization](Solution/Foundations/StateHistories.lean#L123) takes that set to be $\mathcal S(B)$.

Taking the distinct functions $f_j$ as formal basis labels gives a unique linear extension of each update. Encoding them instead by matrices $X_j$ may introduce linear relations. For each input $a$, the assignment $X_j\mapsto X_{ja}$ must preserve every such relation. This is exactly what makes the update well defined on their span. A unique update on the entire matrix space additionally requires that the matrices span that space. These are the two conditions in [`representation_chain`](Challenge.lean#L959).

## Necessity and uniqueness of the coupled gravitational and particle construction

The continuation functions determine which pasts can be distinguished. What forces the four-way refinement and the resulting laws? To formulate this question independently of the proposed answer, specify which histories count as closed, which realizations reproduce a given history and how their predictions are to be expressed in a common gauge.

**Uniqueness criterion.** For each closed history there must be at least one realization in which the ordered Pauli coordinates identify the distinguished direction and the phase parameter at every step. Every realization must advance the support, give the same responses on the four children, reproduce the corresponding event geometry and agree with the source on every event probe. In [`coupled_law_criterion`](Challenge.lean#L980) we prove that these conditions are necessary and sufficient for the common coupled prediction, including the comparison over all candidate laws below.

### From a local frame to its four children

The initial support is a line. At each advance the support retains the previous subspace and gains an orthogonal copy of it. After $k$ advances its dimension is $2^k$, so the operators on it form a space of dimension $4^k$. In the Pauli basis, the four extensions of a history $j$ have operators $Q_{k+1}^{(j,\mu)}$ with $\mu\in\{t,x,y,z\}$. They have the same parent. The four new operator directions span the space on which the boundary window acts.

Arrange the input components in the four rows of a matrix $X$ and the corresponding responses in the rows of $Y$, as in [the construction of the child inputs](Solution/Recovery/ChildInputs.lean). A unitary window $V$ satisfying $VX=Y$ must preserve the inner products of the columns. Since $X$ has a right inverse $Z$, the data determine $V$ by

$$
X^\dagger X=Y^\dagger Y,\qquad XZ=I_4,\qquad V=YZ.
$$

The Gram identity ensures that every linear relation among the input columns holds among the output columns as well. Consequently the formula for $V$ is independent of the right inverse. This determines a window at each history. Two further tests connect these windows to the original construction. The entries in the ordered Pauli basis must identify the distinguished direction and the phase parameter. Successive window comparisons around each loop must induce the same action on tangent vectors as the corresponding transports in event space.

### One construction for the field equation and the particle sectors

These tests determine a table $P$ with one parameter for each history. In [the joint theorem](Solution/Coupling/JointCriterion.lean), the same table supplies the parents of the four children and the transports that determine the event geometry. The geometry gives the Einstein tensor. The operators give the source tensor and the orthogonal particle sectors. The proof establishes the field identity for every realization reproducing the data. It also establishes the [particle representation](Solution/Coupling/ParticleTransport.lean), including the kernel of order six and the $8+3+1$ generator dimensions of the Standard Model gauge action.

Several continuations can contribute to the same event. A single expectation at that event can conceal differences between their contributions. The test therefore ranges over all positive density operators of trace one. If two proposed tensors differ in one component on one continuation, a density concentrated on that continuation gives its event weight one and distinguishes the two values. Hence agreement for every such probe determines the tensor component by component, even when the map to events is many-to-one.

## Reciprocal parameterization

A change from a nonzero phase parameter $z$ to $z^{-1}$ preserves the construction when the inverse change is also made in recovering the operator. The [reciprocal identities](Solution/Coupling/Joint.lean) show that equality of the reciprocal readings at every history is equivalent both to equality of the parameter tables and to equality of the resulting parents, event geometry and tensor. The comparison is made after expressing the outputs in a common gauge.

The distinction matters when comparing two proposed operators. In [`reciprocal_scope`](Solution/Coupling/Joint.lean#L394), a different operator preserves the phase reading and several derived quantities, including the action by conjugation along continuations. Its responses to the same four child inputs nevertheless differ. It therefore fails the comparison on those inputs.

## Comparison with alternative physical laws

Suppose a proposed law is a system of partial differential equations. A candidate solution $u$ consists of the unknown fields on their domain. The condition $\operatorname{Solves}(u)$ states that the fields satisfy the equations and any specified initial and boundary conditions. The comparison uses only which $u$ satisfy this condition and which predictions each such $u$ makes.

This formulation applies to any set $D$ of candidates and any condition on its members. Fix a history and specify how each solution represents it. Write $F(u)$ for the prediction obtained from that realization in the common coordinates. The [general comparison](Solution/Foundations/StateInput.lean#L132) asks whether

$$
\{F(u)\mid u\in D,\ \operatorname{Solves}(u)\}=\{F_P\},
$$

where $F_P$ denotes the coupled output determined by the parameter table $P$. Thus a law with no solutions fails the test. So does a law with one matching solution and another that gives a different prediction.

Under the uniqueness criterion, [`law_image`](Challenge.lean#L858) proves this equality for every nonempty law whose solutions all realize the specified history. When a law supplies [its own proposed tensor](Solution/Coupling/MeasuredLaw.lean#L57), a single differing component can be distinguished by the event probe above. This excludes that law for the specified data. Distinct equations can still give identical predictions, and different histories may give different solutions of the same field equation.

## Formal verification and earlier results

[Challenge.lean](Challenge.lean) states the challenge and [Solution.lean](Solution.lean) assembles the proofs. The original [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) identifies [commit `9600968`](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/tree/960096871e589aa2a0d13309dfb74c1b2f01fb5b). That revision already contains the proofs of uniqueness for continuation responses, linear extensions and the central decomposition of the particle sectors.

[PriorResults.lean](Solution/PriorResults.lean) identifies these results by prefixing the original declaration names with `Earlier.` and checks them against their original proofs. The file concludes with the representation theorem and the coupled uniqueness criterion.

The [comparator](comparator.json) checks the principal statements, their supporting results and the identities used to define the operators. The one linear map supplied by the solution is [`matrixRecord`](Challenge.lean#L657). The equation [`matrixRecord_apply`](Challenge.lean#L658) fixes its value on every input matrix.

<details>
<summary>Statements checked by the comparator</summary>

| Mathematical task | Formal statement |
|---|---|
| Represent each history, identify its minimal states and characterize finite matrix encodings. | [`state_history_iff`](Challenge.lean#L146), [`representation_chain`](Challenge.lean#L959) |
| Characterize the common coupled output across realizations and across candidate laws. | [`coupled_law_criterion`](Challenge.lean#L980), [`law_image`](Challenge.lean#L858) |
| Derive the four-way refinement and characterize the joint conclusion from the child responses. | [`four_way`](Challenge.lean#L836), [`joint_iff`](Challenge.lean#L941) |
| Recover the same parameters and predictions in reciprocal coordinates. | [`reciprocal_table_iff`](Challenge.lean#L833), [`reciprocal_decoding`](Challenge.lean#L847) |
| Test equality on events and exhibit a probe that distinguishes any differing tensor entry. | [`agreeOnEvents_iff`](Challenge.lean#L827), [`separating_probe`](Challenge.lean#L674) |
| Prove the unit and product identities for the rectangular action and identify the action of its cover. | [`rectangularAction_one`](Challenge.lean#L68), [`rectangularAction_mul`](Challenge.lean#L69), [`action32_one`](Challenge.lean#L332), [`action32_mul`](Challenge.lean#L333), [`smAction_source`](Challenge.lean#L343) |
| Verify unitarity of the identity, adjoint, carrier lift, Pauli basis and child window under the stated hypotheses. | [`isMatrixUnitary_one`](Challenge.lean#L160), [`isMatrixUnitary_adjoint`](Challenge.lean#L161), [`liftCarrier_unitary`](Challenge.lean#L195), [`windowPauliFrame_unitary`](Challenge.lean#L207), [`childWindow_unitary`](Challenge.lean#L327) |
| Establish uniqueness of the minimal central projections defining the sectors. | [`central_resolution_unique`](Challenge.lean#L368) |
| Verify the Gram identities for the link columns and the record inclusion. | [`linkPauliColumn_gram`](Challenge.lean#L469), [`linkRecordInclusion_gram`](Challenge.lean#L470), [`markedLinkColumn_gram`](Challenge.lean#L560) |
| Prove the lift identities and unitarity of the induced actions. | [`lift_mul`](Challenge.lean#L490), [`lift_one`](Challenge.lean#L491), [`lift_unitary`](Challenge.lean#L492), [`linkBasis_unitary`](Challenge.lean#L496), [`barred_unitary`](Challenge.lean#L501), [`sourceLinkPair_isUnitary`](Challenge.lean#L532), [`recordUnitary_unitary`](Challenge.lean#L644) |
| Prove the unit, product and unitarity identities for the marked action. | [`markedLinkPair_one`](Challenge.lean#L562), [`markedLinkPair_mul`](Challenge.lean#L563), [`markedLinkPair_unitary`](Challenge.lean#L564) |
| Specify the linear map on every input matrix. | [`matrixRecord`](Challenge.lean#L657), [`matrixRecord_apply`](Challenge.lean#L658) |

</details>

From the repository root, with the project dependencies available, run

```sh
lake build +CompanionChallenges.UniversalityAndUniqueness.Challenge:olean +CompanionChallenges.UniversalityAndUniqueness.Solution:olean
lake comparator --config CompanionChallenges/UniversalityAndUniqueness/comparator.json
```

The [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) and [manuscript](https://doi.org/10.6084/m9.figshare.35322865) refer to Jason Zalev, *Unifying particles and gravity with relational quantum frames from algebraic first principles* (2026).
