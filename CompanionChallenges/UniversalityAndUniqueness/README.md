# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions

**Jason Zalev · December 2026**

**Do quantum-state transitions uniquely determine the laws of particles and gravity?**

## Abstract

In [earlier work](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035), we proved that a single family of relational quantum frames can realize the gauge symmetry of the Standard Model and satisfy the Einstein gravitational field equation. Is this construction unique? Could a different system of physical laws describe the same quantum-state transitions?

This work addresses a substantive research problem in quantum foundations, linking quantum measurement and discrete geometry. We establish when quantum-state transitions uniquely determine the spacetime geometry and particle content of a physical system.

We first consider the general problem of representing quantum-state transitions. A quantum state is defined as a normalized positive linear functional on a complex algebra with an involution. We allow arbitrary sequences of transitions, including those for which the subsequent evolution depends on the history of the system. We prove that every such history admits a representation by successive state updates. The minimal representation retaining enough information to predict the state after every possible continuation is unique up to relabelling.

In the [original construction](../../README.md), the same operators that relate successive frames determine both the geometry of spacetime and the particle sectors. Here we establish conditions under which the transitions determine those operators uniquely.

We represent each proposed physical law by the set of solutions it permits. This allows us to compare arbitrary systems of equations, including partial differential equations. We give necessary and sufficient conditions for every realization of a given history to yield the same coupled description of particles and gravity, up to a change of representation. This uniqueness concerns the predictions for that history, which different systems of equations may share. For the family of frames constructed in our earlier work, we prove that this criterion singles out precisely the description of particles and gravity derived there from operator algebra.

## Relation to Operator Algebraic Quantum Frames

The [original challenge](../../Challenge.md) asks whether one family of frames can satisfy the particle and gravitational requirements simultaneously. Its [solution](../../Solution.md) constructs such a family. An [open question of that work](../../README.md#L92-L94) concerns the converse: **To what extent do the interactions available to a local frame determine the overall dynamics?**

In the [earlier construction](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/960096871e589aa2a0d13309dfb74c1b2f01fb5b/docs/Solution/PartI.md?plain=1#L311-L321), successive measurements advance the local frame. Each unitary change of frame is paired with its adjoint, so their actions on the global state cancel. We investigate how much of that fixed structure can be recovered from the sequence of local changes.

## Statement of the challenge

**Does every algebraically representable history of quantum-state transitions in a closed stationary system determine, up to a change of representation, how local frames evolve and how the Einstein field equation couples to the particle sectors of the Standard Model?**

We allow the next quantum state to depend on the entire sequence of preceding transitions. We first ask what information a system must retain to reproduce every possible continuation. We then ask whether two physical laws that reproduce all these transitions can disagree about particles or gravity.

We answer the first question for arbitrary sequences of transitions. For the second, we give a criterion for uniqueness and prove it in both directions.

For the [family of frames in the original solution](../../Solution.lean#L69-L90), the challenge is to demonstrate that [the conditions for uniqueness hold](Solution/Recovery/ChildInputs.lean#L124-L149) and that **the [unique description of particles and gravity](Solution/Recovery/ChildInputs.lean#L167-L195) is precisely the one derived there from operator algebra.**

## Universality and uniqueness of the algebraic representation of quantum-state transitions

In the algebraic formulation of quantum theory, a state assigns an expectation to each observable. We use the [standard definition given by Fewster and Rejzner, §2.2](https://arxiv.org/pdf/1904.04051#page=6), which lets us state the problem before choosing a Hilbert space or specifying its dimension.

Let $B$ be a complex algebra with identity $1$ and an involution $b\mapsto b^*$. This operation is conjugate-linear, reverses products and satisfies $(b^*)^*=b$. A state is a complex-linear functional $\omega:B\to\mathbb C$ such that

$$
\omega(1)=1,\qquad \omega(b^*b)\geq 0\quad\text{for every }b\in B.
$$

For example, when $B$ is an algebra of complex matrices, the involution is the conjugate transpose. A density matrix $\rho$ defines a state by $\omega(X)=\operatorname{Tr}(\rho X)$.

Write $\mathcal S(B)$ for the set of states. Let $A$ be any set of transition labels and $H$ any set of memory states. Allow an arbitrary update

$$
T:H\times\mathcal S(B)\times A\longrightarrow H\times\mathcal S(B).
$$

Starting from a fixed pair $(h_0,\omega_0)$, successive updates determine the quantum state after each finite sequence of transitions. Write $A^*$ for the set of all such sequences, including the empty sequence. A **history** $f:A^*\to\mathcal S(B)$ specifies the state after every possible sequence, including alternatives that differ at the very first step.

Conversely, [every history with initial state $\omega_0$](Solution/Foundations/StateInput.lean#L26) can be realized by such an update. We could take $H=A^*$ and retain the entire past. How much of that past must be retained?

**Representation theorem.** Every such history can be reproduced by a system with an initial internal state, an update for each transition label and a map from internal states to quantum states. If every internal state is reachable from the initial state and some continuation distinguishes each pair of distinct internal states, any two such representations are related by a unique relabelling preserving the initial state, updates and quantum states.

**Approach.** Two sequences $j$ and $j'$ may end in the same quantum state, yet the same subsequent transition $a$ may give $f(ja)\ne f(j'a)$. The present quantum state alone would then be insufficient to determine the next state.

For each $j$, take as internal state the function of the continuation $\eta$ given by

$$
f_j(\eta)=f(j\eta).
$$

The empty continuation gives the present quantum state. After transition $a$ the new internal state is $f_{ja}$, since $f_{ja}(\eta)=f_j(a\eta)$. Thus two pasts can be identified precisely when their continuation functions agree. In a reachable representation every internal state has such a function. If continuations distinguish the internal states, each function occurs exactly once.

The argument depends only on whether the values after each continuation agree. The [original representation theorem](Solution/PriorResults.lean#L27) therefore applies to histories with values in **any set**. Its [quantum-state specialization](Solution/Foundations/StateHistories.lean#L123) takes that set to be $\mathcal S(B)$.

Taking the distinct functions $f_j$ as formal basis labels gives a unique linear extension of each update. Encoding them instead by matrices $X_j$ may introduce linear relations. For each transition label $a$, the assignment $X_j\mapsto X_{ja}$ must preserve every such relation. This is exactly what makes the update well defined on their span. A unique update on the entire matrix space additionally requires that the matrices span that space. These are the two conditions in [the representation theorem](Challenge.lean#L959).

So far we have represented the quantum states and their transitions without specifying any field equations. To address uniqueness we also need a general representation of the proposed laws, since two theories may use different variables and different kinds of equations.

## Comparison with alternative physical laws

We establish necessary and sufficient conditions under which competing systems of physical laws must agree on the coupled description of particles and gravity.

For this comparison, a **physical law** is a condition that determines which members of a set $D$ are possible solutions. Write $\operatorname{Solves}(u)$ when $u\in D$ satisfies the condition. This way of describing a model by the possibilities it permits has a precedent in [Willems’s treatment of dynamical systems](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/2007.1.pdf).

For a system of partial differential equations, for example, $D$ may consist of fields on a specified domain. A field belongs to the solution set if it satisfies the equations and any initial and boundary conditions specified by the problem. The comparison below uses only membership in this set, so it applies equally to laws given in other mathematical forms.

Fix a history. A **realization** is a mathematical construction that reproduces the quantum state after every sequence in that history. For each proposed law we must specify how its solutions realize the history and how to express their predictions for particles and gravity in common coordinates. These rules must be fixed independently of the prediction we are testing.

Write $F(u)$ for the combined prediction for particles and gravity obtained from a solution $u$, and $F_\star$ for the prediction of the original construction. The [comparison over all solutions](Solution/Foundations/StateInput.lean#L132) asks whether

$$
\{F(u)\mid u\in D,\ \operatorname{Solves}(u)\}=\{F_\star\}.
$$

This equality requires at least one solution. It also requires **every** solution to give the same prediction. Finding one solution that agrees with the original construction would leave open the possibility of another that disagrees. Conversely, different equations with identical predictions cannot be distinguished by this comparison.

It remains to establish what fixes $F_\star$. In particular, why should the same quantum-state transitions constrain both the gravitational field and the particle content?

## Necessity and uniqueness of the coupled gravitational and particle construction

The [original solution](../../Solution.md) established why particles and gravity can be considered together in this comparison. In [S.III](../../docs/Solution/PartIII.md) we derived the Einstein field equation by relating the curvature of event space to a source calculated from the operators that compare local frames. In [S.IV](../../docs/Solution/PartIV.md) we showed that differences between the two orders of successive measurements give rise to orthogonal particle sectors carrying the Standard Model gauge symmetry. Both calculations use the same frame comparisons.

This reduces the problem to determining those comparisons from the transitions. For example, two operators might produce the same state in a particular experiment and act differently in another. How much information about their action is sufficient to distinguish them?

The earlier work reduced each step to a comparison on a [four-dimensional operator space](../../docs/Solution/PartII.md#L243), corresponding to the [four orthogonal outcomes of a local measurement](../../Challenge.md#L319-L339). Here we [prove that the components of the measurement operators span this space](Solution/Recovery/ChildInputs.lean#L38). By linearity, any two comparisons that agree on these components [agree on the entire space](Solution/Recovery/WindowSlices.lean#L125-L140).

Recovering the action at each step leaves a further question. Do the comparisons at different steps describe a single system of frames? We check that each comparison preserves inner products and [corresponds to exactly one value of the phase parameter](Solution/Recovery/MarkedTest.lean#L99) used in the original construction. We also [compare two orders of successive measurements](Solution/Coupling/MeasuredReplay.lean#L20-L40). Following one order and reversing the other gives a loop. The transformation around that loop must agree with the one calculated by transporting directions in event space.

We [prove that these tests are necessary and sufficient](Solution/Coupling/JointCriterion.lean#L40-L55) for a system of frames to reproduce the comparisons and for every such system to yield the same [event geometry](Solution/Coupling/MeasuredReplay.lean#L53-L65) and [particle representation](Solution/Coupling/ParticleTransport.lean#L125).

A proposed law may supply [its own value for the gravitational field tensor](Solution/Coupling/MeasuredLaw.lean#L57). In the [original construction](../../docs/Solution/PartV.md#L1835), several continuations of the same history can contribute to a measurement at a single event. Their contributions enter the expectation as a weighted sum. Agreement of two such sums can conceal a difference. For example, suppose two continuations lead to the same event and have equal weight. Increasing the value of one tensor component on the first continuation and decreasing it by the same amount on the second leaves the average unchanged.

We therefore compare the two predictions for every choice of state, represented by a positive density operator of trace one. Among them is a state that gives the first continuation weight one and the second weight zero. In that state the discrepancy is visible. We [prove that agreement for all these states](Solution/Foundations/EventTests.lean#L24-L43) determines each tensor component on each continuation, even when several continuations lead to the same event.

**General uniqueness criterion.** For a proposed class of systems, we must specify which histories describe closed systems and what it means for a realization to reproduce a history. We then [prove that the following conditions are necessary and sufficient](Challenge.lean#L980) for the coupled construction to exist and be unique for every such history.

1. For each history, at least one realization passes the phase test at every step.
2. All realizations of that history follow the [original rule for advancing a local frame](../../docs/Solution/PartI.md#L156). They agree on how the frame comparisons transform the measurement operators, reproduce the corresponding event geometry and satisfy the field equation in every event measurement.

Under these conditions, [every proposed law with at least one solution](Challenge.lean#L858) gives the single prediction $F_\star$ if all its solutions realize that history. Applying the theorem to a particular class of systems still requires deriving the two conditions for that class.

## Uniqueness up to a change of representation

Two descriptions may use different bases for the same internal degrees of freedom. Even when they describe the same operation, their matrix entries can differ. We therefore express the quantities being compared in a common gauge. The [formal comparison](Solution/Coupling/Joint.lean#L301-L307) requires a common convention that preserves all the information being compared. Its validity for the proposed class of systems must be justified.

Even in a fixed basis, the same operator can be described by different parameters. We prove that expressing a phase $z$ by its reciprocal $z^{-1}$ and inverting that change when reconstructing the operator [preserves the entire construction](Solution/Coupling/Joint.lean#L215). The frame operators, geometry and field agree at every history.

The phase reading alone does not determine an arbitrary operator. In [one example](Solution/Coupling/Joint.lean#L394), two operators give the same phase reading and act identically by conjugation on every continuation. Comparing their full action on the measurement operators distinguishes them.

## Formal verification and earlier results

[Challenge.lean](Challenge.lean) states the challenge and [Solution.lean](Solution.lean) assembles the proofs. The original [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) identifies [commit `9600968`](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/tree/960096871e589aa2a0d13309dfb74c1b2f01fb5b). That revision already contains the proofs of uniqueness for continuation responses, linear extensions and the central decomposition of the particle sectors.

[PriorResults.lean](Solution/PriorResults.lean) identifies these results by prefixing the original declaration names with `Earlier.` and checks them against their original proofs. The file concludes with the representation theorem and the coupled uniqueness criterion.

The [comparator](comparator.json) checks the principal statements, their supporting results and the identities used to define the operators. The one linear map supplied by the solution is [`matrixRecord`](Challenge.lean#L657). The equation [`matrixRecord_apply`](Challenge.lean#L658) fixes its value on every matrix.

<details>
<summary>Statements checked by the comparator</summary>

| Mathematical task | Formal statement |
|---|---|
| Represent each history, identify its minimal states and characterize finite matrix encodings. | [`state_history_iff`](Challenge.lean#L146), [`representation_chain`](Challenge.lean#L959) |
| Characterize the common predictions for particles and gravity across realizations and candidate laws. | [`coupled_law_criterion`](Challenge.lean#L980), [`law_image`](Challenge.lean#L858) |
| Derive the four branches and test existence and uniqueness from their responses. | [`four_way`](Challenge.lean#L836), [`joint_iff`](Challenge.lean#L941) |
| Recover the same parameters and predictions in reciprocal coordinates. | [`reciprocal_table_iff`](Challenge.lean#L833), [`reciprocal_decoding`](Challenge.lean#L847) |
| Test equality on events and exhibit a probe that distinguishes any differing tensor entry. | [`agreeOnEvents_iff`](Challenge.lean#L827), [`separating_probe`](Challenge.lean#L674) |
| Prove the unit and product identities for the rectangular action and identify the action of its cover. | [`rectangularAction_one`](Challenge.lean#L68), [`rectangularAction_mul`](Challenge.lean#L69), [`action32_one`](Challenge.lean#L332), [`action32_mul`](Challenge.lean#L333), [`smAction_source`](Challenge.lean#L343) |
| Verify unitarity of the identity, adjoint, carrier lift, Pauli basis and branch window under the stated hypotheses. | [`isMatrixUnitary_one`](Challenge.lean#L160), [`isMatrixUnitary_adjoint`](Challenge.lean#L161), [`liftCarrier_unitary`](Challenge.lean#L195), [`windowPauliFrame_unitary`](Challenge.lean#L207), [`childWindow_unitary`](Challenge.lean#L327) |
| Establish uniqueness of the minimal central projections defining the sectors. | [`central_resolution_unique`](Challenge.lean#L368) |
| Verify the Gram identities for the link columns and the record inclusion. | [`linkPauliColumn_gram`](Challenge.lean#L469), [`linkRecordInclusion_gram`](Challenge.lean#L470), [`markedLinkColumn_gram`](Challenge.lean#L560) |
| Prove the lift identities and unitarity of the induced actions. | [`lift_mul`](Challenge.lean#L490), [`lift_one`](Challenge.lean#L491), [`lift_unitary`](Challenge.lean#L492), [`linkBasis_unitary`](Challenge.lean#L496), [`barred_unitary`](Challenge.lean#L501), [`sourceLinkPair_isUnitary`](Challenge.lean#L532), [`recordUnitary_unitary`](Challenge.lean#L644) |
| Prove the unit, product and unitarity identities for the marked action. | [`markedLinkPair_one`](Challenge.lean#L562), [`markedLinkPair_mul`](Challenge.lean#L563), [`markedLinkPair_unitary`](Challenge.lean#L564) |
| Specify the linear map on every matrix. | [`matrixRecord`](Challenge.lean#L657), [`matrixRecord_apply`](Challenge.lean#L658) |

</details>

From the repository root, with the project dependencies available, run

```sh
lake build +CompanionChallenges.UniversalityAndUniqueness.Challenge:olean +CompanionChallenges.UniversalityAndUniqueness.Solution:olean
lake comparator --config CompanionChallenges/UniversalityAndUniqueness/comparator.json
```

The [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) and [manuscript](https://doi.org/10.6084/m9.figshare.35322865) refer to Jason Zalev, *Unifying particles and gravity with relational quantum frames from algebraic first principles* (2026).
