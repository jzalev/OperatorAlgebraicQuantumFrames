# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions

**Jason Zalev · December 2026**

**Do quantum-state transitions uniquely determine the laws of particles and gravity?**

## Abstract

In earlier work, we proved that a single family of relational quantum frames can realize the gauge symmetry of the Standard Model and satisfy the Einstein gravitational field equation. Both results were obtained from the same algebraic construction. Is this construction unique? Could a different system of physical laws describe the same quantum-state transitions?

We first consider the general problem of representing quantum-state transitions. A quantum state is defined as a normalized positive linear functional on a complex algebra with an involution. We allow arbitrary sequences of transitions, including those for which the subsequent evolution depends on the history of the system. We prove that every such history admits a representation by successive state updates. When states that agree on every possible continuation are identified, the reachable representation is unique up to relabelling.

We then investigate what the algebraic structure of these transitions determines about particles and gravity. In the relational-frame construction, each successive measurement produces four orthogonal child frames. The resulting operator space grows by a factor of four at each step. We establish conditions under which the action on these four children uniquely determines the operators from which both the particle sectors and the geometry of spacetime are derived.

We compare competing physical laws through the predictions of their solutions, allowing arbitrary systems of equations, including partial differential equations. For the same complete measurement data satisfying the conditions of the construction, we show that every admissible realization yields the same coupled gravitational and particle description. We examine the freedom associated with changes of coordinates and reciprocal parameterization, and establish how a differing tensor prediction can be distinguished by a measurement in event space.

## Relation to Operator Algebraic Quantum Frames

The [original challenge](../../Challenge.md) asks whether one family of frames can satisfy the particle and gravitational requirements simultaneously. The [solution](../../Solution.md) constructs such a family. The question here is what another construction would have to reproduce if it agreed with the first on the results of measurement.

Two kinds of data enter the comparison. A history specifies the state following each finite sequence of inputs. A recording specifies how a frame and its four outcome labels are related by the update. Different recordings can give the same history of states. The first question concerns the representation of that history. The second asks what can be recovered when the recording is also known.

## Universality and uniqueness of the algebraic representation of quantum-state transitions

Let $A$ be a set of inputs and $B$ a unital complex algebra with involution. Write $\mathcal S(B)$ for the complex linear functionals $\omega$ satisfying $\omega(1)=1$ and $\omega(b^*b)\geq 0$ for every $b\in B$. A history is any function $f:A^*\to\mathcal S(B)$ on finite words, including the empty word.

Two words can give the same state now and give different states after the same next input. To retain exactly the information needed for subsequent updates, associate to each word $j$ the function

$$
f_j(\eta)=f(j\eta),\qquad \eta\in A^*.
$$

**Challenge.** Prove that every history admits successive updates and that any reachable representation which distinguishes states by their continuation responses is unique up to a unique relabelling preserving the initial state, answers and updates. Determine when an encoding by finite matrices admits a unique linear update on the whole matrix space for each input.

**Solution.** The update for input $a$ sends $f_j$ to $f_{ja}$. If $f_j=f_{j'}$, the two functions agree in particular on all words $a\eta$, so the update is well defined. Every reachable state of another representation has a continuation function of this form. Distinguishability makes this correspondence injective, and reachability makes it surjective. On formal basis vectors the update extends uniquely by linearity. For a matrix encoding, each update must preserve all linear relations among the encoded states, and the encoded states must span the matrix space. These conditions suffice.

The formal result is [`representation_chain`](Solution/PriorResults.lean). The same file identifies the earlier results on state histories, linear extensions, support advances and the four-dimensional boundary window by their original declaration names.

## Necessity and uniqueness of the coupled gravitational and particle construction

In [Definition D034](../../Challenge.md), a local measurement extends the definite history of a frame by one outcome. The complete unitary dilation retains the relations between the four orthogonal outcome spaces. Comparing only the four outcome probabilities would discard the entries between different labels.

At each history $j$ of length $k$, let $W_{k,j}$ be the unitary operator on the boundary window. Use the four input directions

$$
I_2,\qquad \frac{I_2+i\sigma_x}{\sqrt 2},\qquad
\frac{I_2+i\sigma_y}{\sqrt 2},\qquad
\frac{I_2+i\sigma_z}{\sqrt 2}.
$$

These are four preparations of the input. For each preparation the data consist of the entire output density matrix, including the entries between outcome labels. All three spatial preparations have nonzero overlap with the first. This fixes their relative phases. Equality of the four outputs is equivalent to equality of the recording on every input state and every output observable. The window operator is determined up to one common phase at each history. See [`probe_phase_iff` and `probe_states_iff`](Solution/Recording/RecordingProbes.lean).

### Conditions on the recording

Write $M$ for the matrix of a window in the ordered, marked Pauli basis and put $r_{ab}=\overline{M_{00}}M_{ab}$. These products are independent of the common phase. The entry conditions at every history are

$$
\operatorname{Re}r_{00}=\operatorname{Re}r_{12}=\operatorname{Re}r_{33}=1,
\qquad \operatorname{Re}r_{21}>0,\qquad \operatorname{Im}r_{21}>0.
$$

Under these conditions the temporal entry has modulus one and fixes a representative $\overline{M_{00}}W_{k,j}$. For the resulting family, the test [`Fits`](../../Solution/ExclusionChain.lean) requires an event representation with the same recorded columns. Its coordinates must reproduce the four measurement effects, and its tangent map must have the ordered axes recovered from the window. Unitarity, the relative entry conditions and existence of this representation constitute [`RecordingDomain`](Solution.lean). The original constant-parameter families satisfy these conditions by `original_recording`.

**Challenge.** For any history $f$ and any recording family $W$, prove that these conditions are equivalent to a closed measurement and the existence of exactly one parameter table $P$ with the common predictions specified below. The table has an entry $P_{k,j}$ for each history, beginning with the empty word. For every infinite index set $I$ of the ambient Hilbert space $\ell^2(I)$, establish that a realization exists. Determine when every solution of a candidate system of equations has this same coupled description.

### Common predictions and the freedom of description

**Solution.** The four coherent outputs recover the same phase-corrected parent for every realization. In the ordered basis the relative products recover a parameter $p=(u,v)$ with $u,v>0$ and $u^2+v^2=1$. Compatibility of successive windows imposes the [loop condition](Solution/Foundations/LoopCriterion.lean) on the resulting table. Conversely, the common recording and this condition recover the entry and geometry tests. This is the equivalence proved in [`recording_table_iff`](Solution.lean).

The recovered family determines both the event geometry and the orthogonal defect sectors. The [particle construction](Solution/Coupling/ParticleTransport.lean) carries the marked representations, their conjugates and the charge action along the same histories. It identifies the order-six kernel of the gauge action and the $8+3+1$ dimensions of its generators after the common scalar direction is removed. In the [field comparison](Solution/Coupling/Joint.lean), agreement on every event probe in the family $\mathrm{Ric}-aR g=\kappa T$ fixes $a=1/2$ and $\kappa=1$. The coefficients may initially vary with the history.

The reciprocal parameterization records $(u+iv)^{-1}=u-iv$ in place of $u+iv$. Taking the inverse again recovers both entries of $p$. Thus two tables agree exactly when their reciprocal readings agree at every history. This calculation leaves intact the many-to-one map from histories to events. See [`reciprocal_table_iff`](Solution/Coupling/Joint.lean).

### Comparison with alternative laws

A candidate law specifies which objects are its solutions. Each solution must supply a realization of the history, an advance of the support, a unitary family and an ordered event geometry. It also supplies a tensor prediction to be tested against the source constructed from that realization. The comparison requires at least one solution. Every solution must reproduce the four coherent outputs and give the same tensor as the constructed source for all normalized joint states at every event of positive weight.

Several histories can contribute to one event. If a tensor entry differs on one history, a state concentrated on that history gives its event weight one and detects the difference. This is why agreement for **all** these probes suffices even when one particular snapshot cannot distinguish the histories. See [`separating_probe`](Solution/Coupling/TrialBridge.lean).

The theorem [`recording_uniqueness`](Solution.lean) establishes uniqueness of the recovered table and common predictions for the given data. Different equations, including different systems of partial differential equations, may have this same image. The comparison tests the predictions of the solutions. Existence of solutions to a particular differential equation must be established separately.

## Formal verification

[Challenge.lean](Challenge.lean) states the two principal results, `representation_chain` and `recording_uniqueness`. [Solution.lean](Solution.lean) assembles the proofs. The [comparator](comparator.json) also checks the intermediate statements above and the identities needed to define the actions, sectors and recordings.

The solution supplies one linear map, `matrixRecord`. Its defining equation, `matrixRecord_apply`, prescribes the image of every input matrix. It embeds the marked matrix in the upper block, writes the block as a vector and applies the record inclusion. These values determine the map uniquely.

The construction uses the earlier [uniqueness of the central decomposition](../../Solution/JointBase.lean#L825) to define the particle sectors. [PriorResults.lean](Solution/PriorResults.lean) collects the results used from the [original source revision](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/tree/960096871e589aa2a0d13309dfb74c1b2f01fb5b). Each declaration beginning with `Earlier.` refers to the original declaration of the same name without this prefix.

<details>
<summary>Statements checked by the comparator</summary>

| Mathematical task | Formal statement |
|---|---|
| Represent any history and characterize the unique reachable representation that separates continuation responses. | [`representation_chain`](Challenge.lean#L840) |
| Determine a unitary parent up to phase from the four probe outputs and recover its aligned representative. | [`probe_phase_iff`](Challenge.lean#L869), [`probe_states_iff`](Challenge.lean#L870), [`probe_recovery`](Challenge.lean#L873) |
| Identify the unique parameter at each history and the compatibility condition on the full table. | [`recording_pattern_iff`](Challenge.lean#L878), [`recording_table_iff`](Challenge.lean#L970) |
| Show that the original families qualify and that the given data admit an implementation. | [`original_recording`](Challenge.lean#L973), [`domain_implementation`](Challenge.lean#L975) |
| Recover the table from its reciprocal readings. | [`reciprocal_table_iff`](Challenge.lean#L931) |
| Prove that the acceptance test is independent of the choice of unitary representative. | [`recording_invariance`](Challenge.lean#L974) |
| Distinguish differing tensor entries by event probes, including when several words contribute to one event. | [`agreeOnEvents_iff`](Challenge.lean#L925), [`separating_probe`](Challenge.lean#L747) |
| Characterize when the coupled image exists and is unique for the given recording. | [`recording_uniqueness`](Challenge.lean#L982) |
| Prove the unit and product identities for the rectangular action and identify the action of its cover. | [`rectangularAction_one`](Challenge.lean#L79), [`rectangularAction_mul`](Challenge.lean#L80), [`action32_one`](Challenge.lean#L391), [`action32_mul`](Challenge.lean#L392), [`smAction_source`](Challenge.lean#L402) |
| Verify unitarity of the identity, adjoint, carrier lift, Pauli basis and child window under the stated hypotheses. | [`isMatrixUnitary_one`](Challenge.lean#L174), [`isMatrixUnitary_adjoint`](Challenge.lean#L175), [`liftCarrier_unitary`](Challenge.lean#L250), [`windowPauliFrame_unitary`](Challenge.lean#L262), [`childWindow_unitary`](Challenge.lean#L386) |
| Establish uniqueness of the minimal central projections defining the sectors. | [`central_resolution_unique`](Challenge.lean#L427) |
| Verify the Gram identities for the link columns and the record inclusion. | [`linkPauliColumn_gram`](Challenge.lean#L528), [`linkRecordInclusion_gram`](Challenge.lean#L529), [`markedLinkColumn_gram`](Challenge.lean#L627) |
| Prove the lift identities and unitarity of the induced actions. | [`lift_mul`](Challenge.lean#L557), [`lift_one`](Challenge.lean#L558), [`lift_unitary`](Challenge.lean#L559), [`linkBasis_unitary`](Challenge.lean#L563), [`barred_unitary`](Challenge.lean#L568), [`sourceLinkPair_isUnitary`](Challenge.lean#L599), [`recordUnitary_unitary`](Challenge.lean#L711) |
| Prove the unit, product and unitarity identities for the marked action. | [`markedLinkPair_one`](Challenge.lean#L629), [`markedLinkPair_mul`](Challenge.lean#L630), [`markedLinkPair_unitary`](Challenge.lean#L631) |
| Supply the recording map and prove its value on every matrix. | [`matrixRecord`](Challenge.lean#L724), [`matrixRecord_apply`](Challenge.lean#L725) |

</details>

From the repository root, with the project dependencies available, run

```sh
lake build +CompanionChallenges.UniversalityAndUniqueness.Challenge:olean +CompanionChallenges.UniversalityAndUniqueness.Solution:olean
lake comparator --config CompanionChallenges/UniversalityAndUniqueness/comparator.json
```

The [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) and [manuscript](https://doi.org/10.6084/m9.figshare.35322865) refer to Jason Zalev, *Unifying particles and gravity with relational quantum frames from algebraic first principles* (2026).
