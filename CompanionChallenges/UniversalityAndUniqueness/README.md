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

Two kinds of data enter the comparison. A history specifies the state following each finite sequence of inputs. A recording specifies how a frame and its four outcome labels are related by the update. The same history can be represented with different recordings. The distinction determines which uniqueness question can be answered at each stage.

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

The temporal entry fixes a representative $\overline{M_{00}}W_{k,j}$. The corrected family must admit an event representation that reproduces the labelled children and the ordered tangent axes of the [original construction](../../Solution/ExclusionChain.lean). Unitarity, the relative entry conditions and existence of this representation constitute [`RecordingDomain`](Solution.lean). The original constant-parameter families satisfy these conditions by `original_recording`.

**Challenge.** For any history $f$ and any recording family $W$, prove that these conditions are equivalent to a closed measurement and the existence of exactly one parameter table $P$ with the common predictions specified below. The table has an entry $P_{k,j}$ for each history, beginning with the empty word. The comparison must admit at least one realization and must apply to every solution of each candidate system of equations.

### Common predictions and the freedom of description

**Solution.** The four coherent outputs recover the same phase-corrected parent for every realization. In the ordered basis the relative products recover a parameter $p=(a,b)$ with $a,b>0$ and $a^2+b^2=1$. Compatibility of successive windows imposes the [loop condition](Solution/Foundations/LoopCriterion.lean) on the resulting table. Conversely, the common recording and this condition recover the entry and geometry tests. This is the equivalence proved in [`recording_table_iff`](Solution.lean).

The recovered family determines both the event geometry and the orthogonal defect sectors. The [particle construction](Solution/Coupling/ParticleTransport.lean) carries the marked representations, their conjugates and the charge action along the same histories. It identifies the order-six kernel of the gauge action and the $8+3+1$ dimensions of its generators after the common scalar direction is removed. In the [field comparison](Solution/Coupling/Joint.lean), agreement on every event probe in the family $\mathrm{Ric}-aR g=\kappa T$ fixes $a=1/2$ and $\kappa=1$. The coefficients may initially vary with the history.

A reciprocal parameterization uses the inverse of the phase $a+ib$ at each entry of the table. Since inversion is one-to-one on these phases, equal reciprocal readings at every history recover the same table. This calculation leaves intact the many-to-one map from histories to events. See [`reciprocal_table_iff`](Solution/Coupling/Joint.lean).

### Comparison with alternative laws

A candidate law specifies which objects are its solutions. Each solution must supply a realization of the history, an advance of the support, a unitary family and an ordered event geometry. It also supplies a tensor prediction to be tested against the source constructed from that realization. The law must have a solution, and every solution must reproduce the recording and agree with the source for all normalized joint states at every event of positive weight.

Several histories can contribute to one event. If a tensor entry differs on one history, a state concentrated on that history gives its event weight one and detects the difference. This is why agreement for **all** these probes suffices even when one particular snapshot cannot distinguish the histories. See [`separating_probe`](Solution/Coupling/TrialBridge.lean).

The theorem [`recording_uniqueness`](Solution.lean) establishes uniqueness of the recovered table and common predictions for the given data. Different equations, including different systems of partial differential equations, may have this same image. The theorem imposes no restriction on how many solutions such equations have beyond the existence and agreement requirements.

## Formal verification

[Challenge.lean](Challenge.lean) states the obligations. [Solution.lean](Solution.lean) imports the proofs and establishes the main equivalence. The [comparator](comparator.json) names the declarations to compare. In [PriorResults.lean](Solution/PriorResults.lean), removing the prefix `Earlier.` gives the declaration used from the [original source revision](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/tree/960096871e589aa2a0d13309dfb74c1b2f01fb5b).

From the repository root, with the project dependencies available, run

```sh
lake build +CompanionChallenges.UniversalityAndUniqueness.Challenge:olean +CompanionChallenges.UniversalityAndUniqueness.Solution:olean
lake comparator --config CompanionChallenges/UniversalityAndUniqueness/comparator.json
```

The [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035) and [manuscript](https://doi.org/10.6084/m9.figshare.35322865) refer to Jason Zalev, *Unifying particles and gravity with relational quantum frames from algebraic first principles* (2026).
