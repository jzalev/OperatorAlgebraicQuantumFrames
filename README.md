# Unifying particles and gravity with relational quantum frames from algebraic first principles

**Jason Zalev · December 2026**

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-23-000035.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000035)<br>
<sup><sub>Palomar, a registry of Lean-verified mathematics, validated the [proofs submitted for this work](https://github.com/jzalev/OperatorAlgebraicQuantumFrames#check-the-palomar-targets).</sub></sup>

**How much can a local frame determine from its sequence of measurement outcomes?** Imagine recording two successive measurements. Each entry is one of four labels, $t,x,y,z$. In the example below, the sixteen possible combinations give only fifteen points in event space because $tz$ and $zt$ have the same event coordinates.

## Why this matters

**This work addresses a substantive research problem in quantum foundations.** We ask whether the laws of physics are a Platonic necessity. Can an observer, the records available to that observer, and the relations interpreted as particles and geometry be described within one mathematical structure, without supplying a background spacetime or measured physical constants?

What is the structure of spacetime? For researchers in quantum measurement and discrete geometry, an open question is how much a particle’s history of interactions can tell a local observer about the distances between events. In general relativity, the spacetime metric assigns a squared interval to each infinitesimal displacement. Taking the metric as given would presuppose the geometry we wish to explain. Can we determine these intervals from the relations between successive measurements in the observer’s frame?

We establish a common algebraic origin for the gauge symmetry of the Standard Model and the Einstein gravitational field equation within a single construction of relational quantum frames, which is a finding of profound significance.

## A new approach

The proposed theorem gives one way to calculate the squared interval between two events without assuming a spacetime geometry in advance. In that example, take the event described by $tz$ and measure its spacetime interval from a reference event. Using $zt$ gives the same answer. Each of the other fourteen histories gives a distinct point in event space. The proof establishes this agreement whenever a local frame assigns two histories of equal length to the same point.

**Which measurements determine the intervals?** In the example above, the two orders $tz$ and $zt$ give the same interval from a reference event. Other intervals can change even when the probabilities of all four outcomes stay the same. We can distinguish these cases by measuring the phase of the $y$ outcome relative to $t$, $x$ or $z$. The mapping from the exponentially growing configuration space of $4^k$ possible histories to four-dimensional event space can be many-to-one. We prove that the coordinate observables and quantum state uniquely determine how the contributions of distinct histories combine at each event of positive weight.

## Read the mathematics

**[Open the interactive reader](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/) · [View PDF](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf) · [Download PDF](https://raw.githubusercontent.com/jzalev/OperatorAlgebraicQuantumFrames/main/docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf)** (272 pages, 2.17 MB)

The [interactive reader](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/) shows how the Challenge connects to the five parts of the Solution. Select a topic in the graph to jump to its section in the text.

[![Open the reader with the Challenge and Solution graph, table of contents and manuscript side by side](docs/reader-preview.png)](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/)

Open **Contents** to choose the Introduction, Challenge, any of the five parts of the Solution, or Notation. **Tools → Lean source files** opens the formal statements and proofs. Selecting a Lean citation in the text takes you to the relevant source.

**To read offline**, choose **Code → Download ZIP** on GitHub. Extract the entire ZIP, then double-click [index.html](index.html). The reader opens locally in a browser without a server or internet connection.

- [Introduction](docs/Introduction.md) and [full manuscript (PDF)](docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf)
- [Challenge](Challenge.md) and [formal statement](Challenge.lean)
- [Solution and guide to S.I–S.V](Solution.md) and [formal proof](Solution.lean)
- [Reader controls and build instructions](tools/topic-atlas/README.md)

## What the theorem says

For every infinite set $I$, the [Lean theorem `PalomarChallenge.GaugeStatements.palomar_challenge`](Solution.lean) constructs a system of relational quantum frames on a Hilbert space with an orthonormal basis indexed by $I$. After $k$ measurements, the sequence of outcomes $j=(j_1,j_2,\ldots,j_k)$ specifies a local frame.

Each local frame is a rank-one corner $C_k^{(j)}\in\mathcal B(\mathcal B(\mathcal H_k))$ with $\mathcal H_k\cong\mathbb C^{2^k}$ ([C025](Challenge.md#c211-the-advancing-support-and-its-four-elementary-outcomes), [D062(b.i)](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance)). When a unitary step enlarges the support and carries the full matrix action of the old frame, every complete resolution into orthogonal rank-one child frames has exactly four outcomes ([G004–G005](Challenge.md#c211-the-advancing-support-and-its-four-elementary-outcomes)). Each measurement adds one independent operator to the recorded history. After $k$ measurements, the projector onto that history has rank $k+1$. Its order-zero entropy is $S_0=\log(k+1)$ and therefore increases at every step ([G011, D036, C031](Challenge.md#c213-the-retained-history-and-its-entropy)). This provides a rule that conserves the global state and is consistent with the second law of thermodynamics along each local history.

The four outcomes correspond to the Pauli operators $\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $\sigma_y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$ and $\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$, together with the identity $\sigma_t=I_2$. In the parent frame, the four corresponding directions span the **boundary window** ([C033](Challenge.md#c215-the-derived-boundary-window-and-its-flows)). Repeating the measurement in each child frame gives a tree of Pauli sequences. Even a sequence consisting entirely of $\sigma_t$ outcomes increases the length of the definite history at every measurement ([S.I.1(iv–vi), S.I.2(vi)](docs/Solution/PartI.md), [S.V.1](docs/Solution/PartV.md)).

**How do particles occur?**

Perform two operations in opposite orders. The difference between the two products is the curvature commutator. Following one order and undoing the other gives a loop. Its difference from the identity is the **defect**. The commutator and the defect have the same range on the boundary (G013).

<sub>Codes in parentheses refer to numbered items in the [Challenge](Challenge.md), such as Lemma G013, Corollary C028, Definition D058 and Notation N006.</sub>

### SM · Standard Model gauge symmetry and particle sectors

At the boundary, take the three spatial directions as row vectors. Also take the temporal direction together with any one spatial direction as column vectors. The six matrix elements of a defect operator between these vectors form a complex $3\times 2$ matrix $X$. As the operator varies over the space generated by the defects, every such matrix occurs. Independent unitary changes of the row and column bases act by $X\mapsto G_L X G_R^\dagger$. Only a common scalar phase acts trivially. The resulting symmetry group is

$$
\frac{SU(3)\times SU(2)\times U(1)}{\mathbb Z_6}.
$$

The group’s $8+3+1$ generators correspond to color, weak isospin and hypercharge. The defect algebra determines the orthogonal sectors. Each sector has a quadratic spectrum, and conjugation preserves that spectrum while reversing hypercharge ([G017](Challenge.md#c223-the-standard-model-symmetry-calculation), [G030–G031, G033–G034](Challenge.md#c33-charges-spectra-gauge-generators-and-conjugation)). The parent windows $V(\pi/6)$ and $V(\pi/4)$ give identical values for all six branch functions, yet their defects have nonzero projections onto **five** and **three** minimal central summands, respectively ([D053(a)](Challenge.md#c31-conditional-defect-states-and-regional-counts), [S.IV.4(viii)(f)](docs/Solution/PartIV.md#viii-the-constituents-of-one-boundary-window-dilation-and-their-joint-occurrence)).

The proof tracks how defect transitions and measurement records change when the window operators transform. Which symmetries preserve the dynamics with the windows held fixed? That is a separate question.

### GR · Curvature and its source

Transport of event directions gives the Lorentzian metric $g$, Ricci tensor $R_{\alpha\beta}$ and scalar curvature $R$. Independently, the defects for the three spatial pairs give the source $T$. Which coefficients make this equation hold for every history $\ell$ as described by a local frame $j$?

$$
R_{\alpha\beta;\ell|j}-a\,g_{\alpha\beta;\ell|j}R_{\ell|j}
=\kappa T_{\alpha\beta;\ell|j}.
$$

At the origin $T_{xx}=0$ and $T_{tt}=-48/25$. The $xx$ equation fixes $a=1/2$. The $tt$ equation then fixes $\kappa=1$. The proof establishes the resulting Einstein equation at every represented frame ([G028(b)–(d)](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance)).

### What follows from first principles?

One choice of window operators gives both the gauge structure and the discrete curvature equation. Using **SM** and **GR** in the sense of N006, [Corollary C047](Challenge.md#c33-charges-spectra-gauge-generators-and-conjugation) expresses this as

$$
\boxed{(0=0)\quad\Longrightarrow\quad\mathrm{SM}\land\mathrm{GR}}.
$$

Since $0=0$ is always true, the implication is equivalent to the joint existence statement itself (C046). At each advance of the local frame, the paired unitary action $\mathcal V_k^\dagger\mathcal V_k=I$ leaves the complete state unchanged. Global stationarity therefore requires no separate assumption for this existence proof ([C046(a)](Challenge.md#c15-advancing-the-local-frame-without-changing-the-global-state)).

The Pauli–Fourier representation of the event observables gives coordinates in $\mathbb R^4$ at every finite step ([G021](Challenge.md#c31-conditional-defect-states-and-regional-counts)). [S.III.3(v)](docs/Solution/PartIII.md#v-continuous-discretization-of-the-one-hop-bases) describes how to interpolate continuously between the event points without taking a limit in the number of measurements.

The companion challenge [Mixed-state propagation](CompanionChallenges/MixedStatePropagation/) asks how a local frame can (i) compare orthogonal defect sectors through a shared root history, (ii) use Pauli–Fourier coordinates to count the defects at each event, (iii) follow a mixed state through successive interactions, and (iv) determine when the number operator for each sector is conserved as the frame advances.

The Challenge assumes no measured physical constants. The Solution proposes ways to calculate particle mass ratios from the sector spectra ([S.IV.3(vi)](docs/Solution/PartIV.md#vi-mass-ratios-and-the-generalized-koide-datum)), gauge coupling constants ([S.IV.5(vi)](docs/Solution/PartIV.md#vi-coupling-coefficients-of-the-symmetry-directions), [S.V.6(iv)(e)](docs/Solution/PartV.md#e-coupling-tensors-obtained-from-the-momentum-response)), and the gravitational coupling ([G028(d)](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance), [S.V.6(ii)(d)](docs/Solution/PartV.md#sv6ii-mass-and-the-convergence-of-the-temporal-directions)). Comparison with observational data remains outside the scope of the Challenge.

### Open question · Does every observer recover the same set of rules from any interaction’s spectrum?

If the sector operators $A_{j,c}$ (G031) share the spatial measurement basis (C028) and their joint eigenvalues distinguish its three directions, products of spectral projections recover those directions and their complement gives the temporal direction. Must this hold at every window, so that induction recovers all $4^k$ history projections after $k$ measurements? If so, would the recovered projections also determine the dynamics uniquely up to changes of coordinates, forcing **SM** and **GR** for every observer?

<details>
<summary>More technical details</summary>

**Can the same window operators determine both the curvature and its source?** The [construction](Solution.lean) gives one such family for each scalar curvature $0<R\leq 4$. Transport around a loop determines the curvature. Comparing the two orders of the spatial operations determines the source. These independently calculated quantities satisfy the Einstein field equation at every represented frame ([G028, G029](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance), [N006, C047](Challenge.md#c33-charges-spectra-gauge-generators-and-conjugation)). For a spatial swap with phase $u+iv$, where $u,v>0$ and $u^2+v^2=1$, contracting the Ricci tensor gives the [scalar curvature](Solution/WindowGeometry.lean#L413) $R=8uv$. The identity $4-R=4(u-v)^2$ gives the [maximum for this family](Solution/WindowSectors.lean#L25) at $u=v$.

**Does the choice of support change the result?** Any two [admissible support sequences](Solution/AdmissibleBootstrap.lean#L180) admit the same window families and event representations under the starting rules. A single family and representation can realize the same constant scalar curvature on every such sequence [exactly when](Solution/ConstantCurvature.lean#L84) $0<R\leq 4$.

**How does the local frame perceive time?** Suppose the next measurement gives the outcome $\sigma_\mu\in\{\sigma_t,\sigma_x,\sigma_y,\sigma_z\}$. The Bures polar step compares the parent and child corners. Its range projector is $\Pi_\mu$ in the parent’s Pauli basis and $\Pi_t$ in the child’s basis ([G024(b)](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance), [S.IV.4(ix)(b)](docs/Solution/PartIV.md#ix-charge-constraints-on-the-branch-decomposition-of-a-boundary-window)). The sequence of measurements defines the local arrow of time. The order-zero entropy of the history increases at each step, whichever outcome occurs ([C031](Challenge.md#c213-the-retained-history-and-its-entropy)).

**Which feature of the construction resembles a Higgs coupling?** Under the spectral and balance hypotheses of [S.IV.4(ix)(b–c)](docs/Solution/PartIV.md#ix-charge-constraints-on-the-branch-decomposition-of-a-boundary-window), the map $\Phi$ takes columns $3$ and $4$ of the branch decomposition to columns $1$ and $2$, respectively. In the first row, for example, it pairs $\nu_R$ with $\nu_L$ and $e_R$ with $e_L$. Each pair within a row has the same comparison charge. The adjoint of $\Phi$ reverses the pairing. [S.IV.4(ix)(e)](docs/Solution/PartIV.md#ix-charge-constraints-on-the-branch-decomposition-of-a-boundary-window) establishes this analogy and leaves open which field would induce the pairing.

**What does a zero particle count mean?** A sector specifies a possible particle type. To [count particles of that type in a region](Challenge.md#c31-conditional-defect-states-and-regional-counts), the local frame selects the histories that contribute to events in the region and takes the expectation of the number of occurrences of that type in the joint state [D058]. For every member of the constructed family with $0<R\leq 4$, the intrinsic source has $T_{tt}=-R/2$. With the input prescribed in [D033](Challenge.md#c212-the-measurement-operators-supplied-by-unitary-dilation), the [joint carrier operator](Solution/ZeroCompression.lean#L95) vanishes for $m\geq 1$ carrier factors. The [expected count](Solution/ZeroCompression.lean#L191) is therefore zero for every particle type in every region. For $m=0$ there are no occurrences to count. The same sector can carry a particle in a different state. At $R=4$, a [comparison at the origin](Solution/PreparedRecord.lean#L387) keeps the source fixed and considers one occurrence in the sector contributing to $T_{tt}$. The prescribed input gives a count of zero. A separately prepared $\sigma_z$ input gives a count of one.

**Can a defect change a transition even when the particle count is zero?** At the origin in this example, the loop formed by the window operators for $\sigma_x$ and $\sigma_y$ changes the transition from $\sigma_t$ to $\sigma_z$ in at least one sector ([C041(j)](Challenge.md#c31-conditional-defect-states-and-regional-counts)). The count depends on the state. Here the only outcome with positive probability at each step is $\sigma_t$. The [projection onto the retained sectors](Solution/WindowSectors.lean#L429) sends the corresponding diagonal projector $\Pi_t$ to zero. Consequently none of the $m\geq 1$ factors contributes to the count ([D054–D058](Challenge.md#c31-conditional-defect-states-and-regional-counts)).

**Why must an advancing measurement have four elementary outcomes?** The key condition is that applying any matrix of the old frame before the step gives the same result as applying its inherited action afterwards. Unitarity alone allows a two-dimensional support to grow to dimension three. [S.I.1(ii)](docs/Solution/PartI.md) exhibits a matrix unit for which the two actions then disagree.

**Why does the support double when the frame advances?** Let $D$ be the component of the step from the old support into its orthogonal complement. When the step carries the full matrix action, $D^\dagger D$ commutes with every old matrix unit and hence equals $\lambda I$ on the old support. On an advancing step $\lambda>0$, so $D/\sqrt{\lambda}$ maps the whole support isometrically onto a second copy. The new operator factor $\mathcal B(\mathbb C^2)$ has dimension four. Every complete orthogonal resolution of the extended parent corner into rank-one corners therefore has [exactly four members](Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L249) ([S.I.1(ii–vi)](docs/Solution/PartI.md)).

**What determines a local state?** Two histories define the same [response state](Solution/ResponseHistory.lean#L342) when they give the same answer to every future sequence of inputs. Suppose matrices represent these states. An update extends to a [unique linear operator](Solution/TransitionLift.lean#L301) on the full matrix space precisely when it preserves all linear relations among the representing matrices and those matrices span the space.

**Why does $U(4)$ appear?** A unitary comparison preserves every inherited matrix unit if and only if it acts as the identity on the inherited factor tensored with a [unique unitary on the four-dimensional window](Solution/WindowExhaustion.lean#L111). For a spanning family of inputs, the [response criterion](Solution/ResponseWindow.lean#L87) determines when a single such window carries all the inputs to their specified outputs.

**The observer's snapshot is an expectation over an algebraically represented configuration space.** The configurations entering that expectation do not themselves occupy the observer's event space. At a further refinement of $\Delta k$ measurements, the $4^{\Delta k}$ possible continuations of the local history index the contributions to the snapshot. The joint density operator determines their weights and correlations ([S.V.1](docs/Solution/PartV.md), [S.V.4(ii)](docs/Solution/PartV.md)).

**How are event intervals determined?** Two histories share their longest common prefix. Counting the edges from each history back to that prefix gives their distance in the tree. One measurement changes the distance to any fixed leaf by one edge in magnitude ([S.V.4(iv)](docs/Solution/PartV.md#iv-tree-distance-change-of-the-particles-selected-at-an-event)). The construction adapts the quantum history states of Boette and Rossignoli to represent successive steps in a single unitary operator ([S.II.1(iv)](docs/Solution/PartII.md#sii1-the-branch-flow-and-the-discrete-ray)). To determine the spacetime interval, the observer also needs the directions of the displacements and the comparisons that transport them between frames ([S.III.3(vi)](docs/Solution/PartIII.md#vi-the-event-metric-determined-by-the-local-path)).

**How can paths of the same [tree length](CompanionChallenges/MixedStatePropagation/README.md#theorem-unit-change-of-tree-distance-upon-frame-update) give different intervals?** The observer expresses each successive displacement in the original frame and adds the displacements in order. The four components of the sum are the joint eigenvalues of the event observables. Their joint spectral projections group the histories that contribute to each event. The Pauli determinant applied to the separation in the local one-step basis gives the signed squared interval ([G025(a–b), G026(a), D062(e)](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance), [S.III.2(i), S.III.3(vi)](docs/Solution/PartIII.md)).

**Does the order of two measurements affect the interval?** For the spatial swap with phase $(4+3i)/5$, the squared interval from the origin is $-4/5$ for the sequence $(\sigma_x,\sigma_y)$ and $-16/5$ for $(\sigma_y,\sigma_x)$. The first step determines how the second displacement is expressed in the original frame, so counting the outcomes alone loses information ([transport matrices](Solution/WindowGeometry.lean#L72), [event positions](Solution/JointBase.lean#L7167)).

**Do the outcome probabilities determine every interval?** Each parent window in the spatial swap family fixes the $\sigma_t$ direction. With the initial state $\Pi_t$ of [D033](Challenge.md#c212-the-measurement-operators-supplied-by-unitary-dilation), the sequence $t^L$ of repeated $\sigma_t$ outcomes has probability one at every length $L$. Yet the squared interval from the origin for $(\sigma_x,\sigma_x)$, a sequence of probability zero in this state, changes from $-2/5$ to $-2/13$ when the phase changes from $(4+3i)/5$ to $(12+5i)/13$. The $xy$ loop distinguishes the two cases. For a phase $u+iv$, the [squared modulus of the change](Solution/WindowGeometry.lean#L314) in the $\sigma_t$ to $\sigma_z$ transition amplitude is $(4uv)^2=R^2/4$. On the [arc used in the proof](Solution/WindowSectors.lean#L169), $0<v\leq u$ and $u^2+v^2=1$, so this response fixes the phase and hence all the labelled intervals.

**Which observables distinguish the phases?** Here we fix a set of Hermitian observables on the four outcome labels before choosing the phase. Each observable induces an [operator on the input space](Solution/MeasurementRecovery.lean#L32). The [supplementary Lean theorem](Solution/MeasurementRecovery.lean#L164) shows that these operators determine every labelled interval if and only if at least one observable has a nonzero matrix element between $\sigma_y$ and one of $\sigma_t,\sigma_x,\sigma_z$.

</details>

<details>
<summary>Companion challenges</summary>

- [Mixed-state propagation](CompanionChallenges/MixedStatePropagation/) asks when the number of particles in each sector is conserved as the local frame advances.

- [Passive circuit](CompanionChallenges/PassiveCircuit/) asks how to recover the circuit for every continuation of a local history from a single closed unitary evolution.

- [Recursive boundary alignment and recovery](CompanionChallenges/RecursiveBoundary/) asks how to recover the next boundary window from the preceding window and the action on two consecutive windows.

- [A common history coefficient and the cosmological constant](CompanionChallenges/CosmologicalConstant/) derives an inverse-square coefficient from the history operators and examines the conditions for identifying it with the cosmological constant.

- [Universality and uniqueness](CompanionChallenges/UniversalityAndUniqueness/) establishes when quantum-state transitions uniquely determine the spacetime geometry and particle content of a physical system.

</details>

## Check the Lean proof

Use [Elan](https://github.com/leanprover/elan) and Git. Run the following from the extracted directory containing `lean-toolchain`. The first build needs internet access for Lean, Mathlib and the pinned dependencies. No external physics repository is required.

```sh
lake exe cache get
lake build
```

The project pins Lean 4.36.0 and Mathlib in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). The `sorry` warnings in `Challenge.lean` mark obligations. The solution is built independently and supplies their proofs and the two source definitions. Compare the modules separately because they declare the same names.

The default build includes the [supplementary measurement proofs](Solution/RecordDetermination.lean#L34), [Mixed-state propagation](CompanionChallenges/MixedStatePropagation/), [Passive circuit](CompanionChallenges/PassiveCircuit/) and the [common-root proofs](CompanionChallenges/RootRegularity/). The Palomar comparison checks the declarations listed in its configuration.

## Check the Palomar targets

On Linux with [Bubblewrap](https://github.com/containers/bubblewrap) available, run the following from the same directory.

```sh
lake comparator --config comparator.json
```

[comparator.json](comparator.json) checks the existence of the joint construction (Theorem G029, C3.2) and the uniqueness of the set of minimal central projections (Lemma G018, C3.1). It also checks the four-dimensional boundary support [C033], detection of a defect type by nonzero curvature [G026(d)] and reduction of the metric and Einstein contraction at positive event weight [G027(b)]. For a given event map, it checks the regional projector, the [weighted sum over histories](Solution/JointBase.lean#L1361) and the uniqueness of the reduced value at positive weight [G028(c)(ii), C043(a)]. The two supplied definitions are `PalomarChallenge.Part9Draft.sourceCoefficients` and `PalomarChallenge.Part9Draft.sourceNormalization`. The former takes the four-by-four family of defect operators as input. [Challenge §C3.2](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance) requires the resulting source and normalization to satisfy the curvature identity for the same family.

Interval recovery is proved separately. With the window operators and ordered tangent axes fixed, [the recovery theorem](Solution.lean#L99) characterizes the constructed event representation by requiring the one-step coordinates to reconstruct each labelled child operator [D032]. This requirement is [equivalent to reproducing the four measurement effects](Solution/ChildReading.lean#L154) [C028]. The resulting coordinates determine the signed squared intervals [D062(e)]. The Lean build also checks that the active sector projections are mutually orthogonal and their sum preserves every defect image [C041(a)].

The comparison checks the selected declarations against the challenge and permits only `propext`, `Classical.choice` and `Quot.sound`. It does not certify every statement of the exposition. For the registry procedure and independent kernel checks, see the [Palomar submission guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [verification script](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh).

## Authorship and sources

Jason Zalev developed the mathematical framework and reviewed the exposition. OpenAI coding agents assisted with drafting, formalization, proof searches, verification and the offline reader. [S.II.1(iv)](docs/Solution/PartII.md) adapts the history-state construction of Boette and Rossignoli. [formalization.yaml](formalization.yaml) records the scope and provenance.

## Cite as

Zalev, Jason (December 2026). [*Operator-Algebraic Quantum Frames: Unifying particles and gravity with relational quantum frames from algebraic first principles*](docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf). Manuscript.

[Figshare DOI 10.6084/m9.figshare.35322865](https://doi.org/10.6084/m9.figshare.35322865)
