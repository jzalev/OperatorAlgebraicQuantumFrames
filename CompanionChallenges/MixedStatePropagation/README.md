# Mixed-state propagation in relational quantum frames

When the observer advances one step, a particle can leave the region being counted, change its type, or contribute through interference. **How can the observer distinguish these effects using the original joint density operator?** Which totals must stay the same through every allowed transition?

A local frame describes a nonlocal part of the system by a density operator. When that operator has rank greater than one, the local frame sees a mixed state [[S.V.1]](../../docs/Solution/PartV.md#sv1-the-nonlocal-density-operator-seen-by-a-local-frame).

## Operator Algebraic Quantum Frames

The [main OAQF Challenge](../../Challenge.md) asks whether one family of relational quantum frames can realize the Standard Model gauge symmetry and satisfy the Einstein gravitational field equation. The model maps a sequence of quantum measurements to particles and fields in $\mathbb R^4$ event space. Continuous interpolation of the one-hop bases represents the field equation at every center and on every overlap [[S.III.3(v)]](../../docs/Solution/PartIII.md#v-continuous-discretization-of-the-one-hop-bases).

This standalone challenge draws on Part S.V of the same [Solution](../../Solution.md). It follows the regional particle counts defined in [[C3.1]](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/#topic-YzpDMy4x) through a frame update [[S.V.4]](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/#topic-czpWLjQ6c2VjdGlvbg) and asks which combinations of those counts are conserved for every incoming state [[S.V.5(iv)]](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/#topic-czpWLjUoaXYpOnN1YnNlY3Rpb24).

## Read the mathematics

**[Open the interactive reader](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/)** to explore how the Challenge connects to the five parts of the Solution. Select a topic in the graph to jump to its section in the text.

[![Open the reader with the Challenge and Solution graph, table of contents and manuscript side by side](../../docs/reader-preview.png)](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/)

Open **Contents** to choose the Introduction, Challenge, any of the five parts of the Solution, or Notation. **Tools → Lean source files** opens the formal statements and proofs. Selecting a Lean citation in the text takes you to the relevant source.

## A local history and its continuations

Each measurement has four possible outcomes, labelled by $\Lambda=\{t,x,y,z\}$. A local history after $k$ measurements is a word $j=(j_1,\ldots,j_k)\in\Lambda^k$. To compare two successive observations, fix a final length $K>k$. The number of measurements still to be recorded is $\Delta k=K-k$ [[S.III.1]](../../docs/Solution/PartIII.md#siii1-future-state-event-positions-and-one-unit-forward-distance).

The set of histories of length $K$ that extend $j$ is

$$
J_{\Delta k|j}=\{(j,\eta):\eta\in\Lambda^{\Delta k}\}
\subseteq\Lambda^K.
$$

Thus $\Lambda^k$ lists possible local histories, whereas $J_{\Delta k|j}$ lists the $4^{\Delta k}$ completions of **one** such history. On recording $\mu\in\Lambda$, the local history becomes $j'=(j,\mu)$. The $4^{\Delta k-1}$ remaining completions have the form $\ell=(j',\xi)$ with $\xi\in\Lambda^{\Delta k-1}$. Their total length is still $K$ [[S.V.6(i)(b)]](../../docs/Solution/PartV.md#sv6i-shared-histories-and-the-comparison-of-two-successive-snapshots).

### Theorem [Unit change of tree distance upon frame update]

The possible measurement histories form a recursive tree. Each outcome extends a history by one edge. For this comparison, the histories of length $K$ are the leaves.

Consider the path from $j$ to a fixed history $i$. If the path begins with the edge from $j$ to $j'$, the frame advances along that path and the distance to $i$ decreases by one. Otherwise the path from $j'$ to $i$ passes back through $j$, so the distance increases by one.

The **shared root** $j\wedge i$ of two histories is their longest common prefix [[S.III.1]](../../docs/Solution/PartIII.md#siii1-future-state-event-positions-and-one-unit-forward-distance). The distance $d(j,i)=|j|+|i|-2|j\wedge i|$ counts the edges between them.

At refinement level $k$, two distinct histories $a,b\in\Lambda^k$ agree on the first $r=|a\wedge b|$ outcomes. This common definite history measures their temporal overlap. Each branch extends $k-r$ edges beyond the shared root, so their spatial separation in the configuration tree is $d(a,b)=2(k-r)$ edges. Neither history precedes the other in the prefix order. Distances in event space are computed from the frame’s coordinate observables.

When a measurement gives outcome $\mu$, the local frame advances from $j$ to $j'$, increasing the history length by one. The tree distance from the local frame to a stationary leaf $i$ changes by

$$
\delta_\mu(i)=d(j',i)-d(j,i)
=\begin{cases}
-1 & \text{if } j' \text{ is a prefix of }i,\\
+1 & \text{otherwise}.
\end{cases}
$$

Opposite changes can cancel in a mean. Their squares still register every step [[S.V.4(iv)]](../../docs/Solution/PartV.md#iv-tree-distance-change-of-the-particles-selected-at-an-event). For the diagonal operator $\Delta_\mu\mathsf d_j$ with entries $\delta_\mu(i)$ and any positive density $R$ on those histories, even one restricted to an event region, this gives

$$
(\Delta_\mu\mathsf d_j)^2=I,\qquad
\operatorname{Tr}\!\left[R(\Delta_\mu\mathsf d_j)^2\right]
=\operatorname{Tr}R.
$$

## Pauli–Fourier coordinates and their inverse

An event is specified by four real coordinates relative to an observer’s local frame. The Pauli–Fourier transform maps a sequence of measurements to the observable event-space coordinates in that frame. The spatial components define a snapshot of the three-dimensional space the observer perceives [[S.III.1]](../../docs/Solution/PartIII.md#siii1-future-state-event-positions-and-one-unit-forward-distance).

Write $L=\Delta k$. For a word $s\in\Lambda^L$, let $Q_s=\sigma_{s_1}\otimes\cdots\otimes\sigma_{s_L}$. With $\mathrm i^2=-1$, the identity and the three Pauli matrices are

$$
\sigma_t=I_2,\quad
\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
\sigma_y=\begin{pmatrix}0&-\mathrm i\\\mathrm i&0\end{pmatrix},\quad
\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

Commuting two Pauli matrices gives a sign $\chi(u,v)$. It is $+1$ if $u=v$ or either letter is $t$, and $-1$ otherwise. Multiplying the signs along two words gives the kernel

$$
\widehat Q_L^{(s\cdot\eta)}
=2^{-L}\operatorname{Tr}
  (Q_\eta^\dagger Q_s Q_\eta Q_s^\dagger)
=\prod_{r=1}^{L}\chi(s_r,\eta_r).
$$

For each $\alpha\in\Lambda$, the Pauli–Fourier transform gives the observable position coordinate $x_{(j,\eta)|j}^{\alpha}$ for every continuation $\eta$. Its inverse recovers the coefficients $a_{s|j}^{\alpha}$ from all these values.

$$
\boxed{x_{(j,\eta)|j}^{\alpha}=\sum_{s\in\Lambda^L}a_{s|j}^{\alpha}\widehat Q_L^{(s\cdot\eta)},\qquad a_{s|j}^{\alpha}=4^{-L}\sum_{\eta\in\Lambda^L}x_{(j,\eta)|j}^{\alpha}\widehat Q_L^{(s\cdot\eta)}.}
$$

The inverse works because different rows of the kernel are orthogonal and each row has squared length $4^L$. At $L=0$ the empty product is one.

### From Pauli–Fourier coefficients to the event observable

An **observable** is a self-adjoint operator on the Hilbert space representing the histories and carrier factors. Its spectral projections specify the possible measurement outcomes [[D061(a)]](../../Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance). To measure an event position, the observer uses four commuting observables, one for each coordinate [[D057(a)]](../../Challenge.md#c31-conditional-defect-states-and-regional-counts).

On the record space $\ell^2(J_{L|j})$, let $E^J_{\ell\ell}$ project onto the basis vector for history $\ell$. Each row $s$ of the Pauli–Fourier kernel gives a diagonal record operator [[S.III.3(vi)(b)]](../../docs/Solution/PartIII.md#vi-the-event-metric-determined-by-the-local-path) of the form

$$
Z_s^{(j)}=\sum_{\eta\in\Lambda^L}\widehat Q_L^{(s\cdot\eta)} E^J_{(j,\eta),(j,\eta)}.
$$

The observable $A_{k+L}^{(j|\alpha)}$ is the operator with Pauli–Fourier coefficients $a_{s|j}^{\alpha}$ and eigenvalues $x_{\ell|j}^{\alpha}$. Its two expansions are

$$
\boxed{A_{k+L}^{(j|\alpha)}
=\sum_{s\in\Lambda^L} a_{s|j}^\alpha Z_s^{(j)}
=\sum_{\ell\in J_{L|j}}x_{\ell|j}^\alpha E^J_{\ell\ell}.}
$$

Conversely, the trace over the record space recovers the coefficients,

$$
a_{s|j}^{\alpha}=4^{-L}\operatorname{Tr}_J\!\left(Z_s^{(j)}A_{k+L}^{(j|\alpha)}\right).
$$

All four coordinate operators are diagonal in the same record basis [[S.III.1]](../../docs/Solution/PartIII.md#siii1-future-state-event-positions-and-one-unit-forward-distance). Their joint eigenvalue on history $\ell$ is its event position $x_{\ell|j}$. Two histories describe the same event exactly when all four coordinates agree [[G021]](../../Challenge.md#c31-conditional-defect-states-and-regional-counts). The frame comparisons determine these coordinates by adding the successive displacements in the receiving frame [[S.III.3(vi)(a)]](../../docs/Solution/PartIII.md#vi-the-event-metric-determined-by-the-local-path).

### Example [Squared interval in Minkowski space]

What squared interval does the local frame assign to the event of history $\ell$ relative to a reference event $y$? The four columns of $\mathbf E_{\ell|j}$ are the one-hop displacements at $\ell$ expressed in frame $j$ [[D062(d)]](../../Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance) [[S.III.3(vi)(c)]](../../docs/Solution/PartIII.md#vi-the-event-metric-determined-by-the-local-path). In this basis the separation has components $v=\mathbf E_{\ell|j}^{-1}(x_{\ell|j}-y)$. The Pauli determinant gives the signed squared interval [[G024(a), D062(e)]](../../Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance)

$$
s_{\ell|j}^{\,2}(y)
=\det\!\left(\sum_{\alpha\in\Lambda}v^\alpha\sigma_\alpha\right)
=(v^t)^2-(v^x)^2-(v^y)^2-(v^z)^2.
$$

These intervals are the eigenvalues of the squared-distance observable [[D064(b)]](../../Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance)

$$
\boxed{\mathsf S_{|j}^{J;L}(y)
=\sum_{\ell\in J_{L|j}}s_{\ell|j}^{\,2}(y)\,E_{\ell\ell}^{J}.}
$$

In the [two-measurement example](../../README.md#why-this-matters), the histories $tz$ and $zt$ have the same event coordinates and metric. They therefore give the same eigenvalue of the squared-distance observable for every reference event $y$.

## Which defect sectors can occur?

Each possible outcome determines a unitary action on a four-dimensional space called the **boundary window**. Performing two updates in opposite orders need not give the same result. Following one order and undoing the other gives a loop. The **defect** of the loop is the change it produces in a window operator [[S.II.3(ii)]](../../docs/Solution/PartII.md#ii-oriented-plaquette).

For a unitary parent window $V$ acting on the space of complex $2\times2$ matrices, let $B_\mu$ act by left multiplication by $\sigma_\mu$ [[S.II.2(ii)]](../../docs/Solution/PartII.md#ii-the-typed-pauli-branch-action). The child actions $V_\mu$, the loop $W_{\mu\nu}$ and its defect on a window operator $X$ are

$$
\begin{aligned}
V_\mu&=B_\mu V B_\mu^\dagger,\\
W_{\mu\nu}&=V_\mu V_\nu V_\mu^\dagger V_\nu^\dagger,\\
D_{\mu\nu}(X)&=W_{\mu\nu}XW_{\mu\nu}^\dagger-X.
\end{aligned}
$$

The six pairs of distinct outcomes give six faces. To separate defect types, the construction groups the window operators into orthogonal sectors that the face actions preserve. A **central projection** belongs to the generated algebra $\mathcal B_V$ and commutes with every member of it. Each minimal nonzero central projection $P_c$ selects one sector. The corresponding **central summand** is $P_c\mathcal B_V$ [[S.IV.2(i)]](../../docs/Solution/PartIV.md#i-orthogonal-sectors-of-the-signature-and-defect-actions).

<details>
<summary>How the window determines which sectors are active</summary>

For a face $p$ and matrix units $E_{ab}$ of the window, put $X_{p,ab}=D_p(E_{ab})$. The positive matrix $G_p=\sum_{a,b}X_{p,ab}X_{p,ab}^\dagger$ records the response on that face. Let $F_p(u)$ project onto its eigenspace of eigenvalue $u$. The algebra $\mathcal B_V$ is the complex star algebra generated by the loop conjugations and all maps $X\mapsto F_p(u)XF_q(v)$ [[S.IV.2(i)]](../../docs/Solution/PartIV.md#i-orthogonal-sectors-of-the-signature-and-defect-actions).

Let $\mathcal D_V$ be the smallest linear space containing the defect images and closed under $XY^\dagger Z$ [[S.IV.1(ii)]](../../docs/Solution/PartIV.md#ii-closure-of-the-defect-images-under-xydagger-z). A sector is **active** if $P_c X\ne0$ for some $X\in\mathcal D_V$. If $S$ is the sum of the active projections, the minimal central projections of $S\mathcal B_V S$ are exactly the original minimal central projections satisfying $P_cS=P_c$. Thus restricting to the active part preserves the identity of each retained sector.

</details>

For each face, a branch function records how the loop redistributes the temporal basis state among the four outcomes [[S.IV.4(vi)]](../../docs/Solution/PartIV.md#vi-the-unitary-dilation-and-its-outer-product-components). Even an observer with access to all six branch functions cannot in general infer the active sectors. For the family of parent windows $V(\theta)$, the six functions agree at both angles below [[S.IV.4(viii)(f)]](../../docs/Solution/PartIV.md#viii-the-constituents-of-one-boundary-window-dilation-and-their-joint-occurrence). The same twelve matrix units contribute, but the window groups them differently.

| Parent angle | Active sectors | Ranks |
| --- | ---: | --- |
| $\pi/6$ | 5 | $4,2,2,2,2$ |
| $\pi/4$ | 3 | $4,4,4$ |

Here the distinction comes from the action of the loop on all the matrix units. If a diagonal loop has entries $w_i$, conjugation multiplies the matrix unit in row $i$, column $h$ by $w_i\overline{w_h}$. In this family equal nontrivial ratios belong to the same active sector. At $\pi/4$ two pairs of ratios coincide.

The window determines which types are available. The joint state determines which of them are **occupied** at an event.

## Counting defects at an event

A sector projector answers a yes-or-no question about **one occurrence**. A number operator counts how many occurrences have that type [[S.V.4(i)]](../../docs/Solution/PartV.md#i-the-regional-count-of-an-orthogonal-defect-type). If two occurrences both have type $c$, each test returns one and the number operator returns two.

On a history $\ell$ with $m_\ell$ represented occurrences, let $P_{\ell,c}^{[a]}$ test for type $c$ on factor $a$ and act as the identity on every other factor. On a joint assignment of types $(c_1,\ldots,c_{m_\ell})$, the number operator

$$
\widehat N_{\ell,c}=\sum_{a=1}^{m_\ell}P_{\ell,c}^{[a]}
$$

has eigenvalue $\sum_{a=1}^{m_\ell}\delta_{c,c_a}$, where $\delta_{c,c_a}$ is one for a match and zero otherwise.

To report this count in frame $j$, the observer compares the source and receiving histories through their shared root $r=\ell\wedge j$ [[S.V.6(i)(a)]](../../docs/Solution/PartV.md#sv6i-shared-histories-and-the-comparison-of-two-successive-snapshots). If $T_{r\to i}$ is the product of child actions along the path from $r$ to $i$, the comparison is

$$
T_{\ell\to j}=T_{r\to j}T_{r\to\ell}^\dagger.
$$

The adjoint takes the source back to the root. The other factor carries it to the observer. Applying this comparison to the occurrence operators and representing them in the common space gives $\widehat N_{\ell,c|j}$ [[S.V.3(i)]](../../docs/Solution/PartV.md#sv3-entanglement-and-the-forward-step-of-a-local-frame).

The observer’s **snapshot** is an expectation over an algebraically represented configuration space. The configurations entering that expectation do not themselves occupy the observer’s event space.

For each sector $c$, the snapshot assigns an expected count to every event region $M$ [[S.V.4(ii)]](../../docs/Solution/PartV.md#ii-the-snapshot-relative-to-the-local-frame). Let $E_{\ell\ell}^J$ project onto the history $\ell$ in the basis indexed by $J_{L|j}$. The superscript $J$ identifies the record factor. The joint density $\boldsymbol\rho_{L|j}$ is a positive operator on that factor and the represented occurrence space. It can include correlations between occurrences and between histories.

The regional number operator counts occurrences of type $c$ at events in $M$. Its trace against the joint density gives the expected count [[S.V.4(i)]](../../docs/Solution/PartV.md#i-the-regional-count-of-an-orthogonal-defect-type).

$$
\begin{aligned}
\mathsf N_{c|j}^{J;L}(M)
&=\sum_{\substack{\ell\in J_{L|j}\\ x_{\ell|j}\in M}}
 E_{\ell\ell}^J\otimes\widehat N_{\ell,c|j},\\
\mathbb N_{c|j}^{L}(M)
&=\operatorname{Tr}\!\left[\boldsymbol\rho_{L|j}\mathsf N_{c|j}^{J;L}(M)\right].
\end{aligned}
$$

For a normalized state this is the mean number of defects of type $c$ in $M$ per trial. A point count uses $M=\{x\}$. Counts add over disjoint regions.

<details>
<summary>Why a geometric average and a defect count use different normalizations</summary>

A geometric average at $x$ asks what an observer measures **given** that the history maps to $x$. The expected defect count at $x$ also depends on the probability of observing that event. Let $P_{j,x}=\sum_{\ell:\,x_{\ell|j}=x}E_{\ell\ell}^J\otimes I$ select the histories there. In a normalized state their probability is $p_j(x)=\operatorname{Tr}(P_{j,x}\boldsymbol\rho_{L|j})$. For a geometry observable $O_j$ acting on the record space, the conditional value when $p_j(x)>0$ is

$$
O^{\mathrm{red}}_{|j}(x)=
\frac{\operatorname{Tr}(P_{j,x}\boldsymbol\rho_{L|j}P_{j,x}O_j)}{p_j(x)}.
$$

Dividing the point count by $p_j(x)$ would give a count conditional on reaching $x$. The snapshot keeps the contribution to the full ensemble. If $p_j(x)=0$, the contribution is zero and the conditional average is undefined [[S.III.2(vi)]](../../docs/Solution/PartIII.md#vi-reduced-curvature-as-the-unique-conditional-value) [[S.V.4(ii)]](../../docs/Solution/PartV.md#ii-the-snapshot-relative-to-the-local-frame).

</details>

The **zero-event projector** $P_{j,0}$ selects precisely the histories assigned to the observer's origin $x=(0,0,0,0)$. The compressed density $P_{j,0}\boldsymbol\rho_{L|j}P_{j,0}$ retains their mutual correlations. A positive trace means that the state contributes at the origin. To tell whether a defect of type $c$ arrives there, the test is $\mathbb N_{c|j}^{L}(\{0\})>0$ [[S.V.2(iii)]](../../docs/Solution/PartV.md#sv2-information-carried-from-a-nonlocal-event).

## What survives a frame advance?

The observer can follow the original type through an update. A different question is whether the **new window's own sector tests** give the same count. The distinction matters whenever an interaction connects two sectors.

Both observations must refer to the same branch. The incoming density $\rho_{\mathrm{in}}=(\boldsymbol\rho_{L|j})_{\mu\mu}$ is the block in which the next outcome is $\mu$. For a normalized initial state its trace is the probability of that outcome. The outgoing density keeps this probability, so the comparison does not count the removal of the other three outcomes as a loss of defects.

The unitary $U_k^{(j,\mu)}$ acts on the represented occurrence space and $I_{\Lambda^{L-1}}$ is the identity on the remaining suffixes. The update preserves the trace of the selected density [[S.V.4(iii)]](../../docs/Solution/PartV.md#iii-the-change-associated-with-the-selected-forward-branch).

$$
\begin{aligned}
\mathcal U_\mu&=I_{\Lambda^{L-1}}\otimes U_k^{(j,\mu)},\\
\rho_{\mathrm{out}}&=\boldsymbol\rho_{L-1|j'}
=\mathcal U_\mu\rho_{\mathrm{in}}\mathcal U_\mu^\dagger,\\
\operatorname{Tr}\rho_{\mathrm{out}}&=\operatorname{Tr}\rho_{\mathrm{in}}.
\end{aligned}
$$

### Theorem [Transport of the number operator]

The frame update carries each occurrence projector into the receiving frame [[S.V.3(i)]](../../docs/Solution/PartV.md#sv3-entanglement-and-the-forward-step-of-a-local-frame). For a history $\ell$ and sector $c$, their sum in the receiving frame $j'$ is the number operator $\widehat N_{\ell,c|j'}$ [[S.V.4(i)]](../../docs/Solution/PartV.md#i-the-regional-count-of-an-orthogonal-defect-type). When the same single-occurrence unitary $T$ acts on all $m$ factors, the new tests $P'_a$ expressed in the earlier frame satisfy

$$
(T^{\otimes m})^\dagger
\left(\sum_{a=1}^m (P'_a)^{[a]}\right)T^{\otimes m}
=\sum_{a=1}^m(T^\dagger P'_aT)^{[a]}.
$$

If each new test is the transported original, the right side is the original number operator. The next result decides when a total survives even if individual tests change.

### Theorem [Conservation of particle counts by sector in event space]

A particle can move from one event to another without changing the total number of particles in its sector. The number operator for a sector counts all occurrences of that type across event space on the selected branch. A weighted sum of sector counts is conserved for every input state exactly when **every possible transition preserves its value** [[S.V.5(iv)]](../../docs/Solution/PartV.md#iv-conserved-combinations-and-the-action-of-the-generators).

An interaction that converts one type into another changes their individual counts. Their sum is conserved if every transition preserves the combined number of occurrences.

Let $P_\xi$ and $Q_\zeta$ be the incoming and outgoing orthogonal projections onto complete assignments of history and sector labels on the selected branch. Each family sums to the identity, including any remaining subspace [[S.V.5(ii)]](../../docs/Solution/PartV.md#ii-the-complete-history-and-defect-type-resolutions). The block $B_{\zeta\xi}=Q_\zeta\mathcal U_\mu P_\xi$ is nonzero precisely when some input in $\xi$ has a component in $\zeta$ after the update.

Assign real weights $n_\xi$ and $m_\zeta$ to these assignments. With $N_{\mathrm{in}}=\sum_\xi n_\xi P_\xi$ and $N_{\mathrm{out}}=\sum_\zeta m_\zeta Q_\zeta$, the criterion is

$$
\boxed{\begin{aligned}
\mathcal U_\mu^\dagger N_{\mathrm{out}}\mathcal U_\mu
 &= N_{\mathrm{in}}\\
 &\Updownarrow\\
B_{\zeta\xi}\ne0\quad &\Longrightarrow\quad m_\zeta=n_\xi
\quad\text{for all }\zeta,\xi .
\end{aligned}}
$$

This gives the full list of conserved sector-diagonal observables. Join two labels whenever the transition block between them is nonzero. All labels connected by a chain must receive the same value, and each connected group can be assigned its own value independently.

<details>
<summary>Why the transition test is sufficient</summary>

The test checks every way a contribution can reach an output sector. On the block from $\xi$ to $\zeta$, counting after transport multiplies the contribution by $m_\zeta$, while counting before transport multiplies it by $n_\xi$. Their difference is $(m_\zeta-n_\xi)B_{\zeta\xi}$. The two families of projections resolve the identity, so agreement on every block gives agreement on the whole space. Unitarity then gives the displayed equality. In particular a symmetry that commutes with every sector projector preserves all counts formed from those projectors [[S.V.5(iv)]](../../docs/Solution/PartV.md#iv-conserved-combinations-and-the-action-of-the-generators).

</details>

## Where did the count go?

A conserved total can move into or out of a region. The observer can calculate how much of the change comes from assigning histories to different events and how much comes from a change in the sector count itself [[S.V.6(iii)(h)]](../../docs/Solution/PartV.md#sv6iii-carrier-propagation-slowness-and-event-space-balance).

Consider the same coordinate region $M$ in both frames. Let $E_{\mathrm{in}}(M)$ and $E_{\mathrm{out}}(M)$ select its histories on the branch before and after the update. To ask which earlier contributions will be in the new region, express the new selection in the earlier frame as

$$
F(M)=\mathcal U_\mu^\dagger E_{\mathrm{out}}(M)\mathcal U_\mu.
$$

The earlier density restricted to the old region is $R=E_{\mathrm{in}}(M)\rho_{\mathrm{in}}E_{\mathrm{in}}(M)$. The density restricted to the histories selected by the new region is $\widetilde R=F(M)\rho_{\mathrm{in}}F(M)$. For a conserved total the observer can therefore compute the new regional count from

$$
\boxed{\mathbb N_{\mathrm{out}}(M)
=\operatorname{Tr}(\widetilde R\,N_{\mathrm{in}}).}
$$

In particular, if the count at the origin drops and the total is conserved, the observer can account for the entire drop by identifying which contributions now lie elsewhere. A change of the point count alone is insufficient evidence of a change of type.

<details>
<summary>The exact balance when interactions can change a count</summary>

The same calculation also measures a change of type. First compare the two number operators on the contributions selected by the new region. Then compare the two event selections using the original number operator. The difference between the two regional counts is the sum of those changes [[S.V.6(iii)(h)]](../../docs/Solution/PartV.md#sv6iii-carrier-propagation-slowness-and-event-space-balance).

$$
\begin{aligned}
\mathbb N_{\mathrm{out}}(M)-\mathbb N_{\mathrm{in}}(M)
&=\operatorname{Tr}\!\left[
\widetilde R(\mathcal U_\mu^\dagger N_{\mathrm{out}}\mathcal U_\mu-N_{\mathrm{in}})\right]\\
&\quad+\operatorname{Tr}\!\left[(\widetilde R-R)N_{\mathrm{in}}\right].
\end{aligned}
$$

The first term detects a net change of the chosen count. The second measures redistribution. In the full event space both selections are the identity, so only the first term remains [[S.V.5(iii)]](../../docs/Solution/PartV.md#iii-the-coherent-pointwise-interaction-balance).

</details>

<details>
<summary>How far did a contribution move in event coordinates?</summary>

A nonzero transition from event $x$ to event $y$ carries displacement $y-x$. This vector can be read directly from the coordinate operators. Write $E_{\mathrm{in}}(x)$ and $E_{\mathrm{out}}(y)$ for the selections of those single points, and let $A_{\mathrm{in}}^\alpha,A_{\mathrm{out}}^\alpha$ multiply each history basis vector by the corresponding event coordinate, $x^\alpha$ in the incoming frame and $y^\alpha$ in the outgoing frame [[S.V.4(v)]](../../docs/Solution/PartV.md#v-the-count-change-throughout-event-space). The two frames describe the same histories of length $K$. Their coordinate observables must first be expressed in a common basis [[D062(f)]](../../Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance). In the incoming basis the difference is

$$
\Delta_\mu A^\alpha
=\mathcal U_\mu^\dagger A_{\mathrm{out}}^\alpha\mathcal U_\mu
 - A_{\mathrm{in}}^\alpha.
$$

The part of the update connecting the two points is $K_\mu(y,x)=E_{\mathrm{out}}(y)\mathcal U_\mu E_{\mathrm{in}}(x)$. The change on this block satisfies

$$
\begin{aligned}
&E_{\mathrm{out}}(y)
(A_{\mathrm{out}}^\alpha\mathcal U_\mu-\mathcal U_\mu A_{\mathrm{in}}^\alpha)
E_{\mathrm{in}}(x)\\
&\qquad=(y^\alpha-x^\alpha)K_\mu(y,x).
\end{aligned}
$$

The unit change in tree distance fixes neither the length nor the direction of this coordinate difference. Straight motion would require a further relation between successive displacements.

</details>

## Successive interactions

An interaction can carry a contribution out of a sector and a later interaction can bring it back. Testing only for that sector at every intermediate step would discard precisely those paths. The calculation instead keeps the full state until the specified observation.

For a selected sequence $\nu=(\nu_1,\ldots,\nu_h)$ of $1\le h\le L$ outcomes, let $j_s$ be $j$ followed by the first $s$ outcomes. On the common space of the remaining suffixes and occurrences, the **propagator** is the product of the updates in time order [[S.V.5(v)]](../../docs/Solution/PartV.md#v-successive-interactions-retain-the-compatible-histories-and-their-correlations).

$$
\begin{aligned}
\mathcal U_s^\nu&=I_{\Lambda^{L-h}}\otimes U_{k+s}^{(j_s,\nu_{s+1})},
\qquad 0\le s<h,\\
\mathcal U_\nu&=\mathcal U_{h-1}^\nu\cdots\mathcal U_0^\nu .
\end{aligned}
$$

If $R_\nu$ is the initial block selected by $\nu$, the state becomes $\mathcal U_\nu R_\nu\mathcal U_\nu^\dagger$. Correlations with another sequence $\nu'$ are retained by updating the off-diagonal block $\boldsymbol\rho_{\nu\nu'}$ to $\mathcal U_\nu\boldsymbol\rho_{\nu\nu'}\mathcal U_{\nu'}^\dagger$.

The observer can also follow the number operator itself. In the original frame the final number operator $N_h$ becomes $\mathcal U_\nu^\dagger N_h\mathcal U_\nu$. If the transition test holds at each step for the successive counts, this is the initial number operator $N_0$.

<details>
<summary>Which paths contribute to the observed count?</summary>

Each update is the identity plus a change $D_s=\mathcal U_s^\nu-I$. Expanding the product gives a finite sum over subsets $A$ of the update times [[S.V.5(v)]](../../docs/Solution/PartV.md#v-successive-interactions-retain-the-compatible-histories-and-their-correlations). Let $D_A$ multiply the selected changes with the latest time on the left and put $D_{\varnothing}=I$. For the final event selection $E$ the expected contribution is

$$
\operatorname{Tr}(E\mathcal U_\nu R_\nu\mathcal U_\nu^\dagger E N_h)
=\sum_{A,B}\operatorname{Tr}(E D_A R_\nu D_B^\dagger E N_h).
$$

The terms with $A\ne B$ retain interference between different contributions. Resolving the identity into all the intermediate sectors likewise retains paths that leave and return. For loop actions of a single fixed parent, each central projection commutes with every factor. In that case projecting to the chosen sector throughout gives the same result on that sector [[S.V.5(vi)]](../../docs/Solution/PartV.md#vi-complete-sector-resolutions-and-the-projected-defect-expansion).

</details>

## Notation

| Symbol | Meaning |
| --- | --- |
| $A_{k+L}^{(j\mid\alpha)}$ | Observable operator for the event coordinate labelled by $\alpha$ in frame $j$ |
| $a_{s\mid j}^{\alpha}$ | Pauli–Fourier coefficient of that operator for the word $s$ |
| $x_{\ell\mid j}^{\alpha}$ | Observable position coordinate, the eigenvalue of $A_{k+L}^{(j\mid\alpha)}$ on the basis vector for history $\ell$ |
| $\Delta_\mu\mathsf d_j$ | Change in the tree-distance observable when the measurement gives outcome $\mu$ |
| $\widehat N_{\ell,c\mid j'}$ | Number operator for sector $c$ on history $\ell$ in the receiving frame $j'$ |

## Formal statement

[Challenge.lean](Challenge.lean) states the finite-dimensional results. The number-operator transport law is `PartV6JointMomentumFactors.siteSum_conjugate`. The complete conservation test is `PartVDerivedConservation.conserved_iff_linked_constant`. The regional balance is `PartV6ConditionalEventBalance.selected_observable_comparison`. The proofs use the same declaration names in the [Solution](../../Solution.md).

The window and the update determine which totals are conserved for every state. The state determines whether a particular sector is occupied. The five-sector and three-sector examples are worked out in the Solution [[S.IV.4(viii)(f)]](../../docs/Solution/PartIV.md#viii-the-constituents-of-one-boundary-window-dilation-and-their-joint-occurrence).
