# Notation

A frame operator, the projection onto its line, and a density operator for its unresolved future can all describe the same stage of refinement. They act on different spaces. To read a formula, first identify the space on which its operator acts, then the frame in which it is expressed, and finally which record or carrier factors are retained.

## Operators, vectors and corners

| Symbol | Meaning |
| --- | --- |
| $\widetilde{\mathcal H}_\infty$ | The complete infinite-dimensional Hilbert space. The tilde marks the unrestricted space in this notation. |
| $\mathcal H_k$, $P_k$, $d_k$ | The current finite support, its orthogonal projector, and its dimension. The projector acts on the complete Hilbert space. |
| $B(\mathcal H_k)$, $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$ | Operators on the finite support, and Hilbert–Schmidt operators on the complete space. Zero extension embeds the first in the second. |
| $(A\mid B)$, $\vert A)$ | The trace pairing $\operatorname{Tr}(A^\dagger B)$, and the operator $A$ regarded as a vector with this pairing. |
| $\mathcal A_k$, $\vert A)(B\vert$ | The algebra $B(B(\mathcal H_k))$ acting on operator vectors, and one elementary member of it. The outer product sends $X$ to $A\operatorname{Tr}(B^\dagger X)$. |
| $E_{ij}^{(k)}$, $\mathcal T_{\alpha\beta}^{(k)}$ | A matrix unit on the support, and a transition between matrix units. With $\alpha=(a,b)$ and $\beta=(i,j)$, the transition takes the $E_{ij}^{(k)}$ component of its input to the $E_{ab}^{(k)}$ direction. |
| $\overline U$, $\overline{P_k}$ | Two-sided actions on operators. A unitary gives $\overline U[X]=UXU^\dagger$. A support projection gives the compression $\overline{P_k}[X]=P_kXP_k$. |

**Read the brackets.** In $P_kv$, the input is a Hilbert-space vector. In $\overline{P_k}[X]$, the input is itself an operator. At a support of dimension $d_k$, the two projectors have ranks $d_k$ and $d_k^2$, respectively. [Challenge C1.2](index.html#topic-YzpDMS4y)

| Symbol | Meaning |
| --- | --- |
| $Q_k^{(j)}$, $\widehat Q_k^{(j)}$ | The frame operator at grade $k$ on history $j$, and its normalization to unit Hilbert–Schmidt norm. |
| $C_k^{(j)}$ | The rank-one support projection $\vert\widehat Q_k^{(j)})(\widehat Q_k^{(j)}\vert$ on operator space. Its range is the line spanned by the frame operator $Q_k^{(j)}$, which can have higher rank on the underlying Hilbert space. |
| $\mathcal C_k^{(j)}$ | In Solution I.2 the unscaled outer product $\vert Q_k^{(j)})(Q_k^{(j)}\vert$ has rank one and squares to $d_k\mathcal C_k^{(j)}$. Its support projection is the normalized corner. |
| $C_{k,n}^{(j)}$ | A history projection at position $n$, expressed at comparison grade $k$. The branch history $j$ belongs in the superscript. |

A **corner projection** $C$ and its **corner algebra** $C\mathcal A_k C$ have related meanings. At rank one every member of that algebra is a scalar multiple of $C$, and $C$ is its identity. This also explains why normalizing the vector in an outer product matters when the result is used as a projection. [Challenge C1.3](index.html#topic-YzpDMS4z) · [Solution I.2](index.html#topic-czpJLjI6c2VjdGlvbg) · [Solution II.1](index.html#topic-czpJSS4xOnNlY3Rpb24)

## Histories, comparisons and future states

| Symbol | Meaning |
| --- | --- |
| $\Lambda$, $j\in\Lambda^k$, $j'=(j,\mu)$ | The four-letter record alphabet $\{t,x,y,z\}$, the complete history of the current frame, and the child reached by appending the recorded letter $\mu$. |
| $L$, $\Delta k$, $J_{L\vert j}$ | The number of future steps represented beyond $j$ (also written $\Delta k$), and the set of compatible continuations $\ell=(j,\eta)$ with $\eta\in\Lambda^L$. |
| $X_{\ell\mid j}$, $\mathcal T_{\ell\to j}$ | An object associated with $\ell$ expressed in the coordinates of $j$, and the comparison that gives that representation. The arrow in the comparison specifies its direction. |
| $\Omega_{n\vert j}$ | The joint operator of $n$ closed refinements beyond the current history, retaining their records and the boundary factor. |
| $\rho_{L\vert j}$, $\mathcal C_{k+L}^{(j)}[\rho_{L\vert j}]$ | The normalized future record density when its total weight is positive, and its representation on future frame-operator and record factors. |
| $\boldsymbol\rho_{L\vert j}$ | The joint operator on records and retained carrier factors in the local frame's coordinates. Its trace keeps track of the retained weight. |
| $h=a\wedge b$ | The longest common history prefix of $a$ and $b$. It provides their shared root for comparing two frame descriptions. |

**Read the update.** When $j$ becomes $j'=(j,\mu)$, the current grade advances from $k$ to $k+1$. One of the represented future letters has become definite, so the remaining horizon changes from $L$ to $L-1$. The terminal grade stays $k+L$. Two descriptions at that grade can therefore have different current frames and different record spaces. [Challenge C3.2](index.html#topic-YzpDMy4y) · [Solution V.6(i)](index.html#topic-czpWLjYoaSk6c2VjdGlvbg)

In $\mathcal C_{k+L}^{(j)}[\rho_{L\vert j}]$, the square brackets supply a **density matrix**. Its diagonal entries weight definite frame and record alternatives. Its off-diagonal entries retain coherence between pairs of alternatives. The represented state has the rank of that normalized density. In Solution III.1 the restriction of a state to the *diagonal* record algebra is represented by the probabilities $p_{\ell\vert j}$. Those probabilities suffice for expectations of diagonal record observables. More general joint observables can depend on the off-diagonal blocks as well. [Challenge C3.2](index.html#topic-YzpDMy4y) · [Solution III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u) · [Solution V.1](index.html#topic-czpWLjE6c2VjdGlvbg)

## Pauli coordinates, observables and event regions

| Symbol | Meaning |
| --- | --- |
| $\sigma_a$, $\widehat e_a$, $\Pi_a$ | A Pauli matrix with $\sigma_t=I_2$, the normalized vector $\widehat e_a=\sigma_a/\sqrt2$ in $B(\mathbb C^2)$, and the orthogonal projector onto its line. |
| $\widehat Q_L^{(s\cdot\eta)}$ | The scalar Pauli–Fourier character of the two words $s,\eta\in\Lambda^L$, obtained from the normalized trace of their Pauli group commutator. Here the hat belongs to a transform kernel. |
| $Z_s^{(n)}$, $a_s^\alpha$ | The diagonal Pauli–Fourier record operator at record length $n$, and the coefficient of the $\alpha$ component of the event observable in this basis. |
| $A^\alpha$, $x_\eta^\alpha$ | A diagonal event-coordinate observable, and its numerical coordinate on record $\eta$. The four commuting components determine a joint event position. |
| $E_{\ell\ell}^{J}$, $\mathsf P_j^J(M)$ | A single compatible record projector, and the sum over all compatible records whose positions lie in the event region $M$ in frame $j$. |
| $p_{\ell\vert j}$ | The probability weight of one future record. Several records can give the same event coordinate. |

For example, $x_\eta^\alpha=\sum_s a_s^\alpha\widehat Q_L^{(s\cdot\eta)}$ reads the value of one coordinate at one record. Changing between its record values and its Fourier coefficients preserves the observable and its event projectors. The hat on $\widehat Q_k^{(j)}$ in the corner formula has a different local definition, Hilbert–Schmidt normalization. The indices and the defining equation tell the two hats apart. Solution V.6(iv) explicitly uses $\widehat e_a$ for a normalized Pauli basis vector. Earlier passages also specify normalization by writing the quotient $\sigma_a/\sqrt2$ directly. The proposed wider use of hats on normalized basis vectors is an editorial preference for a future revision. [Challenge C3.1](index.html#topic-YzpDMy4x) · [Solution III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u) · [Solution V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24)

## From a window action to an event field

| Symbol | Meaning |
| --- | --- |
| $\Pi_{U(4)}^{(j)}$, $\mathfrak M_j$ | The projection onto the four-dimensional boundary window, and the algebra of operators on that window, isomorphic to $M_4(\mathbb C)$. |
| $U_\Pi^{(j,\mu)}$, $W_{\mathrm{win}}^{(j)\mu\nu}$ | The restricted child-window unitary, and the oriented plaquette built from the two child unitaries and their adjoints. |
| $\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}$, $\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}$ | The composition commutator of the two adjoint actions, and the residual of the plaquette action after subtracting the identity action. Both act on window matrices. |
| $\overline{\mathfrak R}_{\ell\vert j}^{\mu\nu}$, $\mathcal R_{\alpha;\ell\vert j}^{\mu\nu}$ | The leaf curvature transported to the common frame $j$, and a marginal component in that representation. |
| $\overline R_{\alpha\vert j}^{\mu\nu;\Delta k}(x)$ | The curvature component reduced to event coordinate $x$ at the stated horizon. It is defined by a weighted average when the event has positive weight. |
| $\mathbf E_{\ell\vert j}$, $\mathbf E_{\mu;\ell\vert j}$ | The real event-basis matrix whose entries are $D_\mu x_{\ell\vert j}^{\alpha}$, and its $\mu$th column. |
| $e^\alpha{}_{\mu;\ell\vert j}$, $\mathfrak m_{\mu\nu}$ | Solution III.3 writes the entries of that one-hop event basis with an unhatted $e$, and the diagonal Pauli determinant form in components with a fraktur $m$. This $e$ is a coordinate derivative. The hatted $\widehat e_a$ in V.6(iv) is a normalized Pauli matrix. |
| $\mathbf M$, $g_{\ell\vert j}$ | The fixed coefficient matrix $\operatorname{diag}(1,-1,-1,-1)$ of the Pauli determinant, and the metric expressed using the inverse of a nondegenerate event basis. |
| $\Lambda_{\mu\vert j}$, $\mathcal H_{\mu\nu;\ell\vert j}$ | Indexed real frame transport, and its loop represented in the event basis. Here $\Lambda_{\mu\vert j}$ is a matrix. The unindexed $\Lambda$ in $\Lambda^L$ is the record alphabet. |
| $T_\ell$, $T_{\ell\vert j}$ | Source coefficients in the intrinsic Pauli basis and the coefficients expressed in the event coordinates of $j$. |

**Read the reduction.** First express each leaf's marginal curvature in the same frame $j$. For a coordinate $x$, select every leaf $\ell$ with $x_{\ell\vert j}=x$. Sum its represented component times $p_{\ell\vert j}$ and divide by the total weight of these leaves. The first operation changes coordinates on individual leaf data. The last combines different leaves assigned to one event. This is why a leaf component carries $\ell\vert j$ while the reduced field carries the event argument $(x)$. The positive-weight condition specifies where that value is determined. [Solution II.4](index.html#topic-czpJSS40OnNlY3Rpb24) · [Solution II.5](index.html#topic-czpJSS41OnNlY3Rpb24) · [Solution III.2](index.html#topic-czpJSUkuMjpzZWN0aW9u) · [Challenge C3.2](index.html#topic-YzpDMy4y)

## Defect sectors and what is counted

| Symbol | Meaning |
| --- | --- |
| $\mathcal E_j$, $\mathsf L_j$, $\mathsf R_j$ | The window defect space generated from the samples under $XY^\dagger Z$, and its left and right algebras generated linearly by $XY^\dagger$ and $X^\dagger Y$. |
| $\mathcal B_\ell$, $\mathsf P_c^{\mathrm{rec}}(\ell)$, $c$ | The algebra of represented defect actions, a retained minimal central projection, and its type label. In these formulas $c$ labels a component on which at least one actual defect sample has nonzero projection. |
| $c^\dagger$ | The conjugate of the retained type $c$ is specified by taking adjoints of the sector's window operators. |
| $Y_j$, $y_r$ | The Hermitian generator of the relative phase action specified in Challenge C3.3, and a hypercharge eigenvalue on a corresponding eigenvector. A sector label and a charge eigenvalue answer different questions. |
| $\widehat N_{\ell,c}$, $\widehat N_{\ell,c\vert j}$ | The type-count operator summed over the retained carrier factors, and its local representative. Each summand tests a single factor for membership in sector $c$. |
| $\mathsf N_{c\vert j}^{J;L}(M)$, $\mathbb N_{c\vert j}^{L}(M)$ | The joint regional count observable, and the scalar obtained by pairing that observable with $\boldsymbol\rho_{L\vert j}$. The scalar retains the event weight. |

To read a regional count, start at the right-hand argument $M$. The event projector selects the records in that region, while the count operator tests the retained factors for type $c$. Taking their joint expectation gives a density-weighted count. The event-field average divides by the probability of the selected event when that probability is positive. [Challenge C2.2.2](index.html#topic-YzpDMi4yLjI) · [Challenge C3.1](index.html#topic-YzpDMy4x) · [Challenge C3.3](index.html#topic-YzpDMy4z) · [Solution IV.2](index.html#topic-czpJVi4yOnNlY3Rpb24)

The working label for the retained type is lowercase $c$. The author considered $\tau$ and $\gamma$ in the notation discussions and retained $c$ for this edition.

## Spectra, snapshots and interactions

| Symbol | Meaning |
| --- | --- |
| $\mathsf P_i^L$, $\mathsf P_n^R$, $\mathsf E_{in}^{(j;L,R)}$ | Left and right resolution projectors, and the corresponding corner selection on the window matrix space. A component of a defect map has both a source corner and a target corner. |
| $A_{j,c}$, $\lambda_{j,c,g}$, $m_{j,c,g}$ | The positive quadratic response for sector $c$ on the three-dimensional spatial carrier, its three spectral levels counted with multiplicity, and the nonnegative mass parameter $\sqrt{\lambda_{j,c,g}}$. Here $g$ indexes a root. |
| $H_L$, $H_R$, $H_{\rm eff}^{LR}$ | On a complete sector of matrices from the right space to the left, the effective generator acts as $H_LX-XH_R$. The derivative of the two unitary actions contributes the factor $i$ to this expression. |
| $\rho_{\mathrm{partner},L-1\vert j_{n+1}}^{q}$ | The partner's conditional operator after a carrier from source event $q$ has been measured. Its pairing with every partner observable agrees with the corresponding joint expectation on the selected branch. |
| $O_{\vert j}^{\mathrm{red}}(x)$, $\mathbb N_{c\vert j}^{L}(M;\boldsymbol\rho)$ | The two kinds of data in a snapshot. One is a geometric field value at an event of positive weight. The other is the regional type-count measure evaluated on $M$. |
| $\mathcal U_{\mu;\zeta\xi}$ | The block of the selected comparison $\mathcal U_\mu$ from incoming component $\xi$ to receiving component $\zeta$. Reconstructing the outgoing joint density uses both diagonal blocks and cross terms of the incoming density. |
| $\widehat p_{\mathrm{loc},-}^{\alpha}$, $\widehat p_{\mathrm{inc},+}^{\alpha}$ | Examples of the four spectral momentum operators. The subscript identifies the local frame or an incident carrier. The signs distinguish incoming and receiving descriptions. |
| $K_L$, $K_R$ | The two coupling tensors in Solution V.6(iv). They contract the momentum response against the left and right generators. Their matrix entries retain which generator component is being tested. |

For example, the $A^\alpha$ of the event observable has a coordinate-component index, whereas $A_{j,c}$ in the spectrum calculation has a frame and a type index. Similarly, the scalar $m_{j,c,g}$ is read from the spectrum of the latter operator. Comparing the two inscriptions gives more information than looking up the letter $A$ alone. [Solution IV.3](index.html#topic-czpJVi4zOnNlY3Rpb24) · [Solution IV.4](index.html#topic-czpJVi40OnNlY3Rpb24) · [Solution IV.5](index.html#topic-czpJVi41OnNlY3Rpb24) · [Solution IV.6](index.html#topic-czpJVi42OnNlY3Rpb24)

The signs in the momentum symbols can be read in the same order as an interaction block. In $\mathcal U_{\mu;\zeta\xi}=\mathsf P_{+,\zeta}\circ\mathcal U_\mu\circ\mathsf P_{-,\xi}$, start on the right with the incoming resolution. Apply the comparison for the selected letter $\mu$, then take the indicated receiving component. Summing these blocks reconstructs the comparison. [Solution V.3](index.html#topic-czpWLjM6c2VjdGlvbg) · [Solution V.4](index.html#topic-czpWLjQ6c2VjdGlvbg) · [Solution V.5](index.html#topic-czpWLjU6c2VjdGlvbg) · [Solution V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24)

*Edition note.* The organization follows the author's requests in *Zalev's Notation Review* for a guide to object types, observables, future states, and marginal and reduced quantities. The December 9–11, 2026 discussions in *Propose Lean challenge theorem* and *Explain Lean Proof Submission* clarify the role of $L$, the placement of the branch superscript, the working label $c$, and the local use of $\widehat e_a$. The forms in these tables follow the Challenge and Solution passages linked above.

## Symbol index

Each link opens the passage containing the first matching formula in the Challenge or a Solution part. The index matches the written forms in the guide’s tables, including their decorations and indices. For a single letter listed alongside an expression containing it, the link points to that expression. A letter can have different meanings in different passages.

| Written form | Challenge | Solution |
| --- | --- | --- |
| $\vert A)$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0.1](index.html#topic-czpJLjAuMTpzdWJzZWN0aW9u), [S.II.1(iv)(b) / Theorem](index.html#topic-czpJSS4xKGl2KShiKSAvIFRoZW9yZW06dGhlb3JlbQ), [S.V.3(vii)(b)](index.html#topic-czpWLjModmlpKShiKTpzdWJpdGVt) |
| $A^\alpha$ | [C3.1](index.html#topic-YzpDMy4x) | — |
| $(A\mid B)$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg) |
| $\vert A)(B\vert$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0.1](index.html#topic-czpJLjAuMTpzdWJzZWN0aW9u) |
| $A_{j,c}$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.3(iii)](index.html#topic-czpJVi4zKGlpaSk6c3Vic2VjdGlvbg), [S.V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24) |
| $\mathcal A_k$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg), [S.II.1(i)](index.html#topic-czpJSS4xKGkpOnN1Yml0ZW0) |
| $a_s^\alpha$ | [C3.1](index.html#topic-YzpDMy4x) | — |
| $\mathcal B_\ell$ | [C3.1](index.html#topic-YzpDMy4x) | — |
| $B(\mathcal H_k)$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.1(iii)](index.html#topic-czpJLjEoaWlpKTpzdWJpdGVt), [S.II.1(i)](index.html#topic-czpJSS4xKGkpOnN1Yml0ZW0), [S.III.3(vii)(a)](index.html#topic-czpJSUkuMyh2aWkpKGEpOnN1Yml0ZW0), [S.IV.0](index.html#topic-czpJVi4wOnNlY3Rpb24) |
| $c$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $c^\dagger$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.2(ii)](index.html#topic-czpJVi4yKGlpKTpzdWJzZWN0aW9u) |
| $C_k^{(j)}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.3(vii)(a)](index.html#topic-czpJSUkuMyh2aWkpKGEpOnN1Yml0ZW0) |
| $\mathcal C_k^{(j)}$ | [C2.1.1](index.html#topic-YzpDMi4xLjE) | [S.I.1(vi)](index.html#topic-czpJLjEodmkpOnN1Yml0ZW0), [S.II.2(iv)](index.html#topic-czpJSS4yKGl2KTpzdWJzZWN0aW9u), [S.III.3(vi)](index.html#topic-czpJSUkuMyh2aSk6c3Vic2VjdGlvbg) |
| $\mathcal C_{k+L}^{(j)}[\rho_{L\vert j}]$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $C_{k,n}^{(j)}$ | — | [S.II.1(ii)](index.html#topic-czpJSS4xKGlpKTpzdWJpdGVt) |
| $d_k$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg) |
| $\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}$ | — | [S.II.5(ii)](index.html#topic-czpJSS41KGlpKTpzdWJzZWN0aW9u), [S.IV](index.html#topic-czpJVjpwYXJ0) |
| $\Delta k$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u), [S.IV.2(iii)](index.html#topic-czpJVi4yKGlpaSk6c3Vic2VjdGlvbg), [S.V.3(vii)(b)](index.html#topic-czpWLjModmlpKShiKTpzdWJpdGVt) |
| $\widehat e_a$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24) |
| $e^\alpha{}_{\mu;\ell\vert j}$ | — | [S.III.3(ii)](index.html#topic-czpJSUkuMyhpaSk6c3Vic2VjdGlvbg) |
| $E_{\ell\ell}^{J}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u), [S.IV.3(vii)](index.html#topic-czpJVi4zKHZpaSk6c3Vic2VjdGlvbg), [S.V.3(vii)(b)](index.html#topic-czpWLjModmlpKShiKTpzdWJpdGVt) |
| $\mathbf E_{\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $E_{ij}^{(k)}$ | [C1.3](index.html#topic-YzpDMS4z) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg) |
| $\mathsf E_{in}^{(j;L,R)}$ | — | [S.IV.1(vi)](index.html#topic-czpJVi4xKHZpKTpzdWJzZWN0aW9u) |
| $\mathcal E_j$ | [C2.2.2](index.html#topic-YzpDMi4yLjI) | [S.IV.1(ii)](index.html#topic-czpJVi4xKGlpKTpzdWJzZWN0aW9u) |
| $\mathbf E_{\mu;\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $g_{\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.3(vi)(c)](index.html#topic-czpJSUkuMyh2aSkoYyk6c3ViaXRlbQ) |
| $h=a\wedge b$ | — | [S.V.6(i)(a)](index.html#topic-czpWLjYoaSkoYSk6c3ViaXRlbQ) |
| $\widetilde{\mathcal H}_\infty$ | [C1.1](index.html#topic-YzpDMS4x) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg), [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u) |
| $\mathcal H_k$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.1(iii)](index.html#topic-czpJLjEoaWlpKTpzdWJpdGVt), [S.II.1(i)](index.html#topic-czpJSS4xKGkpOnN1Yml0ZW0), [S.III.3(vii)(a)](index.html#topic-czpJSUkuMyh2aWkpKGEpOnN1Yml0ZW0), [S.IV.0](index.html#topic-czpJVi4wOnNlY3Rpb24) |
| $H_L$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.2(v)](index.html#topic-czpJVi4yKHYpOnN1YnNlY3Rpb24), [S.V.6(iv)(e)](index.html#topic-czpWLjYoaXYpKGUpOnN1YnNlY3Rpb24) |
| $\mathcal H_{\mu\nu;\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $H_R$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.2(v)](index.html#topic-czpJVi4yKHYpOnN1YnNlY3Rpb24), [S.V.6(iv)(e)](index.html#topic-czpWLjYoaXYpKGUpOnN1YnNlY3Rpb24) |
| $H_{\rm eff}^{LR}$ | — | [S.IV.5(vi)](index.html#topic-czpJVi41KHZpKTpzdWJzZWN0aW9u), [S.V.6(iv)(e)](index.html#topic-czpWLjYoaXYpKGUpOnN1YnNlY3Rpb24) |
| $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg), [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u) |
| $j\in\Lambda^k$ | [C2.1.1](index.html#topic-YzpDMi4xLjE) | [S.I.1(vi)](index.html#topic-czpJLjEodmkpOnN1Yml0ZW0), [S.II.4(iii)](index.html#topic-czpJSS40KGlpaSk6c3Vic2VjdGlvbg), [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u), [S.IV](index.html#topic-czpJVjpwYXJ0), [S.V.1(i)](index.html#topic-czpWLjEoaSk6c3ViaXRlbQ) |
| $j'=(j,\mu)$ | [C3.1](index.html#topic-YzpDMy4x) | [S.III.3(i)](index.html#topic-czpJSUkuMyhpKTpzdWJzZWN0aW9u), [S.IV.0(iii)](index.html#topic-czpJVi4wKGlpaSk6c3ViaXRlbTp0aGUtcmVjZWl2aW5nLWJvdW5kYXJ5LWNvb3JkaW5hdGVzLW9mLWEtcmVhbGl6ZWQtYnJhbmNo), [S.V.3(vii)](index.html#topic-czpWLjModmlpKTpzdWJpdGVt) |
| $J_{L\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.3(vi)](index.html#topic-czpJSUkuMyh2aSk6c3Vic2VjdGlvbg), [S.V.4(ii)](index.html#topic-czpWLjQoaWkpOnN1YnNlY3Rpb24) |
| $K_L$ | — | [S.IV.4(iv)](index.html#topic-czpJVi40KGl2KTpzdWJzZWN0aW9u), [S.V.6(iv)(e)](index.html#topic-czpWLjYoaXYpKGUpOnN1YnNlY3Rpb24) |
| $K_R$ | — | [S.IV.4(iv)](index.html#topic-czpJVi40KGl2KTpzdWJzZWN0aW9u), [S.V.6(iv)(e)](index.html#topic-czpWLjYoaXYpKGUpOnN1YnNlY3Rpb24) |
| $L$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.3(vi)](index.html#topic-czpJSUkuMyh2aSk6c3Vic2VjdGlvbg), [S.V.4(ii)](index.html#topic-czpWLjQoaWkpOnN1YnNlY3Rpb24) |
| $\mathsf L_j$ | [C2.2.2](index.html#topic-YzpDMi4yLjI) | [S.IV.1(iii)](index.html#topic-czpJVi4xKGlpaSk6c3Vic2VjdGlvbg) |
| $\Lambda$ | [C2.1.1](index.html#topic-YzpDMi4xLjE) | [S.I.1(vi)](index.html#topic-czpJLjEodmkpOnN1Yml0ZW0), [S.II.2](index.html#topic-czpJSS4yOnNlY3Rpb24), [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u), [S.IV](index.html#topic-czpJVjpwYXJ0), [S.V.0](index.html#topic-czpWLjA6c2VjdGlvbg) |
| $\lambda_{j,c,g}$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.3(v)](index.html#topic-czpJVi4zKHYpOnN1YnNlY3Rpb24) |
| $\Lambda_{\mu\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $\mathbf M$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $\mathfrak M_j$ | — | [S.IV](index.html#topic-czpJVjpwYXJ0), [S.V.0(i)](index.html#topic-czpWLjAoaSk6c3ViaXRlbQ) |
| $m_{j,c,g}$ | — | [S.IV.3(vi)](index.html#topic-czpJVi4zKHZpKTpzdWJzZWN0aW9u) |
| $\mathfrak m_{\mu\nu}$ | — | [S.III.3(ii)](index.html#topic-czpJSUkuMyhpaSk6c3Vic2VjdGlvbg) |
| $\mathsf N_{c\vert j}^{J;L}(M)$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $\mathbb N_{c\vert j}^{L}(M)$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(v)](index.html#topic-czpWLjQodik6c3Vic2VjdGlvbg) |
| $\mathbb N_{c\vert j}^{L}(M;\boldsymbol\rho)$ | — | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $\widehat N_{\ell,c}$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $\widehat N_{\ell,c\vert j}$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $O_{\vert j}^{\mathrm{red}}(x)$ | [C3.2](index.html#topic-YzpDMy4y) | [S.V.4(ii)](index.html#topic-czpWLjQoaWkpOnN1YnNlY3Rpb24) |
| $\Omega_{n\vert j}$ | [C2.1.2](index.html#topic-YzpDMi4xLjI) | [S.V.0](index.html#topic-czpWLjA6c2VjdGlvbg) |
| $\mathsf P_c^{\mathrm{rec}}(\ell)$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4(i)](index.html#topic-czpWLjQoaSk6c3Vic2VjdGlvbg) |
| $p_{\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.1](index.html#topic-czpJSUkuMTpzZWN0aW9u), [S.V.3(vii)](index.html#topic-czpWLjModmlpKTpzdWJpdGVt) |
| $\mathsf P_i^L$ | — | [S.IV.1(iv)](index.html#topic-czpJVi4xKGl2KTpzdWJzZWN0aW9u) |
| $\widehat p_{\mathrm{inc},+}^{\alpha}$ | — | [S.V.6(iii)(g)](index.html#topic-czpWLjYoaWlpKShnKTpzdWJpdGVt) |
| $\mathsf P_j^J(M)$ | [C3.1](index.html#topic-YzpDMy4x) | [S.III.2(i)](index.html#topic-czpJSUkuMihpKTpzdWJzZWN0aW9u), [S.IV.2(iii)](index.html#topic-czpJVi4yKGlpaSk6c3Vic2VjdGlvbg), [S.V.4(ii)](index.html#topic-czpWLjQoaWkpOnN1YnNlY3Rpb24) |
| $P_k$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg), [S.III.3(i)](index.html#topic-czpJSUkuMyhpKTpzdWJzZWN0aW9u) |
| $\overline{P_k}$ | [C1.2](index.html#topic-YzpDMS4y) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg) |
| $\widehat p_{\mathrm{loc},-}^{\alpha}$ | — | [S.V.6(iii)(g)](index.html#topic-czpWLjYoaWlpKShnKTpzdWJpdGVt) |
| $\mathsf P_n^R$ | — | [S.IV.1(iv)](index.html#topic-czpJVi4xKGl2KTpzdWJzZWN0aW9u) |
| $\Pi_a$ | — | [S.III.3(i)](index.html#topic-czpJSUkuMyhpKTpzdWJzZWN0aW9u), [S.IV.0(iii)](index.html#topic-czpJVi4wKGlpaSk6c3ViaXRlbTp0aGUtcmVjZWl2aW5nLWJvdW5kYXJ5LWNvb3JkaW5hdGVzLW9mLWEtcmVhbGl6ZWQtYnJhbmNo), [S.V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24) |
| $\Pi_{U(4)}^{(j)}$ | [C2.1.5](index.html#topic-YzpDMi4xLjU) | [S.II.2(iv)](index.html#topic-czpJSS4yKGl2KTpzdWJzZWN0aW9u), [S.IV](index.html#topic-czpJVjpwYXJ0) |
| $Q_k^{(j)}$ | [C2.1.1](index.html#topic-YzpDMi4xLjE) | [S.I.1(v)](index.html#topic-czpJLjEodik6c3ViaXRlbQ), [S.II.2(iv)](index.html#topic-czpJSS4yKGl2KTpzdWJzZWN0aW9u), [S.III.3(i)](index.html#topic-czpJSUkuMyhpKTpzdWJzZWN0aW9u) |
| $\widehat Q_k^{(j)}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $\widehat Q_L^{(s\cdot\eta)}$ | [C3.1](index.html#topic-YzpDMy4x) | [S.III.3(vi)(b)](index.html#topic-czpJSUkuMyh2aSkoYik6c3ViaXRlbQ), [S.V.4(v)](index.html#topic-czpWLjQodik6c3Vic2VjdGlvbg) |
| $\mathcal R_{\alpha;\ell\vert j}^{\mu\nu}$ | — | [S.III.3(iii)](index.html#topic-czpJSUkuMyhpaWkpOnN1YnNlY3Rpb24) |
| $\overline R_{\alpha\vert j}^{\mu\nu;\Delta k}(x)$ | — | [S.III.2(vi)](index.html#topic-czpJSUkuMih2aSk6c3Vic2VjdGlvbg) |
| $\overline{\mathfrak R}_{\ell\vert j}^{\mu\nu}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.2(iii)](index.html#topic-czpJSUkuMihpaWkpOnN1YnNlY3Rpb24) |
| $\mathsf R_j$ | [C2.2.2](index.html#topic-YzpDMi4yLjI) | [S.IV.1(iii)](index.html#topic-czpJVi4xKGlpaSk6c3Vic2VjdGlvbg) |
| $\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}$ | — | [S.II.4(i)](index.html#topic-czpJSS40KGkpOnN1YnNlY3Rpb24), [S.III.3(vii)(b)](index.html#topic-czpJSUkuMyh2aWkpKGIpOnN1Yml0ZW0), [S.IV.1(vi)](index.html#topic-czpJVi4xKHZpKTpzdWJzZWN0aW9u) |
| $\boldsymbol\rho_{L\vert j}$ | [C3.1](index.html#topic-YzpDMy4x) | [S.V.4](index.html#topic-czpWLjQ6c2VjdGlvbg) |
| $\rho_{L\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | [S.III.3(vi)(d)](index.html#topic-czpJSUkuMyh2aSkoZCk6c3ViaXRlbQ), [S.V.4(iv) / Theorem](index.html#topic-czpWLjQoaXYpIC8gVGhlb3JlbTp0aGVvcmVt) |
| $\rho_{\mathrm{partner},L-1\vert j_{n+1}}^{q}$ | — | [S.V.3(v)](index.html#topic-czpWLjModik6c3ViaXRlbQ) |
| $\sigma_a$ | [C3.1](index.html#topic-YzpDMy4x) | [S.III.3(i)](index.html#topic-czpJSUkuMyhpKTpzdWJzZWN0aW9u), [S.IV.0(iii)](index.html#topic-czpJVi4wKGlpaSk6c3ViaXRlbTp0aGUtcmVjZWl2aW5nLWJvdW5kYXJ5LWNvb3JkaW5hdGVzLW9mLWEtcmVhbGl6ZWQtYnJhbmNo), [S.V.6(iv)](index.html#topic-czpWLjYoaXYpOnNlY3Rpb24) |
| $\mathcal T_{\alpha\beta}^{(k)}$ | [C1.3](index.html#topic-YzpDMS4z) | [S.I.0](index.html#topic-czpJLjA6c2VjdGlvbg) |
| $T_\ell$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $T_{\ell\vert j}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
| $\mathcal T_{\ell\to j}$ | [C2.2.1](index.html#topic-YzpDMi4yLjE) | [S.III.2(iii)](index.html#topic-czpJSUkuMihpaWkpOnN1YnNlY3Rpb24), [S.IV.3(vii)](index.html#topic-czpJVi4zKHZpaSk6c3Vic2VjdGlvbg), [S.V.6(iii)(e)](index.html#topic-czpWLjYoaWlpKShlKTpzdWJpdGVt) |
| $\overline U$ | [C2.1.4](index.html#topic-YzpDMi4xLjQ) | [S.II.1(i)](index.html#topic-czpJSS4xKGkpOnN1Yml0ZW0), [S.III.3(vii)(b)](index.html#topic-czpJSUkuMyh2aWkpKGIpOnN1Yml0ZW0), [S.IV.0(ii)](index.html#topic-czpJVi4wKGlpKTpzdWJpdGVt), [S.V.2(i) / Definition](index.html#topic-czpWLjIoaSkgLyBEZWZpbml0aW9uOmRlZmluaXRpb24) |
| $\mathcal U_{\mu;\zeta\xi}$ | — | [S.V.5(iii)](index.html#topic-czpWLjUoaWlpKTpzdWJzZWN0aW9u) |
| $U_\Pi^{(j,\mu)}$ | [C2.1.5](index.html#topic-YzpDMi4xLjU) | [S.II.3](index.html#topic-czpJSS4zOnNlY3Rpb24), [S.IV.0](index.html#topic-czpJVi4wOnNlY3Rpb24) |
| $W_{\mathrm{win}}^{(j)\mu\nu}$ | — | [S.II.5(i)](index.html#topic-czpJSS41KGkpOnN1YnNlY3Rpb24) |
| $X_{\ell\mid j}$ | [C3.1](index.html#topic-YzpDMy4x) | [S.III.3(ii)](index.html#topic-czpJSUkuMyhpaSk6c3Vic2VjdGlvbg) |
| $x_\eta^\alpha$ | [C3.1](index.html#topic-YzpDMy4x) | — |
| $Y_j$ | [C3.3](index.html#topic-YzpDMy4z) | [S.IV.4(v)(i)](index.html#topic-czpJVi40KHYpKGkpOnN1Yml0ZW0) |
| $y_r$ | [C3.3](index.html#topic-YzpDMy4z) | — |
| $Z_s^{(n)}$ | [C3.2](index.html#topic-YzpDMy4y) | — |
