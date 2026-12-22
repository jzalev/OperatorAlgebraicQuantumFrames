## C1. Foundational axioms and local frames

### C1.1. Initial symmetry on infinite dimensional space

This framework derives reference frames from algebraic principles. The assumptions involve global symmetry, such that the algebra treats each frame on equal footing. 

We assume that $\widetilde{\mathcal H}_\infty$ is a complex Hilbert space (Assumption A001 — ambient space), and separately assume that it is infinite-dimensional (Assumption A002 — infinite dimension). To specify its coordinates, we assume an orthonormal basis $(b_i)_{i\in I}$ indexed by a set $I$, with no ordering included in the data (Assumption A003 — basis data).

Here $I$ is only the collection of basis labels: $i\in I$ labels one vector $b_i\in\widetilde{\mathcal H}_\infty$. This notation specifies neither a natural basis nor a preferred order. We define the topology on the label set $I$ to be **discrete**, meaning that every subset is open (Definition D001 — discrete indexing); it follows that the discrete labels do not change the Hilbert-space topology of $\widetilde{\mathcal H}_\infty$ itself (Corollary C001 — scope of discreteness). To distinguish identity operators from the index set, we write an identity with its space as subscript, such as $I_{\widetilde{\mathcal H}_\infty}$.

An initial local support can now be specified without assigning the dimensions of later supports. It follows from A002 and A003 that $I$ is infinite and therefore nonempty (Corollary C002 — available coordinates). We define $i_0$ by a classical choice from $I$, define $\mathcal H_0:=\mathbb C b_{i_0}$, and define $P_0$ to be the orthogonal projector onto that line (Definition D002 — initial support). Since the basis vector has norm one, it follows that $\dim_{\mathbb C}\mathcal H_0=1$ and $\operatorname{rank}P_0=1$ (Corollary C003 — initial rank). The construction must also prove that two such choices are related by $P'_0=WP_0W^\dagger$ for a complete unitary coordinate comparison $W$ on $\widetilde{\mathcal H}_\infty$ (Proof obligation G001 — initial-coordinate comparison).

**[Corollary C045 — the ambient space and basis from an infinite index set.]** To construct the space and basis of A001–A003, it suffices to assume that $I$ is infinite. Every infinite-dimensional complex Hilbert space admits such a coordinate description.

**Proof.** Assume that $I$ is infinite. Define the space and its coordinate vectors by

$$
\widetilde{\mathcal H}_\infty:=\ell^2(I;\mathbb C),
\qquad b_i(j):=\delta_{ij}.
$$

With the inner product $\langle x,y\rangle=\sum_{i\in I}\overline{x(i)}y(i)$, the completeness of $\ell^2$ gives A001. Since $\langle b_i,b_j\rangle=\delta_{ij}$, the vectors are orthonormal. Since $\langle b_i,x\rangle=x(i)$, the only vector orthogonal to all of them is zero. It follows that they form an orthonormal basis (A003). This basis is infinite, so the space is infinite-dimensional (A002).

Conversely, assume A001 and A002. By the orthonormal basis theorem, we can choose a basis as in A003. Its index set $I$ is infinite by C002. Parseval's identity makes the coordinate map $x\mapsto(\langle b_i,x\rangle)_{i\in I}$ an isometry into $\ell^2(I;\mathbb C)$. Its range is closed by completeness and contains every coordinate vector, so the map is unitary. Thus the coordinate description preserves the original space and its chosen basis up to unitary equivalence.

Moreover, the natural numbers constitute an infinite index set. It follows from C045 that a space satisfying A001–A003 exists without any additional hypothesis.

**[Corollary C046 — implication from reflexivity.]** For every mathematical proposition $P$,
\[
\boxed{\big((0=0)\implies P\big)\iff P.}
\]

**Proof.** Since $0=0$ holds by reflexivity, the forward implication follows by modus ponens. Conversely, a proof of $P$ establishes $P$ under the additional premise $0=0$. $\square$

**[Corollary C046(a) — global stationarity under local frame advance.]** The proof is given in C1.5.
\[
\boxed{
(0=0)\implies
\begin{gathered}
\text{There exists a stationary complete description}\\
\text{admitting advancing unitary local frames.}
\end{gathered}
}
\]

### C1.2. The finite support and the algebra acting on its operators

To distinguish the spaces used below, we define $B(\mathcal H)$ to be the algebra of bounded complex-linear operators on a complex Hilbert space $\mathcal H$, and define $U(\mathcal H)$ to be its unitary group (Definition D003 — operator notation). We define $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$ to be the Hilbert space of Hilbert–Schmidt operators on the complete infinite space (Definition D004 — complete operator space).

We will establish the finite-support properties at every finite stage by mathematical induction: the initial support is a line, and each next support is obtained from the preceding one and its image. To express this induction before identifying the directions furnished by the actual refinement, we define the following **support sequence** as a function of any sequence of bounded linear operators $V_k\in B(\widetilde{\mathcal H}_\infty)$ (Definition D005 — support recursion for induction):

$$
\mathcal H_{k+1}:=\mathcal H_k+V_k\mathcal H_k,
\qquad k\in\mathbb N.
$$

The identification of the directions with those of the constructed dilation is the supporting lemma G003 below; it is not assumed by this recursive formula. It follows by induction that every $\mathcal H_k$ is finite-dimensional: the initial space is finite-dimensional, and the sum of a finite-dimensional space and its linear image is finite-dimensional (Corollary C004 — finite supports). It then follows that every $\mathcal H_k$ is closed and contains the nonzero initial support (Corollary C005 — closed supports). We can therefore define $P_k\in B(\widetilde{\mathcal H}_\infty)$ to be its orthogonal projector and define $d_k:=\dim_{\mathbb C}\mathcal H_k$ (Definition D006 — support projectors). It follows from the orthogonal decomposition theorem that (Corollary C006 — local support and complement)

$$
\widetilde{\mathcal H}_\infty
=\mathcal H_k\oplus\mathcal H_k^\perp.
$$

The global space here is the complete infinite Hilbert space $\widetilde{\mathcal H}_\infty$. Its first summand is the finite-dimensional current support, and it follows that the second summand $\mathcal H_k^\perp$ is infinite-dimensional: two finite-dimensional summands could not have the infinite-dimensional sum in A002 (Corollary C021 — infinite complement). We define $P_k^\perp:=I_{\widetilde{\mathcal H}_\infty}-P_k$ for the complementary projector (Definition D007 — complement projector).

The local algebra must distinguish an operator on $\mathcal H_k$ from an operator acting on such operators. We define the **trace inner product** on $B(\mathcal H_k)$ and define its operator algebra by (Definition D008 — finite operator Hilbert space and algebra)

$$
(A\mid B):=\operatorname{Tr}(A^\dagger B),
\qquad
\mathcal A_k:=B(B(\mathcal H_k)).
$$

It follows that an element of $B(\mathcal H_k)$ acts on $\mathcal H_k$, whereas an element of $\mathcal A_k=B(B(\mathcal H_k))$ acts on the operator Hilbert space $B(\mathcal H_k)$ (Corollary C007 — two different operator spaces).

We now define the **Liouville ket** $|A)$ to denote an operator $A$ regarded as a vector of $B(\mathcal H_k)$ (Definition D022 — Liouville ket). We define the corresponding **bra** to be the linear functional (Definition D023 — Liouville bra)

$$
(A|:B(\mathcal H_k)\longrightarrow\mathbb C,
\qquad (A|X):=\operatorname{Tr}(A^\dagger X).
$$

We define the **outer product** of a ket and a bra by (Definition D024 — Liouville outer product)

$$
\begin{aligned}
|A)(B|&\in B(B(\mathcal H_k))=\mathcal A_k,\\
\bigl(|A)(B|\bigr)[X]&:=A\operatorname{Tr}(B^\dagger X),
\qquad X\in B(\mathcal H_k).
\end{aligned}
$$

It follows that, for nonzero $A$ and $B$, this outer product has one-dimensional range $\mathbb C A$ (Corollary C020 — outer-product rank). The ket and bra therefore refer to vectors and functionals on the operator Hilbert space, while their outer product is an element of its operator algebra.

To compare the local and complete descriptions, we define the representation of $B(\mathcal H_k)$ in $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$ by extending each operator as zero on $\mathcal H_k^\perp$, and define the corresponding **compression** by (Definition D009 — zero extension and compression)

$$
\overline{P_k}:\operatorname{HS}(\widetilde{\mathcal H}_\infty)
\longrightarrow\operatorname{HS}(\widetilde{\mathcal H}_\infty),
\qquad
\overline{P_k}[X]:=P_kXP_k.
$$

It follows that $\overline{P_k}$ is an orthogonal projector with range the zero-extended copy of $B(\mathcal H_k)$, of dimension $d_k^2$ (Corollary C008 — compression space). We define the **zero extension** of $\mathcal X\in\mathcal A_k$ to act as $\mathcal X$ on $\operatorname{Ran}\overline{P_k}$ and as zero on its orthogonal complement in the Hilbert–Schmidt space (Definition D010 — extension of algebra elements).

### C1.3. Corners and the transition between them

We first specify what a corner means within this algebra. For an orthogonal projection $C\in\mathcal A_k$, so that $C^2=C=C^\dagger$, we define its **corner algebra** to be (Definition D025 — corner)

$$
C\mathcal A_k C:=\{CXC:X\in\mathcal A_k\}.
$$

We define a **rank-one corner** to be such a corner with $\dim_{\mathbb C}\operatorname{Ran}C=1$ (Definition D026 — rank-one corner). It follows that the corner algebra then equals $\mathbb C C$, with $C$ as its identity (Corollary C022 — rank-one corner algebra). We refer to $C$ as the corner projection when distinguishing the projection from the algebra $C\mathcal A_k C$.

The finite support supplies the coordinates needed for an explicit transition between two such corners. It follows from finite dimensionality that $\mathcal H_k$ admits an ordered orthonormal basis indexed by $0,\ldots,d_k-1$ (Corollary C009 — finite coordinate choices). We define the **local coordinate basis** by a classical choice from this nonempty collection and define the **matrix units** $E_{ij}^{(k)}\in B(\mathcal H_k)$ by (Definition D011 — local coordinates)

$$
\bigl(E_{ij}^{(k)}\bigr)_{pq}:=\delta_{pi}\delta_{qj},
\qquad 0\leq i,j,p,q<d_k.
$$

We define $\alpha:=(a,b)$ and $\beta:=(i,j)$, with each index between $0$ and $d_k-1$, and define the **elementary transition operator** by (Definition D012 — transition operator)

$$
\begin{aligned}
\mathcal T_{\alpha\beta}^{(k)}
&:=|E_{ab}^{(k)})(E_{ij}^{(k)}|\in\mathcal A_k,\\
\mathcal T_{\alpha\beta}^{(k)}:
B(\mathcal H_k)&\longrightarrow B(\mathcal H_k),\\
\mathcal T_{\alpha\beta}^{(k)}[X]
&:=E_{ab}^{(k)}
\operatorname{Tr}\!\left((E_{ij}^{(k)})^\dagger X\right).
\end{aligned}
$$

It follows from orthonormality of the matrix units that (Corollary C010 — transition and rank)

$$
\mathcal T_{\alpha\beta}^{(k)}[E_{ij}^{(k)}]=E_{ab}^{(k)},
\qquad
\operatorname{Ran}\mathcal T_{\alpha\beta}^{(k)}
=\mathbb C E_{ab}^{(k)},
$$

so this transition operator has rank one. Its initial operator coordinate is $E_{ij}^{(k)}$, indexed by $\beta$, and its image is the final operator coordinate $E_{ab}^{(k)}$, indexed by $\alpha$.

We define the **initial corner projection** to be $\mathcal T_{\beta\beta}^{(k)}$ and the **final corner projection** to be $\mathcal T_{\alpha\alpha}^{(k)}$, with their corner algebras as in D025 (Definition D013 — initial and final corners). It follows from D012 that the transition carries the initial corner projection to the final one by (Corollary C011 — explicit corner change)

$$
\mathcal T_{\alpha\beta}^{(k)}
\mathcal T_{\beta\beta}^{(k)}
\bigl(\mathcal T_{\alpha\beta}^{(k)}\bigr)^\dagger
=\mathcal T_{\alpha\alpha}^{(k)}.
$$

Thus the two corner projections and the transition between them are elements of the same $\mathcal A_k$. It follows from the matrix-unit formulas that (Corollary C012 — algebra relations)

$$
\begin{aligned}
\bigl(\mathcal T_{\alpha\beta}^{(k)}\bigr)^\dagger
&=\mathcal T_{\beta\alpha}^{(k)},\\
\mathcal T_{\alpha\beta}^{(k)}\mathcal T_{\gamma\delta}^{(k)}
&=\delta_{\beta\gamma}\mathcal T_{\alpha\delta}^{(k)},\\
\operatorname{span}_{\mathbb C}
\{\mathcal T_{\alpha\beta}^{(k)}\}_{\alpha,\beta}
&=\mathcal A_k.
\end{aligned}
$$

It consequently follows that no separate multiplication-law assumption is needed for this concrete algebra of transition operators and corner projections (Corollary C013 — no separate algebra-law premise).

### C1.4. The fixed global state and complete comparisons

The global premise concerns the complete state, not a separately postulated unitary evolution law. We assume that the complete global state never changes through refinement: the local descriptions are descriptions of that same fixed state on the complete infinite system (Assumption A004 — global stationarity). The complete operator description acts on $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$, with operator algebra $B(\operatorname{HS}(\widetilde{\mathcal H}_\infty))$.

For the existence claim in C046(a), A004 is redundant as an independent assumption because the advances constructed in C1.5 preserve the same complete state at every step.

It follows that the expectation of each fixed global observable in this same global state is unchanged through refinement (Corollary C023 — conservation in the complete description). A local frame can nevertheless change its description, because its support, coordinates, and compression specify which part of that complete description it resolves.

To implement stationarity by construction, we define an **identity insertion** in a complete operator expression to be multiplication by the identity on its full space (Definition D027 — identity insertion). A unitary frame comparison will realize this identity as an adjoint-paired factorization; its existence and both inverse identities must be established from the complete frame construction.

An elementary transition already admits a complete comparison by ordinary Hilbert-space mathematics. We define its **unitary completions** to be the following set, using the zero extensions in D010 (Definition D014 — completion set):

$$
\left\{\mathcal U\in
U\!\left(\operatorname{HS}(\widetilde{\mathcal H}_\infty)\right):
\mathcal U\mathcal T_{\beta\beta}^{(k)}
=\mathcal T_{\alpha\beta}^{(k)}\right\}.
$$

It follows that a completion exists: exchange the two orthonormal operator coordinates $E_{ij}^{(k)}$ and $E_{ab}^{(k)}$, and act as the identity on the orthogonal complement of their span; if the coordinates coincide, use the identity throughout (Corollary C014 — elementary completion exists). This map preserves the inner product and is onto, so its inverse is its adjoint and both unitary identities hold on the complete operator Hilbert space.

It follows from the completion equation that the complete comparison carries the initial corner projection to the final one (Corollary C015 — completed corner transition):

$$
\mathcal U\mathcal T_{\beta\beta}^{(k)}\mathcal U^\dagger
=\mathcal T_{\alpha\alpha}^{(k)}.
$$

The elementary transition does not uniquely specify the rest of the complete comparison. We define, for each completion $\mathcal U$ in D014, its **compatible ensemble** to be the completions $\mathcal U'$ with the same local compression (Definition D015 — compatible ensemble):

$$
\overline{P_k}\mathcal U'\overline{P_k}
=\overline{P_k}\mathcal U\overline{P_k}.
$$

It follows that this ensemble contains $\mathcal U$ itself (Corollary C016 — nonempty ensemble). This definition introduces no probability distribution over completions.

### C1.5. Advancing the local frame without changing the global state

We now connect a complete coordinate comparison to the local support recursion. We define the **comparison between two complete orthonormal coordinate bases** to be the continuous linear extension of the map taking each vector of the first basis to its corresponding vector in the second (Definition D028 — complete coordinate comparison). It follows that this comparison preserves inner products and is onto: finite linear combinations preserve their inner products, continuity extends the identity to the Hilbert space, and its closed isometric image contains the complete second basis and hence the whole space (Corollary C024 — unitary coordinate comparison).

For a comparison $V_k$ on $\widetilde{\mathcal H}_\infty$ constructed in this way, its inverse is therefore its adjoint, so

$$
V_k^\dagger V_k=V_kV_k^\dagger
=I_{\widetilde{\mathcal H}_\infty}.
$$

We define its **left action** on the complete operator Hilbert space by (Definition D016 — left action)

$$
\mathcal V_k:\operatorname{HS}(\widetilde{\mathcal H}_\infty)
\longrightarrow\operatorname{HS}(\widetilde{\mathcal H}_\infty),
\qquad
\mathcal V_k[X]:=V_kX.
$$

It follows from the two inverse identities that $\mathcal V_k$ is unitary and that every compatible completion satisfies the change-of-frame identity (Corollary C017 — change of frame)

$$
\mathcal U'
=\mathcal V_k^\dagger(\mathcal V_k\mathcal U').
$$

This is a comparison implementing an identity insertion in the fixed complete description. Global stationarity is A004; the displayed equation expresses how the changed frame and its inverse give the same complete action.

We define a step to be **advancing** exactly when $V_k\mathcal H_k\not\subseteq\mathcal H_k$ (Definition D017 — advancing step). It follows that the support in D005 is strictly larger and is the least subspace containing both $\mathcal H_k$ and $V_k\mathcal H_k$ (Corollary C018 — exact generated support). Indeed, both subspaces are contained in their sum. An advancing step supplies a vector of $V_k\mathcal H_k$ outside $\mathcal H_k$, so the inclusion of $\mathcal H_k$ in the sum is strict. Every linear subspace containing both summands contains all their sums, which proves the asserted minimality.

**Proof of C046(a).** Take $I=\mathbb N$ in C045 and start with the line $\mathcal H_0$ of D002. At each step write $A=\mathcal H_k$, $P_A=P_k$ and $P_{A^\perp}=P_k^\perp$ in the decomposition $\widetilde{\mathcal H}_\infty=A\oplus A^\perp$ (C006, D007).

Since $A$ is finite-dimensional and $A^\perp$ is infinite-dimensional (C004, C021), pair an orthonormal basis of $A$ with an orthonormal family of the same size in $A^\perp$. Define $V_k$ to exchange each pair and fix the orthogonal complement of their span. By C024, $V_k$ is unitary. Consequently,
\[
0=\operatorname{Tr}(P_A P_{A^\perp})
 =\operatorname{Tr}\!\left[(P_A V_k)(P_{A^\perp}V_k)^\dagger\right].
\]
Both traces exist because $P_A$ has finite rank.

Since $V_k A\subseteq A^\perp$, the local support advances to $A\oplus V_k A$ by D005. This larger support is again finite-dimensional, so the step can be repeated. By D016 and C017, the paired action $\mathcal V_k^\dagger\mathcal V_k$ is the identity on the complete operator space. Inserting this identity at every step leaves any complete state unchanged. In particular, the rank-one projection $|P_0)(P_0|$ defines such a state by D002, D010 and D024. C046 gives the stated implication. $\square$

The support-growth proof needs the represented action of each operator $A\in B(\mathcal H_k)$ through refinement from grade $k$ to grade $k+1$. The supporting refinement lemma must construct, on the copies of $\mathcal H_k$ in the completed dilation, a complex-linear, product-preserving and adjoint-preserving representation (Lemma G002 — inherited matrix action)

$$
\iota_k:B(\mathcal H_k)\longrightarrow
B(\widetilde{\mathcal H}_\infty)
$$

and prove, for every $A\in B(\mathcal H_k)$, the identities

$$
P_k\iota_k(A)=\iota_k(A)P_k=A,
\qquad
V_k\iota_k(A)=\iota_k(A)V_k,
$$

with $A$ zero-extended in the first identity. These equations state that each operator $A\in B(\mathcal H_k)$ has the same represented action on every copy of $\mathcal H_k$ and that the actual advance intertwines those actions. They are conclusions required of the refinement lemma, not an additional assumption about an arbitrary advance.

The construction must establish that the directions furnished by the compatible ensemble and the actual closed dilation are the complete comparisons just described, that their least generated supports obey D005, and that the inherited action in G002 is the one supplied by that same construction (Lemma G003 — realization of the local advance).

## C2. Branching flows, curvature and defects

### C2.1. From algebraic refinement to the branching flows

#### C2.1.1. The advancing support and its four elementary outcomes

The refinement carries the represented action of every operator $A\in B(\mathcal H_k)$, as established in G002–G003. This determines how an advancing frame enlarges its support.

We define the part of the transported support outside $\mathcal H_k$ by

$$
D_k:=P_k^\perp V_kP_k
\in B(\widetilde{\mathcal H}_\infty)
$$

(Definition D029 — support innovation).

For every advancing refinement, the represented-action identities imply

$$
D_k^\dagger D_k=\lambda_kP_k,
\qquad \lambda_k>0.
$$

Consequently, the image of $D_k$ is a copy of the complete support $\mathcal H_k$, and the least enlarged support satisfies

$$
\begin{aligned}
d_{k+1}&=2d_k,\\
\mathcal H_{k+1}
&\cong\mathcal H_k\otimes\mathbb C^2,\\
B(\mathcal H_{k+1})
&\cong B(\mathcal H_k)\otimes B(\mathbb C^2)
\end{aligned}
$$

(Lemma G004 — support growth and the new factor).

Here the grade counts advancing refinements. It follows by induction from $d_0=1$ that

$$
d_k=2^k,
\qquad
\dim_{\mathbb C}B(\mathcal H_k)=4^k
$$

(Corollary C025 — dimensions along the refinement).

The additional operator factor $B(\mathbb C^2)$ has dimension four. An elementary parent corner has a one-dimensional range in $B(\mathcal H_k)$, so its extension over this additional operator factor has dimension four. Its exhaustive orthogonal resolution into elementary rank-one corner projections therefore contains exactly four members, and the closed refinement realizes that resolution (Lemma G005 — four disjoint child frames).

Only after deriving this count, we define

$$
\Lambda:=\{t,x,y,z\},
\qquad
\Lambda^k:=\{\text{length-}k\text{ words in }\Lambda\}
$$

as labels for the four outcomes and their successive histories (Definition D018 — branch labels and histories).

In the derived two-copy coordinates, we define the **Pauli operators** from the matrix units $E_{rs}\in B(\mathbb C^2)$, with $r,s\in\{0,1\}$, by

$$
\begin{aligned}
\sigma_t&:=E_{00}+E_{11}=I_{\mathbb C^2},\\
\sigma_x&:=E_{01}+E_{10},\\
\sigma_y&:=-iE_{01}+iE_{10},\\
\sigma_z&:=E_{00}-E_{11}
\end{aligned}
$$

(Definition D030 — Pauli coordinates of the new factor).

It follows from the matrix-unit multiplication rules that

$$
\sigma_\mu^\dagger=\sigma_\mu,
\qquad
\sigma_\mu^2=I_{\mathbb C^2},
\qquad
\operatorname{Tr}(\sigma_\mu^\dagger\sigma_\nu)
=2\delta_{\mu\nu}
$$

(Corollary C026 — Pauli identities).

We define the orthogonal projections onto these four operator lines by

$$
\begin{aligned}
\Pi_\mu&:=\frac12|\sigma_\mu)(\sigma_\mu|
\in B(B(\mathbb C^2)),\\
\Pi_\mu[X]
&=\frac12\sigma_\mu
\operatorname{Tr}(\sigma_\mu^\dagger X),
\qquad X\in B(\mathbb C^2).
\end{aligned}
$$

The factor $1/2$ follows from the trace inner product; it does not rescale $\sigma_\mu$ (Definition D031 — Pauli-line projections).

The compatible-completion construction identifies the four elementary outcomes with these four lines in the matched frame coordinates. Every line occurs across the compatible ensemble. Each completed parent supplies one direction

$$
V_{k+1}^{(j)}\in U(B(\mathbb C^2)),
$$

from which its four outcomes are constructed together (Lemma G006 — parent direction and elementary outcomes).

We define the supported operators representing successive frame histories by

$$
Q_0:=P_0,
\qquad
Q_{k+1}^{(j,\mu)}
:=Q_k^{(j)}\otimes\sigma_\mu,
$$

and define their **unscaled frame elements** by

$$
\mathcal C_k^{(j)}
:=|Q_k^{(j)})(Q_k^{(j)}|
\in\mathcal A_k.
$$

We define $\operatorname{supp}\mathcal C_k^{(j)}$ to be the orthogonal projection onto its range (Definition D032 — frame element and corner projection).

It follows that

$$
\begin{aligned}
(Q_k^{(j)})^\dagger&=Q_k^{(j)},\\
(Q_k^{(j)})^2&=P_k,\\
\operatorname{rank}\mathcal C_k^{(j)}&=1,\\
(\mathcal C_k^{(j)})^2&=d_k\mathcal C_k^{(j)}.
\end{aligned}
$$

Thus the unscaled element and its corner projection are distinguished explicitly (Corollary C027 — frame identities).

In the common level-$k$ coordinates, the complete refinement produces exactly the corner positions indexed by $\Lambda^k$, with

$$
\sum_{j\in\Lambda^k}
\operatorname{supp}\mathcal C_k^{(j)}
=
I_{B(\mathcal H_k)}.
$$

The correspondence includes realization of every word and the identification of records under the frame comparison of the construction (Lemma G007 — complete branching histories).

The $4^k$ count therefore describes the complete collection of distinguishable frame records. It is not an independently prescribed dimension or probability distribution.

#### C2.1.2. The measurement operators supplied by unitary dilation

The four child frames belong to one complete unitary refinement. Their local measurement operators are obtained from that refinement’s recorded blocks.

We define the **boundary dilation space** to be

$$
\ell^2(\Lambda)\otimes B(\mathbb C^2),
$$

where the first factor records the outcome. On the complete finite operator space, the dilation is amplified by the identity on $B(\mathcal H_k)$ (Definition D019 — closed dilation space).

For a parent record $(j,\eta)$, where $j\in\Lambda^k$ and $\eta\in\Lambda^n$, the closed construction supplies

$$
\mathcal D_{(j,\eta)}
\in U\!\left(\ell^2(\Lambda)\otimes B(\mathbb C^2)\right).
$$

Its block from the blank register coordinate $t$ to the receiving coordinate $\mu$ acts by

$$
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}[X]
=
\sigma_\mu^\dagger\,
\Pi_\mu\!\left[
V_{k+n+1}^{(j,\eta)}[X]
\right],
\qquad X\in B(\mathbb C^2).
$$

The factor $\sigma_\mu^\dagger$ expresses the selected child in its receiving frame’s coordinates (Lemma G008 — closed dilation and its recorded action).

It follows that the effects of these actual branch blocks are

$$
\begin{aligned}
&\left(\mathcal D_{(j,\eta)}\right)_{\mu t}^{\dagger}
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}\\
&\qquad=
\left(V_{k+n+1}^{(j,\eta)}\right)^\dagger
\Pi_\mu
V_{k+n+1}^{(j,\eta)}.
\end{aligned}
$$

They are positive and satisfy

$$
\sum_{\mu\in\Lambda}
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}^{\dagger}
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}
=
I_{B(\mathbb C^2)}.
$$

They therefore form a POVM; on the complete boundary factor these effects are orthogonal projections (Corollary C028 — measurement completeness).

To retain both the recorded histories and their correlations, we define

$$
\Omega_{n|j}
\in
B\!\left(\ell^2(\Lambda^n)\otimes B(\mathbb C^2)\right)
$$

recursively from $\Omega_{0|j}:=\Pi_t$. Its history blocks are defined by

$$
\begin{aligned}
&(\Omega_{n+1|j})_{(\eta,\mu),(\xi,\nu)}\\
&\quad:=
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}
(\Omega_{n|j})_{\eta\xi}
\left(\mathcal D_{(j,\xi)}\right)_{\nu t}^{\dagger}.
\end{aligned}
$$

Both history indices are retained (Definition D033 — joint operator of the refinement).

It follows from the closed dilation that this is its full recorded operator, with

$$
\Omega_{n|j}\succeq0,
\qquad
\operatorname{Tr}\Omega_{n|j}=1,
\qquad
\operatorname{rank}\Omega_{n|j}=1.
$$

In the receiving boundary coordinates, each diagonal history block is a nonnegative multiple of $\Pi_t$ (Corollary C029 — complete and conditional frame states).

We define the **weight of a recorded continuation** by

$$
p_{(j,\eta)|j}
:=
\operatorname{Tr}(\Omega_{n|j})_{\eta\eta},
\qquad \eta\in\Lambda^n.
$$

It follows that

$$
p_{(j,\eta)|j}\geq0,
\qquad
\sum_{\eta\in\Lambda^n}p_{(j,\eta)|j}=1,
$$

and

$$
\sum_{\mu\in\Lambda}
p_{(j,\eta,\mu)|j}
=
p_{(j,\eta)|j}.
$$

Thus the refinement itself supplies a consistent probability distribution over recorded histories (Corollary C030 — branch weights and prefix consistency).

We define a **local measurement** to be the elementary frame advance produced by this dilation, with its outcome appended to the local history. For a history of nonzero weight, its conditional receiving corner is

$$
\frac{(\Omega_{n|j})_{\eta\eta}}
     {p_{(j,\eta)|j}}
=
\Pi_t
$$

(Definition D034 — local measurement and its conditional record).

Each such local frame has a definite recorded history and a pure local corner. The complete operator simultaneously contains the other histories and their cross terms. Subsequent local descriptions extend the measured prefix according to the same recursive construction.

This gives the measurement statement a precise meaning: the outcome records, their weights, and their subsequent consistency are obtained from the complete unitary dilation. No separate collapse operation is added to the complete global description.

#### C2.1.3. The retained history and its entropy

The current corner and the history that produced it are different algebraic objects. The corner has rank one; the support of the retained history grows at every advancing refinement.

We define

$$
\pi_k^{(j)}\in\mathcal A_k
$$

to be the orthogonal projector onto the span of the retained prefix operators, starting with

$$
\pi_0:=\mathcal C_0.
$$

In the derived two-copy coordinates, we define its next range by

$$
\begin{aligned}
\operatorname{Ran}\pi_{k+1}^{(j,\mu)}
:={}&
\{X\otimes E_{00}:X\in\operatorname{Ran}\pi_k^{(j)}\}\\
&+\mathbb C Q_{k+1}^{(j,\mu)}
\end{aligned}
$$

(Definition D035 — prefix-history support).

Here $X\mapsto X\otimes E_{00}$ is zero extension of a retained operator into the first copy. Every operator in that embedded history is supported on the first copy. The new operator $Q_{k+1}^{(j,\mu)}$, however, squares to the projector onto both copies. Its line therefore adds one dimension.

Consequently,

$$
\operatorname{rank}\pi_{k+1}^{(j,\mu)}
=
\operatorname{rank}\pi_k^{(j)}+1,
\qquad
\operatorname{rank}\pi_k^{(j)}=k+1
$$

(Lemma G011 — growth of the recorded history).

We define the **order-zero history entropy** by

$$
S_0(\pi_k^{(j)})
:=
\log\!\left(\operatorname{rank}\pi_k^{(j)}\right)
$$

(Definition D036 — history entropy).

It follows that

$$
S_0(\pi_k^{(j)})=\log(k+1),
$$

and that an advancing refinement increases it by

$$
S_0(\pi_{k+1}^{(j,\mu)})
-
S_0(\pi_k^{(j)})
=
\log\!\left(\frac{k+2}{k+1}\right)>0
$$

(Corollary C031 — entropy increase along the local history).

The three ranks have distinct meanings:

$$
\begin{aligned}
\operatorname{rank}\mathcal C_k^{(j)}&=1
&&\text{for the current frame element},\\
\operatorname{rank}\pi_k^{(j)}&=k+1
&&\text{for its retained history},\\
\operatorname{rank}P_k&=2^k
&&\text{for its Hilbert-space support}.
\end{aligned}
$$

The $k+1$ statement therefore concerns the history generated by the $Q_k^{(j)}$, rather than the ordinary operator rank of $Q_k^{(j)}$.

#### C2.1.4. The complete frame comparisons and their flows

To compare successive stages, we represent the retained histories in a common finite comparison grade $K$. We define $\pi_{K,n}^{(j)}\in\mathcal A_K$ to be the **$n$-step prefix-history projector** carried into that grade by the successive zero extensions of D035, and define its successive **corner projections** by

$$
C_{K,0}^{(j)}:=\pi_{K,0}^{(j)},
\qquad
C_{K,n+1}^{(j)}
:=
\pi_{K,n+1}^{(j)}-\pi_{K,n}^{(j)}
$$

(Definition D037 — corners of the represented history).

It follows from the nested history ranges and G011 that these are mutually orthogonal rank-one projections, with

$$
\pi_{K,n}^{(j)}
=
\sum_{r=0}^{n}C_{K,r}^{(j)}
$$

(Corollary C032 — orthogonal history increments).

The same closed refinement supplies complete ordered frame representatives

$$
\mathcal F_{K,n}^{(j)}
\in U(B(\mathcal H_K)),
\qquad 0\leq n\leq K.
$$

Their coordinates include these history increments, while their complete action carries the branch information and the represented algebra (Lemma G009 — compatible complete frames).

We define the **branch comparison** by

$$
U_n^{(\mu_1,\ldots,\mu_{n+1})}
:=
\mathcal F_{K,n+1}^{(j)}
\bigl(\mathcal F_{K,n}^{(j)}\bigr)^\dagger,
\qquad
j=(\mu_1,\ldots,\mu_K),
$$

and define its **cumulative ordered product** by

$$
\begin{aligned}
\mathcal U_{K,0\to0}^{(j)}
&:=I_{B(\mathcal H_K)},\\
\mathcal U_{K,0\to n+1}^{(j)}
&:=
U_n^{(\mu_1,\ldots,\mu_{n+1})}
\mathcal U_{K,0\to n}^{(j)}.
\end{aligned}
$$

At the endpoint comparison grade $K=k$, we define

$$
\mathcal U_k^{(j)}:=\mathcal U_{k,0\to k}^{(j)}
$$

(Definition D020 — branch and cumulative flows).

We define the corresponding action on algebra elements by

$$
\begin{aligned}
\overline U_n^{(\mu_1,\ldots,\mu_{n+1})}
:\mathcal A_K&\longrightarrow\mathcal A_K,\\
\overline U_n^{(\mu_1,\ldots,\mu_{n+1})}[X]
&:=
U_n^{(\mu_1,\ldots,\mu_{n+1})}
X
\bigl(U_n^{(\mu_1,\ldots,\mu_{n+1})}\bigr)^\dagger
\end{aligned}
$$

(Definition D021 — adjoint-action flow).

It follows that these comparisons are unitary and take corresponding operator coordinates of the earlier complete frame to those of the next:

$$
U_n^{(\mu_1,\ldots,\mu_{n+1})}
\left[\mathcal F_{K,n}^{(j)}[Y]\right]
=
\mathcal F_{K,n+1}^{(j)}[Y],
\qquad Y\in B(\mathcal H_K)
$$

(Corollary C019 — action of the frame comparison).

The comparisons are those supplied by the same refinement, and their products satisfy

$$
\mathcal U_{K,0\to n}^{(j)}
\mathcal F_{K,0}^{(j)}
=
\mathcal F_{K,n}^{(j)},
$$

together with

$$
C_{K,n}^{(j)}
=
\overline{\mathcal U}_{K,0\to n}^{(j)}
[C_{K,0}^{(j)}]
$$

(Lemma G010 — flow along the complete recorded history).

The flow therefore carries the represented history through successive frame comparisons. Its operators are constructed from the refinement rather than supplied independently.

#### C2.1.5. The derived boundary window and its flows

At a parent record $j$, the four child corners exhaust one common boundary support. We define

$$
\Pi_{U(4)}^{(j)}
:=
\sum_{\mu\in\Lambda}
\operatorname{supp}\mathcal C_{k+1}^{(j,\mu)}
\in\mathcal A_{k+1}
$$

(Definition D038 — boundary support).

It follows from the child construction that

$$
\Pi_{U(4)}^{(j)}
=
\bigl(\operatorname{supp}\mathcal C_k^{(j)}\bigr)
\otimes I_{B(\mathbb C^2)},
$$

and hence

$$
\begin{aligned}
\operatorname{Ran}\Pi_{U(4)}^{(j)}
&=
\mathbb C Q_k^{(j)}\otimes B(\mathbb C^2),\\
\operatorname{rank}\Pi_{U(4)}^{(j)}&=4
\end{aligned}
$$

(Corollary C033 — four-dimensional boundary window).

The preceding boundary orientation is removed before comparing the next completed child with its aligned parent. At grade zero we define

$$
\mathcal G_0:=I_{B(\mathcal H_0)}.
$$

After the preceding window factor has been obtained, we define, for $k\geq1$,

$$
\mathcal G_k^{(j)}
:=
I_{B(\mathcal H_{k-1})}
\otimes
\bigl(U_{\mathrm{win},k}^{(j)}\bigr)^\dagger,
\qquad
\widetilde{\mathcal U}_k^{(j)}
:=
\mathcal G_k^{(j)}\mathcal U_k^{(j)}
$$

(Definition D039 — successive boundary alignment).

For the actual completed endpoints, cancellation of the aligned parent gives

$$
\begin{aligned}
&\mathcal U_{k+1}^{(j,\mu)}
\Big[
\bigl(
I_{B(\mathcal H_k)}
\otimes[X\mapsto\sigma_\mu X]
\bigr)
\bigl(
\widetilde{\mathcal U}_k^{(j)}
\otimes I_{B(\mathbb C^2)}
\bigr)
\Big]^\dagger\\
&\qquad=
I_{B(\mathcal H_k)}
\otimes U_{\mathrm{win},k+1}^{(j,\mu)}.
\end{aligned}
$$

The last factor is uniquely determined by that completed comparison and obeys

$$
\begin{aligned}
U_{\mathrm{win},k+1}^{(j,\mu)}
&\in U(B(\mathbb C^2)),\\
U_{\mathrm{win},k+1}^{(j,\mu)}[X]
&=
\sigma_\mu
V_{k+1}^{(j)}[\sigma_\mu^\dagger X],
\qquad X\in B(\mathbb C^2).
\end{aligned}
$$

Thus all four window factors come from the same parent direction, and the factorization applies to the completed frame comparisons already constructed (Lemma G012 — boundary factorization of the actual flows).

We define the corresponding **window operator** by its action on the derived window:

$$
\begin{aligned}
U_\Pi^{(j,\mu)}
:\operatorname{Ran}\Pi_{U(4)}^{(j)}
&\longrightarrow\operatorname{Ran}\Pi_{U(4)}^{(j)},\\
U_\Pi^{(j,\mu)}[Q_k^{(j)}\otimes X]
&:=
Q_k^{(j)}
\otimes U_{\mathrm{win},k+1}^{(j,\mu)}[X].
\end{aligned}
$$

Its adjoint action is defined on the window’s matrix algebra:

$$
\begin{aligned}
\overline U_\Pi^{(j,\mu)}
:B(\operatorname{Ran}\Pi_{U(4)}^{(j)})
&\longrightarrow
B(\operatorname{Ran}\Pi_{U(4)}^{(j)}),\\
\overline U_\Pi^{(j,\mu)}[X]
&:=
U_\Pi^{(j,\mu)}X
\bigl(U_\Pi^{(j,\mu)}\bigr)^\dagger
\end{aligned}
$$

(Definition D040 — window flow and its adjoint action).

By G012, this is the restriction of the actual completed comparison to its boundary support. The four resulting flows act on one specified matrix algebra. Their comparisons in opposite orders and around closed loops are therefore defined on the same space, providing the operators from which the subsequent curvature and defect constructions proceed.

### C2.2. Curvature, defects, and their symmetry on the local window

The four flows constructed in Section C2.1 act on one common boundary window. We now compare their actions in opposite orders and around a closed sequence of advances. These comparisons construct the curvature and the defect from the same operators.

For every grade $k$ and record $j$, Section C2.1 supplies

$$
U_\Pi^{(j,\mu)}
\in U\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right),
\qquad \mu\in\{t,x,y,z\},
$$

and their adjoint actions on

$$
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right)
\cong M_4(\mathbb C).
$$

These are the window flows whose construction is required by G012, rather than four independently supplied unitaries.

We define the **oriented window plaquette** by

$$
W_\Pi^{(j)\mu\nu}
:=
U_\Pi^{(j,\mu)}
U_\Pi^{(j,\nu)}
U_\Pi^{(j,\mu)\dagger}
U_\Pi^{(j,\nu)\dagger},
$$

and define its action on a window operator by

$$
\overline W_\Pi^{(j)\mu\nu}[X]
:=
W_\Pi^{(j)\mu\nu}XW_\Pi^{(j)\mu\nu\dagger}
$$

(Definition D041 — window plaquette).

We define the **boundary curvature** to be the difference between the two orders of adjoint action:

$$
\left[
\overline U_\Pi^\mu,\overline U_\Pi^\nu
\right]_\circ
:=
\overline U_\Pi^\mu\circ\overline U_\Pi^\nu
-
\overline U_\Pi^\nu\circ\overline U_\Pi^\mu,
$$

where the fixed parent record $j$ is suppressed in this expression (Definition D042 — boundary curvature).

We define the **plaquette defect** to be the residual action after completing the closed sequence:

$$
\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi.
$$

Its action on $X$ is therefore

$$
W_\Pi^{(j)\mu\nu}XW_\Pi^{(j)\mu\nu\dagger}-X
$$

(Definition D043 — plaquette defect).

The curvature compares the two orders directly; the defect compares the completed sequence with the identity. The construction must prove their exact relation:

$$
\begin{aligned}
\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi
={}&
\left[
\overline U_\Pi^\mu,\overline U_\Pi^\nu
\right]_\circ\\
&\circ(\overline U_\Pi^\mu)^{-1}
\circ(\overline U_\Pi^\nu)^{-1}
\end{aligned}
$$

(Lemma G013 — common curvature and defect action).

Because the rightmost composition is invertible, **it follows that**

$$
\operatorname{Ran}
\left(\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi\right)
=
\operatorname{Ran}
\left[
\overline U_\Pi^\mu,\overline U_\Pi^\nu
\right]_\circ.
$$

In particular, **it follows that** the defect operator vanishes exactly when the curvature operator vanishes (Corollary C034 — equality of curvature and defect images).

The boundary factorization of Section C2.1 must also give

$$
\overline W^{(j)\mu\nu}-\overline I
=
\overline I_{B(\mathcal H_k)}
\otimes
\left(
\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi
\right),
$$

with the corresponding factorization for the curvature commutator (Lemma G014 — confinement to the boundary window).

Thus **it follows that** the inherited operator factor contributes the identity to these comparisons, while their nontrivial action occurs on the same four-dimensional boundary window (Corollary C035 — common boundary support).

#### C2.2.1. Representing the marginal curvature in the local frame

A later record has its own window coordinates. Comparing its curvature with the curvature seen from $j$ requires the coordinate comparisons along the actual path.

We define the **root-to-leaf window comparison** recursively by

$$
\mathcal T_{j\to j}:=I_4,
\qquad
\mathcal T_{j\to(\ell,\sigma)}
:=
U_{\mathrm{win}}^{(\ell,\sigma)}
\mathcal T_{j\to\ell},
$$

and define

$$
\mathcal T_{\ell\to j}:=\mathcal T_{j\to\ell}^{\dagger}
$$

(Definition D044 — comparison along the recorded path).

It follows from the unitarity of the factors constructed in Section C2.1 that these comparisons are unitary. The construction must establish that they are the comparisons furnished by that same refinement (Lemma G015 — represented path comparison).

We define the **represented marginal-curvature components** in the common $j$-frame by

$$
\begin{aligned}
\mathcal R_{\alpha\beta;\ell|j}^{\mu\nu}
:=\operatorname{Tr}\Big[
(E_\alpha^{\mathrm{win}})^\dagger
\Big(&
\overline{\mathcal T}_{\ell\to j}
\circ
[
\overline U_\Pi^{(\ell,\mu)},
\overline U_\Pi^{(\ell,\nu)}
]_\circ\\
&\circ
\overline{\mathcal T}_{j\to\ell}
\Big)
[E_\beta^{\mathrm{win}}]
\Big],
\end{aligned}
$$

where $\alpha,\beta$ index the window matrix units already determined by the local coordinates (Definition D045 — represented marginal curvature).

This definition transports the curvature operator before extracting its components. It does not transport the future state.

It follows that applying the same comparison to the defect preserves the equality of images in C034. Thus the curvature and defect represented in the local frame still arise from the same window action (Corollary C036 — common action in the local representation).

#### C2.2.2. The operator space generated by that action

We now retain all operators produced by the six plaquette defects, rather than selecting a particle space independently.

We define

$$
\mathcal E_j^{(0)}
:=
\operatorname{span}_{\mathbb C}
\left\{
(\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi)[X]
:
X\in B(\operatorname{Ran}\Pi_{U(4)}^{(j)}),\
\mu<\nu
\right\}
$$

(Definition D046 — initial defect space).

It follows from C034 that the same space is obtained by using the six curvature images instead (Corollary C037 — common generating space).

We define $\mathcal E_j$ to be the smallest complex linear subspace containing $\mathcal E_j^{(0)}$ and closed under

$$
X,Y,Z\longmapsto XY^\dagger Z
$$

(Definition D047 — generated defect space).

This definition introduces no additional hypothesis: the complete matrix algebra is one such space, and their intersection defines the smallest one.

The construction must prove that repeated adjoining of these products reaches $\mathcal E_j$ after finitely many stages, using the ambient dimension

$$
\dim_{\mathbb C}M_4(\mathbb C)=16
$$

(Lemma G016 — finite generation of the defect space).

We define its **left and right algebras** by

$$
\mathsf L_j
:=
\operatorname{span}_{\mathbb C}
\{XY^\dagger:X,Y\in\mathcal E_j\},
\qquad
\mathsf R_j
:=
\operatorname{span}_{\mathbb C}
\{X^\dagger Y:X,Y\in\mathcal E_j\}
$$

(Definition D048 — derived left and right algebras).

It follows from the defining closure that these are finite-dimensional $C^*$-algebras on their supports and that

$$
\mathsf L_j\mathcal E_j\mathsf R_j\subseteq\mathcal E_j
$$

(Corollary C038 — left and right actions).

We define their **unitary action** by

$$
\rho_{LR}(G_L,G_R)[X]
:=
G_LXG_R^\dagger,
\qquad
G_L\in U(\mathsf L_j),\quad
G_R\in U(\mathsf R_j)
$$

(Definition D049 — unitary action on the generated defect space).

It follows that this action preserves $\mathcal E_j$ and its Hilbert–Schmidt pairing. Thus the action is constructed on the operator space generated by the curvature and defect; no independent matter space has been supplied (Corollary C039 — symmetry of the generated space).

#### C2.2.3. The Standard Model symmetry calculation

The existing Pauli-line projections distinguish the temporal line from the three spatial lines. We define

$$
\Pi_{\mathrm{sp}}:=\Pi_x+\Pi_y+\Pi_z,
\qquad
\mathsf P_s^+:=\Pi_t+\Pi_s,
\quad s\in\{x,y,z\},
$$

and it follows that their ranks are three and two, respectively (Definition D050 — marked supports; Corollary C040 — support ranks).

We define the corresponding **defect compression** by

$$
\mathcal E_{j,\mathrm{sp}|s}
:=
\Pi_{\mathrm{sp}}\mathcal E_j\mathsf P_s^+
$$

(Definition D051 — marked defect compression).

The symmetry lemma states the following **conditional conclusion about this derived space**: whenever its completeness has been established,

$$
\mathcal E_{j,\mathrm{sp}|s}
=
\Pi_{\mathrm{sp}}
B(\operatorname{Ran}\Pi_{U(4)}^{(j)})
\mathsf P_s^+
\cong M_{3,2}(\mathbb C),
$$

the full left and right matrix action has kernel

$$
\{(zI_3,zI_2):z\in U(1)\}.
$$

Consequently, its faithful group is

$$
\frac{U(3)\times U(2)}{U(1)_{\mathrm{diag}}}
\cong
\frac{SU(3)\times SU(2)\times U(1)}{\mathbb Z_6},
$$

with twelve independent infinitesimal generators (Lemma G017 — symmetry of a complete $3\times2$ defect compression).

Here completeness is a condition to prove for the constructed compression. It is not a new starting assumption.

The final **realization obligation** is essential: to call the group in G017 the gauge symmetry of the constructed physics, we must establish which of these actions extend to one symmetry of the stationary refinement and its actual defect transitions. The matrix-space calculation alone does not establish that extension.


## C3. Conditional states, event geometry and particle properties

### C3.1. Conditional defect states and regional counts

Section C2.2 constructs curvature and defects from the same window flows. Their images generate the defect operator space at each frame. This section constructs the description of those defect contributions relative to a local frame, using the joint operator $\Omega$ already produced by the closed dilation in Section C2.1. We first identify the actual defect support and its orthogonal components, then represent them in that joint operator and evaluate their event-space counts.

Each frame is labelled by its complete branch history. In a general comparison, we may distinguish two frames by $j_A\in\Lambda^{k_A}$ and $j_B\in\Lambda^{k_B}$, where $\Lambda=\{t,x,y,z\}$. In a local description, j labels the current local frame and $\ell$ labels the frame whose operators are being described. We write $X_{\ell\mid j}$ for an operator associated with $\ell$ expressed in j's coordinates, and $\mathcal T_{\ell\to j}$ for the comparison that gives this representation [Notation N000 — frame-history labels].

We write $j'=(j,\mu)$ for the next local frame. In future-state notation, we also write $\ell=(j,\eta)$, where $\eta\in\Lambda^L$ lists L future branch choices. After one advance, $\mu$ is part of the recorded local history and L-1 future choices remain.

For the window matrix units, define the **defect samples** by [Definition D052(a) — actual window-defect samples]:
$$
X_{\mu\nu;ab}^{(\ell)}
:=(\overline W_\Pi^{(\ell)\mu\nu}-\overline I_\Pi)[E_{ab}^{\mathrm{win}}].
$$
These samples let us construct the space of defect contributions and separate its nonzero orthogonal types. Since the matrix units form a basis, the samples determine the defect action on every window operator and generate the same initial defect space as D046 [Corollary to D046 — defect action from its samples]. Each sample belongs to
$$
B(\operatorname{Ran}\Pi_{U(4)}^{(\ell)})\cong M_4(\mathbb C).
$$

**Left and right multiplication** are defined on this operator Hilbert space by [Definition D052(b) — multiplication actions]:
$$
\mathsf L_H[X]:=HX,\qquad \mathsf R_H[X]:=XH.
$$
The **algebra of the represented defect actions** is defined by [Definition D052(c)]:
$$
\mathcal B_\ell:=C^*\!\left(
\begin{array}{l}
\displaystyle\mathsf L_{\sum_{a,b}X_{\mu\nu;ab}^{(\ell)}X_{\mu\nu;ab}^{(\ell)\dagger}},\\[2mm]
\displaystyle\mathsf R_{\sum_{a,b}X_{\mu\nu;ab}^{(\ell)\dagger}X_{\mu\nu;ab}^{(\ell)}},\\[2mm]
\overline W_\Pi^{(\ell)\mu\nu}
\end{array}
:\mu<\nu\right)
\subseteq B(M_4(\mathbb C)).
$$
Here $C^*$ denotes the unital algebra generated by these operators and their adjoints; in this finite-dimensional setting it is norm closed. Its action includes the left and right responses of the defect samples and the six window plaquette actions.

A **central projection** is defined to be an orthogonal projection in $\mathcal B_\ell$ that commutes with every element of that algebra. A nonzero central projection is defined to be **minimal central** when its only central subprojections are zero and itself [Definition D052(d) — minimal central projections].

We use the following finite-dimensional decomposition to separate the represented action into orthogonal components.

**Lemma G018 — finite central resolution.** There exists a finite family $(P_r)_r$ consisting of all the nonzero minimal central projections of $\mathcal B_\ell$. In particular,
$$
\begin{gathered}
P_r^\dagger=P_r,\qquad P_r^2=P_r,\\
P_rP_s=0\quad(r\ne s),\qquad \sum_rP_r=I_{M_4(\mathbb C)},\\
P_rA=AP_r\quad\text{for every }A\in\mathcal B_\ell.
\end{gathered}
$$
These projections act on the operator Hilbert space $M_4(\mathbb C)$ and resolve that entire space into orthogonal components preserved by the algebra.

From this same family, define the **retained type labels** c to be the indices r for which
$$
P_r[X_{\mu\nu;ab}^{(\ell)}]\ne0
$$
for at least one actual sample with $\mu<\nu$. For each retained index, write $\mathsf P_c^{\mathrm{rec}}(\ell)$ for its projection from G018 [Definition D053(a) — retained orthogonal types].

Define the **retained support** and its operator Hilbert space by [Definition D053(b)]:
$$
\mathsf P_\ell^{\mathrm{ret}}:=\sum_c\mathsf P_c^{\mathrm{rec}}(\ell),
\qquad
\mathcal F_\ell^{(1)}:=\operatorname{Ran}\mathsf P_\ell^{\mathrm{ret}}.
$$
Thus retained means that the component carries some actual defect action. The retained support collects precisely those components for use in the defect representation and its type counts.

It follows from G018 that the set of minimal central projections is unique, and the nonzero-defect criterion in D053(a) therefore determines a unique retained set [Corollary C041(c) — canonical retained sectors]. Thus every complete enumeration of the retained minimal central sectors gives exactly these projections, up to relabelling, and their number is fixed. The symbol c labels one of these projections. Thus the algebra determines the sector subspaces; only their labels and coordinates within each subspace can be chosen. A unitary change of coordinates for the same algebra carries these projections by conjugation.

It follows that the retained projections are mutually orthogonal, that $\mathsf P_\ell^{\mathrm{ret}}$ is an orthogonal projection, and that
$$
\mathsf P_\ell^{\mathrm{ret}}[X_{\mu\nu;ab}^{(\ell)}]
=X_{\mu\nu;ab}^{(\ell)}
$$
for every actual defect sample [Corollary C041(a) — resolution of the actual defect support].

To describe several represented defect contributions jointly, we use m tensor copies of the retained operator Hilbert space. Here $m\geq0$ counts these copies, each of which is one factor of the joint representation. Define the **joint retained representation space** by [Definition D053(c)]:
$$
\mathcal F_\ell^{(m)}:=(\mathcal F_\ell^{(1)})^{\otimes m}.
$$
The factors specify which operator degrees of freedom are represented jointly. Their physical identification with carrier contributions belongs to the realization of that representation.

The inclusion into the generated record description is supplied by the same closed dilation used in Section C2.1.

Define the **one-factor inclusion** by its complete blank-register action [Definition D054(a) — inclusion furnished by the closed dilation]:
$$
\Phi_\ell^{(1)}[X]
:=\mathcal D_{(\ell,(0))}
\left(E_{tt}^{\Lambda}\otimes\mathsf P_\ell^{\mathrm{ret}}[X]\right)
\mathcal D_{(\ell,(0))}^{\dagger}.
$$
Here the completed dilation is evaluated at frame $\ell$, with its record initialized at the blank label $0=t$. The formula places the retained defect operator in the record-and-window operator space generated by that dilation.

The **normalized Pauli basis** used for its matrix coordinates is defined to be [Definition D054(b) — normalized Pauli coordinates]:
$$
\left\{\frac{\sigma_a}{\sqrt2}:a\in\Lambda\right\}.
$$
It follows from the Pauli trace identities that these vectors are orthonormal for the trace inner product [Consequence of the Pauli trace identities — normalization].

Define the **m-factor inclusion** by [Definition D054(c)]:
$$
\Phi_\ell^{(m)}:=(\Phi_\ell^{(1)})^{\otimes m}.
$$
The integer m specifies how many retained operator factors this inclusion represents together. In the normalized Pauli basis, a matrix entry of $\Phi_\ell^{(1)}[X]$ has row $(\mu,a)$ and column $(\nu,b)$. Each pair specifies a branch and a boundary coordinate. We therefore write $n:=4m$ for the number of labels needed to index an entry for $m$ factors [Notation N000(a) — length of the matrix index]. Its retained domain is $\mathcal F_\ell^{(m)}$, and in the normalized Pauli coordinates its record codomain is $\ell^2(\Lambda^n)$. The inclusion is extended by zero outside the retained domain.

**Lemma G019 — inclusion on the retained support.** The inclusions satisfy
$$
\Phi_\ell^{(1)\dagger}\Phi_\ell^{(1)}=\mathsf P_\ell^{\mathrm{ret}},
\qquad
\Phi_\ell^{(m)\dagger}\Phi_\ell^{(m)}
=(\mathsf P_\ell^{\mathrm{ret}})^{\otimes m}.
$$
It follows that $\Phi_\ell^{(m)}$ is an isometry on $\mathcal F_\ell^{(m)}$, so its record representation preserves the inner products of the retained operator vectors [Corollary C041(b) — isometry of the retained inclusion]. The tensor product specifies the factor inclusions; the joint density operator can contain correlations between them.

In D033, *joint* means that $\Omega$ describes both the branch records and the current boundary together. To examine the records alone, we trace over the boundary.

Define the **coherent root-history matrix** by [Definition D055(a)]:
$$
(\rho_{K|0}^{\mathrm{coh}})_{\zeta\chi}
:=\operatorname{Tr}\!\left[(\Omega_{K|0})_{\zeta\chi}\right].
$$
Here *coherent* means that the entries with $\zeta\ne\chi$ are kept along with the diagonal weights. By G008 each child expresses its boundary in the temporal line, since $\sigma_\mu^\dagger\sigma_\mu=I_2$. It follows that each boundary block is its trace times $\Pi_t$. Thus for every record operator $D$ on $\ell^2(\Lambda^K)$ we have [Corollary C041(d) — separation of the record and the current boundary]
$$
\begin{aligned}
\Omega_{K|0}&=\rho_{K|0}^{\mathrm{coh}}\otimes\Pi_t,\\
\operatorname{Tr}(\rho_{K|0}^{\mathrm{coh}}D)
&=\operatorname{Tr}\!\left[\Omega_{K|0}(D\otimes I_{B(\mathbb C^2)})\right].
\end{aligned}
$$

We now select the local history $j$ on both indices. In the root record $(j,\eta,a)$, the next $L$ labels $\eta$ specify the continuation used for event coordinates. D054(c) fixes the number of labels needed for a matrix entry. The choice of which branch outcomes supply those labels enters in D055(b).

For the count in D058(c), we use the next $n=4m$ outcomes after each continuation. For example, when $m=1$, the four successive outcomes $(\mu,r,\nu,s)$ specify the row $(\mu,r)$ and column $(\nu,s)$ of one operator in D054(c). We use the same ordering on both indices of the history matrix.

For $\eta,\xi\in\Lambda^L$ and $a,b\in\Lambda^n$, define the **full-prefix joint record matrix** by [Definition D055(b)]:
$$
(\rho_{L,m|j}^{\mathrm{joint}})_{(\eta,a),(\xi,b)}
:=(\rho_{k+L+n|0}^{\mathrm{coh}})_{(j,\eta,a),(j,\xi,b)}.
$$
This matrix belongs to
$$
B\!\left(\ell^2(\Lambda^L)\otimes\ell^2(\Lambda^n)\right)
$$
and retains both record indices, including their off-diagonal entries. Here *joint* means that the continuation and the subsequent outcomes are kept together. D056(b) uses the inclusion of D054(c) to restrict this matrix to the retained operator factors. Summing their diagonal weights by C030 gives [Corollary C041(e) — weight of the recorded prefix]
$$
\operatorname{Tr}\rho_{L,m|j}^{\mathrm{joint}}
=\sum_{\eta,a}p_{(j,\eta,a)|0}=p_{j|0}.
$$

Using the ordered window comparisons of D044, define the **comparison into the local frame** by [Definition D056(a)]:
$$
\mathcal T_{\ell\to j}
:=\mathcal T_{0\to j}\mathcal T_{0\to\ell}^{\dagger}.
$$
We define the **shared root** $w:=j\wedge\ell$ to be the longest common prefix of the two histories [Definition D056(a.i) — shared root]. By G015, the common product $\mathcal T_{0\to w}$ cancels with its adjoint [Corollary C041(f) — comparison through the shared root],
$$
\mathcal T_{\ell\to j}
=\mathcal T_{w\to j}\mathcal T_{w\to\ell}^{\dagger}.
$$

In a future record, the history on the row is $(j,\eta)$ and the history on the column is $(j,\xi)$ [N000]. Each has shared root $j$ with the local frame. We apply the inclusion and the comparison belonging to each of these two histories on its own side of the matrix.

We define the **conditional joint operator on the future records and retained defect factors** by its blocks [Definition D056(b)]
$$
\begin{aligned}
(\boldsymbol\rho_{L|j})_{\eta\xi}
:={}&(\overline{\mathcal T}_{(j,\eta)\to j})^{\otimes m}
\Phi_{(j,\eta)}^{(m)\dagger}\\
&\cdot(\rho_{L,m|j}^{\mathrm{joint}})_{\eta\xi}
\Phi_{(j,\xi)}^{(m)}
\left((\overline{\mathcal T}_{(j,\xi)\to j})^{\otimes m}\right)^\dagger .
\end{aligned}
$$
Here $m$ is the common number of factors in each block. The operator acts on
$$
\ell^2(\Lambda^L)\otimes M_4(\mathbb C)^{\otimes m},
$$
with zero extension outside the represented retained support. This is the joint description of the retained defect factors in the local frame's coordinates, with the unresolved future still included. The trace of $\boldsymbol\rho_{L|j}$ gives the weight in the represented subspace. A type is retained by D053(a) when a defect sample has a component in that sector. Its weight in a particular state can still be zero.

To verify that extending the local history gives the same description as applying its selected branch flow, we rely on the following consistency lemma.

**Lemma G020 — full-prefix and one-step descriptions agree.** For $j'=(j,\mu)$ and $L\geq1$, the comparison
$$
\mathcal U_\mu:=I_{\Lambda^{L-1}}\otimes
(\overline U_\Pi^{(j,\mu)})^{\otimes m}
$$
is unitary on the full receiving representation space, and
$$
\boldsymbol\rho_{L-1|j'}
=\mathcal U_\mu(\boldsymbol\rho_{L|j})_{\mu\mu}\mathcal U_\mu^{\dagger}
\succeq0.
$$
The identity $(j,\mu,\eta)=(j',\eta)$ shows that the same completed history determines the inclusion on both sides. The comparison into $j'$ adds the child window to the comparison into $j$. The remaining description changes from L future steps to L-1, with the same total continuation grade $k+L=(k+1)+(L-1)$.

The event representation provides the projectors used to ask where the represented defect contributions occur. Thus we can select an event region, include every compatible history assigned to it, and evaluate the defect types represented in that region.

An **event observable** retaining L future steps is defined to be a four-tuple of self-adjoint operators in the diagonal record algebra of $\ell^2(\Lambda^L)$. Its **event coordinates** are defined by [Definition D057(a) — finite record event observable]:
$$
A^\alpha=\sum_{\eta\in\Lambda^L}x_\eta^\alpha E_{\eta\eta},
\qquad x_\eta^\alpha\in\mathbb R,
\qquad\alpha\in\Lambda.
$$
The **Pauli–Fourier kernel** and its **diagonal record operators** are defined as [Definition D057(b) — Pauli–Fourier representation]:
$$
\widehat Q_L^{(s\cdot\eta)}
:=2^{-L}\operatorname{Tr}\!\left[
(Q_L^{(\eta)})^\dagger Q_L^{(s)}Q_L^{(\eta)}(Q_L^{(s)})^\dagger
\right],
$$
$$
Z_s:=\sum_{\eta\in\Lambda^L}\widehat Q_L^{(s\cdot\eta)}E_{\eta\eta}.
$$
Here the **Fourier coefficients** and **spectral event selection** are defined by [Definition D057(c)]:
$$
a_s^\alpha:=4^{-L}\operatorname{Tr}(A^\alpha Z_s),
\qquad
\mathsf P^J(M):=\sum_{\eta:x_\eta\in M}E_{\eta\eta}.
$$
When distinguishing local frames, we write $\mathsf P_j^J(M)$ or $\mathsf P_{j'}^J(M)$ for the projector obtained from that frame's event observable [Notation N001 — frame indices on event projectors].

In the description conditioned by local history j, the Pauli–Fourier representation uses the event observable's coefficients to map compatible future branch records to their event coordinates in $\mathbb R^4$.

**Lemma G021 — exact Pauli–Fourier representation.** The coefficients recover the event coordinates:
$$
x_\eta^\alpha=\sum_{s\in\Lambda^L}a_s^\alpha\widehat Q_L^{(s\cdot\eta)}.
$$
The four $A^\alpha$ commute, and $\mathsf P^J(M)$ is their joint spectral projector for M. Fourier reconstruction leaves every such projection unchanged. This representation applies to each record event observable; its identification with the particular observable furnished by frame advance is part of the later realization claim.

At each completed history $\ell=(j,\eta)$, the type projections are those of D053(a) at that history. For each retained type $c$ there, define the **type-count operator on the joint factors** by [Definition D058(a)]:
$$
\widehat N_{\ell,c}
:=\sum_{a=1}^{m}I^{\otimes(a-1)}\otimes
\mathsf P_c^{\mathrm{rec}}(\ell)\otimes I^{\otimes(m-a)}.
$$
Its **local representative** is defined by [Definition D058(b)]:
$$
\widehat N_{\ell,c|j}
:=(\overline{\mathcal T}_{\ell\to j})^{\otimes m}
\widehat N_{\ell,c}
\left((\overline{\mathcal T}_{\ell\to j})^{\otimes m}\right)^\dagger.
$$
Each summand tests one factor for type c, so the operator counts how many represented factors have that type. Expressing it in the local frame allows this same type question to be evaluated in $\boldsymbol\rho_{L|j}$.

To count a type across histories, we compare their projections in the coordinates of $j$. For this count, define $c$ to label the same type at two histories when their projections agree after the comparison in D058(b) on one factor [Definition D058(b.i) — comparison of type projections]. We define the count to be zero at a history with no such projection. In the child frame the label follows the projection under the same change of coordinates as in G020.

We write $x_{(j,\eta)|j}=x_\eta$ for the coordinates assigned by D057 in the local frame $j$. We define the **regional count operator** and its **regional count value** [Definition D058(c)] by
$$
\mathsf N_{c|j}^{J;L}(M):=
\sum_{\substack{\eta\in\Lambda^L\\x_{(j,\eta)|j}\in M}}
E_{\eta\eta}\otimes\widehat N_{(j,\eta),c|j},
$$
$$
\mathbb N_{c|j}^{L}(M)
:=\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}\mathsf N_{c|j}^{J;L}(M)\right].
$$
The operator $\mathsf N_{c|j}^{J;L}(M)$ combines the event-region selection with the type count. Its value $\mathbb N_{c|j}^{L}(M)$ is the density-weighted count in that region. Varying c and M therefore gives all the regional type counts from the same joint description.

For every continuation $\eta$ in the sum, the same history $(j,\eta)$ determines the event coordinates and the type projection. Expanding the trace gives [Corollary C041(h) — contributions of the individual histories]
$$
\mathbb N_{c|j}^{L}(M)
=\sum_{\substack{\eta\in\Lambda^L\\x_{(j,\eta)|j}\in M}}
\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\eta\eta}
\widehat N_{(j,\eta),c|j}\right].
$$
The common change of coordinates in D056(b) and D058(b) cancels within each trace. It follows that the same count can be evaluated in the joint record of D055(b),
$$
\begin{aligned}
\mathbb N_{c|j}^{L}(M)
&=\sum_{\substack{\eta\in\Lambda^L\\x_{(j,\eta)|j}\in M}}
\operatorname{Tr}\!\Big[
(\rho_{L,m|j}^{\mathrm{joint}})_{\eta\eta}\\
&\hspace{15mm}\cdot\Phi_{(j,\eta)}^{(m)}
\widehat N_{(j,\eta),c}
\Phi_{(j,\eta)}^{(m)\dagger}\Big].
\end{aligned}
$$
For $M=\{x\}$ the sum includes every continuation assigned to $x$. Only diagonal history blocks enter this count. The other blocks are available for observables that compare different records.

The count in D058(c) depends on the weight that the joint state gives to each sector. To see which sectors contribute to a change in an elementary transition, we apply the defect of the $x,y$ plaquette to the transition from $t$ to $z$ and resolve the result using D053(a).

In the normalized Pauli basis of D054(b), we write [Notation N001(a) — elementary transition from $t$ to $z$]
$$
\widehat e_a:=\frac{\sigma_a}{\sqrt 2},
\qquad
\mathcal T_{zt}:=|\widehat e_z)(\widehat e_t|
=E_{zt}^{\mathrm{win}}.
$$
It follows from D012 that $\mathcal T_{zt}[\widehat e_t]=\widehat e_z$.

At a completed history $\ell=(j,\eta)$, define the **component of the defect in sector $c$** by [Definition D058(d)]
$$
\begin{aligned}
Y_c^{(\ell)}
&:=\mathsf P_c^{\mathrm{rec}}(\ell)
   \!\left[X_{xy;zt}^{(\ell)}\right]\\
&=\mathsf P_c^{\mathrm{rec}}(\ell)
   \!\left[(\overline W_\Pi^{(\ell)xy}-\overline I_\Pi)
   [\mathcal T_{zt}]\right].
\end{aligned}
$$
The second equality follows from D052(a). Right multiplication by $\Pi_t$ selects the initial direction and left multiplication by $\Pi_z$ selects the final direction. It follows from $\Pi_t^2=\Pi_t$, $\Pi_z^2=\Pi_z$ and cyclicity of the trace that the squared magnitude of this change is [Corollary C041(i) — response of the elementary transition]
$$
\begin{aligned}
\left\|\Pi_z Y_c^{(\ell)}\Pi_t\right\|_{\mathrm{HS}}^2
&=\operatorname{Tr}\!\left[
\Pi_t Y_c^{(\ell)\dagger}\Pi_zY_c^{(\ell)}
\right].
\end{aligned}
$$

**Lemma G021(a) — positive response in a retained sector.** The window family in G029 can be chosen so that for every history $\ell$ there is a retained sector $c$ satisfying
$$
\left\|\Pi_z Y_c^{(\ell)}\Pi_t\right\|_{\mathrm{HS}}^2>0.
$$

At the root $j=0$ with $L=0$, the only continuation is the empty word. Its event coordinate is $x_{0|0}=0$ by G026(a), and its boundary state is $\Omega_{0|0}=\Pi_t$ by D033. It follows that at the origin there is a retained sector $c$ for which [Corollary C041(j) — response at the zero event]
$$
\operatorname{Tr}\!\left[
\Omega_{0|0}\,Y_c^{(0)\dagger}\Pi_zY_c^{(0)}
\right]>0.
$$
The test at the origin uses the original boundary state with $m=0$. It detects a change in the transition from $t$ to $z$ in sector $c$. A positive count at the same event requires positive weight in sector $c$ on at least one represented factor of the joint state in D056(b).

To characterize the complete receiving matrix and obtain every regional count from one advance, the trace theorem specifies its pairing with every operator on the receiving space.

**Theorem G022 — conditional description and all regional type counts.** For each window family furnished by Sections C2.1–C2.2, local frame $j$, factor count $m$, incoming future-step count $L\geq1$ and selected symbol $\mu$, there is exactly one positive operator Y on
$$
\ell^2(\Lambda^{L-1})\otimes M_4(\mathbb C)^{\otimes m}
$$
satisfying, for every operator X on that space,
$$
\operatorname{Tr}(YX)
=\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\mathcal U_\mu^{\dagger}X\mathcal U_\mu\right].
$$
It equals the full-prefix operator $\boldsymbol\rho_{L-1|j'}$ of D056. For every retained type c and event region M,
$$
\mathbb N_{c|j'}^{L-1}(M)
=\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\mathcal U_\mu^{\dagger}\mathsf N_{c|j'}^{J;L-1}(M)\mathcal U_\mu\right].
$$
These regional values are nonnegative and additive on disjoint regions, and are unchanged by Pauli–Fourier reconstruction of the event observable.

The same joint operator also determines the density operator describing one retained nonlocal factor and its individual observables.

Define the **first-factor restriction** of a joint matrix R with at least one such factor by [Definition D059 — retained nonlocal factor]:
$$
(\rho^{\mathrm{nonloc}})_{ab}
:=\sum_{\eta,r}R_{(\eta,a,r),(\eta,b,r)}.
$$
Here a and b index the first operator factor, $\eta$ indexes the future record and r indexes the other factors. This restriction acts on the first factor's operator Hilbert space $M_4(\mathbb C)$.

**Lemma G023 — unique nonlocal density operator.** For positive R, the restriction is positive and is the unique matrix satisfying
$$
\operatorname{Tr}(\rho^{\mathrm{nonloc}}B)
=\operatorname{Tr}\!\left[R(I\otimes B\otimes I)\right]
\quad\text{for every operator }B\text{ on that factor}.
$$
The definition retains the off-diagonal entries on the selected factor. The lemma has no pure-state or product-state premise.

Finally, the same trace theorem gives the change at each event coordinate.

For $L\geq1$, retained type c and event coordinate x, define the **pointwise count change on the selected branch** by [Definition D060]:
$$
\begin{aligned}
\Delta_\mu\mathbb N_{c|j}^{L}(\{x\})
:={}&\operatorname{Tr}\!\left[
\boldsymbol\rho_{L-1|j'}\mathsf N_{c|j'}^{J;L-1}(\{x\})\right]\\
&-\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\left(\mathsf N_{c|j}^{J;L}(\{x\})\right)_{\mu\mu}\right].
\end{aligned}
$$
It follows from G022 and trace linearity that the change has the following incoming-frame expression [Corollary C042 — count change throughout event space]:
$$
\begin{aligned}
\Delta_\mu\mathbb N_{c|j}^{L}(\{x\})
=\operatorname{Tr}\Big[
(\boldsymbol\rho_{L|j})_{\mu\mu}\Big(
&\mathcal U_\mu^{\dagger}\mathsf N_{c|j'}^{J;L-1}(\{x\})\mathcal U_\mu\\
&-\left(\mathsf N_{c|j}^{J;L}(\{x\})\right)_{\mu\mu}
\Big)\Big].
\end{aligned}
$$
The two terms compare the receiving count with the incoming count in the same selected branch. Each event projector uses its indicated frame's coordinates, and $\mathcal U_\mu$ expresses the receiving observable in the incoming representation. The same joint density operators give these values throughout represented event space, including contributions that remain nonlocal and contributions incident with the receiving origin $x=0$.


### C3.2. Event-space snapshots and geometry under frame advance

Section C3.1 determines the joint density operator in the local frame j and its update when the frame advances. We now use that state to obtain fields on event space: the geometric quantities and defect counts associated with each event coordinate. The purpose is to describe both the event geometry and the represented defects in one local snapshot, and to update that snapshot through the same branch flow.

An **observable** is defined to be a self-adjoint operator on the Hilbert space representing the records and carrier factors [Definition D061(a) — observables and their record representatives]. Its spectral projections specify measurement outcomes. It follows from the spectral decomposition that, for a normalized density operator R, $\operatorname{Tr}(RO)$ is the expectation of the observable O; for a projection, this expectation is the probability of the corresponding outcome [Corollary to the finite-dimensional spectral theorem — spectral expectations].

It follows from G022 and nondegeneracy of the trace pairing that its receiving density operator determines the expectation of every observable [Corollary to G022 — all observable expectations]. The record observables below describe quantities assigned to future histories, including individual components of the metric and curvature. Carrier observables, such as the type-count operators in Section C3.1, act on the carrier factors as well. Complex matrix components are also covered, since every matrix is a complex linear combination of two self-adjoint matrices.

For compact notation, write $L:=\Delta k$ for the number of future steps represented beyond j, and define $J_{L|j}:=\{(j,\eta):\eta\in\Lambda^L\}$ to be the set of continuations represented beyond the current history j [Notation N002(a) — compatible future labels]. Thus $\ell\in J_{L|j}$ means $\ell=(j,\eta)$ in the formulas below. The number L specifies how many future steps this finite description includes. It places no maximum on the future of the system.

It follows from G005, G007 and N002(a) that, at fixed j, the record space $\ell^2(J_{L|j})$ has $4^L$ basis records [Corollary to G007 — number of future records]. The joint density operator
$$
\boldsymbol\rho_{L|j}\in
B\!\left(\ell^2(J_{L|j})\otimes M_4(\mathbb C)^{\otimes m}\right)
$$
retains their correlations with the represented carrier factors. The event observable of D057 assigns each record $\ell$ a coordinate $x_{\ell|j}\in\mathbb R^4$. Several different configurations can have the same coordinate. Reduction to event space sums their contributions at that coordinate.

For each scalar component $O_{\ell|j}$, define its **record operator** by [Definition D061(a), continued]:
$$
\mathsf O_{|j}^{J;L}
:=\sum_{\ell\in J_{L|j}}O_{\ell|j}E_{\ell\ell}^{J}
\in B\!\left(\ell^2(J_{L|j})\right).
$$
Define its action on the joint space to be $\mathsf O_{|j}^{J;L}\otimes I$, where I acts on the carrier factors. For real components this is self-adjoint. It follows from D057 and the definition of the record operator that its record projections commute with the event projectors, since they belong to the same diagonal record algebra [Corollary to D057 and D061(a) — commuting record selection].

To quantify how much of the state contributes to one represented history or to an event region M, define the **history and region weights** by [Definition D061(b) — event weights]:
$$
\begin{aligned}
p_{\ell|j}
&:=\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}(E_{\ell\ell}^{J}\otimes I)\right],\\
p_j^L(M)
&:=\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}(\mathsf P_j^J(M)\otimes I)\right].
\end{aligned}
$$
It follows from G020 and positivity of the projections that these weights are nonnegative [Corollary to G020 and D061(b) — positive event weights]. Section C3.1 retains unnormalized prefix and support restrictions, so the weights can be subnormalized. If $\operatorname{Tr}\boldsymbol\rho_{L|j}=1$, they are probabilities; otherwise their ratios to this total trace give the probabilities in the normalized represented state.

To obtain the value of O conditioned on the event coordinate x, define its **reduced event component**, at positive event weight, by [Definition D061(c) — reduction to an event coordinate]:
$$
O_{|j}^{\mathrm{red}}(x)
:=
\frac{\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\bigl(\mathsf P_j^J(\{x\})\mathsf O_{|j}^{J;L}\otimes I\bigr)
\right]}{p_j^L(\{x\})}.
$$
The numerator is the density-weighted sum of O over the configurations at x. Dividing by their total weight gives the conditional expectation there. Regional type counts retain their unnormalized sums, so they give density-weighted numbers of the represented type rather than probabilities of a yes-or-no event.

**[Corollary C043(a) — event reduction and uniqueness.]** It follows from the orthogonal record projections and trace linearity that
$$
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\bigl(\mathsf P_j^J(M)\mathsf O_{|j}^{J;L}\otimes I\bigr)\right]
=
\sum_{\substack{\ell\in J_{L|j}\\x_{\ell|j}\in M}}
p_{\ell|j}O_{\ell|j}.
$$
In particular,
$$
O_{|j}^{\mathrm{red}}(x)
=
\frac{\displaystyle\sum_{\ell:x_{\ell|j}=x}
p_{\ell|j}O_{\ell|j}}
{\displaystyle\sum_{\ell:x_{\ell|j}=x}p_{\ell|j}},
$$
and this is the unique component whose product with $p_j^L(\{x\})>0$ equals the event numerator.

This is the reduction from the exponentially large configuration description to a field on four-dimensional event space: all configurations mapped to x contribute to its field value. The joint density matrix still retains the information needed for other observables and later updates. The reduced event fields describe the specified marginal quantities.

To identify the geometry of these event coordinates, we use the Pauli algebra already obtained in the frame construction.

**[Definition D062(a) — Pauli representation of a real displacement.]** For $v\in\mathbb R^4$, define
$$
X(v):=v^t\sigma_t+v^x\sigma_x+v^y\sigma_y+v^z\sigma_z
\in B(\mathbb C^2)_{\mathrm{sa}}.
$$
Define $\mathbf M:=\operatorname{diag}(1,-1,-1,-1)$ to name the coefficient matrix of the following determinant identity [Notation N002(b) — Minkowski coefficient matrix].

**[Lemma G024(a) — Minkowski interval from the Pauli algebra.]** It follows from the Pauli identities that
$$
X(v)^\dagger=X(v),\qquad
\det X(v)
=(v^t)^2-(v^x)^2-(v^y)^2-(v^z)^2
=v^{\mathsf T}\mathbf Mv.
$$
Thus the Lorentzian signature is a consequence of the Pauli determinant. In the construction of G029, we can arrive at the one-step displacement for outcome $\sigma_\mu$ directly from the child frame operator [D032]. In the fixed Pauli basis, the unique vector $v$ satisfying $Q_k^{(j)}\otimes X(v)=Q_{k+1}^{(j,\mu)}$ is $e_\mu$. Reconstructing the four child operators in this way is equivalent to reproducing the four measurement effects of C028 [S.III.3(ii, vi)]. We obtain the event coordinates by transporting the successive displacements into the initial frame and adding them in order [G025(a), G026(a)]. Among the event representations satisfying G025–G027 with the same window operators and ordered tangent axes, this is the unique representation that reconstructs the recorded child operator at every step. The Pauli determinant then gives the signed interval without a separate metric assumption [D062(e)]. The relationship between tree distance in configuration space and the particle contributions selected in event space is developed in S.V.4(iv–v), with the propagation of the joint density operator and the distribution of first arrival treated in S.V.5 and S.V.7, respectively.

The forward temporal direction is determined by the relation between a local frame and its next realized frame. Both operators must first be expressed in the same space.

Write $Q_{k\uparrow}^{(j)}$ for the predecessor expressed by its stationary embedding in the child grade, and $Q_{k+1}^{(j,\mu)}$ for its nonzero selected component. Both belong to $B(\mathcal H_{k+1})$ [Notation N003(a) — common-grade predecessor].

Define the **normalized local frame** by
$$
C_k^{(j)}:=|\widehat Q_k^{(j)})(\widehat Q_k^{(j)}|,
\qquad
\widehat Q_k^{(j)}:=\frac{Q_k^{(j)}}{\|Q_k^{(j)}\|_{\mathrm{HS}}},
$$
and similarly define $C_{k\uparrow}^{(j)}$ and $C_{k+1}^{(j,\mu)}$ on the common child grade [Definition D062(b.i) — rank-one frame supports]. It follows from this normalization and C027 that $C_k^{(j)}$ is the rank-one support projection of $|Q_k^{(j)})(Q_k^{(j)}|$, with $(C_k^{(j)})^2=C_k^{(j)}$ and $\operatorname{rank}C_k^{(j)}=1$ [Corollary to C027 — normalized corner].

Define $\operatorname{Pol}(A)$ to be the canonical partial isometry in the polar decomposition
$$
A=\operatorname{Pol}(A)\sqrt{A^\dagger A},
$$
with zero action on $\ker A$. Define the **Bures polar step** by [Definition D062(b.ii) — polar comparison]:
$$
T_t^{(j,\mu)}
:=
\operatorname{Pol}\!\left(
\sqrt{C_{k+1}^{(j,\mu)}}\sqrt{C_{k\uparrow}^{(j)}}
\right)
\in B\!\left(B(\mathcal H_{k+1})\right).
$$
This is the ordinary polar factor applied to the product of the two positive square roots. It follows from uniqueness of the canonical polar factor that positive rescaling to the unscaled rank-one corners gives the same factor [Corollary to D062(b.ii) — polar factor under positive rescaling].

**[Lemma G024(b) — temporal line from the actual refinement.]** It follows from orthogonality of the Pauli components that
$$
\bigl(Q_{k+1}^{(j,\mu)}\mid Q_{k\uparrow}^{(j)}\bigr)
=\|Q_{k+1}^{(j,\mu)}\|_{\mathrm{HS}}^2>0.
$$
Consequently,
$$
T_t^{(j,\mu)}
=
\frac{|Q_{k+1}^{(j,\mu)})(Q_{k\uparrow}^{(j)}|}
{\|Q_{k+1}^{(j,\mu)}\|_{\mathrm{HS}}
 \|Q_{k\uparrow}^{(j)}\|_{\mathrm{HS}}},
$$
and
$$
T_t^\dagger T_t=C_{k\uparrow}^{(j)},\qquad
T_tT_t^\dagger=C_{k+1}^{(j,\mu)},\qquad
\overline T_t[C_{k\uparrow}^{(j)}]=C_{k+1}^{(j,\mu)}.
$$
Here the bar denotes conjugation, $\overline T_t[C]:=T_tCT_t^\dagger$. In the four-dimensional boundary representation the receiving support is $\Pi_\mu$, and its expression in the receiving Pauli basis satisfies
$$
\overline{\mathscr K}_\mu[\Pi_\mu]
=\mathscr K_\mu\Pi_\mu\mathscr K_\mu^\dagger
=\Pi_t.
$$
The temporal line is therefore selected by the actual predecessor-to-next-frame comparison.

The projection $\Pi_\mu[Q]$ acts on an operator vector Q; its conjugation action on a corner C is instead $\overline{\Pi_\mu}[C]=\Pi_\mu C\Pi_\mu^\dagger$. These act at different operator levels.

The rank-one current frame is distinct from the density operator describing unresolved future alternatives. The case m=0 of D055 contains the future records without additional carrier factors. For positive total weight, define its **normalized future record density** by
$$
\rho_{L|j}
:=
\frac{\rho_{L,0|j}^{\mathrm{joint}}}
{\operatorname{Tr}\rho_{L,0|j}^{\mathrm{joint}}}.
$$
Define its **future-state representation**, using the normalized future frame operators, by [Definition D062(b.iii) — unresolved future state]:
$$
\mathcal C_{k+L}^{(j)}[\rho_{L|j}]
:=
\sum_{\eta,\xi\in\Lambda^L}
(\rho_{L|j})_{\eta\xi}
|\widehat Q_{k+L}^{(j,\eta)})
(\widehat Q_{k+L}^{(j,\xi)}|
\otimes E^J_{(j,\eta),(j,\xi)}.
$$
This acts on
$$
B(\mathcal H_{k+L})\otimes\ell^2(J_{L|j}).
$$
It follows from the isometric record representation that its rank equals the rank of $\rho_{L|j}$ [Corollary C043(b) — rank of the future-state representation]. When $\rho_{L|j}$ is diagonal, it follows that
$$
\mathcal C_{k+L}^{(j)}[\rho_{L|j}]
=
\sum_{\eta\in\Lambda^L}
(\rho_{L|j})_{\eta\eta}
C_{k+L}^{(j,\eta)}
\otimes E^J_{(j,\eta),(j,\eta)}.
$$
It is then a sum of disjoint rank-one local frames with their weights, and is mixed whenever more than one weight is nonzero [Corollary C043(b), continued — diagonal future state]. The displayed general form also retains coherent record entries. Thus C denotes a definite rank-one frame, while $\mathcal C[\rho]$ describes its unresolved future and is mixed precisely when the represented density has rank greater than one [Notation N003(b) — current frame and future state].

We next specify the event coordinates and the operators that describe their transport. Their existence, together with the identities in G025–G028, is asserted in Theorem G029.

**[Definition D062(c) — event coordinates and transport.]** Define an **event-coordinate and transport family** to consist of event-coordinate families $x_{\ell|j}\in\mathbb R^4$, real-linear maps
$$
\iota_j^{\mathrm{ev}}:\mathbb R^4\longrightarrow M_4(\mathbb C),
$$
and real transport matrices
$$
\Lambda_{\mu|j}
=(\Lambda^\alpha{}_{\beta;\mu|j})_{\alpha,\beta}
\in M_4(\mathbb R).
$$
The existence of such a family with the injectivity, nondegeneracy and branch-flow identities stated in G025–G027 is part of the conclusion of G029.

**[Corollary C043(c) — record regrouping under frame advance.]** It follows from G005, G007 and G008 that the advance from history j of length k to $j'=(j,\mu)$ of length $k+1$ admits the following regrouping of its record factors at fixed total grade:
$$
\ell^2(\Lambda^k)\otimes\ell^2(\Lambda^L)
\cong
\ell^2(\Lambda^{k+1})\otimes\ell^2(\Lambda^{L-1}),
\qquad L\ge1.
$$
The identification sends $(j,\mu,\xi)$ to $((j,\mu),\xi)$. It follows from this bijection and $|\Lambda|=4$ that both descriptions have dimension $4^{k+L}$ [Corollary C043(c), continued — unchanged total record dimension]. At fixed j, the four values of $\mu$ give four disjoint next-frame blocks, each with $4^{L-1}$ future records. It follows from G005 and G008 that all four are present in the complete dilation; within each next frame, the corresponding symbol is now part of its definite history [Corollary to G005 and G008 — four disjoint next frames].

It follows that $k\to k+1$ is the frame advance, while $L\to L-1$ records that one represented future step has become definite [Corollary C043(c), continued]. The selected-block density update is G020; the complete regrouping retains all four blocks.

**[Construction obligation G025(a) — event-coordinate update under frame advance.]** For $j'=(j,\mu)$, the completed branch advance constructs the receiving event observables $A_{k+L}^{(j'|\alpha)}$ and their Pauli–Fourier coefficients $a_{s|j'}^\alpha$. The incoming and receiving coordinate expressions are
$$
\begin{aligned}
A_{k+L}^{(j|\alpha)}
&=\sum_{s\in\Lambda^L}a_{s|j}^\alpha Z_s^{(L)},\\
A_{k+L}^{(j'|\alpha)}
&=\sum_{s\in\Lambda^{L-1}}a_{s|j'}^\alpha Z_s^{(L-1)}.
\end{aligned}
$$
Here $Z_s^{(n)}$ denotes the diagonal Pauli–Fourier record operator of D057 at n future steps [Notation N002(d) — record length on Fourier operators]. The first observable acts on $\ell^2(J_{L|j})$ and the second on $\ell^2(J_{L-1|j'})$; both refer to total grade $k+L$.

The receiving coefficients are constructed from the advanced frame and its branch flow. Fourier inversion in G021 expresses those coefficients in event coordinates; constructing them from the branch flow is the additional assertion of G025(a).

To compare the receiving event observable with its incoming selected-branch value, define the **coordinate-observable change** on the joint receiving-size space by [Definition D062(f) — coordinate change on the selected branch]:
$$
\begin{aligned}
\Delta_\mu A_{k+L}^{\alpha}
:={}&
\mathcal U_\mu^\dagger
\bigl(A_{k+L}^{(j'|\alpha)}\otimes I\bigr)
\mathcal U_\mu\\
&-\bigl(A_{k+L}^{(j|\alpha)}\otimes I\bigr)_{\mu\mu}.
\end{aligned}
$$
Here $\mathcal U_\mu=I_{\Lambda^{L-1}}\otimes(\overline U_\Pi^{(j,\mu)})^{\otimes m}$ is the branch comparison of G020. It follows from G022 that
$$
\begin{aligned}
&\operatorname{Tr}\!\left[
\boldsymbol\rho_{L-1|j'}
(A_{k+L}^{(j'|\alpha)}\otimes I)\right]\\
&\quad-\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
(A_{k+L}^{(j|\alpha)}\otimes I)_{\mu\mu}\right]\\
&=
\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\Delta_\mu A_{k+L}^{\alpha}\right]
\end{aligned}
$$
[Corollary to G022 and D062(f) — coordinate expectation under frame advance]. This compares the event-coordinate observable before and after the same branch advance.

Once the coordinates are represented in the common $j$-frame, their one-hop differences define the event basis.

**[Definition D062(d) — one-hop event basis and metric.]** For $\ell=(j,\eta)$, define
$$
D_\mu x_{\ell|j}^{\alpha}
:=
x_{(\ell,\mu)|j}^{\alpha}
-
x_{\ell|j}^{\alpha},
$$
and define the **event-basis matrix** by
$$
\bigl[\mathbf E_{\ell|j}\bigr]^\alpha{}_\mu
:=
D_\mu x_{\ell|j}^{\alpha}.
$$

Define the represented metric by
$$
g_{\ell|j}
:=
\bigl(\mathbf E_{\ell|j}^{-1}\bigr)^{\mathsf T}
\mathbf M\,
\mathbf E_{\ell|j}^{-1}.
$$

Write $\mathbf E_{\mu;\ell|j}$ for the mu-th column [Notation N002(c) — event-basis columns]. The inverse is used on the nondegenerate event bases produced by G026. The nondegeneracy statement is G026(a), and its construction from the starting rules is part of G029.

A real symmetric matrix g is called **Lorentzian** when
$$
\exists B\in GL_4(\mathbb R),\qquad
g=B^{\mathsf T}\mathbf M B
$$
[Notation N004 — Lorentzian metrics].

It follows from D062(d) that the columns of $\mathbf E_{\ell|j}$ are the four one-hop displacement vectors, all expressed in the local frame j [Corollary to D062(d) — displacement columns]. The inverse converts an event-coordinate displacement into its components along those vectors. It follows that the Pauli determinant defines the relativistic signed interval for these actual event displacements through the following identity.

**[Lemma G025(b) — the event interval in the represented basis.]** It follows from G024(a) and the definition of the represented metric that
$$
\det X\!\left(
\mathbf E_{\ell|j}^{-1}v
\right)
=
\sum_{\alpha,\beta}
v^\alpha g_{\alpha\beta;\ell|j}v^\beta.
$$

For a reference event $y$, define the squared interval component by
$$
s_{\ell|j}^{\,2}(y)
:=
\det X\!\left(
\mathbf E_{\ell|j}^{-1}
(x_{\ell|j}-y)
\right).
$$
**[Definition D062(e) — represented interval component.]**

It follows from G025(b) and the nondegeneracy in G026(a) that the event coordinates carry the Minkowski quadratic form in their derived basis [Corollary to G025(b) and G026(a) — event-interval signature]. Its timelike, null and spacelike distinctions come from the sign of the Pauli determinant. G025(a) constructs the event observables through the actual branch advance, and G026(a) identifies the branch action on their real directions through $\iota_j^{\mathrm{ev}}$. G029 asserts the existence of frames, event coordinates and transports satisfying both statements.

The next identities express the action of the boundary operators on these real event directions.

**[Construction obligation G026(a) — realization of event transport.]** The event coordinates and transport family constructed in G029 satisfy the following identities:

The current frame has zero event coordinate, and every event basis is nondegenerate:
$$
x_{j|j}=0,
\qquad
\det\mathbf E_{\ell|j}\ne0.
$$

The map $\iota_j^{\mathrm{ev}}$ is injective and represents the temporal direction by
$$
\iota_j^{\mathrm{ev}}(1,0,0,0)=\Pi_t.
$$

The aligned window action and the real transport agree:
$$
\overline U_\Pi^{(j,\mu)}
\bigl[\iota_j^{\mathrm{ev}}(v)\bigr]
=
\iota_j^{\mathrm{ev}}
\!\left(\Lambda_{\mu|j}v\right).
$$

Each real transport is invertible and preserves the local Minkowski form:
$$
\Lambda_{\mu|j}^{\mathsf T}
\mathbf M\,
\Lambda_{\mu|j}
=
\mathbf M.
$$

These properties specify the realization of the branch-generated family in G029.

**[Definition D063(a) — curvature and loop transport on event directions.]** Define the **transport commutator** by
$$
[\Lambda_{\mu|j},\Lambda_{\nu|j}]
:=
\Lambda_{\mu|j}\Lambda_{\nu|j}
-\Lambda_{\nu|j}\Lambda_{\mu|j}.
$$
Define the **closed-loop transport** to be the product
$$
\Lambda_{\mu|j}\Lambda_{\nu|j}
\Lambda_{\mu|j}^{-1}\Lambda_{\nu|j}^{-1}.
$$

Define the **successive-window comparison** to be the product
$$
\mathcal T_{j\to j\nu\mu}\,
\mathcal T_{j\to j\mu\nu}^{\dagger},
$$
where both ordered products use the actual child windows of Section C2.2. It compares the two orders of advance in their common representation.

**[Construction obligation G026(b) — successive advances and the geometric loop.]** Its conjugation action satisfies
$$
\begin{aligned}
&\overline{\mathcal T_{j\to j\nu\mu}
\mathcal T_{j\to j\mu\nu}^{\dagger}}
[\iota_j^{\mathrm{ev}}(v)]\\
&\quad=\iota_j^{\mathrm{ev}}\!\left(
\Lambda_{\mu|j}\Lambda_{\nu|j}
\Lambda_{\mu|j}^{-1}\Lambda_{\nu|j}^{-1}v
\right).
\end{aligned}
$$
This identifies the loop formed by actual successive frames with the loop acting on their event directions.

**[Lemma G026(c) — common geometric curvature and defect action.]** For the realized family, the boundary curvature and defect satisfy
$$
\begin{aligned}
&[\overline U_\Pi^{(j,\mu)},\overline U_\Pi^{(j,\nu)}]_\circ
\bigl[\iota_j^{\mathrm{ev}}(v)\bigr]\\
&\qquad=
\iota_j^{\mathrm{ev}}
\!\left([\Lambda_{\mu|j},\Lambda_{\nu|j}]v\right),
\end{aligned}
$$
and
$$
\begin{aligned}
&(\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi)
\bigl[\iota_j^{\mathrm{ev}}(v)\bigr]\\
&\qquad=
\iota_j^{\mathrm{ev}}
\!\left[
((\Lambda_{\mu|j}\Lambda_{\nu|j}\Lambda_{\mu|j}^{-1}\Lambda_{\nu|j}^{-1})-I)v
\right].
\end{aligned}
$$

Here the first left-hand side is exactly the difference of the two window adjoint-action orders defined in Section C2.2.

**[Lemma G026(d) — nonzero geometric curvature detects a defect type.]** Whenever
$$
[\Lambda_{\mu|j},\Lambda_{\nu|j}]v\ne0,
\qquad \mu<\nu,
$$
there exist a retained type $c$ and a window operator $X$ such that
$$
\mathsf P_c^{\mathrm{rec}}(j)
\left[
(\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi)[X]
\right]
\ne0.
$$

Thus nonzero curvature in the represented event directions has a nonzero contribution in the actual retained defect resolution.

To express its components in event coordinates, all curvature indices must be transformed together.

**[Definition D063(b) — event-coordinate curvature and contractions.]** Define the matrix-valued curvature components by
$$
\begin{aligned}
R_{\gamma\delta;\ell|j}
:=\sum_{\mu,\nu}
&\bigl[\mathbf E_{\ell|j}^{-1}\bigr]^\mu{}_\gamma
\bigl[\mathbf E_{\ell|j}^{-1}\bigr]^\nu{}_\delta\\
&\cdot
\mathbf E_{\ell|j}\,
[\Lambda_{\mu|\ell},\Lambda_{\nu|\ell}]\,
\mathbf E_{\ell|j}^{-1},
\end{aligned}
$$
and define
$$
R^\alpha{}_{\beta\gamma\delta;\ell|j}
:=
\bigl[R_{\gamma\delta;\ell|j}\bigr]^\alpha{}_\beta.
$$

Define the contractions by
$$
\begin{aligned}
R_{\alpha\beta;\ell|j}
&:=\sum_\gamma
R^\gamma{}_{\alpha\gamma\beta;\ell|j},\\
R_{\ell|j}
&:=\sum_{\alpha,\beta}
g^{\alpha\beta}_{\ell|j}
R_{\alpha\beta;\ell|j},\\
G_{\alpha\beta;\ell|j}
&:=
R_{\alpha\beta;\ell|j}
-\frac12g_{\alpha\beta;\ell|j}R_{\ell|j}.
\end{aligned}
$$

Define the fully covariant curvature by lowering its first index with $g_{\ell|j}$.

**[Construction obligation G027(a) — curvature symmetries and event-fiber compatibility.]** The realized covariant curvature satisfies
$$
\begin{aligned}
R_{\alpha\beta\gamma\delta}
&=-R_{\beta\alpha\gamma\delta},\\
R_{\alpha\beta\gamma\delta}
&=-R_{\alpha\beta\delta\gamma},\\
R_{\alpha\beta\gamma\delta}
&=R_{\gamma\delta\alpha\beta},\\
R_{\alpha\beta\gamma\delta}
+R_{\alpha\gamma\delta\beta}
+R_{\alpha\delta\beta\gamma}
&=0.
\end{aligned}
$$

The represented metrics also agree within each event fiber:
$$
x_{\ell|j}=x_{\ell'|j}
\quad\Longrightarrow\quad
g_{\ell|j}=g_{\ell'|j}.
$$

This identity makes the metric a well-defined event-space quantity when several histories have the same event coordinates. It is a property to prove for the realized family, and is the compatibility used in the following reduction lemma.

**[Definition D063(c) — the geometric snapshot components.]** Define the temporal-direction component by
$$
u^\alpha_{\ell|j}
:=
\bigl[\mathbf E_{\ell|j}\bigr]^\alpha{}_t.
$$

Define the represented holonomy matrix by
$$
\mathcal H_{\mu\nu;\ell|j}
:=
\mathbf E_{\ell|j}\,
(\Lambda_{\mu|\ell}\Lambda_{\nu|\ell}\Lambda_{\mu|\ell}^{-1}\Lambda_{\nu|\ell}^{-1})\,
\mathbf E_{\ell|j}^{-1}.
$$

Define the record operators for the metric, curvature, temporal direction and holonomy by applying D061(a) to their respective component arrays. Define their reduced event-space fields by the same trace ratio. Each reduced field sums the contributions of every compatible configuration assigned to the event, as in C043; the type counts use their unnormalized regional sums.

Define the snapshot relative to $j$ to consist of these reduced geometric fields, together with the regional type-count measures
$$
M\longmapsto\mathbb N_{c|j}^{L}(M).
$$

**[Lemma G027(b) — reduced metric and curvature contraction.]** For the realized family, at every event of positive weight, the reduced metric is Lorentzian. Moreover, reduction agrees with the Einstein contraction:
$$
\overline G_{\alpha\beta|j}^{L}(x)
=
\overline R_{\alpha\beta|j}^{L}(x)
-\frac12
\overline g_{\alpha\beta|j}^{L}(x)
\,\overline R_{|j}^{L}(x),
$$
where the **reduced scalar** is defined using the inverse of the reduced metric [Definition D063(d) — reduced scalar contraction]:
$$
\overline R_{|j}^{L}(x)
:=
\sum_{\alpha,\beta}
\overline g^{\alpha\beta|j}_{L}(x)
\overline R_{\alpha\beta|j}^{L}(x).
$$

The same defects also supply the proposed energy–momentum operator. Its independent construction is the additional content needed to connect the curvature identity to its source.

**[Construction obligation G028(a) — independent source and normalization.]** The source construction produces a real matrix $T_\ell\in M_4(\mathbb R)$ from the actual defect family
$$
\bigl(\overline W_\Pi^{(\ell)\mu\nu}-\overline I_\Pi\bigr)_{\mu,\nu},
$$
and a derived normalization $\kappa\ne0$. These source coefficients are constructed independently of the Einstein tensor.

Write $T_\ell=(T_{\alpha\beta;\ell})_{\alpha,\beta}$ for the source coefficients in the intrinsic Pauli basis, before their conversion into the event coordinates of j [Notation N005 — intrinsic source coefficients].

For the spatial pairs $xy,xz,yz$, take the magnitudes of the $tz,ty,tx$ entries of the defect samples $X_{xy;tz}^{(\ell)},X_{xz;ty}^{(\ell)},X_{yz;tx}^{(\ell)}$, respectively [D052(a)]. These magnitudes give $T_{zz;\ell},T_{yy;\ell},T_{xx;\ell}$ in that order. Their negative sum gives $T_{tt;\ell}$. All off-diagonal entries vanish [S.III.3(iv)].

**[Definition D064(a) — represented source operator.]** Define the source components in the event-coordinate basis by
$$
T_{\ell|j}
:=
(\mathbf E_{\ell|j}^{-1})^{\mathsf T}
T_\ell
\mathbf E_{\ell|j}^{-1}.
$$

Define its record operator by
$$
\mathsf T_{\alpha\beta|j}^{J;L}
:=
\sum_{\ell\in J_{L|j}}
T_{\alpha\beta;\ell|j}E_{\ell\ell}^{J},
$$
and define $\mathsf G_{\alpha\beta|j}^{J;L}$ from the Einstein-component array in the same way.

**[Construction obligation G028(b) — source identity.]** The family realized from the starting rules satisfies
$$
G_{\alpha\beta;\ell|j}
=
\kappa T_{\alpha\beta;\ell|j}.
$$

G028(b) states the coefficient identity at each future frame \(\ell\in J_{L|j}\). To evaluate both sides in an event region \(M\subseteq\mathbb R^4\), we use the record projections, the joint state of D056 and the event observable of D057.

For the already fixed ordered window matrix units
\(E_{ab}^{\mathrm{win},j}\in B(\operatorname{Ran}\Pi_{U(4)}^{(j)})\),
define their **record corners** by
\[
D_{(a,b)}^j
:=
|E_{ab}^{\mathrm{win},j})(E_{ab}^{\mathrm{win},j}|
=\mathcal T_{(a,b),(a,b)}.
\]
These are the diagonal elementary transitions on the window operator space. Define the **restriction to the local record algebra** by [Definition D064(a.ii) — record restriction]
\[
\mathbb E_{\mathrm{rec}}^j(S)
:=
\sum_{a,b}D_{(a,b)}^j\circ S\circ D_{(a,b)}^j,
\qquad
S\in B\!\left(B(\operatorname{Ran}\Pi_{U(4)}^{(j)})\right).
\]

D044 defines the comparisons \(\mathcal T_{\ell\to j}=\mathcal T_{j\to\ell}^{\dagger}\). Using their adjoint actions, define the **curvature operator represented in j's window coordinates** by [Definition D064(a.ii), continued]
\[
\overline{\mathfrak R}_{\ell|j}^{\mu\nu}
:=
\overline{\mathcal T}_{\ell\to j}
\circ
\left[
\overline U_\Pi^{(\ell,\mu)},
\overline U_\Pi^{(\ell,\nu)}
\right]_\circ
\circ
\overline{\mathcal T}_{j\to\ell}.
\]
Its matrix components are the \(\mathcal R_{\alpha\beta;\ell|j}^{\mu\nu}\) of D045. The curvature used in the local record is defined to be
\(\mathbb E_{\mathrm{rec}}^j(\overline{\mathfrak R}_{\ell|j}^{\mu\nu})\)
[Definition D064(a.ii), continued — curvature in the local record].

The scalar \(O_{\ell|j}\) is the coefficient of \(E_{\ell\ell}^J\) in the record operator \(\mathsf O_{|j}^{J;L}\) of D061(a). For real coefficients this is an observable; the same definition covers the complex matrix components described there. For the identity of G028(b), the two choices of these coefficients are \(G_{\alpha\beta;\ell|j}\) and \(T_{\alpha\beta;\ell|j}\). The history weights
\[
p_{\ell|j}
=
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}(E_{\ell\ell}^J\otimes I)
\right]
\]
are those of D061(b). To evaluate this record operator on a set of event coordinates, we sum the values \(p_{\ell|j}O_{\ell|j}\) over the labels selected by that set.

For a function \(w:J_{L|j}\to\mathbb C\) and an event region \(M\subseteq\mathbb R^4\), define the **pushforward operator** through \(x_{\cdot|j}\) by [Definition D064(a.iii) — pushforward operator]
\[
\bigl((x_{\cdot|j})_*w\bigr)(M)
:=
\sum_{\substack{\ell\in J_{L|j}\\x_{\ell|j}\in M}}w(\ell).
\]
The set \(M\) is a set of event coordinates, as in D057(c); its corresponding projector is \(\mathsf P_j^J(M)\). The operator \((x_{\cdot|j})_*\) converts a function of the configuration label \(\ell\) into a function of the event region \(M\). For the record operator \(\mathsf O_{|j}^{J;L}\), the input is \(\ell\mapsto p_{\ell|j}O_{\ell|j}\). G028(c)(ii) states its equality with the event-selected trace.

D064(a) represents the two sides of G028(b) by the record operators \(\mathsf G_{\alpha\beta|j}^{J;L}\) and \(\mathsf T_{\alpha\beta|j}^{J;L}\). To evaluate these operators in the joint state \(\boldsymbol\rho_{L|j}\) after selection by \(\mathsf P_j^J(M)\), define their **values on the event region M** by [Definition D064(a.iii), continued]
\[
\begin{aligned}
\mathbb G_{\alpha\beta|j}^{L}(M)
&:=
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\bigl(\mathsf P_j^J(M)\mathsf G_{\alpha\beta|j}^{J;L}\otimes I\bigr)
\right],\\
\mathbb T_{\alpha\beta|j}^{L}(M)
&:=
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\bigl(\mathsf P_j^J(M)\mathsf T_{\alpha\beta|j}^{J;L}\otimes I\bigr)
\right].
\end{aligned}
\]
The event projector and record operators act on \(\ell^2(J_{L|j})\). The identity \(I\) acts on the carrier factors \(M_4(\mathbb C)^{\otimes m}\) from D056. The reduced values of these components are defined by D061(c).

To condition these values on an event \(x\) of positive weight, define their **reduced curvature and source values** by the D061(c) formula [Definition D064(a.iii), continued]:
\[
\overline G_{\alpha\beta|j}^{L}(x)
:=\frac{\mathbb G_{\alpha\beta|j}^{L}(\{x\})}{p_j^L(\{x\})},
\qquad
\overline T_{\alpha\beta|j}^{L}(x)
:=\frac{\mathbb T_{\alpha\beta|j}^{L}(\{x\})}{p_j^L(\{x\})},
\qquad p_j^L(\{x\})>0.
\]

**[Proof obligation G028(c) — record restriction and event reduction.]** The corner projections in D064(a.ii), event projectors in D057(c) and joint state in D056 satisfy the following identities and uniqueness statements.

**(i)** For every \(S\) in the operator algebra specified in D064(a.ii), \(\mathbb E_{\mathrm{rec}}^j(S)\) is the unique
\[
Y\in\operatorname{span}_{\mathbb C}\{D_{(a,b)}^j\}
\]
satisfying
\[
D_{(a,b)}^j\circ Y\circ D_{(a,b)}^j
=
D_{(a,b)}^j\circ S\circ D_{(a,b)}^j
\quad\text{for every }(a,b).
\]
For the curvature represented by D045, this gives
\[
\mathbb E_{\mathrm{rec}}^j
\!\left(\overline{\mathfrak R}_{\ell|j}^{\mu\nu}\right)
\!\left[E_{ab}^{\mathrm{win},j}\right]
=
\mathcal R_{(a,b),(a,b);\ell|j}^{\mu\nu}
E_{ab}^{\mathrm{win},j}.
\]
The coefficient on the right is the D045 component with its two window-component indices equal to \((a,b)\). Its complex value is retained.

**(ii)** For every event region \(M\subseteq\mathbb R^4\), the projector \(\mathsf P_j^J(M)\) is the unique joint spectral projector of the event observable of D057 and satisfies
\[
\mathsf P_j^J(M)
=
\sum_{\substack{\ell\in J_{L|j}\\x_{\ell|j}\in M}}E_{\ell\ell}^J.
\]
For the record operator \(\mathsf O_{|j}^{J;L}\) of D061(a), the regional trace is the pushforward of the values \(p_{\ell|j}O_{\ell|j}\) under the event map \(\ell\mapsto x_{\ell|j}\). In the notation of D064(a.iii), this identity reads
\[
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\bigl(\mathsf P_j^J(M)\mathsf O_{|j}^{J;L}\otimes I\bigr)
\right]
=
\bigl((x_{\cdot|j})_*[\ell\mapsto p_{\ell|j}O_{\ell|j}]\bigr)(M).
\]
It follows that the values defined in D064(a.iii) are the pushforwards
\[
\begin{aligned}
\mathbb G_{\alpha\beta|j}^{L}
&=
(x_{\cdot|j})_*[\ell\mapsto p_{\ell|j}G_{\alpha\beta;\ell|j}],\\
\mathbb T_{\alpha\beta|j}^{L}
&=
(x_{\cdot|j})_*[\ell\mapsto p_{\ell|j}T_{\alpha\beta;\ell|j}].
\end{aligned}
\]
These are equalities of functions of the event region \(M\). At an event \(x\) with \(p_j^L(\{x\})>0\), the reduced values of D061(c) are the unique values satisfying
\[
\begin{aligned}
p_j^L(\{x\})\,\overline G_{\alpha\beta|j}^{L}(x)
&=\mathbb G_{\alpha\beta|j}^{L}(\{x\}),\\
p_j^L(\{x\})\,\overline T_{\alpha\beta|j}^{L}(x)
&=\mathbb T_{\alpha\beta|j}^{L}(\{x\}).
\end{aligned}
\]

**(iii)** It follows from G028(b) that
\[
\begin{aligned}
\mathsf G_{\alpha\beta|j}^{J;L}
&=\kappa\,\mathsf T_{\alpha\beta|j}^{J;L},\\
\mathbb G_{\alpha\beta|j}^{L}(M)
&=\kappa\,\mathbb T_{\alpha\beta|j}^{L}(M),\\
\overline G_{\alpha\beta|j}^{L}(x)
&=\kappa\,\overline T_{\alpha\beta|j}^{L}(x).
\end{aligned}
\]
The second identity holds for every event region \(M\subseteq\mathbb R^4\); the third holds at events with \(p_j^L(\{x\})>0\). The normalization is the \(\kappa\) constructed in G028(a). The density operator in these evaluations is the joint operator of D056.

**[Construction obligation G028(d) — uniqueness of the curvature coefficients and source normalization.]**

With the source rule of G028(a) fixed, comparison with the curvature determines the two coefficients $a$ and $\kappa$.

For the family constructed in G029, the unique pair of real coefficients satisfying

$$
R_{\alpha\beta;\ell|j}
-a\,g_{\alpha\beta;\ell|j}R_{\ell|j}
=
\kappa T_{\alpha\beta;\ell|j}
$$

at every represented frame is

$$
\boxed{a=\frac12,\qquad \kappa=1.}
$$

It follows that the coefficient of the scalar curvature term in D063(b) and the normalization in G028(b) are both determined by the independently calculated curvature and source components.

Theorem G029 asserts that the supports and flows of C1–C2, the conditional state of Section C3.1, and the event geometry and source identity of G025–G028 can all be constructed together from the starting rules. Each condition below records the corresponding conclusion explicitly.

**[Theorem G029 — simultaneous construction from the starting rules.]** Under the starting assumptions of Section C1.1, there exist finite supports $\mathcal H_k$, realized advances $V_k$, compatible complete comparisons, a unitary window family, event coordinates $x_{\ell|j}$, real-linear embeddings $\iota_j^{\mathrm{ev}}$, real transports $\Lambda_{\mu|j}$, and the source construction of G028(a), such that the following hold.

- **The support sequence is generated by the realized advances** [D002, D005, G003]:
  $$
  \mathcal H_0=\mathbb Cb_{i_0},
  \qquad
  \mathcal H_{k+1}=\mathcal H_k+V_k\mathcal H_k.
  $$

- **Its finite coordinate spaces have the derived dimensions and unitary identifications** [G004, C025, G007]:
  $$
  \mathbb C^{\,2^k}\cong_{\mathrm{unitary}}\mathcal H_k,
  \qquad
  \dim_{\mathbb C}\mathcal H_k=2^k.
  $$

- **Each parent window direction occurs in a compatible complete comparison** [compatible-comparison conclusion of G029, using D015, G006 and G012]. For every k and j there exist a complex-linear isometric embedding
  $$
  e:B(\mathbb C^2)\longrightarrow
  \operatorname{HS}(\widetilde{\mathcal H}_\infty)
  $$
  and a unitary $\mathcal U$ on $\operatorname{HS}(\widetilde{\mathcal H}_\infty)$ satisfying
  $$
  \overline{P_k}e=0,\qquad
  \overline{P_k}\mathcal U\overline{P_k}=\overline{P_k},
  \qquad
  \mathcal Ue=eV_{k+1}^{(j)}.
  $$
  The middle identity is membership in the D015 ensemble with the identity as reference comparison; the last identity realizes the parent window direction on that complementary copy.

- **The event coordinates and transports satisfy G025(a), G026(a–b) and G027(a).** In particular, at every represented frame and future length,
  $$
  x_{j|j}=0,\qquad
  \det\mathbf E_{\ell|j}\ne0,\qquad
  \ker\iota_j^{\mathrm{ev}}=\{0\},\qquad
  \iota_j^{\mathrm{ev}}(1,0,0,0)=\Pi_t,
  $$
  $$
  \overline U_\Pi^{(j,\mu)}
  [\iota_j^{\mathrm{ev}}(v)]
  =
  \iota_j^{\mathrm{ev}}(\Lambda_{\mu|j}v),
  \qquad
  \det\Lambda_{\mu|j}\ne0,\qquad
  \Lambda_{\mu|j}^{\mathsf T}\mathbf M\Lambda_{\mu|j}=\mathbf M,
  $$
  $$
  \begin{aligned}
  &\overline{\mathcal T_{j\to j\nu\mu}
  \mathcal T_{j\to j\mu\nu}^{\dagger}}
  [\iota_j^{\mathrm{ev}}(v)]\\
  &\quad=
  \iota_j^{\mathrm{ev}}\!\left(
  \Lambda_{\mu|j}\Lambda_{\nu|j}
  \Lambda_{\mu|j}^{-1}\Lambda_{\nu|j}^{-1}v\right),
  \end{aligned}
  $$
  $$
  x_{\ell|j}=x_{\ell'|j}
  \ \Longrightarrow\
  g_{\ell|j}=g_{\ell'|j}.
  $$
  The four covariant curvature identities are those displayed in G027(a). The event observables and their receiving Fourier coefficients are the ones constructed by the branch advance in G025(a).

- **The independently constructed source satisfies the curvature equation** [G028(a–c)]:
  $$
  \kappa\ne0,\qquad
  G_{\alpha\beta;\ell|j}
  =\kappa T_{\alpha\beta;\ell|j},
  \qquad
  \mathsf G_{\alpha\beta|j}^{J;L}
  =\kappa\mathsf T_{\alpha\beta|j}^{J;L}.
  $$

- **The generated joint state gives all observable expectations and regional type counts using these same event coordinates** [G020–G022, C043]. For each selected advance there is exactly one positive Y on $\ell^2(J_{L-1|j'})\otimes M_4(\mathbb C)^{\otimes m}$ such that
  $$
  \forall X,\qquad
  \operatorname{Tr}(YX)
  =
  \operatorname{Tr}\!\left[
  (\boldsymbol\rho_{L|j})_{\mu\mu}
  \mathcal U_\mu^\dagger X\mathcal U_\mu\right].
  $$
  It satisfies
  $$
  Y=\boldsymbol\rho_{L-1|j'},\qquad
  \mathbb N_{c|j'}^{L-1}(M)
  =
  \operatorname{Tr}\!\left[
  Y\,\mathsf N_{c|j'}^{J;L-1}(M)\right],
  $$
  with the event projectors obtained from the event observables in G025(a).

- **The geometry has a nonzero curvature contribution** [additional existence conclusion of G029, interpreted by G026(c–d)]:
  $$
  \exists k,\ j\in\Lambda^k,\ \mu<\nu,\ v\in\mathbb R^4,
  \qquad
  [\Lambda_{\mu|j},\Lambda_{\nu|j}]v\ne0.
  $$
  The existence of such a contribution is part of G029; G026(d) identifies its retained defect type once nonzero curvature has been established.

- **The window curvature and defect have the same image** [G013, C034]:
  $$
  \operatorname{Ran}
  \bigl(\overline W_\Pi^{(j)\mu\nu}-\overline I_\Pi\bigr)
  =
  \operatorname{Ran}
  [\overline U_\Pi^{(j,\mu)},\overline U_\Pi^{(j,\nu)}]_\circ.
  $$

Thus the support advances, window family, event-coordinate representation and source identity are constructed as conclusions of G029, using only its stated starting assumptions.

Finally, the generic snapshot update applies to the interval components of that realized geometry.

**[Corollary C044 — interval snapshot under frame advance.]** For $j'=(j,\mu)$, it follows from G022 and the coordinate-advance identity that the receiving event coordinates and their interval components are obtained through the same selected branch advance.

At every receiving event $x$ of positive weight, the reduced squared interval relative to a reference event $y$ satisfies
$$
\overline{s^{\,2}}_{|j'}^{\,L-1}(x;y)
=
\frac{
\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\mathcal U_\mu^\dagger
\bigl(
\mathsf P_{j'}^J(\{x\})
\mathsf S_{|j'}^{J;L-1}(y)\otimes I
\bigr)
\mathcal U_\mu
\right]
}{
\operatorname{Tr}\!\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\mathcal U_\mu^\dagger
\bigl(\mathsf P_{j'}^J(\{x\})\otimes I\bigr)
\mathcal U_\mu
\right]
},
$$
where we define
$$
\mathsf S_{|j'}^{J;L-1}(y)
:=
\sum_{\ell\in J_{L-1|j'}}
s_{\ell|j'}^{\,2}(y)E_{\ell\ell}^{J}.
$$
**[Definition D064(b) — interval record operator.]**

The metric, curvature, temporal direction, holonomy and type-count observables use this same joint density update. Their reduced values describe the snapshot in the receiving local frame, while the joint density operator retains the correlations used in subsequent advances.


### C3.3. Charges, spectra, gauge generators and conjugation

The following statements concern the same retained sectors and the same flow family as the preceding sections. Their charge and spectral operators are obtained from those defect operations.

**[Theorem G030 — gauge action and hypercharge of the retained sectors.]** The left and right action of G017 is realized by the actual closed comparisons and defect transitions. Let \(L\) and \(R\) denote the two copies of the four-dimensional window space. The two off-diagonal embeddings of \(X\in M_4(\mathbb C)\) are
\[
\iota_{LR}(X):=\begin{pmatrix}0&X\\0&0\end{pmatrix},
\qquad
\iota_{RL}(X):=\begin{pmatrix}0&0\\X&0\end{pmatrix}.
\]
For each retained sector \(c\), define \(\mathsf P_c^{\mathrm{link}}(j)\) by applying \(\mathsf P_c^{\mathrm{rec}}(j)\) to each off-diagonal block and setting both diagonal blocks to zero. Its range is the linked sector of type \(c\).

The common neutral commutant supplies a differentiable unitary action \(G_Y^{(j)}\) of \(U(1)\) on \(M_8(\mathbb C)\) with its Hilbert–Schmidt inner product. The normalized relative phase acts on the two orientations by
\[
\begin{aligned}
G_Y^{(j)}(u)[\iota_{LR}(X)]&=u\,\iota_{LR}(X),\\
G_Y^{(j)}(u)[\iota_{RL}(X)]&=u^{-1}\,\iota_{RL}(X).
\end{aligned}
\]
Define its generator by [Definition D065]
\[
Y_j:=-i\left.\frac{d}{d\theta}G_Y^{(j)}(e^{i\theta})\right|_{\theta=0}.
\]
The generator is Hermitian and commutes with each linked sector projection. Thus
\[
Y_j^\dagger=Y_j,\qquad
Y_j\mathsf P_c^{\mathrm{link}}(j)=\mathsf P_c^{\mathrm{link}}(j)Y_j.
\]
Its restriction to each linked sector has the canonical decomposition into charge eigenspaces, with
\[
Y_j[Z_r]=y_r Z_r,\qquad Z_r\in\operatorname{Ran}\mathsf P_c^{\mathrm{link}}(j).
\]
The eigenvalues are its hypercharges in the normalization of the common relative action.

Define the **sector-projected defect samples** by [Definition D066(a)]
\[
X_{c;\mu\nu;ab}^{(j)}:=\mathsf P_c^{\mathrm{rec}}(j)[X_{\mu\nu;ab}^{(j)}].
\]
Define the **sector quadratic operator** on the derived spatial carrier
\(\mathcal G_j=\operatorname{Ran}\Pi_{\mathrm{sp}}\) by [Definition D066(b)]
\[
A_{j,c}:=
\left.\Pi_{\mathrm{sp}}\sum_{\mu<\nu}\sum_{a,b}
\left(X_{c;\mu\nu;ab}^{(j)\dagger}X_{c;\mu\nu;ab}^{(j)}
+X_{c;\mu\nu;ab}^{(j)}X_{c;\mu\nu;ab}^{(j)\dagger}\right)
\Pi_{\mathrm{sp}}\right|_{\mathcal G_j}.
\]

**[Theorem G031 — canonical quadratic operator and three-root spectrum.]** The operator \(A_{j,c}\) is positive semidefinite and is the unique operator whose quadratic form is
\[
(v\mid A_{j,c}v)=\sum_{\mu<\nu}\sum_{a,b}
\left(\|X_{c;\mu\nu;ab}^{(j)}v\|^2+
\|X_{c;\mu\nu;ab}^{(j)\dagger}v\|^2\right),
\qquad v\in\mathcal G_j.
\]
The sum is independent of the orthonormal matrix coordinates used to evaluate the defect maps. Its spectral decomposition is therefore determined by the actual projected defect response. Since \(\dim_{\mathbb C}\mathcal G_j=3\) by C040,
\[
\det(zI_{\mathcal G_j}-A_{j,c})=
\prod_{g=1}^3(z-\lambda_{j,c,g}),\qquad \lambda_{j,c,g}\geq0,
\]
with roots counted with multiplicity. The eigenspaces \(\ker(A_{j,c}-\lambda I)\) and their orthogonal projections are unique. Coordinates within a repeated eigenspace may be chosen; the eigenspace itself is fixed.

It follows from C041(c) and G031 that, for every family of window directions, the actual defect responses determine both the retained sectors and their spectral decomposition. No choice of particle-sector basis or spectral eigenvalues is supplied as a starting assumption.

**[Theorem G033 — gauge generators acting on the defects.]** The same realized complete \(3\times2\) action has eight trace-free left generators, three trace-free right generators and one relative scalar generator, corresponding to the color, weak and hypercharge directions. Their infinitesimal action is
\[
X\longmapsto i(H_LX-XH_R).
\]
Under the same gauge action the generators transform by
\[
H_L\longmapsto\overline{G_L}[H_L],\qquad
H_R\longmapsto\overline{G_R}[H_R],
\]
intertwining their action on the defect operators.

**[Theorem G034 — conjugate sectors, opposite hypercharge and equal spectra.]** For every retained sector c there exists a unique retained sector \(c^\dagger\) satisfying
\[
\mathsf P_{c^\dagger}^{\mathrm{rec}}(j)[X]
=\left(\mathsf P_c^{\mathrm{rec}}(j)[X^\dagger]\right)^\dagger,
\qquad X\in M_4(\mathbb C).
\]
Conjugation is involutive:
\[
(c^\dagger)^\dagger=c.
\]
Adjunction interchanges the two off-diagonal blocks of G030. In particular,
\[
\iota_{LR}(X)^\dagger=\iota_{RL}(X^\dagger).
\]
For \(Z\in\operatorname{Ran}\mathsf P_c^{\mathrm{link}}(j)\), the adjoint \(Z^\dagger\) belongs to \(\operatorname{Ran}\mathsf P_{c^\dagger}^{\mathrm{link}}(j)\). The charge reversal law is
\[
Y_j[Z]=yZ\quad\Longrightarrow\quad
Y_j[Z^\dagger]=-yZ^\dagger,\qquad y\in\mathbb R.
\]
The sector quadratic operators satisfy \(A_{j,c^\dagger}=A_{j,c}\).
Consequently, conjugate sectors have identical quadratic spectral polynomials.

**[Corollary C048 — additional conclusions of G029.]** For every infinite set $I$ of basis labels, the unitary window directions $V_{k+1}^{(j)}$ in G029 can be chosen so that G030, G031, G033 and G034 also hold.

We define two abbreviations for use in C047 [Notation N006 — particle and gravitational conclusions].

- **SM** denotes the faithful gauge symmetry of G017
  \[
  \frac{SU(3)\times SU(2)\times U(1)}{\mathbb Z_6},
  \]
  its action on the defect transitions (G030), its $8+3+1$ independent generators (G033), and the canonical orthogonal sectors (C041(c)) with their quadratic spectra (G031) and conjugate sectors (G034).

- **GR** denotes the Lorentzian event geometry constructed in G029, its nonzero curvature, and the curvature–source identity of G028(b)
  \[
  R_{\alpha\beta;\ell|j}
  -\frac12g_{\alpha\beta;\ell|j}R_{\ell|j}
  =T_{\alpha\beta;\ell|j},
  \]
  with the coefficients uniquely determined by G028(d).

In C047, $\mathrm{SM}\land\mathrm{GR}$ means that both conclusions hold for the same choice of window directions $V_{k+1}^{(j)}$.

**[Corollary C047 — simultaneous realization from algebraic first principles.]** It follows from C045, C046, G029 and C048 that
\[
\boxed{\displaystyle
(0=0)\quad\Longrightarrow\quad
\mathrm{SM}\land\mathrm{GR}.
}
\]

The five parts of the [Solution](Solution.md) prove the results stated in the Challenge and develop many further consequences of the same algebraic principles.
