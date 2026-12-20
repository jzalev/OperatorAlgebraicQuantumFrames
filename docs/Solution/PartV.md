## S.V · Nonlocal frames, carriers, and entanglement

### S.V.0. The joint operator of a closed refinement

A local frame is a rank-one corner. From the perspective of a given local frame, a nonlocal part of the system is described by a density operator that may be mixed. The local record information \(j=(j_1,\ldots,j_k)\in\{t,x,y,z\}^k=\Lambda^k\) fixes the starting frame. The joint operator \(\Omega_{n|j}\) describes its next \(n\) refinements together with the current boundary factor.

This section obtains \(\Omega_{n|j}\) from the closed dilation of Parts I–IV and identifies its current local corner and the operator containing its record. S.V.1 will derive the nonlocal density operator from this same joint operator. S.V.2 will determine when information from a nonlocal source event contributes at the receiving local frame's origin. S.V.3 will derive entanglement and the conditional partner operators produced by a local measurement.

**(i) The closed step in the receiving frame**

For a parent frame \((j,\eta)\in\Lambda^{k+n}\), the dilation produces four mutually disjoint frames
\[
(j,\eta,\mu)\in\Lambda^{k+n+1},
\qquad \mu\in\Lambda.
\]
Each is a local frame at the next level of refinement. From the perspective of any one of these four frames, its three siblings are nonlocal states. Their disjointness is the corner orthogonality of Part I §2(ii):
\[
\mathcal C_{k+n+1}^{(j,\eta,\mu)}
\mathcal C_{k+n+1}^{(j,\eta,\nu)}
=0
\qquad(\mu\ne\nu).
\]
The operator below describes all four frames within the same closed unitary dilation and expresses each in its own ordered basis.

The starting frame has path
\[
j=(j_1,\ldots,j_k)\in\Lambda^k,\qquad k\geq0,\qquad \Lambda=\{t,x,y,z\}.
\]
A continuation of length \(n\) is
\[
\eta=(\eta_1,\ldots,\eta_n)\in\Lambda^n,
\]
and the concatenated path is
\[
(j,\eta):=(j_1,\ldots,j_k,\eta_1,\ldots,\eta_n)\in\Lambda^{k+n}.
\]
The unique zero-length word is written \((0)\).

The boundary coordinates are those of S.II.2 and S.IV.0:
\[
\mathfrak M_j\cong B(B(\mathbb C^2)),
\qquad
\mathscr K_\mu[X]=\sigma_\mu X,
\qquad
\mathscr K_\mu\in U(B(\mathbb C^2)).
\]
Here
\[
\Pi_\mu
=
\operatorname{supp}|\sigma_\mu)(\sigma_\mu|
\in B(B(\mathbb C^2))
\]
is the orthogonal projection onto the Pauli line \(\mathbb C\sigma_\mu\).

The reference corner in this boundary factor is \(\Pi_t\). Its relation to the unscaled identity-line element of Part I §2(i) is
\[
|I_2)(I_2|=2\Pi_t.
\]

For each continuation \(\eta\in\Lambda^n\), the same compatible completion supplies the next unitary
\[
V_{k+n+1}^{(j,\eta)}
\in U(B(\mathbb C^2))
\cong U(4).
\]

**Definition — The forward step in receiving coordinates.**

The closed dilation \(\mathcal D\) is the operator of S.IV.0(i). In the register order \((t,x,y,z)\), it is
\[
\mathcal D=
\begin{pmatrix}
\Pi_t&\Pi_z&\Pi_y&\Pi_x\\
\Pi_x&\Pi_t&\Pi_z&\Pi_y\\
\Pi_y&\Pi_x&\Pi_t&\Pi_z\\
\Pi_z&\Pi_y&\Pi_x&\Pi_t
\end{pmatrix}
\in
U\!\left(\ell^2(\Lambda)\otimes B(\mathbb C^2)\right).
\]
Each displayed entry is an operator in \(B(B(\mathbb C^2))\).

The step from the parent frame \((j,\eta)\in\Lambda^{k+n}\), expressed in the receiving frames of S.IV.0 (“The receiving boundary coordinates of a realized branch”), is
\[
\boxed{
\mathcal D_{(j,\eta)}
:=
\left(
\sum_{\mu\in\Lambda}
E_{\mu\mu}^{\Lambda}\otimes\mathscr K_\mu^\dagger
\right)
\mathcal D
\left(I_\Lambda\otimes V_{k+n+1}^{(j,\eta)}\right).
}
\]
Here \(E_{\mu\nu}^{\Lambda}\in B(\ell^2(\Lambda))\) is the matrix unit with entry \(1\) at \((\mu,\nu)\) and zero elsewhere.

**Theorem — One complete unitary step.**

For every parent frame \((j,\eta)\in\Lambda^{k+n}\),
\[
\boxed{
\mathcal D_{(j,\eta)}^\dagger\mathcal D_{(j,\eta)}
=
\mathcal D_{(j,\eta)}\mathcal D_{(j,\eta)}^\dagger
=
I.
}
\]
Its component from the blank register label \(t\) to the child label \(\mu\in\Lambda\) is
\[
\boxed{
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}
=
\mathscr K_\mu^\dagger
\Pi_\mu V_{k+n+1}^{(j,\eta)}.
}
\]
This component satisfies
\[
\boxed{
\Pi_t
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}
=
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}.
}
\]
The factor \(\mathscr K_\mu^\dagger\) writes the child labelled \(\mu\) in its own ordered basis. In that basis, \(\Pi_t\) is its local corner.

**(ii) The components belonging to a complete word**

A word specifies successive components of the closed steps. The next theorem relates those components to the complete action on all words. This relation is needed before they can be used to construct the joint operator.

**Definition — The component of a word.**

For every \(n\geq0\) and \(\eta\in\Lambda^n\), define
\[
B_{\eta|j}\in B(B(\mathbb C^2))
\]
recursively by
\[
\boxed{
B_{(0)|j}=I_4,
\qquad
B_{(\eta,\mu)|j}
=
\left(\mathcal D_{(j,\eta)}\right)_{\mu t}
B_{\eta|j}.
}
\]

The complete next step on all length-\(n\) words is
\[
\boxed{
\mathcal D_{n|j}^{J}
:=
\sum_{\eta\in\Lambda^n}
E_{\eta\eta}^{\Lambda^n}\otimes\mathcal D_{(j,\eta)}.
}
\]
It acts on
\[
\ell^2(\Lambda^n)\otimes
\ell^2(\Lambda)\otimes B(\mathbb C^2).
\]
The register \(\ell^2(\Lambda^n)\) has dimension \(4^n\); the spaces \(\mathcal H_n\cong\mathbb C^{2^n}\) retain their meaning from Part I.

**Theorem — Completeness of the word components.**

For every finite \(n\),
\[
\boxed{
\left(\mathcal D_{n|j}^{J}\right)^\dagger
\mathcal D_{n|j}^{J}
=
\mathcal D_{n|j}^{J}
\left(\mathcal D_{n|j}^{J}\right)^\dagger
=
I,
}
\]
and
\[
\boxed{
\sum_{\eta\in\Lambda^n}
B_{\eta|j}^\dagger B_{\eta|j}
=
I_4.
}
\]
The sum includes every word produced by the refinement.

**(iii) The joint operator generated from the corner**

The word components now determine one operator containing both the record and the current boundary factor. Its terms with unequal word indices are part of that operator. They will be needed when a later comparison or measurement combines different record components.

**Definition — The joint operator of the refined corner.**

For every finite \(n\), the generated joint operator is
\[
\boxed{
\Omega_{n|j}
:=
\sum_{\eta,\xi\in\Lambda^n}
E_{\eta\xi}^{\Lambda^n}
\otimes
B_{\eta|j}\Pi_t B_{\xi|j}^\dagger
\in
B\!\left(
\ell^2(\Lambda^n)\otimes B(\mathbb C^2)
\right).
}
\]
Its window block between records \(\xi\) and \(\eta\) is
\[
\Omega_{n|j;\eta\xi}
:=
B_{\eta|j}\Pi_t B_{\xi|j}^\dagger
\in B(B(\mathbb C^2)).
\]
At \(n=0\), the one-dimensional register is suppressed, so
\[
\Omega_{0|j}=\Pi_t.
\]

**Theorem — The closed refinement generates a rank-one joint corner.**

For every \(\eta,\xi\in\Lambda^n\) and \(\mu,\nu\in\Lambda\), the next block is exactly the block obtained from the closed step:
\[
\boxed{
\begin{aligned}
\Omega_{n+1|j;(\eta,\mu),(\xi,\nu)}
=
\left(
\mathcal D_{(j,\eta)}
\left(E_{tt}^{\Lambda}\otimes\Omega_{n|j;\eta\xi}\right)
\mathcal D_{(j,\xi)}^\dagger
\right)_{\mu\nu}.
\end{aligned}
}
\]
The pair \((\mu,\nu)\) selects a block in the new register.

Consequently, for every finite \(n\),
\[
\boxed{
\Omega_{n|j}^\dagger=\Omega_{n|j},
\qquad
\Omega_{n|j}^2=\Omega_{n|j},
\qquad
\Omega_{n|j}\geq0,
}
\]
and
\[
\boxed{
\operatorname{Tr}\Omega_{n|j}=1,
\qquad
\operatorname{rank}\Omega_{n|j}=1.
}
\]
These properties are conclusions of the refinement applied to \(\Pi_t\).

**(iv) The current corner and the operator containing its record**

The joint operator can now be separated into its current boundary factor and its record factor. The next theorem separates the current local corner \(\Pi_t\) from the record operator \(\rho_{n|j}^{\mathrm{coh}}\). This separation is needed in S.V.1, where a nonlocal density operator is obtained from the correlations between the record factors.

**Definition — The coherent record operator.**

The operator
\[
\rho_{n|j}^{\mathrm{coh}}
\in B(\ell^2(\Lambda^n))
\]
has entries
\[
\boxed{
\left(\rho_{n|j}^{\mathrm{coh}}\right)_{\eta\xi}
:=
\operatorname{Tr}\Omega_{n|j;\eta\xi}.
}
\]

**Theorem — Separation of the current corner from its record.**

For every \(n\geq1\),
\[
\boxed{
\Omega_{n|j}
=
\rho_{n|j}^{\mathrm{coh}}\otimes\Pi_t.
}
\]
For every finite \(n\),
\[
\boxed{
\rho_{n|j}^{\mathrm{coh}}\geq0,
\qquad
\operatorname{Tr}\rho_{n|j}^{\mathrm{coh}}=1.
}
\]

Moreover, for every record operator
\[
D\in B(\ell^2(\Lambda^n)),
\]
the record expectation is
\[
\boxed{
\operatorname{Tr}
\left(\rho_{n|j}^{\mathrm{coh}}D\right)
=
\operatorname{Tr}
\left[
\Omega_{n|j}
\left(D\otimes I_{B(\mathbb C^2)}\right)
\right].
}
\]
This property determines the record operator uniquely: for every
\(Y\in B(\ell^2(\Lambda^n))\),
\[
\boxed{
\begin{aligned}
Y=\rho_{n|j}^{\mathrm{coh}}
\quad\Longleftrightarrow\quad
&\operatorname{Tr}(YD)
\\
&=
\operatorname{Tr}
\left[
\Omega_{n|j}
\left(D\otimes I_{B(\mathbb C^2)}\right)
\right]
\quad\text{for every }D.
\end{aligned}
}
\]

The closed refinement therefore supplies both objects needed for the following sections: the rank-one current corner \(\Pi_t\), and the record operator \(\rho_{n|j}^{\mathrm{coh}}\) from which nonlocal descriptions and conditional measurements will be derived.


### S.V.1. The nonlocal density operator seen by a local frame

S.V.0 gives the joint operator \(\Omega_{n|j}\) produced by the closed refinement. A local frame’s description of a nonlocal part must agree with this joint operator on the operators belonging to that part. The purpose of this section is to prove that this requirement determines a unique density operator and to obtain its formula, trace, and rank bound.

The construction has two steps. First, the known prefix of the local record identifies the corresponding joint operator on the remaining factors. Second, the description of the specified nonlocal factor is obtained from that joint operator by agreement on its observable algebra.

**(i) The known prefix and the remaining joint operator**

A definite prefix specifies part of the local record. The remaining word can contain both the nonlocal factor being described and other unresolved factors. Their joint operator is supplied by the same refinement of S.V.0, including the correlations between them.

The starting frame is \(j\in\Lambda^k\). For
\[
r,p,n\in\mathbb N,
\]
a continuation of length \(r+p+n\) has the form
\[
(u,v,\eta)\in\Lambda^{r+p+n},
\qquad
u\in\Lambda^r,\quad
v\in\Lambda^p,\quad
\eta\in\Lambda^n.
\]
The prefix \(u\) gives the local record
\[
(j,u)\in\Lambda^{k+r}.
\]
The last factor, indexed by \(\eta\), is the part whose description is sought. The factor indexed by \(v\) contains the other unresolved word components.

Concatenation gives the register identification
\[
\ell^2(\Lambda^{r+p+n})
\cong
\ell^2(\Lambda^r)\otimes
\ell^2(\Lambda^p)\otimes
\ell^2(\Lambda^n).
\]
All operators below are expressed in these coordinates. Their source is the generated operator
\[
\rho_{r+p+n|j}^{\mathrm{coh}}
\in B\!\left(\ell^2(\Lambda^{r+p+n})\right)
\]
of S.V.0(iv).

**Definition — The joint operator associated with a definite prefix.**

For every \(u\in\Lambda^r\), the remaining joint operator is
\[
\boxed{
\begin{aligned}
\rho_{p,n|(j,u)}^{\mathrm{joint}}
:=
\sum_{\substack{v,w\in\Lambda^p\\ \eta,\xi\in\Lambda^n}}
&
\left(\rho_{r+p+n|j}^{\mathrm{coh}}\right)_{(u,v,\eta),(u,w,\xi)}
\\[-1mm]
&\hspace{8mm}\cdot
E_{vw}^{\Lambda^p}\otimes E_{\eta\xi}^{\Lambda^n}.
\end{aligned}
}
\]
It belongs to
\[
B\!\left(\ell^2(\Lambda^p)\otimes\ell^2(\Lambda^n)\right).
\]

**Theorem — Exact restriction to the definite prefix.**

For every compatible completion of S.V.0 and every \(u\in\Lambda^r\),
\[
\boxed{
\begin{aligned}
&
\left(E_{uu}^{\Lambda^r}\otimes I_{\Lambda^p}\otimes I_{\Lambda^n}\right)
\rho_{r+p+n|j}^{\mathrm{coh}}
\left(E_{uu}^{\Lambda^r}\otimes I_{\Lambda^p}\otimes I_{\Lambda^n}\right)
\\
&\hspace{12mm}
=
E_{uu}^{\Lambda^r}\otimes
\rho_{p,n|(j,u)}^{\mathrm{joint}}.
\end{aligned}
}
\]
Thus fixing the prefix leaves the operator
\(\rho_{p,n|(j,u)}^{\mathrm{joint}}\) on the two remaining factors. Its entries are inherited from the generated joint operator.

**(ii) What the nonlocal density operator must represent**

The operators acting on the last factor form the algebra
\[
\left\{
I_{\Lambda^p}\otimes D:
D\in B(\ell^2(\Lambda^n))
\right\}.
\]
The required density operator must reproduce the joint expectation for every operator in this algebra. This condition states what its description of the nonlocal part means before a formula for that description is supplied.

**Definition — Representation on the nonlocal factor.**

An operator
\[
Y\in B(\ell^2(\Lambda^n))
\]
represents the restriction of the joint expectation to the last factor when
\[
\boxed{
\operatorname{Tr}(YD)
=
\operatorname{Tr}
\left[
\rho_{p,n|(j,u)}^{\mathrm{joint}}
\left(I_{\Lambda^p}\otimes D\right)
\right]
\quad
\text{for every }D\in B(\ell^2(\Lambda^n)).
}
\]

**Theorem — The joint operator determines a unique nonlocal density operator.**

There is exactly one operator with this representation property. Denoted by
\[
\rho_{p,n|(j,u)}^{\mathrm{nonloc}}
\in B(\ell^2(\Lambda^n)),
\]
it is
\[
\boxed{
\begin{aligned}
\rho_{p,n|(j,u)}^{\mathrm{nonloc}}
=
\sum_{\eta,\xi\in\Lambda^n}
\left[
\sum_{v\in\Lambda^p}
\left(\rho_{p,n|(j,u)}^{\mathrm{joint}}\right)_{(v,\eta),(v,\xi)}
\right]
E_{\eta\xi}^{\Lambda^n}.
\end{aligned}
}
\]

In particular, for every \(Y\in B(\ell^2(\Lambda^n))\),
\[
\boxed{
\begin{aligned}
Y=\rho_{p,n|(j,u)}^{\mathrm{nonloc}}
\quad\Longleftrightarrow\quad
&\operatorname{Tr}(YD)
\\
&=
\operatorname{Tr}
\left[
\rho_{p,n|(j,u)}^{\mathrm{joint}}
(I_{\Lambda^p}\otimes D)
\right]
\quad\text{for every }D.
\end{aligned}
}
\]

Combining this equality with the prefix restriction in (i) gives its expression directly in the original record operator:
\[
\boxed{
\begin{aligned}
\operatorname{Tr}
\left(\rho_{p,n|(j,u)}^{\mathrm{nonloc}}D\right)
=
\operatorname{Tr}
\left[
\rho_{r+p+n|j}^{\mathrm{coh}}
\left(E_{uu}^{\Lambda^r}\otimes I_{\Lambda^p}\otimes D\right)
\right].
\end{aligned}
}
\]

The sum over \(v\) is therefore derived from agreement on the specified observable algebra. It is the partial trace over \(\ell^2(\Lambda^p)\). Terms with \(\eta\neq\xi\) remain in the nonlocal density operator.

**(iii) Its positivity, weight, and rank**

The nonlocal density operator includes the weight already assigned to the definite prefix \(u\). Its trace must agree with that weight, and its rank must be determined by the generated matrix entries. These properties distinguish the nonlocal description from the rank-one local corner.

**Theorem — Positivity and the weight of the definite prefix.**

For every compatible completion and every \(u\in\Lambda^r\),
\[
\boxed{
\rho_{p,n|(j,u)}^{\mathrm{joint}}\geq0,
\qquad
\rho_{p,n|(j,u)}^{\mathrm{nonloc}}\geq0,
}
\]
and
\[
\boxed{
\operatorname{Tr}\rho_{p,n|(j,u)}^{\mathrm{nonloc}}
=
\operatorname{Tr}\rho_{p,n|(j,u)}^{\mathrm{joint}}
=
\operatorname{Tr}\Omega_{r|j;uu}.
}
\]
Here \(\Omega_{r|j;uu}\in B(B(\mathbb C^2))\) is the prefix block defined in S.V.0(iii). The last equality follows from completeness of the subsequent refinement.

Consequently,
\[
\boxed{
\rho_{p,n|(j,u)}^{\mathrm{nonloc}}=0
\quad\Longleftrightarrow\quad
\operatorname{Tr}\Omega_{r|j;uu}=0.
}
\]

**Theorem — The suffix dimension bounds the nonlocal rank.**

The last factor has \(4^n\) word indices. Its density operator satisfies
\[
\boxed{
\operatorname{rank}
\rho_{p,n|(j,u)}^{\mathrm{nonloc}}
\leq
\dim\ell^2(\Lambda^n)
=
4^n.
}
\]

The number \(4^n\) gives the available dimension. The actual rank is determined by the support and coherence of the matrix obtained in (ii). For a nonzero conditional density operator, rank one is the pure case and greater rank is the mixed case.

The local frame remains the rank-one corner of S.V.0. The possibly higher rank above belongs to its density-operator description of the specified nonlocal factor. Event positions remain those given by \(x_{\ell|j}\) in S.III.1; the integers \(r,p,n\) here count symbols in the word decomposition.

### S.V.2. Information carried from a nonlocal event

A **carrier** is a propagating defect/particle of Part IV that brings information from a nonlocal **source event**. It is represented relative to the local frame \(j_n\) by the density operator \(\rho_{L|j_n}^{q,a}\) of (ii), where \(q=x_{\ell|j}\) identifies the source event and \(a\) identifies the carrier occurrence. The source event is the nonlocal occurrence at which the carried information is generated, represented by the source frame \(\ell\). As the local frame advances step by step, the carrier propagates through its successive conditional descriptions until its contribution is incident with the zero-event projector \(\mathsf P_{j_n}^{J}(0)\). Here \(0=(0,0,0,0)\) denotes zero distance in event coordinates relative to \(j_n\).

The source event \(q\), the carrier represented by \(\rho_{L|j_n}^{q,a}\), and its possible subsequent measurements belong to the same algebraic description conditioned by the local history. The local frame remains a rank-one corner; the density operators below describe the carrier and its unresolved correlations relative to that frame.

**(i) The source event and the successive carrier representations**

The source event is represented relative to the initial local frame by
\[
q=x_{\ell|j}\in\mathbb R^4_{|j},
\qquad
j\in\Lambda^k,
\qquad
\ell\in\Lambda^h.
\]
Here \(\ell\) identifies the source frame, and \(x_{\ell|j}\) is its event coordinate obtained from the shared-root comparison and event observables of Part III.

The histories \(j\) and \(\ell\) have longest common prefix
\[
w=j\wedge\ell.
\]
Writing \(r=|w|\), their decompositions are
\[
j=(w,u),\qquad \ell=(w,v),
\]
where
\[
u\in\Lambda^{k-r},
\qquad
v\in\Lambda^{h-r}.
\]
The comparison through \(w\) retains the entire known local history \(j\).

A carrier is a propagating defect/particle contribution of Part IV, represented relative to \(j_n\) by \(\rho_{L|j_n}^{q,a}\), that brings information from its source event \(q\). For a source event with \(m\) represented carrier occurrences, the index
\[
a\in\{1,\ldots,m\}
\]
distinguishes those occurrences. The represented source algebra of occurrence \(a\), supplied by the source-sector and occurrence representation of S.IV.4(i), is denoted by
\[
\mathcal B_{q,a}^{\ell}.
\]

After \(n\) local advances, the definite local history is
\[
j_n=(j,\eta_1,\ldots,\eta_n)\in\Lambda^{k+n},
\qquad
\eta_s\in\Lambda.
\]
The label \(q\) continues to identify the source event. It does not denote the carrier’s current position.

All operators are expressed in a common finite comparison grade \(N\), with
\[
\mathcal A_N=B(B(\mathcal H_N)).
\]
The complete ordered frame representatives of S.II.1 give
\[
\mathcal F_\ell^{(N)},\,
\mathcal F_{j_n}^{(N)}
\in U(B(\mathcal H_N)).
\]

**Definition — The carrier algebra represented in the local frame.**

The relative unitary and its adjoint action are
\[
U^{(\ell\to j_n)}
:=
\mathcal F_{j_n}^{(N)}
\left(\mathcal F_\ell^{(N)}\right)^\dagger,
\qquad
\overline U^{(\ell\to j_n)}[X]
=
U^{(\ell\to j_n)}X
\left(U^{(\ell\to j_n)}\right)^\dagger.
\]
The represented carrier algebra is
\[
\boxed{
\mathcal B_{q,a}^{j_n}
:=
\left\{
\overline U^{(\ell\to j_n)}[X]:
X\in\mathcal B_{q,a}^{\ell}
\right\}
\subseteq\mathcal A_N.
}
\]

**Theorem — Every local advance propagates the carrier information.**

For every compatible completion and every \(\mu\in\Lambda\), the existing branch operator of S.II.1 carries the source comparison to the child comparison:
\[
\boxed{
\overline U^{(\ell\to(j_n,\mu))}
=
\overline U_{k+n}^{(j_n,\mu)}
\circ
\overline U^{(\ell\to j_n)}.
}
\]
Consequently, the carrier algebra in the child frame satisfies
\[
\boxed{
\mathcal B_{q,a}^{(j_n,\mu)}
=
\left\{
\overline U_{k+n}^{(j_n,\mu)}[X]:
X\in\mathcal B_{q,a}^{j_n}
\right\}.
}
\]

The same action preserves the algebraic relations carrying the source information. For every \(X,Y\in\mathcal B_{q,a}^{j_n}\),
\[
\boxed{
\begin{aligned}
\overline U_{k+n}^{(j_n,\mu)}[XY]
&=
\overline U_{k+n}^{(j_n,\mu)}[X]\,
\overline U_{k+n}^{(j_n,\mu)}[Y],\\
\overline U_{k+n}^{(j_n,\mu)}[X^\dagger]
&=
\left(
\overline U_{k+n}^{(j_n,\mu)}[X]
\right)^\dagger.
\end{aligned}
}
\]
In particular, commutation relations between represented source contributions are preserved when both are carried by this same frame comparison.

This recurrence applies while the carrier is nonlocal as well as when it becomes incident.

**(ii) The complete conditional future advances with the local history**

The carrier’s future description must retain its correlations with the unresolved history and other represented contributions. S.V.1 gives the density operator on these specified algebras. Its source-labelled carrier contribution is denoted by
\[
\rho_{L|j_n}^{q,a}
\in
B\!\left(
\ell^2(\Lambda^L)\otimes B(\mathcal H_N)
\right).
\]
The factor \(B(\mathcal H_N)\) contains the represented carrier and the accompanying unresolved operator factors. No product form for their density operator is imposed. The trace includes the weight of the source-labelled contribution.

For \(L\geq1\), the next symbol separates the operator into four-by-four matrix blocks:
\[
\boxed{
\rho_{L|j_n}^{q,a}
=
\sum_{\mu,\nu\in\Lambda}
E_{\mu\nu}^{\Lambda}\otimes
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\nu}.
}
\]
Here
\[
E_{\mu\nu}^{\Lambda}\in B(\ell^2(\Lambda)),
\]
and
\[
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\nu}
\in
B\!\left(
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N)
\right).
\]

**Theorem — The complete four-child comparison preserves every history block.**

The four outputs of the closed dilation are expressed in their respective child frames by the unitary
\[
\sum_{\mu\in\Lambda}
E_{\mu\mu}^{\Lambda}
\otimes I_{\Lambda^{L-1}}
\otimes U_{k+n}^{(j_n,\mu)}.
\]
Its action carries the block between child records \(\nu\) and \(\mu\) to
\[
\boxed{
\begin{aligned}
&
\left(I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}\right)
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\nu}
\\
&\qquad\cdot
\left(I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\nu)}\right)^\dagger .
\end{aligned}
}
\]
Thus all four child contributions and their off-diagonal terms remain in the complete closed description.

**Theorem — The selected child gives the next conditional carrier operator.**

For the local history
\[
j_{n+1}=(j_n,\mu),
\]
selection of the next record, reindexing of the remaining suffix, and the existing unitary frame comparison give
\[
\boxed{
\begin{aligned}
\rho_{L-1|j_{n+1}}^{q,a}
=
\overline{\,I_{\Lambda^{L-1}}\otimes
U_{k+n}^{(j_n,\mu)}\,}
\left[
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\mu}
\right].
\end{aligned}
}
\]

This is the complete conditional carrier operator at the next step. It includes contributions that are still nonlocal. The zero-event test below does not replace this operator in the propagation recurrence.

**(iii) Arrival at the updated local frame’s origin**

The carrier becomes locally incident when its updated contribution has nonzero weight on the zero-event projector at zero distance relative to the updated local frame. The event projector is therefore evaluated anew in each \(j_n\).

For the remaining horizon \(L\), the origin projector of S.III.2(i) is written
\[
\boxed{
\mathsf P_{j_n}^{J}(0)
=
\sum_{\substack{\eta\in\Lambda^L\\
x_{(j_n,\eta)|j_n}=0}}
E^J_{(j_n,\eta),(j_n,\eta)}.
}
\]
Here \(0\in\mathbb R^4_{|j_n}\) denotes the event-coordinate origin. In the formulas below, this projector includes its identity extension to the accompanying represented carrier factors.

**Definition — The incident carrier density operator.**

The carrier contribution incident at the local origin is
\[
\boxed{
\rho_{L|j_n}^{q,a,\mathrm{inc}}
:=
\mathsf P_{j_n}^{J}(0)\,
\rho_{L|j_n}^{q,a}\,
\mathsf P_{j_n}^{J}(0).
}
\]

**Theorem — Incidence follows from the propagated contribution and the current event projector.**

At the next local frame, the incident operator is
\[
\boxed{
\begin{aligned}
\rho_{L-1|j_{n+1}}^{q,a,\mathrm{inc}}
={}&
\mathsf P_{j_{n+1}}^{J}(0)
\\
&\cdot
\overline{\,I_{\Lambda^{L-1}}\otimes
U_{k+n}^{(j_n,\mu)}\,}
\left[
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\mu}
\right]
\\
&\cdot
\mathsf P_{j_{n+1}}^{J}(0).
\end{aligned}
}
\]
The operator is positive, its trace is real and nonnegative, and actual incidence is characterized by
\[
\boxed{
\rho_{L-1|j_{n+1}}^{q,a,\mathrm{inc}}\ne0
\quad\Longleftrightarrow\quad
\operatorname{Tr}
\rho_{L-1|j_{n+1}}^{q,a,\mathrm{inc}}>0.
}
\]

A step with zero incident contribution still advances the carrier through the recurrence in (ii). The carrier can therefore remain nonlocal through earlier advances and become incident at a later one.

For a continuation on which the carrier arrives, its first arrival level \(n_*\) is characterized by
\[
\boxed{
\rho^{q,a,\mathrm{inc}}_{L_0-n_*|j_{n_*}}\ne0,
\qquad
\rho^{q,a,\mathrm{inc}}_{L_0-m|j_m}=0
\quad(0\leq m<n_*),
}
\]
where \(L_0\) is the initial finite horizon containing that arrival. This level is determined by the successive carrier operators and receiving projectors.

**(iv) The arriving contribution carries the earlier event information**

The information measured at arrival must be evaluated on the same source-labelled operator that has propagated through the preceding local histories. The following identity relates every observable of the arriving contribution to that earlier conditional operator.

**Theorem — The arriving expectation is determined by the preceding carrier information.**

For every
\[
D\in
B\!\left(
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N)
\right),
\]
the expectation at the receiving origin satisfies
\[
\boxed{
\begin{aligned}
&
\operatorname{Tr}
\left(
\rho_{L-1|j_{n+1}}^{q,a,\mathrm{inc}}D
\right)
\\
&=
\operatorname{Tr}
\left[
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\mu}
\,
\overline{\left(
I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}
\right)^\dagger}
\left[
\mathsf P_{j_{n+1}}^{J}(0)\,
D\,
\mathsf P_{j_{n+1}}^{J}(0)
\right]
\right].
\end{aligned}
}
\]
No commutation between the event projector and \(D\) is required.

**Theorem — Successive local advances retain the complete measured history.**

Let
\[
\zeta=(\zeta_1,\ldots,\zeta_m)\in\Lambda^m,
\qquad
1\leq m\leq L,
\]
and define the successive histories by
\[
j_{n+r}=(j_n,\zeta_1,\ldots,\zeta_r),
\qquad 1\leq r\leq m.
\]
Repeated application of (ii) gives
\[
\boxed{
\begin{aligned}
\rho_{L-m|j_{n+m}}^{q,a}
=
\overline{\,
I_{\Lambda^{L-m}}\otimes
\left(
U_{k+n+m-1}^{(j_{n+m-1},\zeta_m)}
\cdots
U_{k+n}^{(j_n,\zeta_1)}
\right)
\,}
\left[
\left(\rho_{L|j_n}^{q,a}\right)_{\zeta\zeta}
\right].
\end{aligned}
}
\]
The block \((\cdot)_{\zeta\zeta}\) selects the entire measured continuation \(\zeta\). Thus the carrier’s later representation and any later arrival are conditioned by every local result already contained in the path history.

**(v) The complete refinement preserves the carrier contribution's trace**

The conditional carrier operators in the four child frames are the four contributions of the same closed refinement. Their total trace equals the trace of the preceding carrier density operator.

**Theorem — The four child weights sum to the preceding carrier weight.**

For every compatible completion, every carrier occurrence \((q,a)\) of (i), and every remaining horizon \(L\geq1\), the update of (ii) satisfies
\[
\boxed{
\begin{aligned}
\operatorname{Tr}
\rho_{L-1|(j_n,\mu)}^{q,a}
&=
\operatorname{Tr}
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\mu}
\qquad(\mu\in\Lambda),\\
\sum_{\mu\in\Lambda}
\operatorname{Tr}
\rho_{L-1|(j_n,\mu)}^{q,a}
&=
\operatorname{Tr}
\rho_{L|j_n}^{q,a}.
\end{aligned}
}
\]
The traces retain the weights already present in the generated conditional operator. An individual child's trace is its own contribution to this equality.

**(vi) Unresolved source alternatives retain their cross terms**

The source information carried by \(\rho_{L|j_n}^{q,a}\) can remain unresolved. A spectral decomposition of an observable in its represented source algebra separates that information into alternatives. Both source indices must be retained in the density operator and in its subsequent propagation to the zero-event projector.

For a self-adjoint source observable
\[
X=X^\dagger\in\mathcal B_{q,a}^{j_n}\subseteq\mathcal A_N,
\]
write \(\mathsf P_s(X)\in\mathcal A_N\) for the orthogonal projector onto \(\ker(X-sI)\), where \(s\in\operatorname{spec}X\). The spectrum is taken on \(B(\mathcal H_N)\), including eigenvalue zero when present. These spectral projectors act on the existing represented factor of (ii) and satisfy
\[
\mathsf P_s(X)^\dagger=\mathsf P_s(X),
\qquad
\sum_{s\in\operatorname{spec}X}\mathsf P_s(X)=I_{B(\mathcal H_N)},
\qquad
\mathsf P_s(X)\mathsf P_{s'}(X)=0
\quad(s\ne s').
\]

**Theorem — The source cross terms are retained in propagation and incidence.**

For every source observable above, the carrier density operator satisfies the full two-index identity
\[
\boxed{
\rho_{L|j_n}^{q,a}
=
\sum_{s,s'\in\operatorname{spec}X}
\left(I_{\Lambda^L}\otimes\mathsf P_s(X)\right)
\rho_{L|j_n}^{q,a}
\left(I_{\Lambda^L}\otimes\mathsf P_{s'}(X)\right).
}
\]
For \(L\geq1\), \(\mu\in\Lambda\), and \(j_{n+1}=(j_n,\mu)\), propagation by (ii) and incidence by (iii) give
\[
\boxed{
\begin{aligned}
\rho_{L-1|j_{n+1}}^{q,a,\mathrm{inc}}
={}&
\sum_{s,s'\in\operatorname{spec}X}
\mathsf P_{j_{n+1}}^J(0)
\\
&\cdot
\overline{\,I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}\,}
\left[
\left(I_{\Lambda^{L-1}}\otimes\mathsf P_s(X)\right)
\left(\rho_{L|j_n}^{q,a}\right)_{\mu\mu}
\left(I_{\Lambda^{L-1}}\otimes\mathsf P_{s'}(X)\right)
\right]
\\
&\cdot
\mathsf P_{j_{n+1}}^J(0).
\end{aligned}
}
\]
Thus the arriving contribution is obtained from all source blocks, including those with \(s\ne s'\). A diagonal source mixture represents the preceding carrier operator exactly when its off-diagonal source blocks already vanish:
\[
\boxed{
\begin{aligned}
\rho_{L|j_n}^{q,a}
&=
\sum_{s\in\operatorname{spec}X}
\left(I_{\Lambda^L}\otimes\mathsf P_s(X)\right)
\rho_{L|j_n}^{q,a}
\left(I_{\Lambda^L}\otimes\mathsf P_s(X)\right)
\\
&\quad\Longleftrightarrow\quad
\left(I_{\Lambda^L}\otimes\mathsf P_s(X)\right)
\rho_{L|j_n}^{q,a}
\left(I_{\Lambda^L}\otimes\mathsf P_{s'}(X)\right)=0
\quad\text{for every }s\ne s'.
\end{aligned}
}
\]

### S.V.3. Entanglement and the forward step of a local frame

An entangled source contribution is represented by a joint density operator on the carrier occurrence algebras of Part IV. As the local frame advances, the carriers and their correlations are represented through the comparisons of S.V.2. When one carrier becomes incident, the existing four-way dilation determines which part of this joint operator belongs to the selected branch. The resulting operator determines the conditional description of the other carrier and the information that can subsequently reach the local frame.

This section connects the orthogonal defect types, the source correlations, and the selected branch within that same closed refinement. The local frame remains a rank-one corner throughout. Its nonlocal carrier descriptions retain the correlations not yet resolved by its path history.

**(i) The source occurrence algebras and their defect-type projectors**

For a represented carrier occurrence \(a\), the **occurrence algebra** \(\mathcal B_{q,a}^{\ell}\) of S.V.2(i) is the algebra of operators acting on that carrier within the joint source representation. Its action on carrier \(a\) and its identity action on the other factors are specified by the tensor formula below. The **shared root** \(\ell\wedge j_n\) is the longest common prefix of the histories \(\ell\) and \(j_n\), using the prefix notation of S.V.2(i). The comparison between these histories is the unitary adjoint action \(\overline U^{(\ell\to j_n)}\) of S.V.2(i). This subitem expresses that comparison through \(\ell\wedge j_n\) and applies it to both carrier algebras and their type projectors.

Fix the source event and histories of S.V.2(i),
\[
q=x_{\ell|j},\qquad
j\in\Lambda^k,\qquad
\ell\in\Lambda^h,\qquad
j_n\in\Lambda^{k+n},\qquad
\Lambda=\{t,x,y,z\}.
\]
In a finite ordered occurrence representation of S.IV.4(i), label the two specified source occurrences by \(a=1,2\). Include every other retained occurrence factor in the same representation, with total number \(m\geq2\). At a common comparison grade \(N\), its actual inclusion is
\[
\Phi_\ell^{(m)}:
\mathcal F_\ell^{(m)}
=\left(\mathcal F_\ell^{(1)}\right)^{\otimes m}
\longrightarrow B(\mathcal H_N),
\qquad
\left(\Phi_\ell^{(m)}\right)^\dagger\Phi_\ell^{(m)}=I.
\]
The inclusion and its identity extensions are those established by S.IV.4(i) and S.IV.5(ii).

Show that the occurrence algebra of S.V.2(i) is
\[
\boxed{
\mathcal B_{q,a}^{\ell}
=
\left\{
\Phi_\ell^{(m)}
\left(I^{\otimes(a-1)}\otimes A\otimes I^{\otimes(m-a)}\right)
\left(\Phi_\ell^{(m)}\right)^\dagger:
A\in B(\mathcal F_\ell^{(1)})
\right\}
\subseteq\mathcal A_N.
}
\]
Here each identity in the tensor product acts on \(\mathcal F_\ell^{(1)}\), and \(\mathcal A_N=B(B(\mathcal H_N))\).

For the orthogonal represented defect-type projectors \(\mathsf P_c^{\mathrm{rec}}\in B(\mathcal F_\ell^{(1)})\) of S.IV.4(i), evaluated at \(\ell\), define their occurrence representations by
\[
\mathsf P_{q,a,c}^{\ell}
:=
\Phi_\ell^{(m)}
\left(I^{\otimes(a-1)}\otimes\mathsf P_c^{\mathrm{rec}}\otimes I^{\otimes(m-a)}\right)
\left(\Phi_\ell^{(m)}\right)^\dagger,
\qquad
\mathsf P_{q,a,c}^{j_n}
:=
\overline U^{(\ell\to j_n)}[\mathsf P_{q,a,c}^{\ell}].
\]
The corresponding composite projection on the \(m\)-factor source is
\[
\Phi_\ell^{(m)}\mathsf Z_{\ell,d}^{(m)}
\left(\Phi_\ell^{(m)}\right)^\dagger,
\]
using \(\mathsf Z_{\ell,d}^{(m)}\in B(\mathcal F_\ell^{(m)})\), the composite-type projector of S.IV.4(ii).

**Theorem — The same shared-root comparison carries both occurrence algebras and their orthogonal types.**

Show that
\[
\boxed{
\overline U^{(\ell\to j_n)}
=
\overline U^{((\ell\wedge j_n)\to j_n)}
\circ
\overline{\left(U^{((\ell\wedge j_n)\to\ell)}\right)^\dagger},
}
\]
where every relative unitary is formed from the complete frame representatives as in S.V.2(i). The conditioning history remains \(j_n\).

For \(a=1,2\), show that the transported projectors satisfy
\[
\boxed{
\begin{aligned}
\mathsf P_{q,a,c}^{j_n}\mathsf P_{q,a,d}^{j_n}
&=\delta_{cd}\mathsf P_{q,a,c}^{j_n},\\
\sum_c\mathsf P_{q,a,c}^{j_n}
&=\overline U^{(\ell\to j_n)}
\left[\Phi_\ell^{(m)}\left(\Phi_\ell^{(m)}\right)^\dagger\right],\\
[A_1,A_2]&=0
\qquad
\left(A_a\in\mathcal B_{q,a}^{j_n}\right).
\end{aligned}
}
\]
Thus the sum is the identity on the represented occurrence space. Show also that each source-type projector advances by the existing comparison,
\[
\mathsf P_{q,a,c}^{(j_n,\mu)}
=\overline U_{k+n}^{(j_n,\mu)}[\mathsf P_{q,a,c}^{j_n}].
\]

**(ii) The joint carrier operator and its entanglement**

Entanglement is a property of the joint density operator on \(\mathcal B_{q,1}^{j_n}\) and \(\mathcal B_{q,2}^{j_n}\), the algebras representing source carriers \(a=1\) and \(a=2\) in (i). The complete operator \(\rho_{L|j_n}^{q,1}\) of S.V.2(ii) retains both carriers and all accompanying unresolved correlations. Its restriction to these two algebras means the unique two-factor density operator that reproduces every joint expectation of their operators, by S.V.1(ii). The trace identity below specifies that restriction for every \(A,B\in B(\mathcal F_\ell^{(1)})\).

Write
\[
\rho_{L|j_n}^{q,(1,2)}
\in B\!\left(\mathcal F_\ell^{(1)}\otimes\mathcal F_\ell^{(1)}\right)
\]
for this two-occurrence density operator. It is the unique operator satisfying, for every \(A,B\in B(\mathcal F_\ell^{(1)})\),
\[
\boxed{
\begin{aligned}
\operatorname{Tr}\!\left[\rho_{L|j_n}^{q,(1,2)}(A\otimes B)\right]
={}&\operatorname{Tr}\!\left[
\rho_{L|j_n}^{q,1}
\left(I_{\Lambda^L}\otimes
\overline U^{(\ell\to j_n)}
\left[
\Phi_\ell^{(m)}
\left(A\otimes B\otimes I^{\otimes(m-2)}\right)
\left(\Phi_\ell^{(m)}\right)^\dagger
\right]\right)
\right].
\end{aligned}
}
\]
Its positivity and weight follow from S.V.1. All propagation below continues to use the complete operator \(\rho_{L|j_n}^{q,1}\).

A positive two-occurrence operator is **separable** when it is a finite sum \(\sum_i A_i\otimes B_i\), with \(A_i,B_i\in B(\mathcal F_\ell^{(1)})\) positive. It is **entangled** when it is not separable. In the represented commuting algebras, write \(\operatorname{Sep}(\mathcal B_1,\mathcal B_2)\) for the same cone expressed as finite sums \(\sum_i A_iB_i\), with \(A_i\in\mathcal B_1\) and \(B_i\in\mathcal B_2\) positive. Show that the unitary adjoint action \(\overline U^{(\ell\to j_n)}\), defined in S.V.2(i) and expressed through \(\ell\wedge j_n\) in (i), carries this cone from \(\mathcal B_{q,1}^{\ell},\mathcal B_{q,2}^{\ell}\) to \(\mathcal B_{q,1}^{j_n},\mathcal B_{q,2}^{j_n}\):
\[
\boxed{
\overline U^{(\ell\to j_n)}
\left[\operatorname{Sep}(\mathcal B_{q,1}^{\ell},\mathcal B_{q,2}^{\ell})\right]
=\operatorname{Sep}(\mathcal B_{q,1}^{j_n},\mathcal B_{q,2}^{j_n}).
}
\]
The operators \(\operatorname{Tr}_1\rho\) and \(\operatorname{Tr}_2\rho\) below are the unique one-factor density operators determined by S.V.1.

**Theorem — A pure joint source can have mixed carrier restrictions.**

For every nonzero rank-one member of the generated two-occurrence family, show that
\[
\boxed{
\begin{aligned}
\rho_{L|j_n}^{q,(1,2)}\text{ is separable}
&\quad\Longleftrightarrow\quad
\operatorname{rank}\operatorname{Tr}_2\rho_{L|j_n}^{q,(1,2)}=1,\\
\rho_{L|j_n}^{q,(1,2)}\text{ is entangled}
&\quad\Longleftrightarrow\quad
\operatorname{rank}\operatorname{Tr}_2\rho_{L|j_n}^{q,(1,2)}>1,\\
\operatorname{rank}\operatorname{Tr}_1\rho_{L|j_n}^{q,(1,2)}
&=\operatorname{rank}\operatorname{Tr}_2\rho_{L|j_n}^{q,(1,2)}.
\end{aligned}
}
\]
For mixed members, use the separable cone just defined. The two-occurrence operator includes its off-diagonal terms before a local branch is selected.

**(iii) The closed dilation carries the joint coherence into its four branches**

The forward step transfers the incoming boundary information into the four-way branch register while expressing each resulting local boundary corner as \(\Pi_t\). This transfer must retain the correlations between that boundary information and the other represented factors.

For one step from \(j_n\), write the measured boundary factor first. The remaining factors are
\[
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_{N-1}),
\qquad L\geq1,\quad N\geq1.
\]
The generated operator used here is \(\Omega_{s|j}\) of S.V.0(iii), with finite refinement depth \(s\) containing the step under consideration and the retained source factors. Its coherent record operator is \(\rho_{s|j}^{\mathrm{coh}}\) of S.V.0(iv). The definite prefix \(j_n\) is selected by the matrix-unit compression of S.V.1(i).

The carrier embeddings are the incoming maps \(\Phi_{-,\xi}\) and receiving maps \(\Phi_{+,\zeta}\) of S.IV.5(ii), for remaining word indices \(\xi,\zeta\in\Lambda^{L-1}\). These maps place the represented factors of \(\Phi_\ell^{(m)}\) into the incoming record \((j_n,\mu,\xi)\) and receiving record \(((j_n,\mu),\zeta)\), respectively, with the record projections specified in S.IV.5(ii). Their direct sums are \(\Phi_-=\bigoplus_\xi\Phi_{-,\xi}\) and \(\Phi_+=\bigoplus_\zeta\Phi_{+,\zeta}\).

The restriction used here is **Representation on the nonlocal factor** in S.V.1(ii): the density operator must reproduce the joint trace expectation of every observable on the retained factor. Here that retained factor is the incoming boundary, the remaining history register, and the represented carrier factors identified by \(\Phi_-\). Denote its source-labelled density operator by \(\rho_{\mathrm{in}}\), using the blank-register input notation of S.IV.5(ii). The equalities below must identify its closed image with the same source contribution in the conditional operator of S.V.2(ii). In the displayed ordering,
\[
\rho_{\mathrm{in}}
\in B\!\left(
B(\mathbb C^2)\otimes\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_{N-1})
\right).
\]
Every \(I\) accompanying a boundary operator in this subitem is the identity on these remaining factors.

The matrix units \(E_{\mu\nu}^{\mathrm{Pauli}}\in B(B(\mathbb C^2))\) in the ordered Pauli boundary basis are
\[
E_{\mu\nu}^{\mathrm{Pauli}}[A]
:=\frac12\sigma_\mu\operatorname{Tr}(\sigma_\nu^\dagger A),
\qquad A\in B(\mathbb C^2),
\]
so that \(E_{\mu\mu}^{\mathrm{Pauli}}=\Pi_\mu\). For an operator on the boundary and the remaining factors, the subscript \((\mu,\nu)\) with superscript \(\mathrm{Pauli}\) denotes its coefficient in this matrix-unit expansion.

**Theorem — The complete refinement retains every joint block and has the child's local corner.**

Using \(\mathcal D_{j_n}\) for the existing step \(\mathcal D_{(j,\eta)}\) of S.V.0(i), where \(j_n=(j,\eta)\), show that
\[
\boxed{
\begin{aligned}
&\overline{\mathcal D_{j_n}\otimes I}
\left[E_{tt}^{\Lambda}\otimes\rho_{\mathrm{in}}\right]\\
&\quad=
\sum_{\mu,\nu\in\Lambda}
E_{\mu\nu}^{\Lambda}\otimes\Pi_t\otimes
\left(
\overline{V_{k+n+1}^{(j_n)}\otimes I}[\rho_{\mathrm{in}}]
\right)_{\mu\nu}^{\mathrm{Pauli}}.
\end{aligned}
}
\]
The relative ordering of the register, boundary and remaining factors is the one displayed in this equation. In particular, show that the block selected by \(\mu\) is
\[
\boxed{
\left(
\overline{\mathcal D_{j_n}\otimes I}
[E_{tt}^{\Lambda}\otimes\rho_{\mathrm{in}}]
\right)_{\mu\mu}
=
\Pi_t\otimes
\left(
\overline{V_{k+n+1}^{(j_n)}\otimes I}[\rho_{\mathrm{in}}]
\right)_{\mu\mu}^{\mathrm{Pauli}}.
}
\]
Under the same boundary-first ordering and the matched occurrence embeddings of S.IV.5(ii), show that this block agrees with the S.V.2(ii) update:
\[
\boxed{
\begin{aligned}
\left(
\overline{\mathcal D_{j_n}\otimes I}
[E_{tt}^{\Lambda}\otimes\rho_{\mathrm{in}}]
\right)_{\mu\mu}
&=\rho_{L-1|(j_n,\mu)}^{q,1}\\
&=\overline{I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}}
\left[\left(\rho_{L|j_n}^{q,1}\right)_{\mu\mu}\right].
\end{aligned}
}
\]
Thus the selected block has the rank-one local boundary corner and the corresponding conditional operator on the remaining factors.

Show that the complete operator in the first equality has the same trace and rank as \(\rho_{\mathrm{in}}\). Show also that its separability across the new register and the remaining factors is equivalent to the separability of \(\overline{V_{k+n+1}^{(j_n)}\otimes I}[\rho_{\mathrm{in}}]\) across the measured boundary and those factors, with the fixed factor \(\Pi_t\) suppressed. This identifies the entanglement carried into the branch register by the complete unitary step.

**(iv) The selected branch, the incident carrier, and its defect type**

For the selected branch \(j_{n+1}=(j_n,\mu)\), the conditional joint operator is \(\rho_{L-1|j_{n+1}}^{q,1}\) of S.V.2(ii). The zero-event projector is \(\mathsf P_{j_{n+1}}^J(0)\) of S.III.2(i), used in S.V.2(iii) to define the incident contribution \(\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}\). The defect-type projectors are \(\mathsf P_c^{\mathrm{rec}}\) of S.IV.4(i), represented on carrier \(a=1\) as \(\mathsf P_{q,1,c}^{j_{n+1}}\) in (i). Branch selection, zero-event incidence, and defect-type selection are evaluated on this same propagated density operator.

On the incoming type support \(\operatorname{Ran}\mathsf P_{q,1,c}^{j_n}\), the positive operator-valued measure is the four-operator family
\(\{\mathsf P_{q,1,c}^{j_n}(\overline{(V_{k+n+1}^{(j_n)})^\dagger}[\Pi_\mu]\otimes I)\mathsf P_{q,1,c}^{j_n}:\mu\in\Lambda\}\).
Here a positive operator-valued measure means positive effects whose sum is the identity on that support. In the incoming ordering of (iii), with each type projector extended by the identity on the remaining history register, show that
\[
\boxed{
\begin{aligned}
0\ \leq\ 
\mathsf P_{q,1,c}^{j_n}
\left(\overline{(V_{k+n+1}^{(j_n)})^\dagger}[\Pi_\mu]\otimes I\right)
\mathsf P_{q,1,c}^{j_n}
&\ \leq\ \mathsf P_{q,1,c}^{j_n},\\
\sum_{\mu\in\Lambda}
\mathsf P_{q,1,c}^{j_n}
\left(\overline{(V_{k+n+1}^{(j_n)})^\dagger}[\Pi_\mu]\otimes I\right)
\mathsf P_{q,1,c}^{j_n}
&=\mathsf P_{q,1,c}^{j_n}.
\end{aligned}
}
\]
Here the identity beside the boundary projector acts on all remaining factors of (iii). The completeness of these effects is on the represented type support. Their form follows from the blank-register component \(\mathscr K_\mu^\dagger\Pi_\mu V_{k+n+1}^{(j_n)}\) of S.V.0(i).

For \(j_{n+1}=(j_n,\mu)\), retain the complete S.V.2 update
\[
\rho_{L-1|j_{n+1}}^{q,1}
=
\overline{I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}}
\left[\left(\rho_{L|j_n}^{q,1}\right)_{\mu\mu}\right].
\]
The incident operator \(\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}\) is the zero-event compression of S.V.2(iii). Define its contribution in source type \(c\) by
\[
\boxed{
\begin{aligned}
\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}
:={}&
\left(I_{\Lambda^{L-1}}\otimes\mathsf P_{q,1,c}^{j_{n+1}}\right)
\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}\\
&\cdot
\left(I_{\Lambda^{L-1}}\otimes\mathsf P_{q,1,c}^{j_{n+1}}\right).
\end{aligned}
}
\]

**Theorem — Branch and type contributions are obtained from the same propagated density operator.**

Show that these operators are positive and satisfy
\[
\boxed{
\begin{aligned}
\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}\ne0
&\quad\Longleftrightarrow\quad
\operatorname{Tr}\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}>0,\\
\sum_c\operatorname{Tr}\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}
&=\operatorname{Tr}\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}.
\end{aligned}
}
\]
Show that the incident contribution has definite type \(c\) precisely when
\[
\boxed{
\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}
=\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}\ne0.
}
\]
The branch label \(\mu\) and the type label \(c\) describe different parts of this comparison. Type contributions are evaluated within the selected branch; the local history remains \(j_{n+1}\). The full type decomposition retains the cross terms as in S.V.2(vi).

**(v) The measured carrier determines the conditional partner description**

The **partner** is source carrier \(a=2\), whose represented operator algebra is \(\mathcal B_{q,2}^{j_{n+1}}\) from (i). It can remain nonlocal when source carrier \(a=1\) becomes incident and the local frame selects \(j_{n+1}=(j_n,\mu)\). The selected incident joint operator is \(\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}\), defined using \(\mathsf P_{j_{n+1}}^J(0)\) in S.V.2(iii). Its restriction to the partner algebra means the unique density operator \(\rho_{\mathrm{partner},L-1|j_{n+1}}^{q}\) reproducing all expectations of \(B_{q,2}^{j_{n+1}}\in\mathcal B_{q,2}^{j_{n+1}}\). The trace identity below gives this restriction and retains the source correlations present in the selected joint operator.

For \(B\in B(\mathcal F_\ell^{(1)})\), let its represented second-occurrence observable be
\[
\begin{aligned}
B_{q,2}^{j_{n+1}}
:=
\overline U^{(\ell\to j_{n+1})}
\left[
\Phi_\ell^{(m)}
\left(I\otimes B\otimes I^{\otimes(m-2)}\right)
\left(\Phi_\ell^{(m)}\right)^\dagger
\right]
\in\mathcal B_{q,2}^{j_{n+1}}.
\end{aligned}
\]
The conditional partner density operator
\[
\rho_{\mathrm{partner},L-1|j_{n+1}}^{q}
\in B(\mathcal F_\ell^{(1)})
\]
is the unique positive operator satisfying
\[
\boxed{
\operatorname{Tr}\!\left(
\rho_{\mathrm{partner},L-1|j_{n+1}}^{q}B
\right)
=
\operatorname{Tr}\!\left[
\rho_{L-1|j_{n+1}}^{q,1,\mathrm{inc}}
\left(I_{\Lambda^{L-1}}\otimes B_{q,2}^{j_{n+1}}\right)
\right].
}
\]

**Theorem — The partner expectation follows from the earlier joint source information.**

Show that the same value is
\[
\boxed{
\begin{aligned}
&\operatorname{Tr}\!\left(
\rho_{\mathrm{partner},L-1|j_{n+1}}^{q}B
\right)\\
&=\operatorname{Tr}\!\left[
\left(\rho_{L|j_n}^{q,1}\right)_{\mu\mu}
\overline{\left(I_{\Lambda^{L-1}}\otimes U_{k+n}^{(j_n,\mu)}\right)^\dagger}
\left[
\mathsf P_{j_{n+1}}^J(0)
\left(I_{\Lambda^{L-1}}\otimes B_{q,2}^{j_{n+1}}\right)
\mathsf P_{j_{n+1}}^J(0)
\right]
\right].
\end{aligned}
}
\]
For a type-resolved contribution, the unique positive partner operator \(\rho_{\mathrm{partner},L-1|j_{n+1}}^{q,c}\in B(\mathcal F_\ell^{(1)})\) satisfies the explicit identity
\[
\boxed{
\operatorname{Tr}\!\left(
\rho_{\mathrm{partner},L-1|j_{n+1}}^{q,c}B
\right)
=\operatorname{Tr}\!\left[
\rho_{L-1|j_{n+1};c}^{q,1,\mathrm{inc}}
\left(I_{\Lambda^{L-1}}\otimes B_{q,2}^{j_{n+1}}\right)
\right].
}
\]

For the boundary and remaining-factor representation in (iii), show that the four conditional remaining-factor operators satisfy
\[
\boxed{
\sum_{\mu\in\Lambda}
\left(
\overline{V_{k+n+1}^{(j_n)}\otimes I}[\rho_{\mathrm{in}}]
\right)_{\mu\mu}^{\mathrm{Pauli}}
=\operatorname{Tr}_{B(\mathbb C^2)}\rho_{\mathrm{in}}.
}
\]
The partial trace here denotes the remaining-factor density operator derived by observable agreement in S.V.1. Each selected branch can give a different conditional partner description, while the complete four-outcome sum recovers that remaining-factor operator.

**(vi) Every later local history retains the measured condition**

Once \(\mu\) is part of the definite local history, later carrier propagation and later measurements are computed from the joint operator conditioned by that prefix. The earlier unresolved operator cannot be substituted for this conditioned operator when the partner's information arrives later.

For a later continuation
\[
\zeta=(\zeta_1,\ldots,\zeta_r)\in\Lambda^r,
\qquad 1\leq r\leq L-1,
\]
write
\[
j_{n+1+s}=(j_n,\mu,\zeta_1,\ldots,\zeta_s),
\qquad 0\leq s\leq r.
\]

**Theorem — Later conditional operators extend the measured branch.**

Show that
\[
\boxed{
\begin{aligned}
\rho_{L-1-r|j_{n+1+r}}^{q,1}
=\overline{\,
I_{\Lambda^{L-1-r}}\otimes
\left(
U_{k+n+r}^{(j_{n+r},\zeta_r)}\cdots
U_{k+n+1}^{(j_{n+1},\zeta_1)}
U_{k+n}^{(j_n,\mu)}
\right)\,}
\left[
\left(\rho_{L|j_n}^{q,1}\right)_{(\mu,\zeta),(\mu,\zeta)}
\right].
\end{aligned}
}
\]
In the common record representation, show also that
\[
\boxed{
\begin{aligned}
&(E_{\nu\nu}^{\Lambda}\otimes I)
\left(E_{\mu\mu}^{\Lambda}\otimes\rho_{L-1|j_{n+1}}^{q,1}\right)
(E_{\nu\nu}^{\Lambda}\otimes I)\\
&\qquad=
\begin{cases}
E_{\mu\mu}^{\Lambda}\otimes\rho_{L-1|j_{n+1}}^{q,1},&\nu=\mu,\\
0,&\nu\ne\mu.
\end{cases}
\end{aligned}
}
\]
Here \(I\) acts on the remaining history and represented operator factors. Thus a different value at the already measured position has zero support in this conditional description.

At a later arrival, apply the zero-event projector of S.V.2(iii) and the observable identity of S.V.2(iv) to this same continued joint operator and its second-occurrence restriction. The same statement applies when an additional carrier brings information about an observable of the second occurrence, using that carrier's represented algebra and propagation from S.V.2. The later contributions are therefore determined by the source correlation and the entire measured prefix, while all four branches and their cross terms remain in the complete closed description of (iii).

**(vii) The POVM of the forward refinement and its definite local records**

The forward step
\[
j\in\Lambda^k\quad\longrightarrow\quad
j'=(j,\mu)\in\Lambda^{k+1},
\qquad \mu\in\Lambda=\{t,x,y,z\},
\]
appends the Pauli symbol \(\mu\) to the local history and gives the conditional density operator \(\rho_{\mu|P}\) defined in b).

This subsection shows that the four branch components \(B_\mu\) of the closed dilation in S.V.0(i) form a Kraus-complete family and therefore determine a positive operator-valued measure; that their probabilities agree with the future-state weights \(p_{\ell|j}\) of S.III.1; and that the same complete unitary evolution \(\overline{\mathcal D_j\otimes I}\) of S.V.3(iii) gives the definite local records and conditional correlations of S.V.3(v–vi). Here the identity acts on any retained factors specified in S.V.3(iii).

**(a) The one-step boundary refinement supplies a POVM.**

The four components of the closed dilation of S.V.0(i) describe the four children \((j,\mu)\) of the parent \(j\). This subitem identifies their Kraus operators and proves that the associated effects satisfy the definition of a POVM on the incoming boundary space \(B(\mathbb C^2)\).

**Definition — A finite positive operator-valued measure.**

A POVM on a finite-dimensional Hilbert space, with outcome labels \(\mu\in\Lambda\), is a family of positive operators whose sum is the identity. Thus its effects satisfy
\[
\mathsf E_\mu\geq0,
\qquad \sum_{\mu\in\Lambda}\mathsf E_\mu=I.
\]
For \(A\subseteq\Lambda\), the corresponding operator-valued measure is
\[
\mathsf E(A):=\sum_{\mu\in A}\mathsf E_\mu.
\]
On a subspace \(\operatorname{Ran}P\), the identity is its orthogonal projector \(P\).

**The Kraus components of the boundary step.**

The incoming boundary space and its operator algebra are
\[
B(\mathbb C^2)\cong\mathbb C^4,
\qquad B(B(\mathbb C^2))\cong M_4(\mathbb C).
\]
The unitary direction \(V_{k+1}^{(j)}\in U(B(\mathbb C^2))\) is the one supplied for this forward step in S.II.2(iii).

The Pauli actions \(\mathscr K_\mu\) and Pauli-line projectors \(\Pi_\mu\) are those of S.II.2(ii) and S.V.0(i):
\[
\mathscr K_\mu[X]=\sigma_\mu X,
\qquad \Pi_\mu=\frac12|\sigma_\mu)(\sigma_\mu|.
\]
They satisfy
\[
\mathscr K_\mu^\dagger\mathscr K_\mu=I_4,
\qquad \Pi_\mu\Pi_\nu=\delta_{\mu\nu}\Pi_\mu,
\qquad \sum_{\mu\in\Lambda}\Pi_\mu=I_4.
\]

Write \(\mathcal D_j\) for the closed step of S.V.0(i) at this parent, with no preceding continuation. Its component from the blank register label \(t\) to the child label \(\mu\) is
\[
\boxed{
B_\mu:=(\mathcal D_j)_{\mu t}
=\mathscr K_\mu^\dagger\circ\Pi_\mu\circ V_{k+1}^{(j)}.
}
\]
These \(B_\mu\in B(B(\mathbb C^2))\) are the Kraus operators of the boundary refinement.

**Theorem — The four boundary components are Kraus complete and their effects form a POVM.**

Show that each incoming effect is
\[
\boxed{
\begin{aligned}
\mathsf E_{\mu,I_4}
&:=B_\mu^\dagger B_\mu\\
&=\left(V_{k+1}^{(j)}\right)^\dagger\circ\Pi_\mu\circ V_{k+1}^{(j)}\\
&=\overline{\left(V_{k+1}^{(j)}\right)^\dagger}[\Pi_\mu].
\end{aligned}
}
\]
This equation expresses the outgoing Pauli projector \(\Pi_\mu\) as an effect on the incoming boundary. The adjoint appears on the left because this is the incoming effect of the forward Kraus component.

Using the Pauli resolution above, show that
\[
\boxed{
\sum_{\mu\in\Lambda}B_\mu^\dagger B_\mu
=\left(V_{k+1}^{(j)}\right)^\dagger\circ
\left(\sum_{\mu\in\Lambda}\Pi_\mu\right)\circ V_{k+1}^{(j)}
=I_4.
}
\]
Thus the boundary refinement is Kraus complete. Moreover,
\[
\boxed{
\mathsf E_{\mu,I_4}\geq0,
\qquad \sum_{\mu\in\Lambda}\mathsf E_{\mu,I_4}=I_4.
}
\]
Consequently, these four effects form a POVM. In this uncompressed boundary case they also satisfy
\[
\mathsf E_{\mu,I_4}\mathsf E_{\nu,I_4}
=\delta_{\mu\nu}\mathsf E_{\mu,I_4},
\]
so this particular POVM is projection-valued.

When the remaining factors of S.V.3(iii) are retained, the Kraus operators are explicitly \(B_\mu\otimes I\). On the incoming defect-type support \(P\) of S.V.3(iv), their effects are
\[
\boxed{
\begin{aligned}
\mathsf E_{\mu,P}
&=P\bigl((B_\mu^\dagger B_\mu)\otimes I\bigr)P\\
&=\bigl((B_\mu\otimes I)P\bigr)^\dagger
\bigl((B_\mu\otimes I)P\bigr).
\end{aligned}
}
\]
Their positivity and completeness give
\[
0\leq\mathsf E_{\mu,P}\leq P,
\qquad \sum_{\mu\in\Lambda}\mathsf E_{\mu,P}=P.
\]
This recovers the supported POVM already established in S.V.3(iv).

**(b) The POVM weights agree with the existing conditional and future-state weights.**

The purpose of this subitem is to derive the probabilities from the effects in a) and check their agreement with the existing density-operator construction. Normalization is performed only when passing from a weighted contribution to its conditional density operator.

For the complete incoming contribution, \(P=I\). For its contribution in defect type \(c\), \(P\) is the represented orthogonal projector \(\mathsf P_{q,1,c}^{j}\) of S.V.3(iv), with the retained-factor extension specified there. For every nonzero contribution \(P\rho_{\mathrm{in}}P\), define
\[
w_P:=\operatorname{Tr}(P\rho_{\mathrm{in}}P),
\qquad \rho_P:=\frac{P\rho_{\mathrm{in}}P}{w_P}.
\]
Positivity gives \(w_P>0\), and \(\rho_P\) is a density operator on \(\operatorname{Ran}P\). Here \(\rho_{\mathrm{in}}\) is the actual incoming restriction of S.V.3(iii). The displayed identity extension is suppressed only when no remaining factor is retained.

Define
\[
\boxed{
p_{\mu|P}:=\operatorname{Tr}\!\left[
(B_\mu\otimes I)\rho_P(B_\mu\otimes I)^\dagger
\right].
}
\]
Show that these weights are precisely the evaluations of the POVM effects:
\[
\boxed{
p_{\mu|P}=\operatorname{Tr}(\rho_P\mathsf E_{\mu,P})
=\frac{\operatorname{Tr}(\rho_{\mathrm{in}}\mathsf E_{\mu,P})}{w_P}.
}
\]
Cyclicity of the trace proves these equalities. Positivity and completeness in a) then give
\[
\boxed{
p_{\mu|P}\in\mathbb R_{\geq0},
\qquad \sum_{\mu\in\Lambda}p_{\mu|P}=1.
}
\]
For a pure incoming density operator \(\rho_P=|A)(A|\), with \((A|A)=1\), this becomes the squared-norm expression
\[
\boxed{p_{\mu|P}=\|(B_\mu\otimes I)|A)\|^2.}
\]

For \(p_{\mu|P}>0\), the conditional density operator is
\[
\boxed{
\rho_{\mu|P}:=
\frac{(B_\mu\otimes I)\rho_P(B_\mu\otimes I)^\dagger}{p_{\mu|P}}.
}
\]
Show that
\[
\rho_{\mu|P}\geq0,
\qquad \operatorname{Tr}\rho_{\mu|P}=1,
\qquad (\Pi_t\otimes I)\rho_{\mu|P}(\Pi_t\otimes I)=\rho_{\mu|P}.
\]
If \(p_{\mu|P}=0\), positivity instead gives
\[
(B_\mu\otimes I)\rho_P(B_\mu\otimes I)^\dagger=0.
\]
These are conditional weights of the indicated incoming contribution. Source or defect-type conditioning remains part of their meaning.

For the complete future state, the existing weights are
\[
p_{\ell|j}=\omega_{\Delta k|j}^{\mathrm{glob}}
\!\left(\iota_j(E_{\ell\ell}^{J})\right),
\qquad \ell=(j,\eta)\in J_{\Delta k|j},
\]
as defined in S.III.1. Using the same closed refinement and compatible completion in S.III.1 and S.V.0, show that
\[
\boxed{
\begin{aligned}
p_{(j,\eta)|j}
&=\operatorname{Tr}\Omega_{\Delta k|j;\eta\eta}\\
&=\operatorname{Tr}(B_{\eta|j}\Pi_t B_{\eta|j}^\dagger)\\
&=\left(\rho_{\Delta k|j}^{\mathrm{coh}}\right)_{\eta\eta}.
\end{aligned}
}
\]
Here \(\Omega_{\Delta k|j;\eta\eta}\) and \(\rho_{\Delta k|j}^{\mathrm{coh}}\) are the block and coherent record operator of S.V.0(iii–iv). The equality with S.III.1 follows by evaluating the same closed state on the corresponding record projection.

The normalization is the one already established in S.V.0(i):
\[
\Pi_t=\frac12|I_2)(I_2|,
\qquad \operatorname{Tr}\Pi_t=1.
\]
Accordingly,
\[
\operatorname{Tr}(B_{\eta|j}\Pi_t B_{\eta|j}^\dagger)
=\left\|B_{\eta|j}\!\left[\frac{I_2}{\sqrt2}\right]\right\|_{\mathrm{HS}}^2.
\]
Show also that later refinement preserves each earlier prefix weight:
\[
\boxed{
\sum_{\zeta\in\Lambda^r}p_{(j,\eta,\zeta)|j}=p_{(j,\eta)|j}.
}
\]
This follows by factoring the extended word components through \(B_{\eta|j}\) and applying completeness from S.V.0(ii) to the suffix components.

Thus the POVM probabilities agree with the existing future-state weights and their conditional refinements. The coherent operator retains its off-diagonal entries; S.III.1 obtains the diagonal record restriction from those same weights.

**(c) The same unitary evolution gives definite local records and their conditional correlations.**

The complete output operator in S.V.3(iii) contains every branch and cross term. Its normalized version for incoming density operator \(\rho_P\) is denoted by
\[
\boxed{
\begin{aligned}
\Omega_P
&:=\overline{\mathcal D_j\otimes I}[E_{tt}^{\Lambda}\otimes\rho_P]\\
&=\sum_{\mu,\nu\in\Lambda}E_{\mu\nu}^{\Lambda}\otimes
(B_\mu\otimes I)\rho_P(B_\nu\otimes I)^\dagger.
\end{aligned}
}
\]
This subitem compares that complete unitary output with the definite record of each child local frame.

**Definition — A frame-relative measurement record.**

For a child local frame \(j'=(j,\mu)\), the measurement record at this step is its definite next symbol \(\mu\). For a contribution with \(p_{\mu|P}>0\), its conditional density operator, including the represented remaining factors, is
\[
E_{\mu\mu}^{\Lambda}\otimes\rho_{\mu|P}.
\]
The conditional partner description is the restriction of this same operator specified in S.V.3(v). Carrier incidence is determined separately by the zero-event compression of S.V.2(iii), using \(\mathsf P_{j'}^{J}(0)\) of S.III.2(i), as in S.V.3(iv).

**Theorem — Unitary refinement, definite records, and the Born weights are compatible at every finite stage.**

Show that \(\Omega_P\) has the same trace and rank as \(\rho_P\), and that its diagonal branch blocks satisfy
\[
\boxed{(\Omega_P)_{\mu\mu}=p_{\mu|P}\rho_{\mu|P}}
\]
whenever \(p_{\mu|P}>0\), with zero block when \(p_{\mu|P}=0\).

Show that each nonzero conditional record has exactly its stated symbol:
\[
\boxed{
\begin{aligned}
&(E_{\nu\nu}^{\Lambda}\otimes I)
(E_{\mu\mu}^{\Lambda}\otimes\rho_{\mu|P})
(E_{\nu\nu}^{\Lambda}\otimes I)\\
&\qquad=\begin{cases}
E_{\mu\mu}^{\Lambda}\otimes\rho_{\mu|P},&\nu=\mu,\\
0,&\nu\ne\mu.
\end{cases}
\end{aligned}
}
\]
By S.V.3(vi), every later continuation retains that symbol at the measured position and propagates the partner information from the corresponding conditional operator.

These statements hold inductively: S.V.0(iii) supplies the initial operator \(\Omega_{0|j}=\Pi_t\) and its exact next-step block identity; a) supplies the POVM at each step; b) supplies its weights and consistent prefix probabilities; and S.V.3(vi) supplies persistence of the recorded condition.

The measurement problem addressed here is therefore the compatibility of complete unitary evolution with definite frame-relative records and their probabilities and correlations. The complete operator retains all four branches and their coherences. Each child local frame has its own definite next symbol, and its subsequent conditional description follows from that same operator.

[Lean: boundary POVM and conditional probabilities](../../SolutionExtensions/PartVMeasurementPOVM.lean) · [Lean: the generated Part III state and definite records](../../SolutionExtensions/PartVMeasurementRecordState.lean)

### S.V.4. Change of the event observables under one forward step

The local frame advances from \(j\in\Lambda^k\) to \(j'=(j,\mu)\in\Lambda^{k+1}\), where \(\Lambda=\{t,x,y,z\}\) and \(\mu\in\Lambda\). This section expresses the change of the regional type counts at every relative event coordinate using the joint density operator, the event projectors of S.III.2(i), and the same branch comparison used in S.V.2(ii).

Let \(j=(j_1,\ldots,j_k)\in\Lambda^k\) be the path sequence of the local frame. The depth \(k\) counts the steps from the root. For a comparison beginning at depth \(k_0\) and ending at depth \(k_0+\Delta k\), the current depth after \(r\) steps is \(k=k_0+r\). The remaining length is \(L=\Delta k-r\).

For \(L\ge1\), write the remaining symbols as \((\mu,\eta)\in\Lambda^L\), with \(\eta\in\Lambda^{L-1}\). Conditioning on branch \(\mu\) extends the current path sequence to \(j'=(j,\mu)\) and leaves \(L-1\) symbols. The completed path sequence is
\[
(j,\mu,\eta)=(j',\eta)\in\Lambda^{k+L}.
\]
Thus \(L-1\) counts the forward steps still represented after the local frame has advanced once.

The integer \(N\in\mathbb N\) is a common finite comparison grade containing all retained occurrence representations on both sides of this step. As in Part I,
\[
\mathcal H_N=\operatorname{Ran}P_N\cong\mathbb C^{2^N},
\qquad
\operatorname{rank}P_N=2^N,
\qquad
\dim B(\mathcal H_N)=4^N.
\]
Here \(N\) specifies the common operator representation, whereas \(L\) specifies the remaining continuation length. Write
\[
\boldsymbol\rho_{L|j}
\in B\!\left(\ell^2(\Lambda^L)\otimes B(\mathcal H_N)\right)
\]
for the joint density operator obtained by S.V.1 on the retained history and occurrence factors of S.V.0–S.V.3. The operator retains their joint correlations.

#### (i) The regional count of an orthogonal defect type

The orthogonal defect-type projectors \(\mathsf P_c^{\mathrm{rec}}(\ell)\) of Part IV determine how many represented occurrences have type \(c\). Their event coordinates \(x_{\ell|j}\in\mathbb R^4_{|j}\) determine which contributions belong to a given event region \(M\subseteq\mathbb R^4_{|j}\).

For a history block \(\ell\), use the ordered occurrence representation of S.IV.4(i) and S.V.3(i). If that representation contains \(m_\ell\) occurrences, define
\[
\widehat N_{\ell,c}
=
\sum_{a=1}^{m_\ell}
I^{\otimes(a-1)}
\otimes\mathsf P_c^{\mathrm{rec}}(\ell)
\otimes I^{\otimes(m_\ell-a)}
\in B(\mathcal F_\ell^{(m_\ell)}).
\]
Show that, on every joint type projection,
\[
\widehat N_{\ell,c}
\left(\bigotimes_{a=1}^{m_\ell}
\mathsf P_{c_a}^{\mathrm{rec}}(\ell)\right)
=
\left(\sum_{a=1}^{m_\ell}\delta_{c,c_a}\right)
\left(\bigotimes_{a=1}^{m_\ell}
\mathsf P_{c_a}^{\mathrm{rec}}(\ell)\right).
\]
Thus this operator counts the occurrences of type \(c\).

The inclusion \(\Phi_\ell^{(m_\ell)}:\mathcal F_\ell^{(m_\ell)}\to B(\mathcal H_N)\) of S.V.3(i) represents the occurrence space in the common operator space, with \(\left(\Phi_\ell^{(m_\ell)}\right)^\dagger\circ\Phi_\ell^{(m_\ell)}=I_{\mathcal F_\ell^{(m_\ell)}}\). An operator \(A\in B(\mathcal F_\ell^{(m_\ell)})\) is represented there by \(\Phi_\ell^{(m_\ell)}\circ A\circ\left(\Phi_\ell^{(m_\ell)}\right)^\dagger\), extended by zero off the inclusion's range.

Express the count in the local frame by
\[
\widehat N_{\ell,c|j}
=
\overline U^{(\ell\to j)}
\left[
\Phi_\ell^{(m_\ell)}
\circ\widehat N_{\ell,c}
\circ\left(\Phi_\ell^{(m_\ell)}\right)^\dagger
\right]
\in B(B(\mathcal H_N)).
\]
For \(M\subseteq\mathbb R^4_{|j}\), define the regional count operator for type \(c\), relative to \(j\), by
\[
\mathsf N_{c|j}^{J;L}(M)
=
\sum_{\substack{\eta\in\Lambda^L\\
x_{(j,\eta)|j}\in M}}
E_{\eta\eta}^{\Lambda^L}
\otimes\widehat N_{(j,\eta),c|j}.
\]
Its value in the joint density operator is
\[
\mathbb N_{c|j}^{L}(M;\boldsymbol\rho)
:=
\operatorname{Tr}
\left[
\boldsymbol\rho_{L|j}
\mathsf N_{c|j}^{J;L}(M)
\right].
\]
Show that this quantity is nonnegative and additive on disjoint event regions. The pointwise count uses \(M=\{x\}\). In particular, \(x=0=(0,0,0,0)\) uses the zero-event projector of S.III.2(i) and S.V.2(iii).

#### (ii) The snapshot relative to the local frame

Metric, curvature and temporal direction are different quantities, but their components are represented in the same forward-record algebra. A single notation therefore allows their event reduction to be stated once. Denote any one of these record operators by \(\mathsf O_{|j}^{J;L}\), and its coefficient on the leaf projection \(E_{\ell\ell}^J\) by \(O_{\ell|j}\). The coefficient can be a metric component \(g_{\alpha\beta;\ell|j}\) of S.III.3(ii), a marginal-curvature component \(\mathcal R_{\alpha;\ell|j}^{\nu\kappa}\) of S.III.2(iv), a temporal-direction component \(e^\alpha{}_{t;\ell|j}\) of S.III.3, or a matrix coefficient of the represented holonomy \(\operatorname{Hol}_{\nu\kappa}(e_{\ell|j})=\widetilde{\overline W}_{\ell|j}^{\nu\kappa}\) of S.III.3(iii).

In each application, the chosen quantity and its component indices are fixed. Its record operator belongs to the algebra \(\mathcal D(J_{L|j})\) of S.III.1:
\[
\mathsf O_{|j}^{J;L}
=
\sum_{\ell\in J_{L|j}}
O_{\ell|j}E_{\ell\ell}^{J}.
\]
The event projector is a sum of the same mutually orthogonal leaf projections. Show that this gives, for every region \(M\),
\[
\mathsf P_j^J(M)\mathsf O_{|j}^{J;L}
=
\mathsf O_{|j}^{J;L}\mathsf P_j^J(M)
=
\sum_{\substack{\ell\in J_{L|j}\\x_{\ell|j}\in M}}
O_{\ell|j}E_{\ell\ell}^{J}.
\]
Consequently, show by linearity of the trace that
\[
\begin{aligned}
&\operatorname{Tr}\left[
\boldsymbol\rho_{L|j}
\left(\mathsf P_j^J(M)\mathsf O_{|j}^{J;L}\otimes I\right)
\right]\\
&\quad=
\sum_{\substack{\ell\in J_{L|j}\\x_{\ell|j}\in M}}
O_{\ell|j}\,
\operatorname{Tr}\left[
\boldsymbol\rho_{L|j}(E_{\ell\ell}^J\otimes I)
\right].
\end{aligned}
\]
The same event-selection and trace formula therefore applies to each of the specified quantities. Self-adjoint record operators give observable values; the identity also retains complex operator components without taking a real part, as required in S.III.2(iv).
At an event with positive event weight, its reduced value is
\[
O_{|j}^{\mathrm{red}}(x)
=
\frac{
\operatorname{Tr}
\left[
\boldsymbol\rho_{L|j}
\left(
\mathsf P_j^J(\{x\})
\mathsf O_{|j}^{J;L}\otimes I
\right)
\right]
}{
\operatorname{Tr}
\left[
\boldsymbol\rho_{L|j}
\left(\mathsf P_j^J(\{x\})\otimes I\right)
\right]
}.
\]
Show that this reproduces the reduced curvature of S.III.2(vi) when
\[
\mathsf O_{|j}^{J;L}
=
\mathsf R_{\alpha|j}^{J,\nu\kappa;L}.
\]

**Definition — The snapshot relative to \(j\).** At the represented horizon \(L\), the snapshot consists of the functions \(x\mapsto O_{|j}^{\mathrm{red}}(x)\) for the geometric components specified above, together with the regional count measures \(M\mapsto\mathbb N_{c|j}^{L}(M;\boldsymbol\rho)\) for the represented types \(c\). The geometric functions are specified at events of positive event weight, as in S.III.2(vi). The joint density operator remains the source of these quantities and of the correlations needed in the next refinement.

#### (iii) The change associated with the selected forward branch

Selecting the first symbol \(\mu\) leaves the suffix \(\eta\in\Lambda^{L-1}\). Accordingly, \((\boldsymbol\rho_{L|j})_{\mu\mu}\) acts on \(\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N)\). The recurrence of S.V.2(ii) expresses this block in the next local frame \(j'=(j,\mu)\):
\[
\boldsymbol\rho_{L-1|j'}
=
\overline{
I_{\Lambda^{L-1}}\otimes U_k^{(j,\mu)}
}
\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\right].
\]
The full continuation has length \(k+L\) before and after this reindexing. Its event coordinates and count observables are evaluated relative to the indicated local frame on each side.

For every type \(c\) and event region \(M\), show that
\[
\begin{aligned}
&\operatorname{Tr}
\left[
\boldsymbol\rho_{L-1|j'}
\mathsf N_{c|j'}^{J;L-1}(M)
\right]\\
&\quad-
\operatorname{Tr}
\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\left(\mathsf N_{c|j}^{J;L}(M)\right)_{\mu\mu}
\right]\\
&=
\operatorname{Tr}
\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\left(
\overline{
I_{\Lambda^{L-1}}\otimes
\left(U_k^{(j,\mu)}\right)^\dagger
}
\left[\mathsf N_{c|j'}^{J;L-1}(M)\right]
-
\left(\mathsf N_{c|j}^{J;L}(M)\right)_{\mu\mu}
\right)
\right].
\end{aligned}
\]
The incoming count in this identity is the block selected by \(\mu\), rather than the unconditional average over all four next symbols. The same coordinate tuple \(x\) denotes relative coordinates in each indicated frame; a claim that an individual contribution moves between two coordinates requires its event-space propagation relation.

Show also that
\[
\operatorname{Tr}\boldsymbol\rho_{L-1|j'}
=
\operatorname{Tr}(\boldsymbol\rho_{L|j})_{\mu\mu}.
\]
The count change retains the branch weight. Conditional mean values, when required, are obtained by dividing by this nonzero weight.

The same identity applies to the event-coordinate and momentum observables specified in Parts III and IV. After identifying the occurrence representations through \(\Phi_{-,\xi}\) and \(\Phi_{+,\eta}\) of S.IV.5(ii), show that its rank-one specialization is the \(\Delta_p\) identity of S.IV.5(v).

#### (iv) Tree-distance change of the particles selected at an event

A carrier density operator can contain several compatible particle histories. The event projector selects its contributions at a given event coordinate or region. The tree-distance observable measures the distance to those particle-history components.

For a carrier occurrence \(a\) of S.V.2, use the complete history representation at a common comparison grade \(N\geq k+1\). Its compatible history components are indexed by \(i\in\Lambda^N\). Write
\[
\mathsf E_{ii}^{(a|j)}
\]
for their orthogonal history projections expressed in the local frame \(j\). These are the represented Part I history-basis projections, with identity extension to the other factors of the joint operator. On this complete history representation,
\[
\mathsf E_{ii}^{(a|j)}\mathsf E_{rr}^{(a|j)}
=\delta_{ir}\mathsf E_{ii}^{(a|j)},
\qquad
\sum_i\mathsf E_{ii}^{(a|j)}=I.
\]

Using the existing frame comparison of S.V.2(ii), show that the representation of the same history component at \(j'=(j,\mu)\) satisfies
\[
\mathsf E_{ii}^{(a|j')}
=
\overline{U_k^{(j,\mu)}}
\left[\mathsf E_{ii}^{(a|j)}\right].
\]

**Definition — The particle’s tree-distance observable.** Using \(d_{\mathrm{edge}}\) from S.III.1, define
\[
\mathsf d_{a|j}
=
\sum_{i\in\Lambda^N}
d_{\mathrm{edge}}(j,i)\,
\mathsf E_{ii}^{(a|j)}.
\]
Its change, with both operators compared in the incoming frame, is
\[
\Delta_\mu\mathsf d_{a|j}
:=
\overline{\left(U_k^{(j,\mu)}\right)^\dagger}
\left[\mathsf d_{a|j'}\right]
-\mathsf d_{a|j}.
\]

**Theorem — Each particle’s tree distance changes by one unit.** Show that
\[
\Delta_\mu\mathsf d_{a|j}
=
\sum_{i\in\Lambda^N}
\left(
d_{\mathrm{edge}}(j',i)-d_{\mathrm{edge}}(j,i)
\right)
\mathsf E_{ii}^{(a|j)}.
\]
For every compatible history \(i\), prove
\[
d_{\mathrm{edge}}(j',i)-d_{\mathrm{edge}}(j,i)
\in\{-1,+1\}.
\]
Consequently, show
\[
\boxed{
\left(\Delta_\mu\mathsf d_{a|j}\right)^\dagger
=\Delta_\mu\mathsf d_{a|j},
\qquad
\left(\Delta_\mu\mathsf d_{a|j}\right)^2=I.
}
\]

**The event-selected particle contribution.** The incoming operator for the selected branch is
\[
\rho_-^{q,a}
=
\left(\rho_{L|j}^{q,a}\right)_{\mu\mu}.
\]
For an event region \(M\subseteq\mathbb R^4_{|j}\), write
\[
\mathsf P_-(M)
=
\left(\mathsf P_j^J(M)\right)_{\mu\mu},
\qquad
\rho_{-,M}^{q,a}
=
\mathsf P_-(M)\rho_-^{q,a}\mathsf P_-(M).
\]
The projectors include their identity extensions to the carrier factors, as in S.V.2.

Show that
\[
\boxed{
\operatorname{Tr}
\left[
\rho_{-,M}^{q,a}
\left(\Delta_\mu\mathsf d_{a|j}\right)^2
\right]
=
\operatorname{Tr}\rho_{-,M}^{q,a}.
}
\]
This holds for every occurrence \(a\), including \(M=\{x\}\) and the zero-event projector. The same identity holds with the represented Part IV type selection and regional count observables. The full joint density operator retains the correlations between particles.

Thus every represented particle contribution has tree-distance increment \(+1\) or \(-1\), including when several particles contribute at the same event. An ambiguous density operator can combine the two signs; its mean increment need not itself be \(+1\) or \(-1\).

#### (v) The count change throughout event space

The Pauli–Fourier construction of S.III.1 gives the event coordinates relative to the local history. For \(\alpha\in\Lambda\), it gives
\[
x_{(j,\eta)|j}^{\alpha}
=
\sum_{s\in\Lambda^L}
a_{s|j}^{\alpha}\widehat Q_L^{(s\cdot\eta)},
\qquad \eta\in\Lambda^L.
\]
At the next local history \(j'=(j,\mu)\), the remaining continuation has length \(L-1\), and the same construction gives
\[
x_{(j',\xi)|j'}^{\alpha}
=
\sum_{s\in\Lambda^{L-1}}
a_{s|j'}^{\alpha}\widehat Q_{L-1}^{(s\cdot\xi)},
\qquad \xi\in\Lambda^{L-1}.
\]
Here the coefficients \(a_{s|j}^{\alpha}\) and \(a_{s|j'}^{\alpha}\) are those of the established event observables in S.III.1. The regional count operators in (i) use their joint spectral projectors
\[
\mathsf P_j^J(M)=\mathbf 1_M(A_{k+L}^{(j)}),
\qquad
\mathsf P_{j'}^J(M)=\mathbf 1_M(A_{k+L}^{(j')}).
\]
Both event-observable families are represented at total grade \(k+L=(k+1)+(L-1)\), with the local histories and remaining horizons indicated above.

The change of the regional type count on the selected branch is
\[
\begin{aligned}
\Delta_\mu\mathbb N_{c|j}^{L}(M)
:={}&
\operatorname{Tr}\left[
\boldsymbol\rho_{L-1|j'}
\mathsf N_{c|j'}^{J;L-1}(M)
\right]\\
&-
\operatorname{Tr}\left[
(\boldsymbol\rho_{L|j})_{\mu\mu}
\left(\mathsf N_{c|j}^{J;L}(M)\right)_{\mu\mu}
\right].
\end{aligned}
\]
This is the outgoing count minus the incoming count in the same selected branch, with both density operators related by the recurrence displayed in (iii).

Show, for every type \(c\) and event region \(M\), that
\[
\Delta_\mu\mathbb N_{c|j}^{L}(M)
=
\sum_{x\in M}
\Delta_\mu\mathbb N_{c|j}^{L}(\{x\}),
\]
where only the finite union of the incoming and receiving event spectra contributes. Show, for disjoint regions \(M_1,M_2\), that
\[
\Delta_\mu\mathbb N_{c|j}^{L}(M_1\cup M_2)
=
\Delta_\mu\mathbb N_{c|j}^{L}(M_1)
+
\Delta_\mu\mathbb N_{c|j}^{L}(M_2).
\]
Thus one application of the branch recurrence determines the count change throughout the represented event space, including contributions that remain nonlocal and contributions incident with \(\mathsf P_{j'}^J(0)\).

The same full joint operator is used at every coordinate. Its restrictions to distinct regions are not propagated as independently supplied density operators. In particular, the two-carrier correlations of S.V.3 remain part of the operator used in (iii), while the zero-event compression is applied only to test incidence at the updated local frame.

### S.V.5. Interactions and pointwise type-count balance

The regional count operators of S.V.4(i) describe the represented particles of each orthogonal defect type. This section resolves their change under the forward step
\[
j\in\Lambda^k
\longrightarrow
j'=(j,\mu)\in\Lambda^{k+1},
\qquad
\Lambda=\{t,x,y,z\},
\]
into components of the actual unitary comparison. The components act on the joint density operator of S.V.0–S.V.3, including its correlations between compatible histories and represented particles.

An interaction associated with an event is evaluated using the event projector of S.III.2(i). Both sides of the comparison select the same event relative to the updated local frame \(j'\), as in S.IV.5(ii). The four possible values of \(\mu\) are the branches of the closed dilation; they do not specify the number of particles contributing at that event.

#### (i) The joint density operator and the event under consideration

The comparison uses the selected branch of the generated joint density operator, rather than independently supplied density operators for the contributing particles.

For \(L\geq1\), write
\[
\ell_\eta=(j,\mu,\eta)=(j',\eta),
\qquad
\eta\in\Lambda^{L-1}.
\]
Use the common comparison grade \(N\) of S.V.4 and put
\[
\mathcal K
=
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N),
\qquad
\mathcal H_N=\operatorname{Ran}P_N.
\]
The incoming and outgoing operators are
\[
\boldsymbol\rho_-
=
(\boldsymbol\rho_{L|j})_{\mu\mu},
\qquad
\boldsymbol\rho_+
=
\boldsymbol\rho_{L-1|j'}.
\]
The recurrence of S.V.2(ii) and S.V.4(iii) gives
\[
\mathcal U_\mu
=
I_{\Lambda^{L-1}}\otimes U_k^{(j,\mu)},
\qquad
\boldsymbol\rho_+
=
\overline{\mathcal U_\mu}[\boldsymbol\rho_-].
\]
Here \(\overline{\mathcal U_\mu}[A]=
\mathcal U_\mu\circ A\circ\mathcal U_\mu^\dagger\).

For an event region \(M\subseteq\mathbb R^4_{|j'}\), define
\[
f_M(\eta)
=
\begin{cases}
1,&x_{\ell_\eta|j'}\in M,\\
0,&x_{\ell_\eta|j'}\notin M.
\end{cases}
\]
The two representations of its event support are
\[
\mathsf P_\pm(M)
=
\sum_{\eta\in\Lambda^{L-1}}
f_M(\eta)\,
E_{\eta\eta}^{\Lambda^{L-1}}\otimes I,
\]
with the incoming and outgoing record identifications of S.IV.5(ii). Thus
\[
\mathsf P_+(M)=\mathsf P_{j'}^J(M)\otimes I,
\]
and \(\mathsf P_-(M)\) selects those same completed occurrences before their expression in \(j'\).

**Theorem — The comparison carries the same event-selected contribution.**

Show that
\[
\boxed{
\mathsf P_+(M)\circ\mathcal U_\mu
=
\mathcal U_\mu\circ\mathsf P_-(M).
}
\]
For
\[
\boldsymbol\rho_\pm^M
=
\mathsf P_\pm(M)\circ
\boldsymbol\rho_\pm\circ
\mathsf P_\pm(M),
\]
deduce
\[
\boxed{
\boldsymbol\rho_+^M
=
\overline{\mathcal U_\mu}[\boldsymbol\rho_-^M],
\qquad
\operatorname{Tr}\boldsymbol\rho_+^M
=
\operatorname{Tr}\boldsymbol\rho_-^M.
}
\]

The pointwise case is \(M=\{x\}\). For
\(0=(0,0,0,0)\) relative to \(j'\), it uses the zero-event projector
\(\mathsf P_{j'}^J(0)\) of S.V.2(iii).

The incoming support in this comparison uses \(x_{\ell_\eta|j'}\). The separate event projector formed from \(x_{\ell_\eta|j}\) occurs in the before-and-after snapshot comparison of S.V.4(iii); those two comparisons must remain distinguished.

#### (ii) The complete history and defect-type resolutions

The type multiplicities in the interaction balance come from the actual orthogonal projectors and occurrence inclusions of Part IV. They are not additional weights assigned to the unitary components.

For each \(\eta\), let \(m_\eta\) be the number of represented occurrence factors in the ordered occurrence construction for \(\ell_\eta\). This number may differ between completed histories. Let
\[
\mathcal C_{\pm,\eta}
\]
be the finite sets indexing the retained orthogonal type projectors in the incoming and outgoing ordered responses of S.IV.4(i) and S.IV.5(ii). Write those projectors as
\[
\mathsf P_{c,\pm}^{\mathrm{rec}}(\ell_\eta).
\]
The signs indicate evaluation in the respective incoming and outgoing representations of the same refinement.

Use the actual inclusions
\[
\Phi_{\pm,\eta}:
\mathcal F_{\ell_\eta,\pm}^{(m_\eta)}
\longrightarrow\mathcal K
\]
of S.IV.5(ii), including their history projections. Their domains are the retained ordered occurrence spaces of S.IV.4(i) and S.V.3(i).

For
\[
\mathbf c=(c_1,\ldots,c_{m_\eta})
\in\mathcal C_{\pm,\eta}^{m_\eta},
\]
define
\[
\mathsf P_{\pm,(\eta,\mathbf c)}
=
\Phi_{\pm,\eta}
\circ
\left(
\bigotimes_{a=1}^{m_\eta}
\mathsf P_{c_a,\pm}^{\mathrm{rec}}(\ell_\eta)
\right)
\circ
\Phi_{\pm,\eta}^\dagger.
\]
Complete these projections on \(\mathcal K\) by
\[
\mathsf P_{\pm,\perp}
=
I_{\mathcal K}
-
\sum_\eta
\Phi_{\pm,\eta}\circ\Phi_{\pm,\eta}^\dagger.
\]
The label \(\perp\) denotes the orthogonal complement of the actual occurrence inclusion. Its particle count is zero.

Let
\[
\Xi_\pm
=
\{\perp\}
\sqcup
\bigsqcup_{\eta\in\Lambda^{L-1}}
\left(\{\eta\}\times
\mathcal C_{\pm,\eta}^{m_\eta}\right).
\]

**Theorem — The actual occurrence inclusions give complete orthogonal resolutions.**

Show that
\[
\boxed{
\begin{aligned}
\mathsf P_{\pm,\xi}^\dagger&=\mathsf P_{\pm,\xi},\\
\mathsf P_{\pm,\xi}\circ\mathsf P_{\pm,\xi'}
&=\delta_{\xi\xi'}\mathsf P_{\pm,\xi},\\
\sum_{\xi\in\Xi_\pm}\mathsf P_{\pm,\xi}
&=I_{\mathcal K}.
\end{aligned}
}
\]

To select the same event region on the two sides, first write the unrestricted counts from S.V.4(i) as
\[
\begin{aligned}
\widehat{\mathsf N}_{-,c}
&=
\left(
\mathsf N_{c|j}^{J;L}(\mathbb R^4_{|j})
\right)_{\mu\mu},\\
\widehat{\mathsf N}_{+,c}
&=
\mathsf N_{c|j'}^{J;L-1}(\mathbb R^4_{|j'}).
\end{aligned}
\]
Define
\[
\mathsf N_{\pm,c}(M)
=
\mathsf P_\pm(M)
\circ\widehat{\mathsf N}_{\pm,c}
\circ\mathsf P_\pm(M).
\]

For \(\xi=(\eta,\mathbf c)\), put
\[
n_{\pm,c}(\xi;M)
=
f_M(\eta)\sum_{a=1}^{m_\eta}\delta_{c,c_a},
\qquad
n_{\pm,c}(\perp;M)=0.
\]
Show that the count operators have the derived spectral expressions
\[
\boxed{
\mathsf N_{\pm,c}(M)
=
\sum_{\xi\in\Xi_\pm}
n_{\pm,c}(\xi;M)\mathsf P_{\pm,\xi}.
}
\]
In particular, show that
\[
\operatorname{Tr}
\left[
\boldsymbol\rho_\pm\circ\mathsf N_{\pm,c}(M)
\right]
=
\operatorname{Tr}
\left[
\boldsymbol\rho_\pm^M
\circ\widehat{\mathsf N}_{\pm,c}
\right].
\]

For a derived composite type \(d\), use its actual projector
\(\mathsf Z_{\ell_\eta,d}^{(m_\eta)}\) of S.IV.4(ii) and its occurrence inclusion. Establish the corresponding count resolution on that composite representation. The count of a single represented composite is its type projector; several represented composite occurrences use the sum of their occurrence projectors, as in S.V.4(i).

#### (iii) The coherent pointwise interaction balance

The interaction components are the components of \(\mathcal U_\mu\) between the complete resolutions in (ii). Their contributions determine the type-count change without replacing the joint density operator by a diagonal mixture.

For \(\xi\in\Xi_-\) and \(\zeta\in\Xi_+\), define
\[
\mathcal U_{\mu;\zeta\xi}
=
\mathsf P_{+,\zeta}
\circ\mathcal U_\mu
\circ\mathsf P_{-,\xi}.
\]

**Theorem — The components reconstruct the comparison and every joint density block.**

Show that
\[
\mathcal U_\mu
=
\sum_{\zeta,\xi}\mathcal U_{\mu;\zeta\xi},
\]
and, for every \(\zeta,\zeta'\in\Xi_+\),
\[
\boxed{
\mathsf P_{+,\zeta}
\circ\boldsymbol\rho_+
\circ\mathsf P_{+,\zeta'}
=
\sum_{\xi,\xi'}
\mathcal U_{\mu;\zeta\xi}
\circ\boldsymbol\rho_-
\circ
\mathcal U_{\mu;\zeta'\xi'}^\dagger.
}
\]
Derive from unitarity that
\[
\boxed{
\sum_{\zeta\in\Xi_+}
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}
=
\delta_{\xi\xi'}\mathsf P_{-,\xi}.
}
\]

**Theorem — The type-count change is the sum of the multiplicity change and the coherent contribution.**

For every retained type \(c\) and event region \(M\), show that
\[
\boxed{
\begin{aligned}
&\overline{\mathcal U_\mu^\dagger}
[\mathsf N_{+,c}(M)]
-\mathsf N_{-,c}(M)\\
={}&
\sum_{\zeta,\xi}
\bigl(n_{+,c}(\zeta;M)-n_{-,c}(\xi;M)\bigr)
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi}\\
&+
\sum_\zeta n_{+,c}(\zeta;M)
\sum_{\xi\ne\xi'}
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}.
\end{aligned}
}
\]
Consequently, prove the pointwise or regional balance
\[
\boxed{
\begin{aligned}
&\operatorname{Tr}
[\boldsymbol\rho_+\mathsf N_{+,c}(M)]
-
\operatorname{Tr}
[\boldsymbol\rho_-\mathsf N_{-,c}(M)]\\
={}&
\sum_{\zeta,\xi}
\bigl(n_{+,c}(\zeta;M)-n_{-,c}(\xi;M)\bigr)
\operatorname{Tr}\!\left[
\boldsymbol\rho_-
\circ\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi}
\right]\\
&+
\sum_\zeta n_{+,c}(\zeta;M)
\sum_{\xi\ne\xi'}
\operatorname{Tr}\!\left[
\boldsymbol\rho_-
\circ\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}
\right].
\end{aligned}
}
\]

Show that every
\[
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi}
\]
is positive, and that, for each \(\zeta\),
\[
\left(
\sum_{\xi\ne\xi'}
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}
\right)^\dagger
=
\sum_{\xi\ne\xi'}
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}.
\]
Deduce that the trace pairing of this latter operator with
\(\boldsymbol\rho_-\) has imaginary part zero.

Also show that
\[
\sum_\zeta\sum_{\xi\ne\xi'}
\mathcal U_{\mu;\zeta\xi}^\dagger
\circ\mathcal U_{\mu;\zeta\xi'}
=0.
\]
The multiplicity-weighted coherent contribution in the displayed count balance remains part of the exact identity.

#### (iv) Conserved combinations and the action of the generators

A conserved combination must be identified from the actual components of the comparison. The count-change identity alone does not assert that every type count is conserved.

For real weights
\[
w_-:\Xi_-\to\mathbb R,
\qquad
w_+:\Xi_+\to\mathbb R,
\]
define the diagonal observables
\[
\mathsf O_-
=
\sum_\xi w_-(\xi)\mathsf P_{-,\xi},
\qquad
\mathsf O_+
=
\sum_\zeta w_+(\zeta)\mathsf P_{+,\zeta}.
\]

**Theorem — Conservation is equivalent to equality of the weights on every nonzero comparison component.**

Show that
\[
\boxed{
\overline{\mathcal U_\mu^\dagger}[\mathsf O_+]
=\mathsf O_-
\quad\Longleftrightarrow\quad
\bigl(w_+(\zeta)-w_-(\xi)\bigr)
\mathcal U_{\mu;\zeta\xi}=0
\quad\text{for all }\zeta,\xi.
}
\]

On the disjoint union
\[
(\{-\}\times\Xi_-)\sqcup(\{+\}\times\Xi_+),
\]
let \(\sim_\mu\) be the smallest equivalence relation containing
\[
(-,\xi)\sim_\mu(+,\zeta)
\qquad\text{whenever}\qquad
\mathcal U_{\mu;\zeta\xi}\ne0.
\]
Show that the conserved diagonal observables are exactly those for which the combined weight function
\[
w(-,\xi)=w_-(\xi),
\qquad
w(+,\zeta)=w_+(\zeta)
\]
is constant on each \(\sim_\mu\)-class.

For the neutral group \(K_\ell\) and its action on the defect sectors in S.IV.6(i), let \(G^{(m)}\) denote the ordered \(m\)-occurrence representation of \(G\in K_\ell\), obtained from S.IV.4(i). Derive
\[
\boxed{
\overline{G^{(m)}}[\widehat N_{\ell,c}]
=
\widehat N_{\ell,c}.
}
\]
The Hermitian generators of this action are those of S.IV.6, with their momentum responses and coupling decomposition given in S.IV.5(vi). They enter through the action on the represented defect sectors.

For the momentum balance of S.IV.5(iii), use the full spectral resolutions of the independently defined total-momentum operators. The conservation criterion above then applies to their spectral weights, including the internal spectrum within a defect type.

#### (v) Successive interactions retain the compatible histories and their correlations

The one-step balance extends through successive local advances using the conditional recurrence of S.V.2. Selecting a continuation restricts the existing joint operator; it does not supply a new independent state at each step.

Fix \(0\leq h\leq L\) and
\[
\nu=(\nu_1,\ldots,\nu_h)\in\Lambda^h.
\]
Write
\[
j_0=j,
\qquad
j_s=(j,\nu_1,\ldots,\nu_s)\in\Lambda^{k+s}.
\]
After the common-grade identifications of S.II.1 and S.V.4, define
\[
\mathcal U_s^\nu
=
I_{\Lambda^{L-h}}
\otimes U_{k+s}^{(j_s,\nu_{s+1})},
\qquad 0\leq s<h,
\]
and
\[
\mathcal U_\nu
=
\mathcal U_{h-1}^\nu
\circ\cdots\circ
\mathcal U_0^\nu.
\]
The empty product is the identity.

Let
\[
\mathcal J_\nu:
\ell^2(\Lambda^{L-h})\otimes B(\mathcal H_N)
\longrightarrow
\ell^2(\Lambda^L)\otimes B(\mathcal H_N)
\]
be the prefix inclusion
\[
\mathcal J_\nu(v)=e_\nu\otimes v,
\]
and put
\[
\boldsymbol\rho_{\nu\nu'}
=
\mathcal J_\nu^\dagger
\circ\boldsymbol\rho_{L|j}
\circ\mathcal J_{\nu'}.
\]

**Theorem — Iterating the conditional recurrence gives the selected continuation and preserves the complete coherent family.**

Show that
\[
\boxed{
\boldsymbol\rho_{L-h|j_h}
=
\overline{\mathcal U_\nu}
[\boldsymbol\rho_{\nu\nu}].
}
\]
For the full \(h\)-step operator of S.V.0(iv) and S.V.3(iii), with its first \(h\) branch symbols separated and its fixed local corner factors identified as there, show that its \((\nu,\nu')\) block is
\[
\boxed{
\mathcal U_\nu
\circ\boldsymbol\rho_{\nu\nu'}
\circ\mathcal U_{\nu'}^\dagger.
}
\]
Thus all \(4^h\) compatible continuation labels and their cross terms remain in the complete operator before a definite prefix is selected.

For each subset \(A\subseteq\{0,\ldots,h-1\}\), define
\[
\mathcal U_{\nu,A}
=
\prod_{s\in A}^{\leftarrow}
(\mathcal U_s^\nu-I),
\]
where the larger index acts on the left and the empty product is \(I\).

**Theorem — The finite ordered expansion is exact on amplitudes and density operators.**

Show that
\[
\boxed{
\mathcal U_\nu
=
\sum_{A\subseteq\{0,\ldots,h-1\}}
\mathcal U_{\nu,A},
}
\]
and
\[
\boxed{
\boldsymbol\rho_{L-h|j_h}
=
\sum_{A,B\subseteq\{0,\ldots,h-1\}}
\mathcal U_{\nu,A}
\circ\boldsymbol\rho_{\nu\nu}
\circ\mathcal U_{\nu,B}^\dagger.
}
\]
Consequently, for the actual endpoint count of S.V.4(i), show that
\[
\begin{aligned}
&\operatorname{Tr}\!\left[
\boldsymbol\rho_{L-h|j_h}
\mathsf N_{c|j_h}^{J;L-h}(M)
\right]\\
&\quad=
\sum_{A,B}
\operatorname{Tr}\!\left[
\mathcal U_{\nu,A}
\circ\boldsymbol\rho_{\nu\nu}
\circ\mathcal U_{\nu,B}^\dagger
\circ\mathsf N_{c|j_h}^{J;L-h}(M)
\right].
\end{aligned}
\]

The subsets \(A,B\) index terms of an algebraic expansion. The continuation branches remain \(\nu\in\Lambda^h\). Incidence of a carrier is tested by the endpoint projector \(\mathsf P_{j_h}^J(0)\), together with the local branch selections already specified in S.V.2–S.V.3.

#### (vi) Complete sector resolutions and the projected-defect expansion

The ordered expansion must also retain contributions that leave a selected sector and later return to it. Inserting a projector after every factor is a different operation unless the relevant invariance has been derived.

For the ordered factors \(\mathcal U_s^\nu\) in (v), let
\[
\{\mathsf P_{s,\xi_s}\}_{\xi_s\in\Xi_s},
\qquad 0\leq s\leq h,
\]
be the complete actual sector resolutions constructed as in (ii), evaluated at the indicated stage and expressed in the common comparison space.

Define
\[
\begin{aligned}
\mathcal U_{\nu;\xi_h,\ldots,\xi_0}
={}&
\mathsf P_{h,\xi_h}
\circ\mathcal U_{h-1}^\nu
\circ\mathsf P_{h-1,\xi_{h-1}}
\circ\cdots\\
&\circ\mathcal U_0^\nu
\circ\mathsf P_{0,\xi_0}.
\end{aligned}
\]

**Theorem — Summing every intermediate sector reconstructs the complete propagation.**

Show that
\[
\boxed{
\mathcal U_\nu
=
\sum_{\xi_0,\ldots,\xi_h}
\mathcal U_{\nu;\xi_h,\ldots,\xi_0},
}
\]
and
\[
\boxed{
\begin{aligned}
\overline{\mathcal U_\nu}
[\boldsymbol\rho_{\nu\nu}]
=
\sum_{\substack{\xi_0,\ldots,\xi_h\\
\xi'_0,\ldots,\xi'_h}}
&\mathcal U_{\nu;\xi_h,\ldots,\xi_0}
\circ\boldsymbol\rho_{\nu\nu}\\
&\circ
\mathcal U_{\nu;\xi'_h,\ldots,\xi'_0}^{\dagger}.
\end{aligned}
}
\]
The event and type-count trace must reproduce the same value after this complete reconstruction.

For an orthogonal projector \(P\) and two successive factors \(U,V\) on the same comparison space, show that
\[
\boxed{
P\circ U\circ V\circ P
=
(P\circ U\circ P)\circ(P\circ V\circ P)
+
P\circ U\circ(I-P)\circ V\circ P.
}
\]
Thus equality with the repeatedly projected expression holds exactly when the displayed contribution through \(I-P\) vanishes.

For the actual same-parent plaquettes, fix \(a\in\Lambda^r\), a central defect-type projector
\[
P=\mathsf P_c^{(a)}
\]
of S.IV.2(i), and an ordered list of plaquette adjoint actions
\[
A_s=\overline W_\Pi^{(a)\alpha_s\beta_s}.
\]
Derive from their membership in the generated algebra and the centrality of \(P\) that
\[
[P,A_s]=0.
\]
Show that
\[
I+P\circ(A_s-I)\circ P
=
(I-P)+P\circ A_s\circ P,
\]
and deduce
\[
\boxed{
\left[
\prod_{s=h-1}^{0}
\left(I+P\circ(A_s-I)\circ P\right)
\right]\circ P
=
(A_{h-1}\circ\cdots\circ A_0)\circ P.
}
\]
Expanding the factors on the left gives the projected-defect ordered series on this derived invariant sector. Its density-operator expression retains every pair of expansion terms, as in (v). For sector selections not covered by this derived invariance, the complete intermediate-sector expression above retains the departures and returns.


### S.V.6(i) Shared histories and the comparison of two successive snapshots

The shared root identifies the common definite history of two compatible frame representations. This subsection first establishes their comparison through that root, and then expresses the complete conditional snapshots before and after one advance of the local frame.

**(a) Comparison through the shared root**

For
\[
a\in\Lambda^{k_a},
\qquad
b\in\Lambda^{k_b},
\qquad
\Lambda=\{t,x,y,z\},
\]
let
\[
h=a\wedge b\in\Lambda^r,
\qquad r=|h|,
\]
be their longest common prefix, as in S.V.2(i).

The shared root \(h\) specifies the common definite history on which the two frame descriptions agree. Their decompositions are
\[
a=(h,u),\qquad b=(h,v),
\]
where
\[
u\in\Lambda^{k_a-r},
\qquad
v\in\Lambda^{k_b-r}.
\]
The suffixes \(u\) and \(v\) specify the portions not shared. The comparison through \(h\), including their ordered Bures–Pauli directions, determines their relative temporal and spatial components through the event observables of S.III.3(vi).

In the representation relative to \(h\), those components are
\[
x^\alpha_{b|h}-x^\alpha_{a|h},
\qquad \alpha\in\{t,x,y,z\},
\]
with \(x_{a|h}\) evaluated at horizon \(k_a-r\) and \(x_{b|h}\) at horizon \(k_b-r\). Thus the comparison remains defined when \(k_a\ne k_b\).

The common comparison grade \(N\) places both descriptions in the same operator representation. Their unresolved contributions are described by the conditional density operators of S.V.1, with the shared-root comparison of S.V.2(i). The two definite history lengths remain \(k_a\) and \(k_b\).

At the common finite comparison grade \(N\), the complete frame representatives of S.II.1 and S.V.2(i) are
\[
\mathcal F_a^{(N)},\quad
\mathcal F_b^{(N)},\quad
\mathcal F_h^{(N)}
\in U(B(\mathcal H_N)).
\]
Their relative unitary and its two-sided adjoint action are
\[
U^{(a\to b)}
:=
\mathcal F_b^{(N)}
\left(\mathcal F_a^{(N)}\right)^\dagger,
\]
\[
\overline U^{(a\to b)}[X]
:=
U^{(a\to b)}X
\left(U^{(a\to b)}\right)^\dagger,
\qquad
X\in B(B(\mathcal H_N)).
\]

Show that comparison through the shared root satisfies
\[
\boxed{
\overline U^{(a\to b)}
\circ
\overline U^{(h\to a)}
=
\overline U^{(h\to b)}.
}
\]

For a fixed \(a\in\Lambda^K\) and its proper prefix \(h\in\Lambda^r\), where \(r<K\), show that
\[
\boxed{
\#\{b\in\Lambda^K:a\wedge b=h\}
=
3\cdot4^{K-r-1}.
}
\]
The three choices occur at the first symbol following \(h\); the remaining \(K-r-1\) symbols are unrestricted.

**(b) The same conditional contribution before and after one advance**

The local frame advances from
\[
j\in\Lambda^k
\quad\text{to}\quad
j'=(j,\mu)\in\Lambda^{k+1},
\qquad \mu\in\Lambda.
\]
Fix a represented horizon \(L\geq1\). The same complete continuation is written
\[
(j,\mu,\eta)=(j',\eta),
\qquad
\eta\in\Lambda^{L-1},
\]
so its total grade satisfies
\[
k+L=(k+1)+(L-1).
\]

Use the joint density operator \(\boldsymbol\rho_{L|j}\) of S.V.4 and define
\[
\rho_-:=
(\boldsymbol\rho_{L|j})_{\mu\mu},
\qquad
\mathcal U_\mu
:=
I_{\Lambda^{L-1}}\otimes U_k^{(j,\mu)}.
\]
Here \(N\) is the common finite representation grade of S.V.4, with
\[
\mathcal H_N=\operatorname{Ran}P_N\cong\mathbb C^{2^N},
\]
and
\[
\rho_-,\rho_+
\in
B\!\left(
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N)
\right).
\]

Show that the receiving density operator is exactly
\[
\boxed{
\rho_+
:=
\boldsymbol\rho_{L-1|j'}
=
\overline{\mathcal U_\mu}[\rho_-],
}
\]
and that its existing branch weight is preserved:
\[
\boxed{
w_\mu:=\operatorname{Tr}\rho_-
=
\operatorname{Tr}\rho_+.
}
\]

The four-child operator of S.V.2(ii) retains all four branches and their cross terms. The displayed equation compares the contribution associated with the particular local advance \(\mu\).

**(c) Event positions in the two conditional snapshots**

For each retained suffix \(\eta\in\Lambda^{L-1}\), put
\[
\ell_\eta=(j,\mu,\eta)=(j',\eta).
\]
The event observables and Pauli–Fourier reconstruction of S.III.1 and S.III.3(vi) give two conditional event coordinates,
\[
x^-_\eta:=x_{\ell_\eta|j},
\qquad
x^+_\eta:=x_{\ell_\eta|j'}.
\]
Both are obtained from the indicated local history and its compatible ensemble.

For event regions
\[
M_-\subseteq\mathbb R^4_{|j},
\qquad
M_+\subseteq\mathbb R^4_{|j'},
\]
define the projection selecting the corresponding contributions in both snapshots by
\[
\mathsf P_\mu^{-+}(M_-,M_+)
:=
\sum_{\substack{\eta\in\Lambda^{L-1}\\
x^-_\eta\in M_-\\
x^+_\eta\in M_+}}
E_{\eta\eta}^{\Lambda^{L-1}}\otimes I.
\]

Writing
\[
p_{\eta|\mu,j}
:=
\operatorname{Tr}\!\left[
\rho_-
\left(E_{\eta\eta}^{\Lambda^{L-1}}\otimes I\right)
\right],
\]
show that
\[
\boxed{
\operatorname{Tr}\!\left[
\rho_-\mathsf P_\mu^{-+}(M_-,M_+)
\right]
=
\sum_{\substack{\eta\\
x^-_\eta\in M_-\\
x^+_\eta\in M_+}}
p_{\eta|\mu,j}.
}
\]

Show that summing over all receiving positions reproduces the incoming selected event measure, while summing over all incoming positions reproduces the receiving event measure of \(\rho_+\).

Thus the comparison retains the conditional relation between the two event descriptions, including all contributions that share an event coordinate. Its construction uses the two local histories, the same selected joint density operator, and the event observables of S.III.3(vi).

### S.V.6(ii) Mass and the convergence of the temporal directions

The metric and reduced curvature of S.III.3 describe the event-space geometry relative to the local path \(j\in\Lambda^k\). This subsection relates its temporal curvature to the independently constructed source of S.III.3(iv). The temporal direction is the Bures direction of S.III.3(i), expressed in the event basis obtained in S.III.3(vi).

**(a) The source contribution to temporal curvature**

Fix a represented horizon \(L\) and an event \(x\in\mathbb R^4_{|j}\) of positive weight,
\[
p_j^L(\{x\})
=
\operatorname{Tr}\!\left[
\boldsymbol\rho_{L|j}
\left(\mathsf P_j^J(\{x\})\otimes I\right)
\right]>0.
\]
The event projector \(\mathsf P_j^J(\{x\})\) is that of S.III.2(i). The reduced metric, Ricci tensor and source tensor are those of S.III.3(iii–vi).

At this event, write their components as
\[
\overline g_{\alpha\beta},
\qquad
\overline R_{\alpha\beta},
\qquad
\overline T_{\alpha\beta},
\qquad \alpha,\beta\in\Lambda.
\]
Define the source contraction by
\[
\operatorname{tr}_{\overline g}\overline T
:=
\sum_{\gamma,\delta\in\Lambda}
\overline g^{\gamma\delta}
\overline T_{\gamma\delta}.
\]

Using the reduced Einstein identity of S.III.3(iv), show that
\[
\boxed{
\overline R
=
-\kappa\,
\operatorname{tr}_{\overline g}\overline T
}
\]
and consequently
\[
\boxed{
\overline R_{\alpha\beta}
=
\kappa\left(
\overline T_{\alpha\beta}
-\frac12\overline g_{\alpha\beta}
\operatorname{tr}_{\overline g}\overline T
\right).
}
\]

Let \(u\) be a future unit temporal direction at \(x\), represented in the derived event basis:
\[
\overline g_{\alpha\beta}u^\alpha u^\beta=1.
\]
Show that its temporal curvature is
\[
\boxed{
\overline R_{\alpha\beta}u^\alpha u^\beta
=
\kappa\left(
\overline T_{\alpha\beta}u^\alpha u^\beta
-\frac12
\operatorname{tr}_{\overline g}\overline T
\right).
}
\]

In the ordered orthonormal basis whose temporal member is \(u\), show that this becomes
\[
\boxed{
\overline R_{tt}
=
\frac{\kappa}{2}
\left(
\overline T_{tt}
+\overline T_{xx}
+\overline T_{yy}
+\overline T_{zz}
\right).
}
\]

**(b) The spatial curvature associated with that temporal direction**

The reduced Riemann tensor of S.III.3(iii) determines a linear map on event-coordinate displacements:
\[
K^\alpha{}_\gamma
:=
\sum_{\beta,\delta\in\Lambda}
\overline R^\alpha{}_{\beta\gamma\delta}
u^\beta u^\delta.
\]
Thus, for a displacement \(v\),
\[
(Kv)^\alpha
=
\sum_{\beta,\gamma,\delta\in\Lambda}
\overline R^\alpha{}_{\beta\gamma\delta}
u^\beta v^\gamma u^\delta.
\]

Using the Riemann symmetries established in S.III.3(iii), show that
\[
\boxed{
Ku=0,
\qquad
K(u^\perp)\subseteq u^\perp,
}
\]
where
\[
u^\perp
:=
\{v:\overline g(u,v)=0\}.
\]
The positive spatial inner product on this subspace is
\[
\langle v,w\rangle_{\mathrm{sp}}
:=
-\overline g(v,w).
\]

Show that \(K|_{u^\perp}\) is self-adjoint for this spatial inner product and that
\[
\boxed{
\operatorname{tr}_{u^\perp}K
=
\overline R_{\alpha\beta}u^\alpha u^\beta
=
\kappa\left(
\overline T_{\alpha\beta}u^\alpha u^\beta
-\frac12
\operatorname{tr}_{\overline g}\overline T
\right).
}
\]

**(c) The source and its motion in the derived metric**

The metric determines how the source’s temporal directions propagate. This subitem obtains that propagation from the source conservation identity of S.III.3, using the same Bures temporal directions that determine the sector momenta of S.IV.3(vii).

Write
\[
g=\overline g_{|j}^{L},
\qquad
T=\overline T_{|j}^{L}
\]
for the actual reduced fields of S.III.3. All their event values are evaluated through the event projector and joint density operator specified in (a).

Consider a represented massive contribution whose components have a common future temporal direction \(u\), with
\[
g(u,u)=1,
\qquad
p_{c,\lambda}=\sqrt{\lambda}\,u.
\]
For this contribution, establish that the independently constructed source has the form
\[
\boxed{
T_{\alpha\beta}
=
T(u,u)\,u_\alpha u_\beta,
\qquad
u_\alpha=g_{\alpha\gamma}u^\gamma.
}
\]
Establish from the same source construction and its spectral weights that
\[
\boxed{\kappa\,T(u,u)\geq0,}
\]
with strict positivity for a nonzero massive source contribution of positive weight.

Let \(\nabla\) denote the metric connection in the continuous discretization of S.III.3(v). Using the source conservation obtained from the Einstein identity, show that
\[
\boxed{
\nabla_\alpha T^{\alpha\beta}=0
\quad\Longrightarrow\quad
\begin{cases}
\nabla_\alpha\!\left(T(u,u)u^\alpha\right)=0,\\[1mm]
T(u,u)\,\nabla_u u=0.
\end{cases}
}
\]
Consequently, wherever \(T(u,u)>0\),
\[
\boxed{\nabla_u u=0.}
\]

In event coordinates, show that this is
\[
\boxed{
u^\beta\partial_\beta u^\alpha
=
-\Gamma^\alpha_{\beta\gamma}u^\beta u^\gamma,
}
\]
where the connection coefficients are determined by the already constructed metric:
\[
\Gamma^\alpha_{\beta\gamma}
=
\frac12g^{\alpha\delta}
\left(
\partial_\beta g_{\delta\gamma}
+\partial_\gamma g_{\delta\beta}
-\partial_\delta g_{\beta\gamma}
\right).
\]

Thus the motion in this source contribution follows from its source identity and conservation in the derived geometry. Its temporal direction remains the direction supplied by the framework.

**(d) Radial attraction and its inverse-square form during expansion**

The radial case gives an explicit relation between enclosed source, spatial expansion and inward acceleration.

In a regular spherically symmetric region of the source in (c), let \(\chi\) label its radial flow lines. Let \(s\) parametrize the existing continuous discretization along \(u\), so that \(u=\partial_s\). This parameter interpolates the unit advances of the local formulation.

Define the areal radius \(r(s,\chi)\) by
\[
\operatorname{Area}(S_{s,\chi})=4\pi r(s,\chi)^2.
\]
Show that the actual metric can be expressed in these coordinates as
\[
\boxed{
g
=
ds^2-b(s,\chi)^2\,d\chi^2-r(s,\chi)^2\,d\Omega^2,
}
\]
where
\[
d\Omega^2
=
d\vartheta^2+\sin^2\vartheta\,d\varphi^2,
\qquad
b>0.
\]
Use a regular radial region with \(r_\chi>0\), and write
\[
\dot r=\partial_s r,
\qquad
r_\chi=\partial_\chi r.
\]

Define the following coefficient directly from that metric:
\[
r_0(s,\chi)
:=
r\left(
1+\dot r^{\,2}-\frac{r_\chi^{\,2}}{b^2}
\right).
\]
Show from the Einstein identity that
\[
\boxed{
\partial_s r_0=0,
\qquad
\partial_\chi r_0
=
\kappa\,T_{ss}\,r^2r_\chi.
}
\]
For a regular center \(\chi_0\), where \(r_0(s,\chi_0)=0\), show that
\[
\boxed{
r_0(\chi)
=
\int_{\chi_0}^{\chi}
\kappa\,T_{ss}(s,\xi)\,
r(s,\xi)^2r_\xi(s,\xi)\,d\xi.
}
\]
Consequently, the source positivity established in (c) gives
\[
r_0(\chi)\geq0,
\]
with strict positivity when the enclosed source is nonzero.

Show that the radial Einstein equation is
\[
2r\ddot r+\dot r^{\,2}
+1-\frac{r_\chi^{\,2}}{b^2}=0.
\]
Substitution of the metric-defined coefficient therefore gives
\[
\boxed{
\ddot r(s,\chi)
=
-\frac{r_0(\chi)}{2r(s,\chi)^2}.
}
\]

This is the inward inverse-square acceleration for that radial source. Its coefficient is determined by the actual enclosed source and metric.

For one unit interval of the continuous discretization, show the finite identity
\[
\boxed{
\dot r(s+1,\chi)-\dot r(s,\chi)
=
-\frac{r_0(\chi)}2
\int_s^{s+1}\frac{dv}{r(v,\chi)^2}.
}
\]
It is strictly negative wherever \(r_0(\chi)>0\).

Finally, show that an expanding radial interval can satisfy both
\[
\boxed{
\dot r>0,
\qquad
\ddot r<0.
}
\]
The radial size can therefore increase while its source-induced acceleration is inward. The spatial volume element is
\[
dV=b\,r^2\sin\vartheta\,d\chi\,d\vartheta\,d\varphi,
\]
with expansion
\[
\boxed{
\partial_s\log(b r^2)
=
\frac{\dot b}{b}+2\frac{\dot r}{r}.
}
\]
This expresses spatial expansion and inward radial acceleration as distinct quantities in the same derived geometry.

### S.V.6(iii) Carrier propagation, slowness, and event-space balance

The local frame advances from \(j\) to \(j'=(j,\mu)\) by the forward step of S.V.6(i)(b). The event-space snapshot of S.V.4(ii) comprises the geometric component fields \(O_{|j}^{\mathrm{red}}(x)\) and regional type-count measures \(\mathbb N_{c|j}^{L}(M;\boldsymbol\rho)\). These quantities are evaluated from the joint density operator \(\boldsymbol\rho_{L|j}\) of S.V.4. Its selected block determines the updated operator \(\boldsymbol\rho_{L-1|j'}\) through the recurrence of S.V.6(i)(b).

A carrier has the definition given at the beginning of S.V.2: a propagating defect/particle of Part IV that carries information from a source event \(q\). Its description relative to \(j_n\) is the source-labelled density operator \(\rho_{L|j_n}^{q,a}\) of S.V.2(ii), where \(a\) identifies the carrier occurrence. A carrier contribution below means this operator or its restriction by a specified event projector.

This subsection relates the regional mass change, spatial volume change, carrier slowness, event-space continuity and momentum balance to that same conditional evolution.

This subsection expresses those changes for
\[
j\in\Lambda^k,
\qquad
j'=(j,\mu)\in\Lambda^{k+1},
\qquad
\mu\in\Lambda=\{t,x,y,z\}.
\]
The selected density operators and complete comparison are those of S.V.6(i):
\[
\rho_-=(\boldsymbol\rho_{L|j})_{\mu\mu},
\qquad
\mathcal U_\mu
=
I_{\Lambda^{L-1}}\otimes U_k^{(j,\mu)},
\qquad
\rho_+=\overline{\mathcal U_\mu}[\rho_-],
\]
where \(L\geq1\). They act on
\[
\ell^2(\Lambda^{L-1})\otimes B(\mathcal H_N),
\]
with \(N\) the common finite representation grade of S.V.4. Their existing branch weight is
\[
w_\mu=\operatorname{Tr}\rho_-=\operatorname{Tr}\rho_+.
\]

The event projectors act on the history register and are extended by \(I_{B(\mathcal H_N)}\) on the common represented operator factor. The carrier occurrence spaces
\[
\mathcal F_\ell^{(m_\ell)}
=
\left(\mathcal F_\ell^{(1)}\right)^{\otimes m_\ell}
\]
are represented in \(B(\mathcal H_N)\) by the inclusions
\[
\Phi_\ell^{(m_\ell)}:
\mathcal F_\ell^{(m_\ell)}
\longrightarrow B(\mathcal H_N)
\]
of S.V.3(i) and S.V.4(i).

The event projectors of S.III.2(i) are written
\[
\mathsf P_-(M)
:=
\left(\mathsf P_j^J(M)\right)_{\mu\mu}\otimes I,
\qquad
\mathsf P_+(M)
:=
\mathsf P_{j'}^J(M)\otimes I.
\]
The coordinates selected on each side are relative to its indicated local frame. S.V.6(i)(c) supplies their joint comparison.

**(a) The mass distribution throughout the two snapshots**

The regional count operator \(\mathsf N_{c|j}^{J;L}(M)\) of S.V.4(i) sums the represented occurrences of type \(c\) selected in the event region \(M\). For each occurrence, its mass levels are determined by the quadratic \(A_{\ell,c}\) and spectral projectors
\[
\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}
=
\mathbf1_{\{\lambda\}}(A_{\ell,c})
\]
of S.IV.3(vii).

Use these spectral projectors in their occurrence representations specified in S.IV.5(ii–iii). Summing the represented projections over the occurrences, in the same manner as S.V.4(i), defines the spectrally resolved regional count operator \(\mathsf N_{c,\lambda|j}^{J;L}(M)\). Thus the projection used for the specified spectral level is \(\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}\), with its stated occurrence representation.

The corresponding mass level is
\[
m=\sqrt{\lambda},
\qquad \lambda\geq0.
\]

Denote the complete operators in the two frames by
\[
\mathsf N_{c,\lambda|j}^{J;L}(M),
\qquad
\mathsf N_{c,\lambda|j'}^{J;L-1}(M).
\]
On the selected comparison space, put
\[
\mathsf N_{c,\lambda,-}(M)
:=
\left(\mathsf N_{c,\lambda|j}^{J;L}(M)\right)_{\mu\mu},
\qquad
\mathsf N_{c,\lambda,+}(M)
:=
\mathsf N_{c,\lambda|j'}^{J;L-1}(M).
\]

Define the regional mass operators and their values by
\[
\mathsf M_\pm(M)
:=
\sum_{c,\lambda}\sqrt{\lambda}\,
\mathsf N_{c,\lambda,\pm}(M),
\qquad
\mathbb M_\pm(M)
:=
\operatorname{Tr}\!\left[\rho_\pm\mathsf M_\pm(M)\right].
\]
The sums use the actual spectral levels of the retained occurrence representation. An absent level contributes zero, and each represented occurrence is counted once.

Show that these mass values are nonnegative and additive on disjoint event regions. Show, for every \(M\), that their change is
\[
\boxed{
\begin{aligned}
\Delta_\mu\mathbb M(M)
&:=
\mathbb M_+(M)-\mathbb M_-(M)\\
&=
\operatorname{Tr}\!\left[
\rho_-
\left(
\overline{\mathcal U_\mu^\dagger}[\mathsf M_+(M)]
-\mathsf M_-(M)
\right)
\right].
\end{aligned}
}
\]
Thus one selected advance determines the change of the mass distribution at every represented event coordinate.

At an event \(x\) of positive weight, show that its conditional mass value is
\[
\boxed{
\overline m_\pm(x)
=
\frac{\mathbb M_\pm(\{x\})}
{\operatorname{Tr}\!\left[\rho_\pm\mathsf P_\pm(\{x\})\right]}.
}
\]
The regional mass measure and this conditional point value retain their respective meanings.

**(b) The change of a conditional geometric component**

The same unitary recurrence applies to every represented observable because its expectation is a trace pairing with the same joint density operator. In particular, it applies to the metric, marginal and reduced curvature, source tensor, and Bures temporal-direction components specified in S.V.4(ii).

Let \(\mathsf O_-\) and \(\mathsf O_+\) be the incoming and receiving operators for one specified component. Tensor components are expressed in a common ordered event basis using S.III.3(v). Define
\[
\Delta_\mu\mathsf O
:=
\overline{\mathcal U_\mu^\dagger}[\mathsf O_+]-\mathsf O_-.
\]
Show that
\[
\boxed{
\operatorname{Tr}(\rho_+\mathsf O_+)
-
\operatorname{Tr}(\rho_-\mathsf O_-)
=
\operatorname{Tr}\!\left[\rho_-\Delta_\mu\mathsf O\right].
}
\]

For event queries \(M_-\) and \(M_+\), write
\[
\mathsf P_-:=\mathsf P_-(M_-),
\qquad
\mathsf P_+:=\mathsf P_+(M_+),
\qquad
\mathsf P
:=
\overline{\mathcal U_\mu^\dagger}[\mathsf P_+].
\]
Define
\[
\omega_\pm
:=
\operatorname{Tr}(\rho_\pm\mathsf P_\pm),
\qquad
\overline O_\pm
:=
\frac{
\operatorname{Tr}
\left[
\rho_\pm\mathsf P_\pm\mathsf O_\pm\mathsf P_\pm
\right]
}{\omega_\pm}
\]
where \(\omega_\pm>0\).

Show that
\[
\boxed{
\begin{aligned}
\omega_+(\overline O_+-\overline O_-)
={}&
\operatorname{Tr}\!\left[
\rho_-\mathsf P(\Delta_\mu\mathsf O)\mathsf P
\right]\\
&+
\operatorname{Tr}\!\left[
\rho_-
\left(
\mathsf P\mathsf O_-\mathsf P
-
\mathsf P_-\mathsf O_-\mathsf P_-
\right)
\right]\\
&-
(\omega_+-\omega_-)\overline O_- .
\end{aligned}
}
\]
This identity includes the change of the component, the change of event incidence, and the change of the conditioning weight.

The identity holds for complex represented components as well as self-adjoint observables. For self-adjoint observables, show that the conditional values are real without applying a real-part operation.

Apply the same comparison to the regional Einstein and source values of S.III.3(iv). Show that
\[
\boxed{
\Delta_\mu\mathbb G_{\alpha\beta}(M)
=
\kappa\,\Delta_\mu\mathbb T_{\alpha\beta}(M)
}
\]
for every event region \(M\), with the same normalization \(\kappa\) on both sides of the advance.

**(c) Spatial volume and mass redistribution**

The metric change determines the change of spatial volume. Comparing this volume with the regional mass separates stretching of the region from redistribution of its mass.

For a pair of spatial cell queries \(M_-\) and \(M_+\), let
\[
z_\pm:K\longrightarrow M_\pm
\]
be their spatial coordinate parametrizations on a common parameter domain \(K\subseteq\mathbb R^3\). The cells are spacelike in their respective derived metrics \(g_\pm\). Their induced positive spatial metrics are
\[
h_{\pm,ab}(\xi)
:=
-g_\pm\!\left(
\partial_a z_\pm(\xi),
\partial_b z_\pm(\xi)
\right),
\qquad a,b\in\{1,2,3\}.
\]
Define their volume elements and volumes by
\[
dV_\pm(\xi)
=
\sqrt{\det h_\pm(\xi)}\,d^3\xi,
\qquad
V_\pm=\int_K dV_\pm,
\]
with \(V_\pm>0\).

Show that the local volume ratio is
\[
\boxed{
\frac{dV_+}{dV_-}(\xi)
=
\sqrt{\frac{\det h_+(\xi)}{\det h_-(\xi)}}.
}
\]
For the finite cell, define
\[
J_\mu:=\frac{V_+}{V_-}.
\]
Show that
\[
\boxed{
J_\mu
=
\frac1{V_-}
\int_K
\sqrt{\frac{\det h_+}{\det h_-}}\,dV_-.
}
\]

Using the mass values of (a), put
\[
\Delta_\mu\mathbb M
:=
\mathbb M_+(M_+)-\mathbb M_-(M_-).
\]
Show the finite mass-per-volume identity
\[
\boxed{
\frac{\mathbb M_+(M_+)}{V_+}
=
\frac1{J_\mu}
\left(
\frac{\mathbb M_-(M_-)}{V_-}
+
\frac{\Delta_\mu\mathbb M}{V_-}
\right).
}
\]
The factor \(J_\mu^{-1}\) gives the effect of spatial stretching on the incoming regional mass value; the second contribution includes the mass redistribution determined by the same density-operator update.

**(d) Carrier propagation and arrival at zero distance**

The carrier definition is that of S.V.2, and its orthogonal defect-type projections \(\mathsf P_{q,a,c}^{j_n}\) are those represented and propagated in S.V.3(i). This subitem applies the carrier recurrence of S.V.2(ii), the zero-event incidence test of S.V.2(iii), and the arriving-observable identity of S.V.2(iv) to the \(L\)-step comparison of S.V.6(i).

At the successive local history \(j_n\), the remaining horizon is \(L-n\), and the carrier is described by \(\rho_{L-n|j_n}^{q,a}\). The formulas below express those earlier results with this common initial horizon and its successive conditional snapshots.

For a compatible continuation
\[
\zeta=(\zeta_1,\ldots,\zeta_L)\in\Lambda^L,
\]
write
\[
j_n=(j,\zeta_1,\ldots,\zeta_n),
\qquad 0\leq n\leq L.
\]
The selected first advance has \(\zeta_1=\mu\).

For \(n<L\), define the complete comparison at the next step by
\[
\mathcal U_{n,\zeta_{n+1}}
:=
I_{\Lambda^{L-n-1}}
\otimes U_{k+n}^{(j_n,\zeta_{n+1})}.
\]
Show that the carrier contribution obeys the S.V.2 recurrence
\[
\boxed{
\rho_{L-n-1|j_{n+1}}^{q,a}
=
\overline{\mathcal U_{n,\zeta_{n+1}}}
\left[
\left(\rho_{L-n|j_n}^{q,a}\right)_
{\zeta_{n+1}\zeta_{n+1}}
\right].
}
\]
The complete four-child construction of S.V.2(ii) retains all four branches and their cross terms before the next local symbol is selected.

At each \(j_n\), the zero-event projector is
\[
\mathsf P_{0,n}:=\mathsf P_{j_n}^{J}(0),
\qquad
0=(0,0,0,0),
\]
with its identity extension to the represented carrier factors. Define
\[
\rho_{L-n|j_n}^{q,a,\mathrm{inc}}
:=
\mathsf P_{0,n}\rho_{L-n|j_n}^{q,a}\mathsf P_{0,n}.
\]
Show that
\[
\boxed{
\rho_{L-n|j_n}^{q,a,\mathrm{inc}}\ne0
\quad\Longleftrightarrow\quad
\operatorname{Tr}
\rho_{L-n|j_n}^{q,a,\mathrm{inc}}>0.
}
\]

Define the first supported arrival level by
\[
n_*^{q,a}(\zeta)
:=
\min\left\{
n\in\{0,\ldots,L\}:
\operatorname{Tr}
\rho_{L-n|j_n}^{q,a,\mathrm{inc}}>0
\right\}.
\]
If the set is empty, put \(n_*^{q,a}(\zeta)=\infty\), meaning that no arrival occurs within the represented horizon.

For every receiving observable \(D\), show that its incident expectation satisfies
\[
\boxed{
\begin{aligned}
&
\operatorname{Tr}\!\left[
\rho_{L-n-1|j_{n+1}}^{q,a,\mathrm{inc}}D
\right]\\
&=
\operatorname{Tr}\!\left[
\left(\rho_{L-n|j_n}^{q,a}\right)_
{\zeta_{n+1}\zeta_{n+1}}\,
\overline{\mathcal U_{n,\zeta_{n+1}}^\dagger}
\left[
\mathsf P_{0,n+1}D\mathsf P_{0,n+1}
\right]
\right].
\end{aligned}
}
\]
Thus the arriving information is evaluated on the same source-labelled contribution that propagated through the preceding local histories.

For a shared-root unitary comparison \(V_n\) of S.V.2(i), show that simultaneous representation of the state and receiving projector preserves each incidence weight:
\[
\boxed{
\operatorname{Tr}\!\left[
\overline V_n[\mathsf P_{0,n}]\,
\overline V_n[\rho]\,
\overline V_n[\mathsf P_{0,n}]
\right]
=
\operatorname{Tr}(\mathsf P_{0,n}\rho\mathsf P_{0,n}).
}
\]
Deduce that it preserves \(n_*^{q,a}(\zeta)\). The source correlations and the selected local branch determine the measured contribution as in S.V.3.

**(e) Directional slowness and reduced window curvature**

For a specified spatial displacement \(v\), directional slowness means the positive temporal coefficient \(s_\pm\) along the comparison’s Bures temporal direction \(e_t\) for which \(s_\pm e_t+v\) lies on the future null cone of the derived metric \(g_\pm\). It specifies the temporal displacement required for that spatial displacement. This subitem calculates how this quantity changes under \(j\to j'=(j,\mu)\).

At a matched positive-weight event comparison of S.V.6(i)(c), express the actual incoming and receiving reduced metrics in the common event basis and denote them by \(g_-\) and \(g_+\). Let \(e_t\) be the comparison’s temporal basis direction and \(v\) the spatial displacement being probed, on a comparison where
\[
g_\pm(e_t,e_t)>0,
\qquad
g_\pm(v,v)<0.
\]

Define \(s_\pm\) to be the positive temporal coefficients satisfying
\[
g_\pm(s_\pm e_t+v,s_\pm e_t+v)=0.
\]
Show that they are uniquely determined by
\[
\boxed{
s_\pm
=
\frac{
-g_\pm(e_t,v)
+
\sqrt{
g_\pm(e_t,v)^2
-g_\pm(e_t,e_t)g_\pm(v,v)
}
}{
g_\pm(e_t,e_t)
}.
}
\]

Put
\[
v_-:=s_-e_t+v,
\qquad
\Delta_\mu g:=g_+-g_-.
\]
Subtract the two null equations and show that
\[
\boxed{
\begin{aligned}
&
\left[
g_+(e_t,e_t)(s_++s_-)
+2g_+(e_t,v)
\right](s_+-s_-)\\
&\qquad=
-\Delta_\mu g(v_-,v_-).
\end{aligned}
}
\]
Show that the bracketed coefficient is positive. Consequently,
\[
\boxed{
s_+\geq s_-
\quad\Longleftrightarrow\quad
\Delta_\mu g(v_-,v_-)\leq0.
}
\]

The curvature entering these metrics and their field equations is the boundary-window curvature of S.II.4. At each compatible frame \(\ell\), it is
\[
\overline{\mathfrak R}_{\Pi}^{(\ell)ab}
=
\overline U_\Pi^{(\ell,a)}
\circ\overline U_\Pi^{(\ell,b)}
-
\overline U_\Pi^{(\ell,b)}
\circ\overline U_\Pi^{(\ell,a)},
\qquad a,b\in\Lambda.
\]
Its representation in the local component basis is
\[
\boxed{
\overline{\mathfrak R}_{\ell|j}^{ab}
=
\overline{\mathcal T}_{\ell\to j}
\circ
\overline{\mathfrak R}_{\Pi}^{(\ell)ab}
\circ
\overline{\mathcal T}_{j\to\ell}.
}
\]
Here \(\mathcal T_{\ell\to j}\) is the shared-root window alignment of S.III.2(iii). The record restriction of S.III.2(iv), event projector, and joint density operator then give the reduced curvature. All compatible contributions selected at the event enter that reduction.

Write
\[
\operatorname{Ric}_\pm,\qquad
R_\pm^{\mathrm{sc}},\qquad
T_\pm
\]
for the corresponding reduced Ricci tensors, scalar curvatures and independently constructed source tensors. Show from S.III.3(iv) that
\[
\boxed{
\begin{aligned}
\Delta_\mu\operatorname{Ric}_{\alpha\beta}
-\frac12
\left(
g_{+,\alpha\beta}R_+^{\mathrm{sc}}
-
g_{-,\alpha\beta}R_-^{\mathrm{sc}}
\right)
=
\kappa\,\Delta_\mu T_{\alpha\beta}.
\end{aligned}
}
\]

Evaluate this equality on the incoming null displacement \(v_-\). Using the preceding metric identity, show that
\[
\boxed{
\begin{aligned}
&
R_+^{\mathrm{sc}}
\left[
g_+(e_t,e_t)(s_++s_-)
+2g_+(e_t,v)
\right](s_+-s_-)\\
&\qquad=
2\left[
\kappa\,\Delta_\mu T(v_-,v_-)
-
\Delta_\mu\operatorname{Ric}(v_-,v_-)
\right].
\end{aligned}
}
\]
This is the finite relation between directional slowness, the source change, and the reduced window-curvature change.

Where \(R_+^{\mathrm{sc}}<0\), show that
\[
\boxed{
s_+>s_-
\quad\Longleftrightarrow\quad
\Delta_\mu\operatorname{Ric}(v_-,v_-)
>
\kappa\,\Delta_\mu T(v_-,v_-).
}
\]
Where \(R_+^{\mathrm{sc}}=0\), show that
\[
\Delta_\mu\operatorname{Ric}(v_-,v_-)
=
\kappa\,\Delta_\mu T(v_-,v_-),
\]
while the preceding null-metric equation continues to determine \(s_+-s_-\).

For a supported carrier contribution whose actual represented displacement is null, establish that its temporal and spatial components satisfy this same null equation through the Pauli interval identity of S.III.3(vi)(c). In a mixed carrier description, form the displacement quantities on the represented contributions before evaluating their conditional values by (b).

The slowness coefficients describe the metric displacement. The first supported arrival level is determined by the propagated carrier density operator and zero-event projections in (d).

In consequence, \(s_+>s_-\) means that the same spatial displacement \(v\) requires a larger future temporal component in the updated metric, and the displayed Einstein identity relates that increase to the actual source and curvature changes. The carrier recurrence in (d) determines how its conditional description continues along the supported branches and whether \(\mathsf P_{j_n}^{J}(0)\) selects an incident contribution, so the metric comparison and arrival test concern the same local-history-conditioned system.

**(f) Continuity throughout event space**

The event-space update groups the same compatible contributions by their incoming and receiving coordinates. This gives an exact continuity identity for the record-diagonal count, mass and momentum observables.

For such an observable, write
\[
\mathsf O_\pm
=
\sum_{\eta\in\Lambda^{L-1}}
E_{\eta\eta}^{\Lambda^{L-1}}
\otimes O_{\eta,\pm}.
\]
Define its weighted contribution in each suffix block by
\[
q_{\eta,\pm}
:=
\operatorname{Tr}
\left[
(\rho_\pm)_{\eta\eta}\,O_{\eta,\pm}
\right].
\]
For momentum components, express both sides in the receiving event basis using the component transformation \(L^\alpha{}_\beta(j\to j')\) of S.IV.5(iii).

Use the two conditional event coordinates
\[
x^-_\eta=x_{(j,\mu,\eta)|j},
\qquad
x^+_\eta=x_{(j',\eta)|j'}
\]
of S.V.6(i)(c). Define
\[
Q_\pm(M)
:=
\sum_{\eta:\,x^\pm_\eta\in M}q_{\eta,\pm}.
\]
For event coordinates \(x,y\), define
\[
J_{\mu,O}(x,y)
:=
\sum_{\substack{\eta\\x^-_\eta=x\\x^+_\eta=y}}
q_{\eta,-},
\]
\[
S_{\mu,O}(y)
:=
\sum_{\eta:\,x^+_\eta=y}
(q_{\eta,+}-q_{\eta,-}).
\]

Show that the first quantity is also
\[
\boxed{
J_{\mu,O}(x,y)
=
\operatorname{Tr}\!\left[
\rho_-\,
\mathsf P_\mu^{-+}(\{x\},\{y\})\,
\mathsf O_-
\right],
}
\]
using the paired event projector of S.V.6(i)(c).

Show, at every represented receiving event, that
\[
\boxed{
Q_+(\{y\})-Q_-(\{y\})
=
\sum_x
\left[
J_{\mu,O}(x,y)-J_{\mu,O}(y,x)
\right]
+
S_{\mu,O}(y).
}
\]
All sums are over the finite union of the represented event spectra.

For every event region \(M\), deduce
\[
\boxed{
\begin{aligned}
Q_+(M)-Q_-(M)
={}&
\sum_{\substack{x\notin M\\y\in M}}J_{\mu,O}(x,y)
-
\sum_{\substack{x\in M\\y\notin M}}J_{\mu,O}(x,y)\\
&+
\sum_{y\in M}S_{\mu,O}(y).
\end{aligned}
}
\]
The internal contributions cancel when the point identities are summed over the region.

For \(\mathsf O_\pm=I\), show that preservation of each matched suffix weight gives
\[
\boxed{S_{\mu,I}(y)=0.}
\]
For a type count, spectral mass or momentum component, \(S_{\mu,O}\) gives the change of that observable among the contributions selected at the receiving event.

These are weighted conditional contributions determined by the local history. Subsequent branch selections refine their density operator, and carrier arrival is tested by (d).

**(g) Momentum exchange and the zero-event projector**

The momentum balance concerns the event selected by \(\mathsf P_{j'}^J(0)\) of S.III.2(i) and S.V.2(iii), where \(0=(0,0,0,0)\) denotes zero relative event coordinates of the updated local frame \(j'=(j,\mu)\). Its terms are the change of the local frame’s momentum, specified by \(\widehat p_{\mathrm{loc},\pm}^{\alpha}\) in S.IV.5(iii), and the combined change of the carrier momenta \(\widehat p_{\mathrm{inc},\pm}^{\alpha}\) specified there for the same event selection.

Define
\[
\mathsf P_+^0:=\mathsf P_+(\{0\}),
\qquad
\mathsf P_-^0
:=
\overline{\mathcal U_\mu^\dagger}[\mathsf P_+^0].
\]
The projector \(\mathsf P_-^0\) expresses the selection by \(\mathsf P_{j'}^J(0)\) in the representation before the update. In the notation of S.V.6(i)(c), it selects contributions satisfying \(x_\eta^+=0\), including contributions whose earlier coordinates \(x_\eta^-\) are nonzero.
\[
\rho_-^0:=\mathsf P_-^0\rho_-\mathsf P_-^0,
\qquad
\rho_+^0:=\mathsf P_+^0\rho_+\mathsf P_+^0.
\]
Show that
\[
\boxed{
\rho_+^0=\overline{\mathcal U_\mu}[\rho_-^0],
\qquad
\operatorname{Tr}\rho_+^0=\operatorname{Tr}\rho_-^0.
}
\]

The occurrence representation is the one constructed in S.IV.5(ii). Let
\[
\Phi_-=\bigoplus_\xi\Phi_{-,\xi},
\qquad
\Phi_+=\bigoplus_\eta\Phi_{+,\eta}
\]
be its inclusions before and after the update. Write
\[
\rho_{\mathrm{joint},\pm}^{0}
:=
\Phi_\pm^\dagger\circ\rho_\pm^0\circ\Phi_\pm.
\]
Denote the actual joint comparison called \(\mathcal U_\mu\) in S.IV.5(ii) by \(\mathcal U_\mu^{\mathrm{joint}}\) in this subitem. Establish that the complete recurrence restricts to
\[
\boxed{
\rho_{\mathrm{joint},+}^{0}
=
\overline{\mathcal U_\mu^{\mathrm{joint}}}
[\rho_{\mathrm{joint},-}^{0}].
}
\]

Use the four independently constructed spectral momentum operators of S.IV.5(iii),
\[
\widehat p_{\mathrm{loc},-}^{\alpha},
\quad
\widehat p_{\mathrm{loc},+}^{\alpha},
\quad
\widehat p_{\mathrm{inc},-}^{\alpha},
\quad
\widehat p_{\mathrm{inc},+}^{\alpha}.
\]
The operator \(\widehat p_{\mathrm{loc},-}^{\alpha}\) uses the Bures temporal direction of the completed step into \(j\). The operator \(\widehat p_{\mathrm{loc},+}^{\alpha}\) uses the temporal direction of the selected step into \(j'\). Each \(\widehat p_{\mathrm{inc},\pm}^{\alpha}\) is the spectral sum of S.IV.5(iii) over the carrier occurrences selected by \(\mathsf P_\pm^0\), evaluated in its indicated representation.

For \(a\in\{\mathrm{loc},\mathrm{inc}\}\), define
\[
D_{\mu,a}^{\alpha}
:=
\overline{(\mathcal U_\mu^{\mathrm{joint}})^\dagger}
[\widehat p_{a,+}^{\alpha}]
-
\widehat p_{a,-}^{\alpha}.
\]
Show that the incident expectation agrees with the change in (f) selected by \(\mathsf P_{j'}^J(0)\):
\[
\boxed{
\operatorname{Tr}\!\left[
\rho_{\mathrm{joint},-}^{0}D_{\mu,\mathrm{inc}}^\alpha
\right]
=
\sum_{\eta:\,x_\eta^+=0}
(q_{\eta,+}^{\alpha}-q_{\eta,-}^{\alpha}).
}
\]

Let
\[
\widehat p_{\mathrm{tot},\pm}^{\alpha}
:=
\widehat p_{\mathrm{loc},\pm}^{\alpha}
+
\widehat p_{\mathrm{inc},\pm}^{\alpha}.
\]
Establish that the finite source conservation of S.III.3 is represented by the actual momentum intertwining identity
\[
\boxed{
\widehat p_{\mathrm{tot},+}^{\alpha}
\circ\mathcal U_\mu^{\mathrm{joint}}
=
\mathcal U_\mu^{\mathrm{joint}}
\circ\widehat p_{\mathrm{tot},-}^{\alpha}.
}
\]
Consequently, show
\[
\boxed{
D_{\mu,\mathrm{loc}}^\alpha
+
D_{\mu,\mathrm{inc}}^\alpha
=0
}
\]
and
\[
\boxed{
\Delta_\mu p_{\mathrm{loc}}^\alpha
+
\Delta_\mu p_{\mathrm{inc}}^\alpha
=0,
\qquad
\Delta_\mu p_a^\alpha
:=
\operatorname{Tr}
\left[
\rho_{\mathrm{joint},-}^{0}D_{\mu,a}^\alpha
\right].
}
\]
The source-conservation identification is to be established for these independently evaluated operators.

Finally, for three successive histories
\[
j_0\preceq j_1\preceq j_2,
\]
let \(\mathcal U_{rs}\) be the actual comparison from \(j_r\) to \(j_s\) on the same represented occurrence, and define
\[
D_{rs}^{\alpha}
:=
\overline{\mathcal U_{rs}^{\dagger}}[\widehat p_s^\alpha]
-\widehat p_r^\alpha,
\]
with components expressed in the common comparison basis. Show that
\[
\boxed{
D_{02}^{\alpha}
=
D_{01}^{\alpha}
+
\overline{\mathcal U_{01}^{\dagger}}[D_{12}^{\alpha}].
}
\]
For two admissible comparison orders \(\mathcal V_1,\mathcal V_2\) representing the same occurrence and endpoints, show that total momentum satisfies
\[
\boxed{
\overline{\mathcal V_1^\dagger}
[\widehat p_{\mathrm{tot},+}^{\alpha}]
=
\overline{\mathcal V_2^\dagger}
[\widehat p_{\mathrm{tot},+}^{\alpha}].
}
\]

The continuity equation accounts for changes of event incidence. The momentum balance at \(\mathsf P_{j'}^J(0)\) accounts for the momentum exchanged by the selected carrier occurrences and the local frame during its advance. Both use the same conditional operator and the same stationary refinement.

**(h) The zero-event momentum balance and its conditional event-space description**

The local frame \(j\in\Lambda^k\) advances to \(j'=(j,\mu)\in\Lambda^{k+1}\). Its interaction with incident carriers is selected by the zero-event projector \(\mathsf P_{j'}^J(0)\), as specified in (g). A nonlocal event coordinate \(x\in\mathbb R^4_{|j}\), however, selects compatible contributions through the event projector of S.III.2(i):
\[
\mathsf P_j^J(\{x\})
=
\sum_{\ell:\,x_{\ell|j}=x}E_{\ell\ell}^{J}.
\]
When several joint eigenlines contribute, this projector has rank greater than one and does not itself specify a particular rank-one local frame. Its selected density operator describes those contributions relative to \(j\), including their unresolved correlations.

The rank of the event projector counts the selected joint eigenlines. It does not require the selected density operator to have that same rank.

The conditional carrier density operator is \(\rho_{L|j_n}^{q,a}\) of S.V.2(ii), where \(q\) identifies the source event and \(a\) identifies the carrier occurrence as in S.V.2(i). For compatible continuations \(j_n=(j,\eta)\), \(\eta\in\Lambda^n\), its event contribution is evaluated relative to the reached local frame \(j_n\), using \(\mathsf P_{j_n}^J(M)\). S.V.2(iv) retains the complete selected continuation, and S.V.2(iii) tests carrier arrival with \(\mathsf P_{j_n}^J(0)\).

The following comparison distinguishes the momentum exchanged in one selected interaction from the change obtained by evaluating an event region in two successive conditional snapshots.

Use the density operators \(\rho_\pm\), unitary comparison \(\mathcal U_\mu\), and event projectors \(\mathsf P_\pm(M)\) defined at the beginning of S.V.6(iii). For an event region \(M\subseteq\mathbb R^4\), define
\[
\rho_\pm^M
:=
\mathsf P_\pm(M)\rho_\pm\mathsf P_\pm(M).
\]
These selected density operators retain their trace weights.

The receiving event selection, expressed before the update, is
\[
\widetilde{\mathsf P}_-(M)
:=
\overline{\mathcal U_\mu^\dagger}
[\mathsf P_+(M)],
\qquad
\widetilde\rho_-^M
:=
\widetilde{\mathsf P}_-(M)\rho_-
\widetilde{\mathsf P}_-(M).
\]

**Theorem — Comparison of the same selected contributions.**

Show that the complete unitary update gives
\[
\boxed{
\rho_+^M
=
\overline{\mathcal U_\mu}
[\widetilde\rho_-^M],
\qquad
\operatorname{Tr}\rho_+^M
=
\operatorname{Tr}\widetilde\rho_-^M.
}
\]
The operators \(\widetilde\rho_-^M\) and \(\rho_+^M\) therefore select the same contributions before and after the update. In contrast, \(\rho_-^M\) uses their earlier event coordinates.

Let \(\mathsf O_\pm\) be the corresponding count, mass, or momentum observables of (f), with momentum components expressed in its common comparison basis. Write
\[
Q_\pm(M):=\operatorname{Tr}(\rho_\pm^M\mathsf O_\pm),
\qquad
D_{\mu,O}
:=
\overline{\mathcal U_\mu^\dagger}[\mathsf O_+]
-\mathsf O_-.
\]
Show that
\[
\boxed{
\begin{aligned}
Q_+(M)-Q_-(M)
={}&
\operatorname{Tr}
\!\left(\widetilde\rho_-^M D_{\mu,O}\right)\\
&+
\operatorname{Tr}
\!\left[
(\widetilde\rho_-^M-\rho_-^M)\mathsf O_-
\right].
\end{aligned}
}
\]
The first term is the change of the observable among the same selected contributions. The second term accounts for the difference between selection by the receiving coordinates and selection by the earlier coordinates.

This identity follows by substituting the unitary update, applying cyclicity of the trace, and adding and subtracting
\(\operatorname{Tr}(\widetilde\rho_-^M\mathsf O_-)\). It requires no decomposition of the density operator into independently propagated particles.

For \(M=\{0\}\), the selection used in (g) is precisely the receiving selection above. Its local-plus-incident momentum change is therefore
\[
\boxed{
\Delta_\mu p_{\mathrm{loc}}^\alpha
+
\Delta_\mu p_{\mathrm{inc}}^\alpha
=
\operatorname{Tr}
\!\left[
\rho_{\mathrm{joint},-}^{0}
\left(
D_{\mu,\mathrm{loc}}^\alpha
+
D_{\mu,\mathrm{inc}}^\alpha
\right)
\right].
}
\]
The equality of this expression to zero is the momentum identity required in (g), for its independently constructed local and incident momentum operators.

At a general event region, even the identity observable satisfies
\[
\boxed{
Q_+(M)-Q_-(M)
=
\operatorname{Tr}
\!\left[
\rho_-
\left(
\widetilde{\mathsf P}_-(M)-\mathsf P_-(M)
\right)
\right],
\qquad
\mathsf O_\pm=I.
}
\]
Thus preservation of the complete density operator's trace does not require preservation of the weight assigned to the same coordinate region in successive snapshots. The conditional event selections must also be compared.

The resulting nonlocal description is a density-operator balance with the event-selection contribution displayed explicitly. Carrier arrival remains the condition of S.V.2(iii): incidence with the zero-event projector of the advancing local frame. A nonzero conditional contribution at another coordinate does not itself establish that arrival.

**(i) The recorded past and comparison of momentum changes**

An interaction selected in the local history is represented at a later local frame by the ordered comparisons along the recorded continuation. This comparison expresses its incoming and outgoing momentum operators in the same later representation, together with the conditional density operator of the unresolved participants.

Consider the histories
\[
j_0\in\Lambda^{k_0},
\qquad
j_1=(j_0,\nu)\in\Lambda^{k_0+1},
\qquad
j_2=(j_1,\zeta)\in\Lambda^{k_0+1+m},
\]
where
\[
\nu\in\Lambda,\qquad
\zeta\in\Lambda^m,\qquad m\geq0.
\]
The step \(j_0\to j_1\) is the earlier interaction, and \(j_2\) is the current local frame. The complete measured continuation is retained by the density-operator recurrence of S.V.2(iv).

Let \(\mathcal U_{01}\), \(\mathcal U_{12}\), and \(\mathcal U_{02}\) be the actual comparisons of (g), evaluated on the same retained joint occurrence support and represented at a common finite grade as in S.IV.5(ii). Show that their ordered composition satisfies
\[
\boxed{
\mathcal U_{02}
=
\mathcal U_{12}\circ\mathcal U_{01}.
}
\]

For each component \(\alpha\in\{t,x,y,z\}\), write the total momentum operators of the earlier interaction as
\[
\widehat p_0^\alpha
:=
\widehat p_{\mathrm{loc},-}^\alpha
+
\widehat p_{\mathrm{inc},-}^\alpha,
\qquad
\widehat p_1^\alpha
:=
\widehat p_{\mathrm{loc},+}^\alpha
+
\widehat p_{\mathrm{inc},+}^\alpha,
\]
using the independently constructed operators of S.IV.5(iii) and (g) for the step \(j_0\to j_1\). Define their difference in the initial representation by
\[
D_{01}^{\alpha}
:=
\overline{\mathcal U_{01}^{\dagger}}
[\widehat p_1^\alpha]
-\widehat p_0^\alpha.
\]

**Theorem — The later comparison gives the transported earlier momentum difference.**

Show that
\[
\boxed{
\overline{\mathcal U_{12}}[\widehat p_1^\alpha]
-
\overline{\mathcal U_{02}}[\widehat p_0^\alpha]
=
\overline{\mathcal U_{02}}[D_{01}^{\alpha}].
}
\]
All components are expressed in the same transported comparison basis. This identity follows by applying \(\overline{\mathcal U_{02}}\) to the definition of \(D_{01}^{\alpha}\), distributing the adjoint action over the difference, and using
\[
\mathcal U_{02}\circ\mathcal U_{01}^{\dagger}
=\mathcal U_{12}.
\]

Let \(\sigma_2\) be any density operator on the same represented joint occurrence space, with its conditional trace weight retained. Show that the corresponding expectation difference is
\[
\boxed{
\begin{aligned}
&\operatorname{Tr}\!\left[
\sigma_2\,
\overline{\mathcal U_{12}}[\widehat p_1^\alpha]
\right]
-
\operatorname{Tr}\!\left[
\sigma_2\,
\overline{\mathcal U_{02}}[\widehat p_0^\alpha]
\right]\\
&\qquad=
\operatorname{Tr}\!\left[
\sigma_2\,
\overline{\mathcal U_{02}}[D_{01}^{\alpha}]
\right].
\end{aligned}
}
\]
This follows by pairing the operator identity with \(\sigma_2\) and applying linearity of the trace. It therefore applies to the conditional density operators retained after subsequent branch selections, including their unresolved joint correlations.

The recorded continuation determines the comparison operators, while the conditional density operator determines the weighting of the represented momentum difference. The formulas permit different event coordinates in the successive local frames and do not require a pure density operator for every participant.

### S.V.6(iv) The window action, momentum response, and coupling tensors

A parent window \(U_{{\rm win},k}^{(j)}\in U(4)\) advances by the refinement of S.II.2(iii). The outgoing compatible-completion direction \(V_{k+1}^{(j)}\) determines the four simultaneous child windows
\[
\boxed{
U_{{\rm win},k+1}^{(j,\nu)}
=
U_\Pi^{(j,\nu)}
=
\mathscr K_\nu V_{k+1}^{(j)}\mathscr K_\nu^\dagger,
\qquad \nu\in\Lambda.
}
\]
This subsection expresses their momentum response using the positive quadratic \(A_{j,c}\) and its spectral resolution from S.IV.3(iii), (v) and (vii), together with the event projector \(\mathsf P_{j'}^J(M)\) of S.III.2(i), represented on the matched occurrence as in S.IV.5(ii).

Fix
\[
j\in\Lambda^k,\qquad
j'=(j,\mu)\in\Lambda^{k+1},\qquad
\Lambda=\{t,x,y,z\},
\]
and write
\[
V:=V_{k+1}^{(j)}
\in U(B(\mathbb C^2))\cong U(4)
\]
for the parent direction of S.II.2(iii). Its closed step in the receiving coordinates is \(\mathcal D_j\) of S.V.0(i).

The trace pairing gives the orthonormal window basis
\[
\boxed{
\widehat e_a:=\frac{\sigma_a}{\sqrt2},
\qquad
(\widehat e_a\mid\widehat e_b)=\delta_{ab},
\qquad
\Pi_a=|\widehat e_a)(\widehat e_a|.
}
\]
The boundary algebra is
\[
\mathfrak M_j=B(B(\mathbb C^2)).
\]

#### (a) The four child components of the parent window

The closed step of S.V.0(i) sends the blank register and the incoming window into all four child components. Its restriction to the blank register is the map
\[
\iota_j:B(\mathbb C^2)
\longrightarrow
\ell^2(\Lambda)\otimes B(\mathbb C^2)
\]
given by
\[
\boxed{
\iota_j u
:=
\mathcal D_j(|t\rangle\otimes u)
=
\sum_{a\in\Lambda}
|a\rangle\otimes
\mathscr K_a^\dagger\Pi_a Vu .
}
\]

Show that the Pauli alignment satisfies
\[
\mathscr K_a^\dagger\Pi_a
=
|\widehat e_t)(\widehat e_a|,
\]
and consequently
\[
\boxed{
\iota_j u
=
\sum_{a\in\Lambda}
(\widehat e_a\mid Vu)\,|a\rangle\otimes \widehat e_t,
\qquad
\iota_j^\dagger\iota_j=I_4.
}
\]

For \(X\in\mathfrak M_j\), let \(X^\Lambda\) denote its matrix in the ordered Pauli basis:
\[
(X^\Lambda)_{ab}:=(\widehat e_a\mid X\widehat e_b).
\]
Show that the full operator produced by the step is
\[
\boxed{
\iota_jX\iota_j^\dagger
=
\bigl(\overline V[X]\bigr)^\Lambda\otimes\Pi_t .
}
\]
In particular, its block with child indices \(a,b\) is
\[
\boxed{
\bigl(\iota_jX\iota_j^\dagger\bigr)_{ab}
=
(\widehat e_a\mid VXV^\dagger \widehat e_b)\,\Pi_t .
}
\]
The terms with \(a\ne b\) remain part of the same operator.

For every \(A,B\in\mathfrak M_j\), show that
\[
\boxed{
\begin{aligned}
\iota_j^\dagger
\left(A^\Lambda\otimes I_4+I_\Lambda\otimes B\right)
\iota_j
={}&
\overline{V^\dagger}[A]
+(\widehat e_t\mid B\widehat e_t)\,I_4 .
\end{aligned}
}
\]
Deduce the finite one-step identity
\[
\boxed{
\iota_j^\dagger(A^\Lambda\otimes I_4)\iota_j-A
=
V^\dagger(AV-VA).
}
\]

These identities locate the complete incoming operator in the new four-way factor while identifying the internal window corner with \(\Pi_t\). They follow from the actual components of \(\mathcal D_j\).

**Hint.** Since \(\sigma_a^\dagger\sigma_a=I_2\),
\[
\mathscr K_a^\dagger \widehat e_a=\widehat e_t,
\qquad
\mathscr K_a^\dagger\Pi_a=|\widehat e_t)(\widehat e_a|.
\]
Substitution into the blank-register component gives
\[
\begin{aligned}
\bigl(\iota_jX\iota_j^\dagger\bigr)_{ab}
&=
|\widehat e_t)(\widehat e_a|VXV^\dagger|\widehat e_b)(\widehat e_t|\\
&=
(\widehat e_a\mid VXV^\dagger \widehat e_b)\,\Pi_t,
\end{aligned}
\]
while summing the component Gram operators gives
\[
\iota_j^\dagger\iota_j
=
V^\dagger\left(\sum_a\Pi_a\right)V
=I_4.
\]
To evaluate
\[
\iota_j^\dagger(A^\Lambda\otimes I_4)\iota_j
\quad\text{and}\quad
\iota_j^\dagger(I_\Lambda\otimes B)\iota_j,
\]
substitute the component formula for \(\iota_j\) and expand \(A\) in the ordered basis \(\{\widehat e_a:a\in\Lambda\}\).
\[
\begin{aligned}
\iota_j^\dagger(A^\Lambda\otimes I_4)\iota_j
&=
V^\dagger
\left(
\sum_{a,b}(\widehat e_a\mid A\widehat e_b)|\widehat e_a)(\widehat e_b|
\right)V\\
&=V^\dagger AV,
\\
\iota_j^\dagger(I_\Lambda\otimes B)\iota_j
&=
(\widehat e_t\mid B\widehat e_t)\,
V^\dagger\left(\sum_a\Pi_a\right)V.
\end{aligned}
\]
The finite-change formula then follows by replacing \(A\) with \(V^\dagger VA\) in the subtraction.

#### (b) The generator on the window and on its represented operator space

The dilation also determines how a symmetry variation acts on window operators. The variation parameter describes a symmetry direction of this one completed hop, as in S.IV.5(vi).

Let
\[
H=H^\dagger\in\mathfrak M_j,
\qquad
H_{\mathrm{win}}:=VHV^\dagger.
\]
Show that the two expressions for the parent variation agree:
\[
\boxed{
V(\epsilon)
=
Ve^{i\epsilon H}
=
e^{i\epsilon H_{\mathrm{win}}}V.
}
\]

Write
\[
\mathcal H_{\mathrm{dil}}
:=
\ell^2(\Lambda)\otimes B(\mathbb C^2),
\qquad
\mathfrak N_j:=B(\mathcal H_{\mathrm{dil}}).
\]
The map induced by the blank-register restriction is
\[
\mathcal I_j:\mathfrak M_j\longrightarrow\mathfrak N_j,
\qquad
\mathcal I_j[X]:=\iota_jX\iota_j^\dagger.
\]
Its Hilbert–Schmidt adjoint is
\[
\mathcal I_j^\dagger[Y]
=
\iota_j^\dagger Y\iota_j.
\]
Show that
\[
\boxed{
\mathcal I_j^\dagger\circ\mathcal I_j
=
I_{\mathfrak M_j}.
}
\]

Define the generator on \(\mathcal H_{\mathrm{dil}}\) by
\[
H_{\mathrm{dil}}
:=
\mathcal D_j(I_\Lambda\otimes H)\mathcal D_j^\dagger.
\]
The corresponding generators on the two operator spaces are
\[
\mathsf H[X]:=HX-XH,
\qquad X\in\mathfrak M_j,
\]
and
\[
\widehat{\mathsf H}_j[Y]
:=
H_{\mathrm{dil}}Y-YH_{\mathrm{dil}},
\qquad Y\in\mathfrak N_j.
\]

Show that these generators are self-adjoint for their Hilbert–Schmidt pairings and satisfy
\[
\boxed{
H_{\mathrm{dil}}\iota_j=\iota_jH,
}
\]
\[
\boxed{
\widehat{\mathsf H}_j\circ\mathcal I_j
=
\mathcal I_j\circ\mathsf H,
\qquad
\mathcal I_j^\dagger
\circ\widehat{\mathsf H}_j
\circ\mathcal I_j
=
\mathsf H.
}
\]

Thus the represented generator and the window generator describe the action of the same parent variation.

**Hint.** Conjugation preserves powers, so
\[
(VHV^\dagger)^n=VH^nV^\dagger,
\qquad
e^{i\epsilon H_{\mathrm{win}}}
=
Ve^{i\epsilon H}V^\dagger.
\]
The same identity applied to the closed step gives
\[
\mathcal D_j(\epsilon)
=
\mathcal D_j(I_\Lambda\otimes e^{i\epsilon H})
=
e^{i\epsilon H_{\mathrm{dil}}}\mathcal D_j.
\]
On its blank-register column, unitarity therefore gives
\[
\begin{aligned}
H_{\mathrm{dil}}\iota_j u
&=
\mathcal D_j(I_\Lambda\otimes H)
\mathcal D_j^\dagger\mathcal D_j(|t\rangle\otimes u)\\
&=
\mathcal D_j(|t\rangle\otimes Hu)
=\iota_jHu.
\end{aligned}
\]
Taking the adjoint gives \(\iota_j^\dagger H_{\mathrm{dil}}=H\iota_j^\dagger\). Consequently,
\[
\begin{aligned}
\widehat{\mathsf H}_j[\mathcal I_j[X]]
&=
H_{\mathrm{dil}}\iota_jX\iota_j^\dagger
-\iota_jX\iota_j^\dagger H_{\mathrm{dil}}\\
&=
\iota_j(HX-XH)\iota_j^\dagger.
\end{aligned}
\]
Applying \(\mathcal I_j^\dagger\) gives the stated pullback. Self-adjointness follows directly from trace cyclicity:
\[
(Y\mid HX-XH)=(HY-YH\mid X).
\]

#### (c) The positive-root momentum in this representation

The momentum observable is supplied by the quadratic and spectral construction of S.IV.3. Its representation in the closed dilation must agree with that existing construction.

For an orthogonal sector projector \(\mathsf P_c^{(j)}\) of S.IV.2(i), let
\[
A_{j,c}^{1/2}
=
\sum_\lambda
\sqrt{\lambda}\,
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}
\]
be the positive root of S.IV.3(vii), extended by zero on the temporal line as in S.IV.5(iv).

For a real component \(v^\alpha\), define the window operator-space observable by its action
\[
\boxed{
\mathsf O_{j,c}^{\alpha}[X]
:=
v^\alpha\,
\mathsf P_c^{(j)}
\left[
A_{j,c}^{1/2}\,
\mathsf P_c^{(j)}[X]
\right].
}
\]
The identities below hold for every real \(v^\alpha\). In a momentum application, it is the transported temporal component of S.IV.3(vii), for which
\[
p^\alpha_{c,\lambda;\ell|j'}
=
\sqrt{\lambda}\,
\sum_{\beta\in\Lambda}
L^\alpha{}_\beta(\ell\to j')
e^\beta{}_{t;\ell|\ell}.
\]

The represented sector projector and represented positive root are
\[
\widehat{\mathsf P}_{j,c}
:=
\mathcal I_j\circ
\mathsf P_c^{(j)}
\circ\mathcal I_j^\dagger,
\qquad
A_{j,c}^{\mathrm{dil},1/2}
:=
\iota_jA_{j,c}^{1/2}\iota_j^\dagger.
\]
Show that
\[
\boxed{
\begin{aligned}
\bigl(
\mathcal I_j\circ
\mathsf O_{j,c}^{\alpha}
\circ\mathcal I_j^\dagger
\bigr)[Y]
=
v^\alpha\,
\widehat{\mathsf P}_{j,c}
\left[
A_{j,c}^{\mathrm{dil},1/2}
\,\widehat{\mathsf P}_{j,c}[Y]
\right].
\end{aligned}
}
\]
Write this represented observable as
\[
\widehat{\mathsf O}_{j,c}^{\alpha}
:=
\mathcal I_j\circ
\mathsf O_{j,c}^{\alpha}
\circ\mathcal I_j^\dagger.
\]

For every positive operator \(S\in B(\mathfrak M_j)\), define its sector spatial density operator by
\[
\boxed{
(\rho_{c}^{\mathrm{sp}})_{ab}
:=
\sum_{d\in\Lambda}
\left(
\mathsf P_c^{(j)}
\circ S\circ
\mathsf P_c^{(j)}
\right)_{(a,d),(b,d)},
\qquad a,b\in\{x,y,z\},
}
\]
where the matrix indices \((a,d)\) refer to the basis \(|\widehat e_a)(\widehat e_d|\) of \(\mathfrak M_j\).

Show that \(\rho_c^{\mathrm{sp}}\geq0\) and that
\[
\boxed{
\begin{aligned}
\operatorname{Tr}\!\left(
S\circ\mathsf O_{j,c}^{\alpha}
\right)
&=
v^\alpha\operatorname{Tr}
\left(\rho_c^{\mathrm{sp}}A_{j,c}^{1/2}\right)\\
&=
v^\alpha\sum_\lambda
\sqrt{\lambda}\,
\operatorname{Tr}\left(
\rho_c^{\mathrm{sp}}
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}
\right).
\end{aligned}
}
\]
This identifies the represented observable with the mass-weighted spectral momentum of S.IV.3(vii), including repeated spectral levels through their full eigenspace projectors.

**Hint.** The identity \(\iota_j^\dagger\iota_j=I_4\) gives
\[
\mathcal I_j[AX]
=
(\iota_jA\iota_j^\dagger)\,\mathcal I_j[X].
\]
Applying this identity between the two represented sector projections gives the displayed formula for \(\widehat{\mathsf O}_{j,c}^{\alpha}\).

The spatial density operator is obtained by the same matrix-index contraction appearing in its trace pairing. In particular,
\[
\begin{aligned}
\operatorname{Tr}(S\circ\mathsf O_{j,c}^{\alpha})
=
v^\alpha
\sum_{\substack{a,b\in\{x,y,z\}\\d\in\Lambda}}
&\left(
\mathsf P_c^{(j)}\circ S\circ\mathsf P_c^{(j)}
\right)_{(a,d),(b,d)}
(A_{j,c}^{1/2})_{ba}.
\end{aligned}
\]
Summing first over \(d\) gives
\(v^\alpha\operatorname{Tr}(\rho_c^{\mathrm{sp}}A_{j,c}^{1/2})\).
For positivity, define
\[
J_d:\mathcal G_j\longrightarrow\mathfrak M_j,
\qquad
J_dv:=|v)(\widehat e_d|.
\]
Then
\[
\rho_c^{\mathrm{sp}}
=
\sum_{d\in\Lambda}
J_d^\dagger\circ
\mathsf P_c^{(j)}\circ S\circ\mathsf P_c^{(j)}
\circ J_d
\geq0.
\]
Finally, orthogonality of the full eigenspace projectors gives
\[
\left(
\sum_\lambda\sqrt{\lambda}\,
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}
\right)^2
=
\sum_\lambda\lambda\,
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}
=A_{j,c}.
\]
The sum is positive, so it is the positive square root. Substituting it into the trace gives the stated spectral momentum sum.

#### (d) The event-selected momentum response

The event projector selects which represented contributions enter the momentum response. It acts on the same density operator and the same completed dilation as the momentum observable.

Let \(\rho\in B(\mathfrak N_j)\) be a positive density operator in the complete representation, with its conditional weight retained. Let \(Q\in B(\mathfrak N_j)\) be an orthogonal projector. For event localization, \(Q\) is the represented action of the event projector \(\mathsf P_{j'}^J(M)\) of S.III.2(i), with the identity on the accompanying occupation factors as in S.IV.5(ii). For incidence with the updated local frame, the region is
\[
M=\{0\},
\qquad
0=(0,0,0,0)
\]
in the relative event coordinates of \(j'\).

The event-selected source operator is
\[
\boxed{
S_Q
:=
\mathcal I_j^\dagger
\circ Q\circ\rho\circ Q
\circ\mathcal I_j.
}
\]
Show that \(S_Q\geq0\) and that it gives the trace identity
\[
\boxed{
\operatorname{Tr}\left(
\rho\circ Q\circ
\widehat{\mathsf O}_{j,c}^{\alpha}
\circ Q
\right)
=
\operatorname{Tr}\left(
S_Q\circ\mathsf O_{j,c}^{\alpha}
\right).
}
\]

For the symmetry variation of (b), define the fixed-observable momentum response by
\[
\boxed{
\begin{aligned}
\delta_H p_{j,c}^{\alpha}(\rho,Q)
:=
\left.\frac{d}{d\epsilon}\,
\operatorname{Tr}\left(
\overline{e^{i\epsilon\widehat{\mathsf H}_j}}[\rho]
\circ Q\circ
\widehat{\mathsf O}_{j,c}^{\alpha}
\circ Q
\right)\right|_{\epsilon=0}.
\end{aligned}
}
\]

Show that
\[
\boxed{
\delta_H p_{j,c}^{\alpha}(\rho,Q)
=
\operatorname{Tr}\left(
\rho\circ
i[Q\circ\widehat{\mathsf O}_{j,c}^{\alpha}\circ Q,
  \widehat{\mathsf H}_j]
\right).
}
\]
Using (b), show that this response is
\[
\boxed{
\begin{aligned}
\delta_H p_{j,c}^{\alpha}(\rho,Q)
={}&
\operatorname{Tr}\left(
S_Q\circ i[\mathsf O_{j,c}^{\alpha},\mathsf H]
\right)\\
&+
\operatorname{Tr}\Bigl(
\rho\circ i\bigl(
[Q,\widehat{\mathsf H}_j]
\circ\widehat{\mathsf O}_{j,c}^{\alpha}\circ Q\\
&\hspace{39mm}
+Q\circ\widehat{\mathsf O}_{j,c}^{\alpha}
\circ[Q,\widehat{\mathsf H}_j]
\bigr)
\Bigr).
\end{aligned}
}
\]

Show that the complete expression is real. Both projector-commutator terms remain in the formula; their vanishing is not presumed.

This response is the generator contribution in S.IV.5(vi). Changes of the spectral observable, its temporal component, and the conditional event description remain part of the complete forward-step comparison specified there.

**Evaluation of the momentum change.**

The complete step determines the momentum change from its incoming density operator and the actual comparison \(\mathcal U_\mu\). The formulas below distinguish a definite incoming component, a density operator diagonal in that component, and the general coherent case.

Fix \(a\in\{\mathrm{loc},\mathrm{inc}\}\) and \(\alpha\in\Lambda\). The momentum operators \(\widehat p_{a,\pm}^{\alpha}\), density operators \(\rho_\pm\), and comparison \(\mathcal U_\mu\) are those of S.IV.5(ii)–(v). Thus
\[
\rho_+
=
\overline{\mathcal U_\mu}[\rho_-].
\]
Write their full eigenspace resolutions on the matched supports as
\[
\widehat p_{a,-}^{\alpha}
=
\sum_u u\,\mathsf P_{a,-,u}^{\alpha},
\qquad
\widehat p_{a,+}^{\alpha}
=
\sum_v v\,\mathsf P_{a,+,v}^{\alpha}.
\]
The sums run over distinct eigenvalues and retain the entire eigenspace at each repeated level.

The momentum change is
\[
\Delta_\mu p_a^\alpha
:=
\operatorname{Tr}\!\left(
\rho_+\widehat p_{a,+}^{\alpha}
\right)
-
\operatorname{Tr}\!\left(
\rho_-\widehat p_{a,-}^{\alpha}
\right).
\]

**A definite incoming component.** If the incoming density operator is supported on the eigenspace at \(u\),
\[
\rho_-
=
\mathsf P_{a,-,u}^{\alpha}
\circ\rho_-
\circ\mathsf P_{a,-,u}^{\alpha},
\]
show that its change is evaluated by
\[
\boxed{
\Delta_\mu p_a^\alpha
=
\sum_v(v-u)\,
\operatorname{Tr}\!\left(
\rho_-\circ\mathcal U_\mu^\dagger
\circ\mathsf P_{a,+,v}^{\alpha}
\circ\mathcal U_\mu
\right).
}
\]
Each trace is nonnegative and includes the weight of the selected occurrence.

**A density operator diagonal in the incoming component.** If
\[
\rho_-=
\sum_u
\mathsf P_{a,-,u}^{\alpha}
\circ\rho_-
\circ\mathsf P_{a,-,u}^{\alpha},
\]
show that
\[
\boxed{
\begin{aligned}
\Delta_\mu p_a^\alpha
=
\sum_{u,v}(v-u)\,
\operatorname{Tr}\Bigl(
&\rho_-\circ\mathsf P_{a,-,u}^{\alpha}
\circ\mathcal U_\mu^\dagger\\
&\circ\mathsf P_{a,+,v}^{\alpha}
\circ\mathcal U_\mu
\circ\mathsf P_{a,-,u}^{\alpha}
\Bigr).
\end{aligned}
}
\]

**The general coherent density operator.** Without either restriction above, show that
\[
\boxed{
\begin{aligned}
\Delta_\mu p_a^\alpha
=
\sum_{u,w,v}(v-u)\,
\operatorname{Tr}\Bigl(
&\mathsf P_{a,+,v}^{\alpha}
\circ\mathcal U_\mu
\circ\mathsf P_{a,-,u}^{\alpha}
\circ\rho_-\\
&\circ\mathsf P_{a,-,w}^{\alpha}
\circ\mathcal U_\mu^\dagger
\circ\mathsf P_{a,+,v}^{\alpha}
\Bigr).
\end{aligned}
}
\]
The terms with \(u\ne w\) retain the incoming coherences. Show that the complete sum is real and reduces to the preceding formulas under their stated conditions.

These formulas evaluate the change using the actual window comparison and the momentum levels obtained from S.IV.3. They do not require an independently assigned transition weight.

#### (e) Coupling tensors obtained from the momentum response

The effective generator obtained in S.IV.5(vi) determines which matrix indices enter the coupling contractions. On a complete rectangular sector \(P_L\mathfrak M_jP_R\), its action and matrix representation are
\[
\boxed{
H_{\rm eff}^{LR}[X]=H_LX-XH_R,
\qquad
H_{\rm eff}^{LR}
=
H_L\otimes I_s-I_r\otimes H_R^{\mathsf T}.
}
\]
Its decomposition from that section is
\[
\boxed{
\begin{aligned}
H_{\rm eff}^{LR}
&=
H_{\mathrm{left}}
+H_{\mathrm{right}}
+H_{\mathrm{relative}},\\
H_{\mathrm{left}}
&=H_L^0\otimes I_s,\\
H_{\mathrm{right}}
&=-I_r\otimes(H_R^0)^{\mathsf T},\\
H_{\mathrm{relative}}
&=(h_L-h_R)I_{rs}.
\end{aligned}
}
\]
The coupling tensors in this subitem are the matrices \(K_L\) and \(K_R\) obtained by evaluating the momentum-response contraction against these left and right tensor factors. Their defining index sums give
\[
\boxed{
\operatorname{Tr}(H_{\rm eff}^{LR}K)
=
\operatorname{Tr}(H_LK_L)
-
\operatorname{Tr}(H_RK_R).
}
\]
Thus \(K_L\) contains the response paired with the left generator, and \(K_R\) contains the response paired with the right generator. Their entries are obtained from the response operator \(K\) defined below.

Define
\[
\boxed{
K
:=
i\left(
S_Q\circ\mathsf O_{j,c}^{\alpha}
-
\mathsf O_{j,c}^{\alpha}\circ S_Q
\right).
}
\]
In the matrix-unit basis \(|\widehat e_a)(\widehat e_n|\), define
\[
\boxed{
(K_L)_{ab}
:=
\sum_{n\in\Lambda}K_{(a,n),(b,n)},
\qquad
(K_R)_{mn}
:=
\sum_{a\in\Lambda}K_{(a,n),(a,m)}.
}
\]

Show that the source-window response satisfies
\[
\boxed{
\begin{aligned}
\operatorname{Tr}\left(
S_Q\circ i[\mathsf O_{j,c}^{\alpha},\mathsf H]
\right)
&=
\operatorname{Tr}(\mathsf H\circ K)\\
&=
\operatorname{Tr}(HK_L)-\operatorname{Tr}(HK_R)\\
&=
\operatorname{Tr}\bigl(H(K_L-K_R)\bigr).
\end{aligned}
}
\]
Here the matrix of the source generator is
\[
\boxed{
\mathsf H
=
H\otimes I_4-I_4\otimes H^{\mathsf T}.
}
\]
The same \(H\) therefore supplies both terms of this window conjugation.

For a complete rectangular sector
\[
X:\operatorname{Ran}P_R\longrightarrow\operatorname{Ran}P_L
\]
of S.IV.2(v), let \(r=\operatorname{rank}P_L\) and \(s=\operatorname{rank}P_R\). The realized generators \(H_L,H_R\) of S.IV.5(vi) act by
\[
\mathsf H_{LR}[X]=H_LX-XH_R.
\]
For an operator \(K\) on this rectangular space, define
\[
(K_L)_{ab}
=
\sum_{n=1}^{s}K_{(a,n),(b,n)},
\qquad
(K_R)_{mn}
=
\sum_{a=1}^{r}K_{(a,n),(a,m)}.
\]
Show that
\[
\boxed{
\operatorname{Tr}\left[
\left(H_L\otimes I_s-I_r\otimes H_R^{\mathsf T}\right)K
\right]
=
\operatorname{Tr}(H_LK_L)-\operatorname{Tr}(H_RK_R).
}
\]

Decomposing \(H_L,H_R\) into their trace-free and scalar parts as in S.IV.5(vi), show that the same contraction is
\[
\boxed{
\operatorname{Tr}(H_L^0K_L)
-
\operatorname{Tr}(H_R^0K_R)
+
(h_L-h_R)\operatorname{Tr}K.
}
\]
These are the contractions with
\(H_{\mathrm{left}}\),
\(H_{\mathrm{right}}\), and
\(H_{\mathrm{relative}}\) defined there.

**Evaluation within a rectangular sector.**

For a complete rectangular sector of dimensions \(r\times s\), the coupling contraction has the following entrywise value:
\[
\boxed{
\begin{aligned}
\operatorname{Tr}(\mathsf H_{LR}K)
={}&
\sum_{a,b=1}^{r}
(H_L)_{ab}
\sum_{n=1}^{s}K_{(b,n),(a,n)}\\
&-
\sum_{m,n=1}^{s}
(H_R)_{mn}
\sum_{a=1}^{r}K_{(a,m),(a,n)}.
\end{aligned}
}
\]
Thus the prescribed result for a given sector is this finite sum, with \(K\) obtained from its represented density operator and momentum observable.

The dimensional cases are
\[
\boxed{
\operatorname{Tr}(\mathsf H_{LR}K)
=
\begin{cases}
(h_L-h_R)\operatorname{Tr}K,
&r=s=1,\\[1mm]
-\operatorname{Tr}(H_R^0K_R)
+(h_L-h_R)\operatorname{Tr}K,
&r=1,\ s>1,\\[1mm]
\operatorname{Tr}(H_L^0K_L)
+(h_L-h_R)\operatorname{Tr}K,
&r>1,\ s=1,\\[1mm]
\operatorname{Tr}(H_L^0K_L)
-\operatorname{Tr}(H_R^0K_R)
+(h_L-h_R)\operatorname{Tr}K,
&r>1,\ s>1.
\end{cases}
}
\]
For an isolated sector with \(K=i[S,\mathsf O]\), show that \(\operatorname{Tr}K=0\). A block restricted from a larger coupled space retains its actual value of \(\operatorname{Tr}K\).

**Scalar couplings.**

For the three factors of S.IV.5(vi), write
\[
B_3:=H_{\mathrm{left}},
\qquad
B_2:=H_{\mathrm{right}},
\qquad
B_1:=H_{\mathrm{relative}}.
\]
In the complete \((3,2)\) case, the operators whose scalar coefficients are evaluated are precisely the three terms of S.IV.5(vi):
\[
\boxed{
B_3=H_L^0\otimes I_2,\qquad
B_2=-I_3\otimes(H_R^0)^{\mathsf T},\qquad
B_1=(h_L-h_R)I_6.
}
\]

For a specified nonzero Hermitian generator \(H_i\), the only possible scalar satisfying \(B_i=g_iH_i\) is
\[
\boxed{
g_i=
\frac{\operatorname{Tr}(H_iB_i)}
     {\operatorname{Tr}(H_i^2)}.
}
\]
Show that this scalar gives the exact factorization precisely when
\[
\boxed{
\left\|B_i-
\frac{\operatorname{Tr}(H_iB_i)}
     {\operatorname{Tr}(H_i^2)}H_i
\right\|_{\mathrm{HS}}^2=0.
}
\]
A common coupling for a factor must satisfy this equality with the same \(g_i\) for all its prescribed generator directions.

If \(H_i=0\), the equation has no solution when \(B_i\ne0\); when \(B_i=0\), the action vanishes and that direction does not determine a scalar coupling.

#### (f) The momentum response from the corner tangent

S.IV.5(vii) derives the quadratic pairing
\[
g_{\mathrm B}(H,K)
=
\frac12\operatorname{Tr}(D_HD_K),
\qquad D_H=i[H,C],
\]
from the overlap of the rank-one corners, and identifies the corresponding quantum Fisher pairing with \(4g_{\mathrm B}\). This subitem determines the second direction that represents a momentum observable \(P\). That direction is
\[
\boxed{K_P=i[C,P].}
\]
The resulting identity expresses the momentum response as the pairing of the actual symmetry direction \(H\) with \(K_P\).

Let \(C\) be the orthogonal rank-one support projector of that comparison. For Hermitian operators \(H\) and \(P\) on the same space, put
\[
D_H:=i[H,C],
\qquad
K_P:=i[C,P].
\]
Show that
\[
\boxed{
CD_H+D_HC=D_H,
\qquad
CD_HC=0,
}
\]
and
\[
\boxed{
i[K_P,C]
=
CP+PC-2CPC.
}
\]

With the Bures pairing of S.IV.5(vii),
\[
g_{\mathrm B}(H,K)
=
\frac12\operatorname{Tr}(D_HD_K),
\]
show that
\[
\boxed{
\begin{aligned}
\operatorname{Tr}\bigl(C\,i[P,H]\bigr)
&=
\operatorname{Tr}(D_HP)\\
&=
2g_{\mathrm B}(H,K_P).
\end{aligned}
}
\]
Since the quantum Fisher pairing in this pure-corner comparison is \(4g_{\mathrm B}\), the momentum response is one half of that pairing evaluated on \(H\) and \(K_P\).

For the event-selected response, \(P\) is the represented Hermitian observable \(Q\circ\widehat{\mathsf O}_{j,c}^{\alpha}\circ Q\). The equality is applied to the complete corner before any restriction that produces a mixed density operator.

**Hint.** Expand the commutators using \(C^2=C\). This gives
\[
CD_H+D_HC=D_H,\qquad CD_HC=0,
\]
and
\[
D_{K_P}=i[K_P,C]=CP+PC-2CPC.
\]
Trace cyclicity then evaluates the pairing:
\[
\begin{aligned}
\operatorname{Tr}(D_HD_{K_P})
&=
\operatorname{Tr}\bigl(D_H(CP+PC-2CPC)\bigr)\\
&=
\operatorname{Tr}\bigl((D_HC+CD_H)P\bigr)
-2\operatorname{Tr}(CD_HCP)\\
&=
\operatorname{Tr}(D_HP)\\
&=
\operatorname{Tr}\bigl(C\,i[P,H]\bigr).
\end{aligned}
\]
This is \(2g_{\mathrm B}(H,K_P)\).

The symmetric logarithmic derivative equation is satisfied by \(2D_H\), because
\[
\frac12\bigl(C(2D_H)+(2D_H)C\bigr)=D_H.
\]
For two such directions, the Fisher pairing is therefore
\[
\begin{aligned}
\frac12\operatorname{Tr}
\left(C\bigl((2D_H)(2D_K)+(2D_K)(2D_H)\bigr)\right)
&=
2\operatorname{Tr}(D_HD_K)\\
&=4g_{\mathrm B}(H,K).
\end{aligned}
\]
For the event-selected momentum observable of (d),
\[
P=Q\circ\widehat{\mathsf O}_{j,c}^{\alpha}\circ Q,
\]
the calculation gives
\[
\boxed{
\delta_Hp_{j,c}^{\alpha}(C,Q)
=
2g_{\mathrm B}\!\left(
\widehat{\mathsf H}_j,\,
i[C,Q\circ\widehat{\mathsf O}_{j,c}^{\alpha}\circ Q]
\right).
}
\]
The pairing is evaluated at the corner \(C\). Its first argument is the window generator from (b); its second is determined by the event-selected momentum observable. For a weighted corner \(\rho=wC\), linearity gives the same expression multiplied by \(w\).

### S.V.7. Multipath dispersion and first arrival at the local frame

A snapshot assigns a location to a source event \(q\) relative to the present frame \(j\). How many more measurements will the observer make before a carrier from that event first contributes at the origin of the observer’s local frame? At every step the observer's accumulated history changes both the conditional description of the carrier and the frame in which incidence is tested [S.V.2]. The question therefore concerns all the compatible continuations of \(j\).

#### (i) First arrival over the next \(\Delta k\) measurements

Let \(j\in\Lambda^k\) be the present local history. After \(n\) further measurements along a continuation \(\eta\), the local history has length \(k+n\). Write
\[
\begin{gathered}\eta=(\eta_1,\ldots,\eta_{\Delta k})\in\Lambda^{\Delta k},\\
j_{k+n}=(j,\eta_1,\ldots,\eta_n)\in\Lambda^{k+n},\qquad 0\le n\le\Delta k.\end{gathered}
\]
There are \(4^{\Delta k}\) such continuations. The next outcome \(\sigma_{\eta_{n+1}}\) specifies the child used in the recurrence of S.V.2(ii). For one carrier occurrence \(a\), write \(\tau_a(q,\eta)\) for the first supported arrival \(n_*^{q,a}\) of S.V.6(iii)(d), evaluated along \(\eta\). It is the first \(n\) for which compression of the carrier density by the zero-event projector \(\mathsf P_{j_{k+n}}^{J}(0)\) gives a positive trace [S.V.2(iii)]. A later return to the origin counts only as a return.

**Theorem [Distribution of first supported arrival].** Fix a positive source-labelled contribution \(\rho_{\Delta k|j}^{q,a}\) of nonzero trace. Its continuation weights, with the source and occurrence held fixed, are
\[
p^{q,a}_{(j,\eta)|j}
=\frac{\operatorname{Tr}\!\left[\rho_{\Delta k|j}^{q,a}
 (E^J_{(j,\eta),(j,\eta)}\otimes I)\right]}
 {\operatorname{Tr}\rho_{\Delta k|j}^{q,a}}.
\]
Group the continuations in \(J_{\Delta k|j}\) by their first supported arrival index \(\tau_a(q,\eta)\). For \(0\le n\le\Delta k\), the distribution and its first moment are
\[
\boxed{\begin{aligned}
\mathbb P_{q,a|j}^{\Delta k}(n)
 &=\sum_{\substack{\eta\in\Lambda^{\Delta k}\\ \tau_a(q,\eta)=n}}
      p^{q,a}_{(j,\eta)|j},\\
\mathbb E_{q,a|j}^{\Delta k}[\tau_a]
 &=\sum_{\substack{\eta\in\Lambda^{\Delta k}\\p^{q,a}_{(j,\eta)|j}>0}}
     p^{q,a}_{(j,\eta)|j}\,\tau_a(q,\eta).
\end{aligned}}
\]
In the uniform case the probability is the number of continuations with \(\tau_a(q,\eta)=n\) divided by \(4^{\Delta k}\). The variance is positive precisely when two different arrival-time level sets have positive weight.

**Proof.** At each prefix the four child traces sum to the parent trace [S.V.2(v)]. Iterating gives the displayed terminal weights, since each selected comparison is unitary. They sum to one. On a continuation of positive weight, at \(n=\Delta k\) the only remaining suffix is empty and \(x_{j_{k+n}|j_{k+n}}=0\). The zero-event projector then acts as the identity. Thus every such continuation has a first supported arrival in the finite representation. Grouping by its unique first index proves the formulas. The variance is a sum of nonnegative weighted squares, which vanishes precisely when the index is constant on the positive support. \(\square\)

#### (ii) Linear propagation and the zero-event projector

The incidence at a given step and the distribution of first arrival answer different questions. A carrier present at the origin on three occasions contributes to three incidence snapshots and to one first arrival.

For a prefix \(u=(\eta_1,\ldots,\eta_n)\), write \(j_{k+n}=(j,u)\). The total incident weight for that prefix, relative to the initial trace, is
\[
\boxed{
\frac{\operatorname{Tr}\!\left[
\mathsf P^J_{j_{k+n}}(0)\rho_{\Delta k-n|j_{k+n}}^{q,a}
\mathsf P^J_{j_{k+n}}(0)\right]}
{\operatorname{Tr}\rho_{\Delta k|j}^{q,a}}
=\sum_{\substack{\xi\in\Lambda^{\Delta k-n}\\ x_{(j_{k+n},\xi)|j_{k+n}}=0}}
p^{q,a}_{(j,u,\xi)|j}.}
\]
Indeed the prefix selects a diagonal block of the joint density operator. The frame comparison acts unitarily on its accompanying factors and the zero-event projector selects the indicated suffixes. Taking the trace gives the sum. This calculation uses the full density operator and requires no independent-leaf assumption.

This is the response to one source, expressed in the successive receiving frames. For fixed comparisons and projectors, the unnormalized response is linear in the incident source density. The first positive response is a condition on its support.

**Corollary [A contribution localized at one initial event].** Suppose the contribution is initially supported on the single event \(q\) in the frame \(j\). Such a contribution can be examined by compressing the joint density with \(\mathsf P_j^J(\{q\})\otimes I\) and retaining the entire resulting block. This localization is an additional condition. In S.V.2 the source label by itself only identifies the origin of the information.

For every positive-weight continuation of that block,
\[
\boxed{\tau_a(q,\eta)=\min\{n:x_{j_{k+n}|j}=q\}.}
\]
In particular one can compute the first arrival using the successive prefixes expressed in the initial frame.

**Proof.** The affine update in G025 subtracts the same one-step origin from both positions and applies the same invertible real transport. Equality of the two positions is therefore preserved in either direction. Applying this comparison along \(u\) gives
\[
 x_{(j_{k+n},\xi)|j_{k+n}}=0
 \quad\Longleftrightarrow\quad
 x_{(j_{k+n},\xi)|j}=x_{j_{k+n}|j}.
\]
For the selected contribution every suffix of positive weight on the right has \(x_{(j_{k+n},\xi)|j}=q\). Hence either all its positive weight is incident at this prefix or none is. The earliest such prefix proves the assertion. \(\square\)

**Green response for first arrival.** In the localized case one can evaluate all the first-arrival weights from the original joint density. For a fixed event \(q\), define the following refinement of the fixed-step response in §13.1 of the Technical Review. Retain the histories in the initial event fiber only on their first visit to \(q\).
\[
\mathsf G_{q|j}^{J;\Delta k}(n)
=\sum_{\substack{\eta\in\Lambda^{\Delta k}\\
 x_{(j,\eta)|j}=q,\ x_{j_{k+n}|j}=q\\
 x_{j_{k+m}|j}\ne q\ \text{for all }m<n}}
 E^J_{(j,\eta),(j,\eta)}\otimes I .
\]
The summands for different \(n\) are disjoint. Their sum over \(n\) is precisely the initial event projector extended by the identity. For the source contribution before event selection, define
\[
G_{q,a|j}^{\Delta k}(n)=
\operatorname{Tr}\!\left[\rho_{\Delta k|j}^{q,a}\,
\mathsf G_{q|j}^{J;\Delta k}(n)\right].
\]
The conditional mean for this event is therefore
\[
\boxed{\displaystyle
\frac{\sum_{n=0}^{\Delta k}n\,G_{q,a|j}^{\Delta k}(n)}
     {\sum_{n=0}^{\Delta k}G_{q,a|j}^{\Delta k}(n)}}
\]
whenever the denominator is positive. This expression weights each history once. No further factor of \(4^{-\Delta k}\) multiplies the trace.

The one-step evolution is linear for fixed operators. The position \(x_{j_{k+n}|j}\) is obtained by accumulating the one-hop basis columns [D062(d), S.III.3(ii)] after transport into the initial frame [S.III.3(vi)]. The transport used for the next column depends on the preceding outcomes. In Planck units the accumulated length assigned to \(n\) elementary steps is \(n\ell_P\). The spatial separation in an event snapshot is a different quantity.

At fixed geometry and fixed event fiber the first-arrival mean is linear in the normalized path weights. As the event varies, the paths entering the expectation, their first arrivals and the normalization can all change. The conditional mean need not scale in proportion to the initial spatial separation.

#### (iii) Scope of the finite comparison

A finite suffix eventually empties. For a question about arrival over *all* future measurements, the choice of final grade must not set the arrival time. In a consistent family, each prefix has the same probability and incidence test under every further extension of the comparison. Let \(F_n\) be the set of length-\(n\) prefixes at which the first supported arrival occurs. Their continuation sets are disjoint. With consistent prefix weights \(p(u)\),
\[
f_n=\sum_{u\in F_n}p(u),\qquad
P(\tau=\infty)=1-\sum_{n\ge0} f_n,\qquad
\mathbb E[\tau\mid\tau<\infty]
=\frac{\sum_{n\ge0}n f_n}{\sum_{n\ge0} f_n}
\]
when the denominator is positive, with a finite mean if the numerator converges. In the uniform case \(f_n=4^{-n}|F_n|\). Each first-arrival prefix contributes once regardless of how many longer continuations it has.

This last extension is conditional. S.V.2(v) establishes consistency down a fixed finite comparison. Extending the final grade can move the factors representing the carrier in D055. Consistency for the same physical source across such comparisons requires its own proof. A supported incidence also needs a measurement rule to give the probability of a first recorded detection.
