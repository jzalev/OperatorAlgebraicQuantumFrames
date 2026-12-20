# Recursive boundary alignment and recovery

## Introduction

In [*Operator Algebraic Quantum Frames*](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1), a sequence of measurement outcomes describes the history of a local frame. At each step of the construction, the dimension of the frame’s support [doubles](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartI.md?plain=1#L229-L257). The space of operators on that support acquires a new four-dimensional tensor factor. We call this newest factor the *boundary window*.

As the history grows, how much of the preceding frame do we need to retain to recover the action on the next window?

In the recursion of [S.II.2](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartII.md?plain=1#L258-L475), the change from one frame to the next **acts on two consecutive windows**. It acts as the identity on all earlier factors. As it turns out, one $16\times16$ block and the preceding $4\times4$ window suffice to recover the new window.

Can the window operators obtained over all finite histories approximate every unitary $4\times4$ matrix? [Section 4 below](#4-which-windows-does-the-tree-enumerate) examines how the answer depends on the family of frame comparisons.

In the [positive-curvature realization used in the main challenge](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution.lean#L19-L36), the boundary window operator $U_{\mathrm{win},k}^{(j)}$ depends only on the final measurement outcome $\sigma_{j_k}$. At each grade $k\geq 1$, the $4^k$ labelled histories yield exactly four distinct window operators, one for each possible final outcome.

## 1. Challenge

Consider a sequence of quantum measurements in which each successive measurement enlarges the operator space by a four-dimensional tensor factor. The problem is to determine whether the change in the boundary action can be expressed recursively, using operators of fixed dimension independently of the length of the measurement history.

### Definition [Measurement history]

Let $\Lambda=\{t,x,y,z\}$ be the four-symbol alphabet used to describe the path of a local frame. At each step the label $\mu\in\Lambda$ identifies the branch corresponding to the measurement outcome $\sigma_\mu$. The four outcomes are the identity $\sigma_t=I_2$ and the three Pauli matrices $\sigma_x,\sigma_y,\sigma_z$.

Hence, a local measurement history of length $k$ is a word $j=(j_1,\ldots,j_k)\in\Lambda^k$. A measurement with outcome $\sigma_\mu$ extends this history to $(j,\mu)\in\Lambda^{k+1}$.

### Definition [Operator space and frame action]

Let $\mathcal W=B(\mathbb C^2)$ carry the Hilbert–Schmidt inner product $\langle X,Y\rangle=\operatorname{Tr}(X^\dagger Y)$ of [S.I.0](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartI.md?plain=1#L35-L40). Denote by $\mathcal W_r$ the copy of $\mathcal W$ introduced at step $r$ by the tensor factorization in [S.II.2(iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartII.md?plain=1#L330-L347), and define

$$
\mathcal E_k=\bigotimes_{r=1}^{k}\mathcal W_r,
\qquad
\mathcal A_k=B(\mathcal E_k),
\qquad
\mathcal E_0=\mathbb C.
$$

For a unitary operator $U$, write $\overline U[X]=UXU^\dagger$ for its adjoint action. Composition of adjoint actions is denoted by $\circ$.

Each measurement outcome induces a unitary operator $\mathscr K_\mu\in U(\mathcal W)$ by left multiplication, $\mathscr K_\mu[X]=\sigma_\mu X$.

### Definition [Successive frame comparisons]

For each history $j\in\Lambda^k$, let $F_{k+1}^{(j)}$ be a unitary operator on $\mathcal E_{k+1}$ whose adjoint action on the inherited algebra satisfies

$$
\overline F_{k+1}^{(j)}[A\otimes I_4]
=
\left(
\overline{\mathscr K}_{j_1}\otimes\cdots\otimes
\overline{\mathscr K}_{j_k}
\right)[A]\otimes I_4,
\qquad A\in\mathcal A_k.
$$

The four child endpoints are obtained from this single operator by

$$
\mathcal U_{k+1}^{(j,\mu)}
=
(I_{\mathcal E_k}\otimes\mathscr K_\mu)
F_{k+1}^{(j)}.
$$

At the initial frame, set $\mathcal U_0^{(\emptyset)}=1$ and $U_{\mathrm{win},0}^{(\emptyset)}=I_4$. The first measurement determines the boundary window

$$
U_{\mathrm{win},1}^{(\mu)}
=
\mathcal U_1^{(\mu)}\mathscr K_\mu^\dagger.
$$

For $k\geq1$, let $\mathsf T_\mu^{(j)}$ denote any diagonal block of

$$
\mathcal U_{k+1}^{(j,\mu)}
\left(\mathcal U_k^{(j)}\otimes\mathscr K_\mu\right)^\dagger
$$

with respect to an orthonormal basis of $\mathcal E_{k-1}$. Each such block acts on $\mathcal W_k\otimes\mathcal W_{k+1}$ and has dimension $16\times16$.

The challenge is to show that the following theorem holds.

### Theorem [Recursive boundary alignment with compact support]

For every measurement history $j\in\Lambda^k$, $k\geq1$, and every subsequent measurement outcome $\sigma_\mu$, the change in boundary alignment is confined to two consecutive tensor factors and satisfies

$$
\boxed{
\begin{aligned}
\overline{\mathcal U}_{k+1}^{(j,\mu)}
={}&
\Bigl(
\operatorname{Id}_{\mathcal A_{k-1}}
\otimes
\bigl(\overline U_{\mathrm{win},k}^{(j)}\bigr)^{-1}
\otimes
\overline U_{\mathrm{win},k+1}^{(j,\mu)}
\Bigr)\\
&\circ
\Bigl(
\overline{\mathcal U}_k^{(j)}
\otimes\overline{\mathscr K}_\mu
\Bigr).
\end{aligned}
}
$$

The boundary window operators $U_{\mathrm{win},k}^{(j)}\in U(4)$ are uniquely determined in the given endpoint convention, independently of the choice of diagonal block, by the recursion

$$
\boxed{
U_{\mathrm{win},k+1}^{(j,\mu)}
=
\frac14
\operatorname{Tr}_{\mathcal W_k}
\left[
\left(
U_{\mathrm{win},k}^{(j)}\otimes I_4
\right)
\mathsf T_\mu^{(j)}
\right].
}
$$

## 2. Solution · Compact support and recovery

The hypothesis in §1 fixes the action of $F_{k+1}^{(j)}$ on every operator inherited from grade $k$. We first determine what freedom remains on the new factor.

Write $j'=(j,\mu)$, $\mathcal U_j=\mathcal U_k^{(j)}$ and $W_j=U_{\mathrm{win},k}^{(j)}$. Put $S_\emptyset=1$ and $S_j=\mathscr K_{j_1}\otimes\cdots\otimes\mathscr K_{j_k}$. The inherited action is conjugation by $S_j$ on $\mathcal E_k$. Consequently $(S_j^\dagger\otimes I_4)F_{k+1}^{(j)}$ commutes with every $A\otimes I_4$ for $A\in\mathcal A_k$.

Commutation with the diagonal matrix units of $\mathcal A_k$ forces the off-diagonal blocks to vanish. Commutation with the remaining matrix units makes all diagonal blocks equal. Thus there is a unique unitary $B_j\in U(\mathcal W)$ such that

$$
F_{k+1}^{(j)}=S_j\otimes B_j,
\qquad
\mathcal U_{j'}=S_j\otimes(\mathscr K_\mu B_j).
$$

This $B_j$ is the parent direction $V_{k+1}^{(j)}$ of [S.II.2(iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartII.md?plain=1#L332-L414). The same $B_j$ enters all four branches.

**Induction on the history length.** We prove that removing the last window from the endpoint leaves $S_j$. At the root set $\mathcal G_\emptyset=\widetilde{\mathcal U}_\emptyset=1$. For the first outcome $\sigma_\mu$, the initial formula in §1 gives $W_{(\mu)}=\mathscr K_\mu B_\emptyset\mathscr K_\mu^\dagger$, so $W_{(\mu)}^\dagger\mathcal U_{(\mu)}=\mathscr K_\mu=S_{(\mu)}$.

For $k\geq1$, suppose the alignment of the parent satisfies

$$
\mathcal G_j=I_{\mathcal E_{k-1}}\otimes W_j^\dagger,
\qquad
\widetilde{\mathcal U}_j=\mathcal G_j\mathcal U_j=S_j.
$$

Substituting this expression for $S_j$ in the child endpoint gives the recursion of [D039 and G012](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1#L819-L876),

$$
\mathcal U_{j'}=
(I_{\mathcal E_k}\otimes\mathscr K_\mu)
(I_{\mathcal E_k}\otimes B_j)
(\widetilde{\mathcal U}_j\otimes I_4).
\tag{1}
$$

Comparing the child with the aligned parent extended along the same branch gives

$$
\mathcal U_{j'}(\widetilde{\mathcal U}_j\otimes\mathscr K_\mu)^\dagger
=I_{\mathcal E_k}\otimes W_{j'},
\qquad
W_{j'}=\mathscr K_\mu B_j\mathscr K_\mu^\dagger.
\tag{2}
$$

The factor $W_{j'}$ is unitary and unique because conjugation preserves unitarity and $X\mapsto I_{\mathcal E_k}\otimes X$ is injective. Removing this window gives

$$
(I_{\mathcal E_k}\otimes W_{j'}^\dagger)\mathcal U_{j'}
=S_j\otimes\mathscr K_\mu=S_{j'},
$$

which completes the induction. For the identity outcome $\sigma_t$, left multiplication is the identity, so $W_{(j,t)}=B_j$.

### Theorem [Support on two successive windows]

For $k\geq1$, comparison with the *unaligned* parent gives

$$
\boxed{
\mathcal U_{j'}(\mathcal U_j\otimes\mathscr K_\mu)^\dagger
= I_{\mathcal E_{k-1}}\otimes W_j^\dagger\otimes W_{j'}.
}
\tag{3}
$$

**Proof.** Rewrite (2) as $\mathcal U_{j'}=(I_{\mathcal E_k}\otimes W_{j'})(\mathcal G_j\otimes I_4)(\mathcal U_j\otimes\mathscr K_\mu)$. Multiplication by the last factor's adjoint leaves $\mathcal G_j\otimes W_{j'}$. Substituting $\mathcal G_j$ gives (3). The inverse orientation acts on the old factor and the new orientation acts on the factor just appended. Taking the adjoint action of the product gives the barred recursion in §1, since $\overline{UV}=\overline U\circ\overline V$ and $\overline{U^\dagger}=(\overline U)^{-1}$. $\square$

### Corollary [Recovery by one partial trace]

In any orthonormal basis of $\mathcal E_{k-1}$, every diagonal block of the left side of (3) is the same matrix $\mathsf T_\mu^{(j)}$. Every off-diagonal block is zero. Thus a single diagonal block gives

$$
\mathsf T_\mu^{(j)}=W_j^\dagger\otimes W_{j'},
\qquad
\boxed{
W_{j'}=\frac14\operatorname{Tr}_{\mathcal W_k}
\left[(W_j\otimes I_4)\mathsf T_\mu^{(j)}\right].
}
\tag{4}
$$

Indeed the product under the trace is $I_4\otimes W_{j'}$. Each of its four diagonal blocks equals $W_{j'}$. The trace sums those four blocks and division by four recovers the operator, including its phase in the chosen frame convention.

For example, on the step $(x,y)\to(x,y,z)$ there are four identical diagonal blocks in (3). At grade $k$ there are $4^{k-1}$ such blocks. The trace in (4) still sums just four terms. This bound concerns recovery **once the block is available**. Producing the block directly from the preceding state is a further question.

## 3. Identifying the window of the support advance

The support calculation determines **where to evaluate the action**. It gives four explicit inputs on which a proposed action can be checked. This is useful even when the basis of the ambient Hilbert space has no preferred order.

### Coordinates supplied by the advance

Let $P_k$ project onto the current support $\mathcal H_k$ and let $V_k$ be the Hilbert-space advance in [G002–G003](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1#L273-L290). It acts on the ambient Hilbert space, while $B_j$ acts on $\mathcal W$. Starting with $\mathcal H_0=\mathbb C$, the successive growing steps identify $\mathcal E_k$ of §1 with $B(\mathcal H_k)$.

By [S.I.1(ii–iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartI.md?plain=1#L188-L244), the innovation $D_k=P_k^\perp V_kP_k$ satisfies $D_k^\dagger D_k=\lambda_k P_k$ with $\lambda_k>0$. The old copy and the new orthogonal copy therefore give a unitary $\Phi_k:\mathcal H_k\otimes\mathbb C^2\to\mathcal H_{k+1}$ defined by

$$
\Phi_k(u\otimes e_0)=u,\qquad
\Phi_k(u\otimes e_1)=D_ku/\sqrt{\lambda_k}.
\tag{5}
$$

The two maps are isometries with orthogonal ranges. Together they span $\mathcal H_k+V_k\mathcal H_k$. Write $\Gamma_k(Y)=\Phi_kY\Phi_k^\dagger$ for the corresponding change of operator coordinates. In the resulting tensor coordinates put $Q_0^{(\emptyset)}=1$, $Q_k^{(j)}=\sigma_{j_1}\otimes\cdots\otimes\sigma_{j_k}$ and $\widehat\sigma_a=\sigma_a/\sqrt2$. The four extensions of $j$ span the boundary window $\mathbb C Q_k^{(j)}\otimes\mathcal W$ [C033](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1#L797-L817). For $\widehat Q_j=Q_k^{(j)}/\|Q_k^{(j)}\|_{\mathrm{HS}}$, the four actual boundary inputs are

$$
e_j(\widehat\sigma_a)=
\Gamma_k(\widehat Q_j\otimes\widehat\sigma_a),
\qquad a\in\Lambda.
\tag{6}
$$

### The ray and the local $U(2)$

Starting at the global unit corner, the successive comparisons along

$$
\emptyset\preceq(j_1)\preceq\cdots\preceq(j_1,\ldots,j_k)=j
$$

give one discrete ray in a common comparison grade [S.II.1(iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartII.md?plain=1#L84-L134). The present frame $j$ is the center of the **discrete Newman–Unti-like gauge** of [S.III.3(i)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartIII.md?plain=1#L774-L808). Its ordered prefixes form the historical tail. The designation describes how local coordinates are rooted and oriented. It imposes no continuum null-coordinate condition.

At this center, $U(2)$ acts on the two-copy factor in (5). The inherited operators act by $A\otimes I_2$, whose unitary commutant consists of $I_{\mathcal H_k}\otimes u$ with $u\in U(2)$. The operator space of the two-copy factor has the Pauli resolution

$$
\mathcal W=\mathbb C\sigma_t\oplus
\operatorname{span}_{\mathbb C}\{\sigma_x,\sigma_y,\sigma_z\}.
$$

The four-dimensional window is this space in the parent corner (6). The map $u\mapsto L_u$, $L_u[X]=uX$, embeds $U(2)$ as a proper closed subgroup of $U(\mathcal W)\cong U(4)$. Its image is compact and every $L_u$ commutes with all right multiplications. For example, transposition on $\mathcal W$ is unitary and fails this last test.

### A Pauli outcome and the direction of the step

**Which outcome was recorded?** The parent resolves the four components using $\Pi_a=|\widehat\sigma_a)(\widehat\sigma_a|$. Recording $\sigma_\mu$ appends the label $\mu$ to the history. In particular, the label $t$ in a history always denotes the identity outcome $\sigma_t$.

**Which way does the frame advance?** For any outcome $\sigma_\mu$ with a nonzero component, express the stationary predecessor and its selected component in the same grade. Denote their normalized operator vectors by $q_\uparrow,q_\mu$ and their rank-one projections by $C_\uparrow,C_\mu$. Orthogonality of the components gives $(q_\mu\mid q_\uparrow)>0$. The [Bures polar step](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartIII.md?plain=1#L680-L773) is therefore

$$
\boxed{
T_t^{(j,\mu;u)}
=\operatorname{Pol}\!\left(\sqrt{C_\mu}\sqrt{C_\uparrow}\right)
=|q_\mu)(q_\uparrow|.
}
$$

The subscript $t$ in $T_t^{(j,\mu;u)}$ denotes the **forward temporal direction**. The outcome $\sigma_\mu$ enters through the separate index $\mu$. This rank-one partial isometry has initial support $T_t^\dagger T_t=C_\uparrow$ and final support $T_tT_t^\dagger=C_\mu$. Reversing the factors under the polar map gives the adjoint of the step. The separate symbol $\mathsf T_\mu^{(j)}$ in (4) denotes the $16\times16$ block comparing two window orientations.

**Example [Outcome $\sigma_x$].** In the general two-copy refinement of [S.I.1(vi)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartI.md?plain=1#L340-L373), take $u=(I_2+i\sigma_x)/\sqrt2$ and select $\sigma_x$. Suppress the common normalized parent factor. Then $q_\uparrow=(\widehat\sigma_t+i\widehat\sigma_x)/\sqrt2$ and $q_x=i\widehat\sigma_x$. The polar step carries $q_\uparrow$ to $q_x$. Its final support has the two coordinate descriptions

$$
\underbrace{\Pi_x}_{\text{parent coordinates}}
\quad\xrightarrow{\ \overline{\mathscr K}_x\ }\quad
\underbrace{\mathscr K_x\Pi_x\mathscr K_x^\dagger=\Pi_t}_{\text{receiving coordinates}} .
$$

The history advances to $(j,x)$. Since $\sigma_x\sigma_x=I_2$, the arriving line is represented by $\mathbb C\sigma_t$ in the receiving frame. The recorded outcome remains $\sigma_x$. The [Lean support identities](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/JointBase.lean#L3397-L3416) implement this distinction for every branch of positive weight. The example uses the general Pauli refinement, before imposing the curvature and field conditions of §4.

### Proposition [Identification by four inputs]

Suppose the preceding endpoint has been matched. Let $X_\mu$ be the completed child endpoint obtained independently from the advancing comparison, expressed in the tensor coordinates (5). Align it with the same parent and branch as in (2) by forming

$$
M_\mu=X_\mu(\widetilde{\mathcal U}_j\otimes\mathscr K_\mu)^\dagger .
$$

Suppose $M_\mu$ commutes with every $A\otimes I_4$ for $A\in B(\mathcal E_k)$. Then $X_\mu$ agrees with (1) **if and only if** for each $a\in\Lambda$,

$$
\boxed{
M_\mu(\widehat Q_j\otimes\widehat\sigma_a)
=\widehat Q_j\otimes W_{j'}[\widehat\sigma_a].
}
\tag{7}
$$

**Proof.** Equation (2) gives necessity. Conversely, for any $Y\in\mathcal E_k$ choose $A=|Y)(\widehat Q_j|$. Commuting $A\otimes I_4$ through (7) replaces $\widehat Q_j$ on both sides by $Y$. The four Pauli inputs span $\mathcal W$, so $M_\mu=I_{\mathcal E_k}\otimes W_{j'}$. Multiplying by the aligned parent recovers (1). $\square$

If the parent direction is unknown, the same four evaluations recover the columns of each $W_{j'}$. All four outcomes come from one parent precisely when the matrices $\mathscr K_\mu^\dagger W_{j'}\mathscr K_\mu$ agree for every $\mu$. The branch for $\sigma_t$ then gives that parent directly.

### Recovering the boundary window from the closed measurement

Equation (5) uses the inherited action of $B(\mathcal H_k)$ on copies of the support. Equation (7) concerns a completed **operator** comparison, and its commutation test uses $B(B(\mathcal H_k))$ [window factorization](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/WindowExhaustion.lean#L73-L119). The two actions are on different spaces.

There is a direct way to see why the complementary realization in [G029](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1#L2354-L2366) alone does not identify them. In (5), the old copy is indexed by $0$. With $\overline P_k[Y]=P_kYP_k$, compression of the actual embedding gives

$$
\overline P_k e_j(X)=X_{00}\,\widehat Q_j
$$

with the old operator extended by zero. For $X=E_{00}$ this is nonzero. The embedding in G029 satisfies $\overline P_k e=0$ on **every** input. Thus the two embeddings cannot simply be equated.

Use the coordinates (5) to perform the closed measurement of [G008](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Challenge.md?plain=1#L456-L477) on the enlarged support. For an input $Q_k^{(j)}\otimes X$ with $X\ne 0$, every nonzero outcome has support $\mathcal H_{k+1}$. The same measurement supplies the four operator blocks $R_\nu=(\mathcal D_j)_{\nu t}$, where $t$ indexes the blank register column. Returning each block to the parent coordinates and summing gives

$$
\sum_{\nu\in\Lambda}\mathscr K_\nu R_\nu
=\sum_{\nu\in\Lambda}\Pi_\nu B_j=B_j.
$$

Expressing this sum in the receiving frame for outcome $\sigma_\mu$ gives the child endpoint $X_\mu=\widetilde{\mathcal U}_j\otimes(\mathscr K_\mu B_j)$ of (1). Hence $M_\mu=I_{\mathcal E_k}\otimes W_{j'}$ as in (2), which proves (7). The support advance fixes the two copies in (5). The closed measurement on those copies supplies the boundary action used for curvature and defects.

## 4. Which windows does the tree enumerate?

Distinct measurement histories can give the same window. We first count the operators that occur across all histories, then ask which histories have positive weight in a given record.

Here we count **distinct boundary window operators** in a common Pauli basis, over all labelled finite histories. Let $\mathcal B=\{B_j:j\in\Lambda^k,\ k\geq0\}$. Equation (2) gives the entire set, including the initial window,

$$
\mathcal R=\{I_4\}\cup\bigcup_{\mu\in\Lambda}
  \mathscr K_\mu\,\mathcal B\,\mathscr K_\mu^\dagger .
\tag{8}
$$

The union is finite over $\mu$, so taking its closure amounts to replacing $\mathcal B$ by its closure. This statement concerns windows at individual histories. The product of the windows along a word is a separate question.

### The submitted example has four child windows

At a fixed $0<R\leq4$, the [submitted realization](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution.lean#L19-L36) uses [one constant parent](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/WindowGeometry.lean#L133-L137) at every history. In the ordered Pauli basis $(\widehat\sigma_t,\widehat\sigma_x,\widehat\sigma_y,\widehat\sigma_z)$, put $s=A+iB$ with $A,B>0$, $A^2+B^2=1$ and $R=8AB$. Its four conjugates are specified by the following table. The indicated pair specifies a $2\times2$ block with zero diagonal. Each matrix is the identity on the other two lines.

| Outcome | Pauli line labels exchanged | Off-diagonal entries, upper then lower |
|---|---|---|
| $\sigma_t$ | $x,y$ | $1,\ s$ |
| $\sigma_x$ | $t,z$ | $-i,\ is$ |
| $\sigma_y$ | $t,z$ | $is,\ -i$ |
| $\sigma_z$ | $x,y$ | $-s,\ -1$ |

These are the [four Pauli conjugates](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/WindowGeometry.lean#L39-L65). The exchanged pair distinguishes the two groups. Within either group equality would require $s=-1$, excluded by $A>0$. Thus every positive grade has precisely four distinct boundary window operators across its $4^k$ labelled histories. Including the initial identity gives five operators over the whole tree.

**How much of the tree is needed?** Denote the four matrices in the table by $W_a$ for $a\in\Lambda$. For successive outcomes $\sigma_a$ and $\sigma_b$, the compact block is simply

$$
\mathsf T_b^{(j)}=W_a^\dagger\otimes W_b.
$$

Every matrix in the table has trace two. Tracing over the first factor gives $2W_b$ and tracing over the second gives $2W_a^\dagger$. Thus the block determines the ordered pair $(a,b)$. All sixteen pairs occur among the labelled histories of length two. The same sixteen blocks suffice for all longer histories. For this family, a lookup by the last two outcomes gives the entire comparison on the two windows. It does not reconstruct the full history or its event coordinates.

### Theorem [Positive curvature excludes density]

Allow the parent direction and the scalar curvature to vary with history. Assume the window directions are unitary, the event representation satisfies the geometry and field identities of the main problem, and the scalar at the empty continuation of **each** parent is positive. Then

$$
\boxed{\quad |\operatorname{Tr}W_{j'}|^2\in\{0,4\}
\quad\text{at every nonempty history }j'.\quad}
\tag{9}
$$

**Proof.** The [positive-parent theorem](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/WindowRigidity.lean#L3130-L3151) gives the following matrix in a local ordering of the three spatial labels. The entries $p,q,b,c$ have modulus one and $q=\pm p$.

$$
B_j=
\begin{pmatrix}
p&0&0&0\\
0&0&c&0\\
0&b&0&0\\
0&0&0&q
\end{pmatrix}.
$$

The trace is $p+q$. Pauli conjugation preserves it. This proves (9). The root has squared trace magnitude $16$. The function $U\mapsto|\operatorname{Tr}U|^2$ is continuous, so its value on the closure of the entire set must belong to $\{0,4,16\}$. In the matrix-unit basis ordered by rows, the following unitary gives a different value.

$$
D=\operatorname{diag}(1,1,i,i),\qquad
|\operatorname{Tr}D|^2=8.
$$

By continuity an open neighborhood of $D$ is therefore missed. The trace test is invariant under a common phase, so the exclusion persists in $PU(4)$. $\square$

This also excludes density in the embedded group $L(U(2))$ for any family confined to it. On matrix units ordered by rows, $D$ acts by $X\mapsto\operatorname{diag}(1,i)X$. Even this member of the left action of $U(2)$ cannot be approximated under (9).

There is a further restriction if one asks which continuations have positive weight. Under these same hypotheses the [recording theorem](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/Solution/WindowRigidity.lean#L4125-L4144) gives weight one to the continuation $(t,\ldots,t)$, consisting entirely of identity outcomes $\sigma_t$, and zero to every other word at that horizon. In the submitted example the window operator along this ray is the same at every positive grade. Its successive histories remain distinct. This statement concerns the weights in that particular record. The definition of the forward temporal direction in §3 applies to any nonzero selected component.

### What the recursion alone permits

Dropping the geometry and field hypotheses changes the answer. Two explicit families illustrate how much freedom is left in (1). These are examples of the recursion alone.

**Distinct at every node, yet confined to diagonal matrices.** Give the root address $n(\emptyset)=1$ and set $n(j,\mu)=4n(j)+d_\mu$ with digits $0,1,2,3$ for $t,x,y,z$. Using the Pauli line projector of §3, choose

$$
B_j=I_4+(e^{i/n(j)}-1)\Pi_t.
$$

Since $\mathscr K_\mu\widehat\sigma_t=\widehat\sigma_\mu$, each child has the same formula with $\Pi_\mu$ in place of $\Pi_t$. The exceptional eigenvalue recovers the parent address and its eigenline recovers the outcome. No two nodes coincide. Nevertheless every matrix is diagonal in the Pauli basis and the windows approach $I_4$ along every infinite history.

**Dense with a fixed rule.** Start with $B_\emptyset=I_4$ and put $B_{(j,\mu)}=F_\mu B_j$. In the Pauli basis let $F_t=I_4$, let $F_x$ cycle the four basis vectors, let $F_y$ rotate the first two through angle $\theta$, and let $F_z$ multiply the first by $e^{i\theta}$. Choose $\theta/(2\pi)$ irrational.

Powers of the rotation and phase approximate every angle. Indeed, among sufficiently many multiples modulo $2\pi$, two lie arbitrarily close. Repeating their positive index difference walks around the circle in arbitrarily small steps in one of the two directions. Conjugating by the cycle supplies every adjacent real plane rotation and each individual coordinate phase in the closure. These generate $U(4)$, since coordinate phases can make a pair of entries real and an adjacent rotation can then eliminate one entry. Successive elimination reduces a unitary matrix to diagonal phases. Every parent direction occurs at its child for $\sigma_t$ by (2), so the set of boundary window operators is dense. Along the ray of repeated $\sigma_t$ outcomes the window stays at the identity.

The first example has no repetitions and fails density. The second is dense across the tree even though one ray is constant. It uses one current matrix and four fixed multipliers. The rule, the digits specifying a particular history and the precision needed to distinguish nearby matrices are three different information requirements.

## 5. Boundary dynamics

For $k\geq1$, the recovery formula gives an exact finite difference along the edge from $j$ to $j'$. Here $\Delta_\mu$ denotes the change along the branch labelled $\mu$. Both windows are already expressed in the same ordered Pauli basis, so we subtract their matrices directly. For an observable in [S.V.6(iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartV.md?plain=1#L3461-L3470), the receiving operator must first be expressed in the incoming frame. Subtracting the block for unchanged orientation from (4) gives

$$
\boxed{
\Delta_\mu W_j:=W_{j'}-W_j
=\frac14\operatorname{Tr}_{\mathcal W_k}\!
\left[(W_j\otimes I_4)
\left(\mathsf T_\mu^{(j)}-W_j^\dagger\otimes W_j\right)\right].
}
\tag{10}
$$

The corresponding relative change $A_\mu(j)=(\Delta_\mu W_j)W_j^\dagger$ satisfies

$$
\Delta_\mu W_j=A_\mu(j)W_j,
\qquad
A_\mu(j)+A_\mu(j)^\dagger+A_\mu(j)^\dagger A_\mu(j)=0.
$$

Indeed $I_4+A_\mu(j)=W_{j'}W_j^\dagger$ is unitary. The quadratic term is present at one finite step. This provides a consistency check on any proposed boundary evolution.

**Open problem [Closed evolution].** Can the advancing comparison determine $\mathsf T_\mu^{(j)}$ by a fixed update of a bounded number of matrices, with no independently supplied $B_j$ at later histories? The preceding orientation alone is insufficient in (1). Two families agreeing through the preceding step can choose different $B_j$ and hence different windows for the same outcome $\sigma_t$. An exact rule must identify which further data the advance carries and how they evolve.

**Open problem [Differential formulation].** The construction in [S.II.1(iv)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/058365e5360dffd6795e01be48899a3beb1f2949/docs/Solution/PartII.md?plain=1#L136-L221) already provides continuous interpolation of the full finite sequence. Along a differentiable unitary interpolation $W(\tau)$ of one ray, $H(\tau)=i\dot W(\tau)W(\tau)^\dagger$ is Hermitian and $i\dot W=HW$. This follows by differentiating $WW^\dagger=I$. It expresses the derivative of a given interpolation. Deriving a local evolution law requires determining its generator from the refinement. A partial differential equation on event space would additionally have to specify how the different branches contribute at a common event and derive their transport and weights. The finite identity (10) requires no continuum limit.

## 6. Lean verification

The checks use the definitions of Operator Algebraic Quantum Frames, release 0.2.0, commit `058365e`.

| Statement | Proof and scope |
|---|---|
| Equations (3) and (4) | [CompactWindowCheck.lean](CompactWindowCheck.lean) proves `compactStep`, `twoBlock_eq` and `recoverNext` for every unitary parent family. The last two use $k+1$ as the preceding grade. |
| Independently supplied endpoint | [`checkEndpoint`](CompactWindowCheck.lean#L72) proves the equivalence between the full comparison identity and equality of endpoints in matched coordinates. The reduction to four inputs in (7) is proved in §3. |
| Coordinates on the enlarged support | [SupportChart.lean](SupportChart.lean#L31) proves (5) and verifies the inherited action on both copies in `inherited_on`. |
| Recovery from the measurement | [ClosedRefinement.lean](ClosedRefinement.lean#L40) proves `full_relative` and `endpoint_agrees`. The four record blocks recover the endpoint in (1). |
| Support and window of the same measurement | [MeasurementAdvance.lean](MeasurementAdvance.lean#L171) proves `same_measurement` and `support_and_factor`. Each nonzero outcome has the enlarged support. The aligned branch acts by (2) and satisfies (7). |
| Submitted family | [BoundaryEnumeration.lean](BoundaryEnumeration.lean) proves `release_image`, `release_four`, `last_symbol` and `sixteen_blocks`. At positive grades the final label determines the window. The final pair determines the block, and each identification is reversible. |
| General positive-curvature family | [`positive_not_dense`](BoundaryEnumeration.lean#L158) proves that the displayed unitary lies outside the closure, including the root. It uses the existing spatial exchange theorem at each parent. |

The reduction of the inherited-action hypothesis in §1 to the parent direction $B_j$ is proved in §2. The Lean checks of (3) and (4) start with that parent direction. The two unrestricted examples and the finite-difference calculation are written arguments. The evolution questions in §5 remain open.
