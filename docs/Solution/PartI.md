# Solution to Palomar challenge proposal (Part I)
Unifying particles and gravity with relational quantum frames from algebraic first principles

Jason Zalev 
December 2026


----



## S.I · Closed refinement and enumeration

### S.I.0. Setup

Consider an infinite-dimensional complex Hilbert space \(\widetilde{\mathcal H}_\infty\) with a discretely indexed orthonormal basis and no preferred order. A frame chooses an order for its own coordinates. Choose a rank-one orthogonal projector \(P_0\in B(\widetilde{\mathcal H}_\infty)\). Any such choice can be carried to any other by a unitary change of frame.

Every theorem below is stated for an arbitrary finite grade \(k\) inside this common infinite space. No completed inductive-limit \(C^*\)-algebra is assumed by the boundary-window theorem.

Write \(\operatorname{Ran}A\) for the range of \(A\), \(\operatorname{rank}A=\dim\operatorname{Ran}A\), and \(\operatorname{span}\) for complex linear span. For a self-adjoint operator \(A\), \(\operatorname{supp}A\) denotes the orthogonal projector onto \((\ker A)^\perp\). Write \(\operatorname{res}_{S\to T}(A)\) for restriction to domain \(S\) and codomain \(T\). An operator on \(S\) is **extended by zero** when it acts as zero on \(S^\perp\).

At step \(k\), let \(P_k\in B(\widetilde{\mathcal H}_\infty)\) be a frame’s finite-rank support projector, as obtained through that step. Write
\[
P_k^\perp=I-P_k,\qquad d_k=\operatorname{rank}P_k.
\]
Different frames can have different supports. If \(F\in U(\widetilde{\mathcal H}_\infty)\) completes the frame’s ordered basis to a full change of coordinates, then
\[
\operatorname{res}_{\widetilde{\mathcal H}_\infty\to F(\operatorname{Ran}P_k)}(FP_k)
\]
has \(d_k\) rows. The full operator \(FP_k\) acts on \(\widetilde{\mathcal H}_\infty\).

The operators represented on the support and the algebra acting on them are, respectively,
\[
P_k B(\widetilde{\mathcal H}_\infty)P_k
\cong B(\operatorname{Ran}P_k),
\qquad
\mathcal A_k=B\!\left(B(\operatorname{Ran}P_k)\right).
\]
Use the trace pairing \((A\mid B)=\operatorname{Tr}(A^\dagger B)\) on the finite operator space \(B(\operatorname{Ran}P_k)\). On the common infinite space, the corresponding Hilbert space of operators is \(\operatorname{HS}(\widetilde{\mathcal H}_\infty)\), the Hilbert–Schmidt operators. Every finite-support operator used below belongs to it. The compression
\[
\overline{P_k}[X]=P_kXP_k
\]
is an orthogonal projector on that operator space. Its range has dimension \(d_k^2\).

Choose matrix units \(E_{ij}^{(k)}\in P_kB(\widetilde{\mathcal H}_\infty)P_k\), with \(0\le i,j<d_k\), in the ordered frame basis. Suppress the superscript on \(E\) within a calculation at one grade. The indices of an elementary **superoperator** are pairs,
\[
\alpha=(a,b),\qquad \beta=(i,j).
\]
The elementary relation from \(\beta\) to \(\alpha\) is
\[
\boxed{\displaystyle
\mathcal T_{\alpha\beta}^{(k)}
=|E_{ab})(E_{ij}|\ \in\mathcal A_k .
}
\]
The outer product denotes the following two-sided operator map, for \(X\in B(\operatorname{Ran}P_k)\):
\[
\mathcal T_{(a,b),(i,j)}^{(k)}[X]
=E_{ab}\operatorname{Tr}(E_{ji}X)
=E_{ai}XE_{jb}
=X_{ij}E_{ab}.
\]
Thus an elementary local element may be a transition \(\mathcal T_{\alpha\beta}^{(k)}\). Its two endpoint corners are \(\mathcal T_{\beta\beta}^{(k)}\) and \(\mathcal T_{\alpha\alpha}^{(k)}\).

#### S.I.0.1. Compatible completions

At the Hilbert-space level, the local information about \(U\in U(\widetilde{\mathcal H}_\infty)\) is \(M_k(U)=P_kUP_k\). Its compatible completions form the set
\[
\{\,U'\in U(\widetilde{\mathcal H}_\infty):
                 P_k(U'-U)P_k=0\,\}.
\]

At the superoperator level, the local information about an element \(\mathcal X\) is
\[
\overline{P_k}\,\mathcal X\,\overline{P_k}.
\]
In particular, for Hilbert–Schmidt operators \(A,B\),
\[
\overline{P_k}\,|A)(B|\,\overline{P_k}
=|P_kAP_k)(P_kBP_k|.
\]
This is the compression used for an elementary relation or a corner.

A unitary completion of the elementary relation \(\mathcal T_{\alpha\beta}^{(k)}\) is a superunitary \(\mathcal U\) on \(\operatorname{HS}(\widetilde{\mathcal H}_\infty)\) satisfying
\[
\mathcal U\,\mathcal T_{\beta\beta}^{(k)}
=\mathcal T_{\alpha\beta}^{(k)}.
\]
Fix the entire grade-\(k\) compression of such a completion. The **ensemble compatible with that local information** is the set of pairs
\[
\left\{
\left(
\overline{P_k}\mathcal U'\overline{P_k},\
\mathcal U'-\overline{P_k}\mathcal U'\overline{P_k}
\right)
:
\mathcal U'\text{ unitary on }\operatorname{HS}(\widetilde{\mathcal H}_\infty),\
\overline{P_k}(\mathcal U'-\mathcal U)\overline{P_k}=0
\right\}.
\]
Every pair sums to its own fixed global completion. Its first member is identical throughout the ensemble. Different completions can supply different next directions.

#### S.I.0.2. The forward step

For any unitary direction \(V\in U(\widetilde{\mathcal H}_\infty)\), its left action on operators is the superunitary
\[
\mathcal V[X]=VX,\qquad \mathcal V^\dagger[X]=V^\dagger X.
\]
On a superoperator \(\mathcal X\), write its adjoint action as
\[
\overline{\mathcal V}[\mathcal X]=\mathcal V\mathcal X\mathcal V^\dagger.
\]

Closure of the isolated system means that each global completion stays fixed through the comparison. The identity is inserted once:
\[
U'=V^\dagger(VU'),\qquad
\mathcal U'=\mathcal V^\dagger(\mathcal V\mathcal U').
\]
Different disjoint copies may have different directions. In the direct sum of their coordinates, if \(s\) indexes the copies, the complete action satisfies
\[
\left(\bigoplus_s\mathcal V_s\right)^\dagger
\left(\bigoplus_s\mathcal V_s\right)
=\bigoplus_s\mathcal I .
\]
Here \(\mathcal I\) denotes the identity on the corresponding operator space.

The innovation relative to the frame is visible directly on its **elementary algebra elements**. For \(X=P_kXP_k\),
\[
\begin{aligned}
\mathcal V[X]&=P_kVP_kX+P_k^\perp VP_kX,\\
D_k&=P_k^\perp VP_k\in B(\widetilde{\mathcal H}_\infty),\\
(\mathcal I-\overline{P_k})\mathcal V[X]&=D_kX.
\end{aligned}
\]
In particular,
\[
\boxed{\displaystyle
(\mathcal I-\overline{P_k})\mathcal V\mathcal T_{(a,b),(i,j)}^{(k)}
=|D_kE_{ab})(E_{ij}|.
}
\]
The old frame annihilates this part under \(\overline{P_k}\). Its operator range is available to the next frame. Taking **all** \(a,b\) tests what happens to the whole old support.

For this direction, the smallest support containing both \(\operatorname{Ran}P_k\) and \(V\operatorname{Ran}P_k\) has range
\[
\operatorname{Ran}P_k\ \oplus\ \operatorname{Ran}D_k.
\]
A direction with \(D_k=0\) leaves this support unchanged. For an advancing boundary refinement the next support is
\[
\boxed{\displaystyle
P_{k+1}=P_k+\operatorname{supp}(D_kD_k^\dagger).
}
\]
The quantifier over candidate insertions is \(V\in U(\widetilde{\mathcal H}_\infty)\). The boundary forward step carries the entire old frame into its image. In the matched bases of the disjoint copies, applying any old matrix before transport gives the same result as applying its common action after transport. Section S.I.1(ii) uses this rule to determine the rank of the generated support.

### S.I.1. Unitary support growth, the \(U(2)\) factor, and the four-way split

**(i) Stationarity and exact support growth.** For each compatible completion \(\mathcal U'\), set \(\mathcal X=\overline{P_k}\mathcal U'\overline{P_k}\) in this calculation. Show that
\[
\operatorname{Tr}\!\left(
\mathcal X^\dagger\mathcal V^\dagger\mathcal V(\mathcal U'-\mathcal X)
\right)=0
\]
and
\[
\overline{P_{k+1}}\mathcal U'\overline{P_{k+1}}
=
\mathcal X+
\overline{P_{k+1}}(\mathcal U'-\mathcal X)\overline{P_{k+1}}.
\]
The trace exists because \(\mathcal X\) has finite rank. The second identity gives exactly the part of the old remainder that the larger frame can represent. Subtracting the new compression from \(\mathcal U'\) gives the new remainder, so the two members still sum to \(\mathcal U'\).

In the ordered frame, choose a matrix unit \(E_{rr}\) on an unused coordinate, so \(E_{rr}P_k=0\). For every \(W\in U(\widetilde{\mathcal H}_\infty)\) there is a compatible completion \(\mathcal U'_W\) given, for \(Y\in\operatorname{HS}(\widetilde{\mathcal H}_\infty)\), by
\[
(\mathcal U^\dagger\mathcal U'_W)[Y]=Y+(W-I)YE_{rr}.
\]
This applies \(W\) to column \(r\) and fixes all other columns. Hence \(\mathcal U'_W\overline{P_k}=\mathcal U\overline{P_k}\). Column \(r\) of \(\mathcal U^\dagger\mathcal U'_W\) recovers \(W\), so the same local compression admits every unitary direction. Using that infinite space for the copy index, the recovered \(W\) gives the whole-frame unitary \(V=I_{\operatorname{Ran}P_k}\otimes W\) in matched coordinates. All such moves act simultaneously by a direct-sum unitary. Recompression on each generated support gives its new local information and remainder. [Compatible completions](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L63) · [Simultaneous update](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L129) · [Moving the whole frame for the compatible completions](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L888)

For the underlying operator direction, establish
\[
D_k^\dagger D_k
=P_k-(P_kVP_k)^\dagger(P_kVP_k),
\qquad
\operatorname{rank}P_{k+1}
=d_k+\operatorname{rank}D_k.
\]

**(ii) Uniform innovation on the whole old frame.** A copy carries the action of every \(A\in B(\operatorname{Ran}P_k)\). Extend \(A\) by zero on \(\operatorname{Ran}P_k^\perp\), and write \(\iota(A)\in B(\widetilde{\mathcal H}_\infty)\) for its common action on the copies. This representation preserves products and adjoints. In the matched frame coordinates the old copy and its transport obey
\[
P_k\iota(A)=\iota(A)P_k=A,\qquad V\iota(A)=\iota(A)V .
\]
Thus, for the actual innovation \(D_k=P_k^\perp VP_k\),
\[
D_k A=P_k^\perp V\iota(A)P_k
     =\iota(A)P_k^\perp V P_k
     =\iota(A)D_k.
\]
Taking adjoints with \(A^\dagger\) in place of \(A\) gives \(D_k^\dagger\iota(A)=A D_k^\dagger\). Hence \(D_k^\dagger D_k\) commutes with every old matrix unit \(E_{ab}^{(k)}\). [Transport of the inherited action](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L29) · [Scalar Gram operator on a growing step](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L55)

In particular, let \(\mathcal K\) be the Hilbert space indexing the copies and \(L\subset\mathcal K\) the line selecting the current copy. In these coordinates \(\iota(A)=A\otimes I_{\mathcal K}\). An arbitrary unitary \(W\in U(\mathcal K)\) gives the transport \(V=I_{\operatorname{Ran}P_k}\otimes W\). Its least generated support has range, in the same coordinates,
\[
\operatorname{Ran}P_k\otimes(L+WL).
\]
If \(WL=L\), the support stays fixed. If \(WL\ne L\), the two lines span a two-dimensional space. The old frame gains one whole copy and \(\operatorname{rank}P_{k+1}=2\operatorname{rank}P_k\). At the following step the entire enlarged support is the current frame. This argument allows an infinite-dimensional \(\mathcal K\). [Generated support](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L155) · [Rank for arbitrary copy motion](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L164)

The earlier \(1,2,3\) calculation tests unrestricted unitary insertion. At its second move \(D_1^\dagger D_1=E_{11}\) on the old rank-two support, and \([E_{11},E_{10}]=E_{10}\ne0\). This identifies the old matrix action that the move fails to carry. The forward rule above excludes that move. [Unrestricted example](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L153) · [Exclusion for every whole-frame step](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L189)

The boundary draft gives a related identity on the **operator history**. In v2 notation its Kraus condition reads \(K_{k,\mu}^\dagger K_{k,\nu}=\delta_{\mu\nu}\pi_k^{(j)}\). For a history operator \(A=A\pi_k^{(j)}\), this gives
\[
\left(\sum_{\mu=0}^3 K_{k,\mu} A K_{k,\mu}^\dagger\right)K_{k,\nu}
=K_{k,\nu}A.
\]
The four embeddings therefore carry the same history action. Their unweighted sum carries the trace of the four-copy input \(A\otimes I_4\). The preceding proof of doubling concerns the physical support \(P_k\in B(\widetilde{\mathcal H}_\infty)\). [History intertwining](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L272) · [Four-copy trace](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L332)

Commutation with the diagonal matrix units makes \(D_k^\dagger D_k\) diagonal on the old support. Commutation with the off-diagonal matrix units makes all its diagonal entries equal. Hence
\[
D_k^\dagger D_k=\lambda_k P_k,\qquad
\lambda_k=\|D_k\|^2\in[0,1].
\]
Here \(\lambda_k\) is a real scalar determined by the direction. For \(\lambda_k>0\),
\[
\operatorname{supp}(D_k^\dagger D_k)=P_k,\qquad
D_kD_k^\dagger=\lambda_k(P_{k+1}-P_k),\qquad
\operatorname{rank}P_{k+1}=2d_k.
\]

The zero-or-one statement that gives doubling concerns the **support** of \(D_k^\dagger D_k\). For the raw displacement, the stronger equality \(D_k^\dagger D_k=P_k\) holds exactly when \(P_kVP_k=0\). For example, a common rotation through angle \(\theta\) on two equal orthogonal copies gives \(D_k^\dagger D_k=\sin^2\theta\,P_k\). An arbitrarily small rotation can already expose the full new copy.

**(iii) Derivation of the two-dimensional factor.** On a growing step, §1(ii) gives \(D_k=P_k^\perp V P_k\) and \(D_k^\dagger D_k=\lambda_kP_k\), with \(\lambda_k>0\). In the ordered frame, \(0\) indexes the old copy \(\operatorname{Ran}P_k\) and \(1\) the innovation copy \(\operatorname{Ran}D_k\). **Show that**, for every old matrix unit \(E_{ab}^{(k)}\),
\[
E_{(a,r),(b,s)}^{(k+1)}
=E_{ab}^{(k)}\otimes E_{rs}
=
\begin{cases}
E_{ab}^{(k)} & (r,s)=(0,0),\\
E_{ab}^{(k)}D_k^\dagger/\sqrt{\lambda_k} & (r,s)=(0,1),\\
D_kE_{ab}^{(k)}/\sqrt{\lambda_k} & (r,s)=(1,0),\\
D_kE_{ab}^{(k)}D_k^\dagger/\lambda_k & (r,s)=(1,1).
\end{cases}
\]
Here \(E_{rs}\in B(\mathbb C^2)\), and the rightmost expressions use the zero extension of the old matrix unit. The displayed factors leave each original involution unscaled.

**Show that** these operators multiply as matrix units and that their diagonal sum is the full next support.
\[
E_{(a,r),(b,s)}^{(k+1)}E_{(c,u),(d,v)}^{(k+1)}
=\delta_{bc}\delta_{su}\,E_{(a,r),(d,v)}^{(k+1)},
\qquad
\sum_{a,r}E_{(a,r),(a,r)}^{(k+1)}=P_{k+1}.
\]
The row address appends \(r\) to \(a\), and the column address appends \(s\) to \(b\). [Lean matrix-unit calculation](../../Solution/Original/part-i-lean-v2/BoundaryV2/TwoCopies.lean#L39)

Show that these four families span the four blocks of the new supported algebra and give
\[
\operatorname{Ran}P_{k+1}\cong\operatorname{Ran}P_k\otimes\mathbb C^2,\qquad
B(\operatorname{Ran}P_{k+1})
\cong B(\operatorname{Ran}P_k)\otimes B(\mathbb C^2).
\]

The inherited algebra acts as \(A\otimes I_2\). An operator commuting with every \(A\otimes I_2\) has scalar entries on the old frame in each of its four blocks. Consequently the unitaries acting on the new copy coordinate while preserving the inherited matrix action are exactly
\[
I_{\operatorname{Ran}P_k}\otimes U(2).
\]
Starting from \(d_0=1\), apply the whole-frame forward rule at each growing step. Induction gives
\[
\boxed{\displaystyle
\operatorname{rank}P_k=2^k,\qquad
\mathcal H_k=\operatorname{Ran}P_k\cong\mathbb C^{2^k},\qquad
\dim B(\mathcal H_k)=4^k.
}
\]

**(iv) Derivation of the four operator sectors.** In the ordered two-copy coordinates, take the sum and difference of the two diagonal matrix units, and the two self-adjoint combinations of the off-diagonal matrix units. These give
\[
\sigma_0=\sigma_t=I_2,\qquad
\sigma_1=\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
\sigma_2=\sigma_y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
\sigma_3=\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
Their products give
\[
\sigma_\mu^\dagger=\sigma_\mu,\qquad
\sigma_\mu^2=I_2,\qquad
\operatorname{Tr}(\sigma_\mu^\dagger\sigma_\nu)=2\delta_{\mu\nu}.
\]
Thus the four lines \(\mathbb C\sigma_\mu\) form an orthogonal decomposition of \(B(\mathbb C^2)\). Their four line projections span the diagonal algebra in these coordinates. An operator commuting with each of those projections preserves each line and is diagonal. This proves that their span is a **maximal abelian \(*\)-subalgebra of \(B(B(\mathbb C^2))\)**, the MASA on the operator space of the new \(U(2)\) factor.

**(v) Four gauge-distinct forward records.** Fix the parent frame and its local record. Compare two realizations by the unitary matching the ordered operator bases from (iii), with their parent coordinates identified. Write \(\sim\) when that identification takes the selected corner and the projector onto its frame history to their counterparts. The history projector is specified in §2(vi).

For every elementary outcome, the local measurement must select a corner whose range satisfies
\[
\operatorname{Ran}\mathcal C_{k+1}
=\operatorname{Ran}\mathcal C_k\otimes L,
\qquad L\in\{\mathbb C\sigma_0,\mathbb C\sigma_1,
                     \mathbb C\sigma_2,\mathbb C\sigma_3\}.
\]
These four child lines are mutually orthogonal, so the selected line determines \(L\) uniquely. The measurement rule must also realize every \(L\) and give the same history projector whenever two outcomes of this parent select the same \(L\) in the matched coordinates. Under these conditions, two outcomes are gauge equivalent exactly when their labels agree, and
\[
\{\text{elementary forward records of the fixed parent}\}/\sim
\ \cong\
\{\mathbb C\sigma_\mu:0\le\mu<4\}.
\]

For the Pauli measurement, write \(\Pi_\mu\in B(B(\mathbb C^2))\) for the orthogonal projection onto \(\mathbb C\sigma_\mu\). A closed implementation has register blocks \((\Pi_{\mu-\nu})_{\mu,\nu=0}^3\), with subtraction modulo four. Orthogonality of the \(\Pi_\mu\) and \(\sum_\mu\Pi_\mu=I\) make this block operator unitary. With the register initially at \(0\), a direction \(W\in U(2)\) gives the local component
\[
\Pi_\mu[W]=\frac{1}{2}\operatorname{Tr}(\sigma_\mu^\dagger W)\,\sigma_\mu .
\]
The \((\mu,\nu)\) block of the evolved corner is \(|\Pi_\mu[W])(\Pi_\nu[W]|\). The nonzero diagonal blocks give the elementary outcomes. The traces of the diagonal blocks sum to the incoming trace. For \(W=\operatorname{diag}(1,i)\), exactly the identity and \(\sigma_3\) outcomes occur. Each of the four sectors occurs for \(W=\sigma_\mu\) with its corresponding \(\mu\). [Unitary dilation](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L354) · [Corner blocks](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L389) · [Phase-gate test](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L522)

Taking the tensor product of the measured components in path order gives a nonzero scalar times the unscaled \(Q_k^{(j)}\). Zero extension at each prefix gives exactly \(\pi_k^{(j)}\) from §2(vi). Equality of the selected corner supports and histories in matched coordinates is therefore equivalent to equality of the Pauli words. This proves selection, coverage and history agreement for this instrument with all \(W\in U(2)\) available in the ordered two-copy frame. The corresponding claim about the elementary actions of the compatible ensemble is stated in (vi). [Gauge equality from the observed components](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L652)

**(vi) A stationary action as a local measurement.** Take an arbitrary direction \(V\) from (i) and a compatible completion \(\mathcal U'\) that supplies it.

A forward step is **stationary on the complete system** when the change of frame leaves the global completion \(\mathcal U'\) unchanged. **Inserting the identity** means writing \(\mathcal U'=\mathcal I\mathcal U'\) and replacing that single factor \(\mathcal I\) by \(\mathcal V^\dagger\mathcal V\). Here \(\mathcal I[X]=X\) for every \(X\in\operatorname{HS}(\widetilde{\mathcal H}_\infty)\). Thus
\[
\mathcal U'
=\mathcal I\mathcal U'
=(\mathcal V^\dagger\mathcal V)\mathcal U'
=\mathcal V^\dagger(\mathcal V\mathcal U').
\]

In the changed frame, the value \(\mathcal U'[X]\) is represented by \(\mathcal V[\mathcal U'[X]]\). Applying \(\mathcal V^\dagger\) returns exactly \(\mathcal U'[X]\) in the original coordinates. The local comparison uses this same \(\mathcal V\) to determine what the enlarged support \(P_{k+1}\) can represent.

For a local relation \(\mathcal T_{\alpha\beta}^{(k)}\in B(B(\mathcal H_k))\), with \(\alpha=(a,b)\) and \(\beta=(i,j)\), the part of that same unitary acting at its endpoint is the rank-one element \(\mathcal V\mathcal T_{\alpha\alpha}^{(k)}\). Composition gives
\[
(\mathcal V\mathcal T_{\alpha\alpha}^{(k)})\mathcal T_{\alpha\beta}^{(k)}
=\mathcal V\mathcal T_{\alpha\beta}^{(k)},\qquad
(\mathcal V\mathcal T_{\alpha\alpha}^{(k)})^\dagger
(\mathcal V\mathcal T_{\alpha\alpha}^{(k)})=\mathcal T_{\alpha\alpha}^{(k)}.
\]
The first identity gives the relative action on the local element. The second identifies its source corner. [Elementary action inside its unitary completion](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L987)

For a forward step \(D_k=P_k^\perp V P_k\ne0\). Compare the same composition in the old frame and in the least support \(P_{k+1}\) generated by \(V\). For \(D_kE_{ab}^{(k)}\ne0\),
\[
\begin{aligned}
\overline{P_k}\,(\mathcal V\mathcal T_{\alpha\beta}^{(k)})\,\overline{P_k}
  &\ne \mathcal V\mathcal T_{\alpha\beta}^{(k)},\\
\overline{P_{k+1}}\,(\mathcal V\mathcal T_{\alpha\beta}^{(k)})\,\overline{P_{k+1}}
  &= \mathcal V\mathcal T_{\alpha\beta}^{(k)}.
\end{aligned}
\]
This gain in what the frame can represent is its **local measurement**. The elementary relation has rank one, and its endpoint again appears as the unit corner in its own frame. A direction with \(D_k=0\) leaves the grade fixed. [Recompression of the same elementary action](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L935)

At a fixed parent \(j\), the new operator coordinate is \(B(L+WL)\) from (ii). The lifted parent has range \(\operatorname{Ran}\mathcal C_k^{(j)}\otimes B(L+WL)\). On a forward step the first factor is a line and \(\dim(L+WL)=2\), so the lifted parent has rank four. Consequently every mutually orthogonal family of rank-one child supports exhausting it has exactly four members. The number of children is derived with an arbitrary index set. [Count of a complete rank-one refinement](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L249)

Fix a parent \(j\). For each compatible forward step, the stationary action is written \(\mathcal U'=\mathcal V^\dagger(\mathcal V\mathcal U')\). In the matched two-copy coordinates, let \(\Pi_\mu\in B(B(\mathbb C^2))\) be the orthogonal projection onto \(\mathbb C\sigma_\mu\). For \(W\in U(2)\), define
\[
c_\mu(W)=\frac12\operatorname{Tr}(\sigma_\mu^\dagger W),
\qquad
\Pi_\mu[W]=c_\mu(W)\sigma_\mu.
\]
Pauli orthogonality gives
\[
W=\sum_{\mu\in\Lambda}\Pi_\mu[W],
\qquad
\Pi_\nu[\Pi_\mu[W]]
=\delta_{\mu\nu}\Pi_\mu[W].
\]

For the parent \(j\in\Lambda^k\), define the resolved block of this channel by
\[
K_{\mu,W}^{(j)}[A]
:=A\otimes\Pi_\mu[W],
\qquad A\in B(\mathcal H_k).
\]
Demonstrate directly that
\[
\sum_{\mu\in\Lambda}K_{\mu,W}^{(j)}[A]
=A\otimes W.
\]
Whenever \(c_\mu(W)\ne0\), show that
\[
K_{\mu,W}^{(j)}[Q_k^{(j)}]
=c_\mu(W)\,Q_k^{(j)}\otimes\sigma_\mu
\]
and hence
\[
\operatorname{supp}
\left|K_{\mu,W}^{(j)}[Q_k^{(j)}]\right)
\left(K_{\mu,W}^{(j)}[Q_k^{(j)}]\right|
=
(\operatorname{supp}\mathcal C_k^{(j)})\otimes\Pi_\mu.
\]
Thus every nonzero resolved channel effect selects exactly one Pauli line. Conversely,
\[
c_\nu(\sigma_\mu)=\delta_{\mu\nu},
\]
so choosing \(W=\sigma_\mu\) realizes the \(\mu\)-line and proves that all four lines occur across the compatible ensemble.

The block unitary \((\Pi_{\mu-\nu})_{\mu,\nu\in\Lambda}\) supplies the closed unitary dilation. After matching the parent frame bases, show that two nonzero resolved effects have the same corner support and zero-extended prefix history exactly when their Pauli labels agree. Consequently,
\[
\{\text{resolved effects at }j\}/\sim
\ \cong\ 
\Lambda=\{t,x,y,z\}.
\]
This proves that the continuous choice of \(W\) has exactly four gauge-distinct resolved effects. Iterating the same channel calculation gives
\[
\{\text{length-}k\text{ resolved sequences}\}/\sim
\ \cong\ 
\Lambda^k,
\qquad
|\Lambda^k|=4^k.
\]
[Criterion for an elementary effect](../../Solution/Original/part-i-lean-v2/BoundaryV2/Sectors.lean#L451) · [Resolution in the Pauli frame](../../Solution/Original/part-i-lean-v2/BoundaryV2/Sectors.lean#L318) · [Unitary dilation](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L354)

Iterate along a discrete sequence of unitary transitions \(V_1,\ldots,V_k\). At each forward step the compatible completion supplies its own direction, and the support generated at that step becomes the next parent. Successive directions may differ. The joint induction to establish is
\[
\operatorname{rank}\mathcal C_{k+1}^{(j,\mu)}=1,\qquad
\operatorname{rank}\pi_{k+1}^{(j,\mu)}=\operatorname{rank}\pi_k^{(j)}+1,\qquad
\operatorname{rank}P_{k+1}=2\operatorname{rank}P_k.
\]
The new involution squares to \(P_{k+1}\). Every operator in the zero-extended old history has its square supported on \(P_k\), so adjoining the new involution adds exactly one independent line. A tree of complete disjoint refinements has four children at each parent and hence \(4^k\) positions after \(k\) forward steps. The four-effect identification above is what identifies those positions across compatible completions. [One-step history proof](../../Solution/Original/part-i-lean-v2/PartIV2.lean#L108) · [Three ranks along a prefix](../../Solution/Original/part-i-lean-v2/PartIV2.lean#L405)

### S.I.2. The global unit corner, frame bases, and the frame algebra

**(i) One distinguished unit corner and the relative frame.** The point at grade zero is
\[
\mathcal C_0=|P_0)(P_0|.
\]
At grade \(k\), write \(\mathcal C_0^{(k)}\) for the rank-one projection representing that point on the supported identity line \(\mathbb CP_k\). With the unscaled trace pairing,
\[
|P_k)(P_k|=d_k\mathcal C_0^{(k)}.
\]
The inherited identity \(I_{\mathcal H_k}\otimes I_2=I_{\mathcal H_{k+1}}\) gives the successive identity-line representatives of this one point.

A frame change \(\mathcal F_\alpha^{(k)}\in\mathcal A_k\) is unitary on \(B(\mathcal H_k)\) in the trace pairing. Choose its phase on the reference line consistently with the matrix unit \(E_{ab}\) for \(\alpha=(a,b)\). Then
\[
\mathcal T_{\alpha\alpha}^{(k)}
=\mathcal F_\alpha^{(k)}\mathcal C_0^{(k)}
  (\mathcal F_\alpha^{(k)})^\dagger,\qquad
\mathcal T_{\alpha\beta}^{(k)}
=\mathcal F_\alpha^{(k)}\mathcal C_0^{(k)}
  (\mathcal F_\beta^{(k)})^\dagger.
\]
The frame of \(\beta\) relative to \(\alpha\) is
\[
\boxed{\displaystyle
\mathcal F_{\alpha\beta}^{(k)}
=(\mathcal F_\alpha^{(k)})^\dagger\mathcal F_\beta^{(k)}.
}
\]
In the \(\alpha\)-frame the first endpoint is the unit corner, and the second is
\[
\mathcal F_{\alpha\beta}^{(k)}\mathcal C_0^{(k)}
(\mathcal F_{\alpha\beta}^{(k)})^\dagger.
\]
The frame freedom at the point is
\[
\operatorname{Stab}(\mathcal C_0^{(k)})
=\{\,\mathcal S\in\mathcal A_k:
\mathcal S\text{ unitary},\
\mathcal S\mathcal C_0^{(k)}\mathcal S^\dagger=\mathcal C_0^{(k)}\,\}.
\]
Changing the two frame representatives on the right by stabilizers \(\mathcal S_\alpha,\mathcal S_\beta\) changes their relative frame to \(\mathcal S_\alpha^\dagger\mathcal F_{\alpha\beta}^{(k)}\mathcal S_\beta\).

**(ii) Local information and involutions.** Begin with \(Q_0=P_0\). In the two-copy coordinates derived in §1, the four extensions of a supported involution are
\[
Q_{k+1}^{(j,\mu)}=Q_k^{(j)}\otimes\sigma_\mu.
\]
Consequently, for the path prefix \(j=(\mu_1,\ldots,\mu_k)\), induction gives
\[
(Q_k^{(j)})^\dagger=Q_k^{(j)},\qquad
(Q_k^{(j)})^2=\operatorname{supp}Q_k^{(j)}=P_k.
\]
The unscaled local Liouville element is
\[
\mathcal C_k^{(j)}=|Q_k^{(j)})(Q_k^{(j)}|,\qquad
\operatorname{rank}\mathcal C_k^{(j)}=1,\qquad
(\mathcal C_k^{(j)})^2=d_k\mathcal C_k^{(j)}.
\]
Its support is the rank-one projection when an idempotent is needed. In the leaf’s own frame that projection is the reference delta. The grade is recorded by the support of the involution and by the scale \(d_k\) of the unscaled Liouville element.

An external frame at a finer grade can distinguish extensions of the same prefix. In the common two-copy coordinates their precise compatibility is
\[
\boxed{\displaystyle
\sum_{\mu=0}^3\operatorname{supp}\mathcal C_{k+1}^{(j,\mu)}
=(\operatorname{supp}\mathcal C_k^{(j)})\otimes I_{B(\mathbb C^2)}.
}
\]
Each child belongs to the same parent ensemble, and the four children exhaust it. This identity matters for the off-diagonal children. For instance, compression of \(Q_k^{(j)}\otimes\sigma_1\) onto the first copy gives zero. Its parent is recovered through the displayed ensemble identity.

**(iii) Closure of the frame algebra.** For \(\alpha,\beta,\gamma,\delta\) each a pair of matrix indices, prove
\[
(\mathcal T_{\alpha\beta}^{(k)})^\dagger
=\mathcal T_{\beta\alpha}^{(k)},\qquad
\mathcal T_{\alpha\beta}^{(k)}\mathcal T_{\gamma\delta}^{(k)}
=\delta_{\beta\gamma}\mathcal T_{\alpha\delta}^{(k)},\qquad
\sum_\alpha\mathcal T_{\alpha\alpha}^{(k)}=I_{B(\mathcal H_k)}.
\]
Their complex span is the full pointed frame algebra \(\mathcal A_k=B(B(\mathcal H_k))\). It is closed under composition and adjoint. Its representation at the next grade carries \(\mathcal X\in\mathcal A_k\) to \(\mathcal X\otimes I_{B(\mathbb C^2)}\in\mathcal A_{k+1}\).

There are \(4^k\) diagonal matrix-unit positions and \(16^k\) elementary relations between ordered pairs of positions. The unscaled involution basis of \(B(\mathcal H_k)\) has pairing
\[
(Q_k^{(j)}\mid Q_k^{(\ell)})=d_k\delta_{j\ell}.
\]
Accordingly, multiplying two Liouville outer products written in that basis introduces the factor \(d_k\) at the contracted index. This factor follows from the grade.

**(iv) Discrete relative ray.** At a fixed comparison grade, a direct ray of \(N\) elementary steps between endpoint frames \(\alpha,\beta\) in a fixed direction \(\mathcal V\) satisfies
\[
\mathcal F_{\alpha\beta}^{(k)}=\mathcal V^N,\qquad
\mathcal F_\beta^{(k)}=\mathcal F_\alpha^{(k)}\mathcal V^N.
\]
The sequence of corners, all expressed in the same coordinates, is
\[
\overline{\mathcal F_\alpha^{(k)}\mathcal V^n}
       [\mathcal C_0^{(k)}],
\qquad n=0,\ldots,N.
\]
At \(n=0\) this is the \(\alpha\)-corner. At \(n=N\) it is the \(\beta\)-corner. The ray claim requires the elementary direction supplied by the frame construction to realize these endpoints. Here \(n\) counts discrete steps. The geometric distance between the endpoints may take a noninteger value.

**(v) Gauge comparison of two sequences.** Define the four-symbol alphabet and its length-\(k\) words by
\[
\Lambda:=\{t,x,y,z\},\qquad
\Lambda^k=\{(j_1,\ldots,j_k):j_n\in\Lambda\text{ for }1\le n\le k\}.
\]

Let
\[
(\mathcal V_1,\ldots,\mathcal V_k),
\qquad
(\mathcal V'_1,\ldots,\mathcal V'_k)
\]
be two sequences of closed forward steps beginning at \(\mathcal C_0\). Let their one-step classes from §1(vi) be
\[
j=(j_1,\ldots,j_k)\in\Lambda^k,
\qquad
j'=(j'_1,\ldots,j'_k)\in\Lambda^k.
\]
Let \(C,\pi\) and \(C',\pi'\) be their respective endpoint-corner and prefix-history projections.

Let \(\mathcal F\in U(B(\mathcal H_k))\) be the unitary determined by matching their ordered matrix-unit bases:
\[
\mathcal F[E_{ab}^{(k)}]=E_{ab}^{\prime(k)}
\qquad\text{for all }a,b.
\]
Show
\[
\boxed{
\overline{\mathcal F}[C]=C'
\quad\text{and}\quad
\overline{\mathcal F}[\pi]=\pi'
\quad\Longleftrightarrow\quad
j_n=j'_n\ \text{for every }1\le n\le k.
}
\]
Also show that every \(j\in\Lambda^k\) occurs. It follows that sequences of closed forward steps yield exactly \(4^k\) distinguishable local records after quotienting by this basis-matching relation. For arbitrary compatible steps, this conclusion uses the one-step classification required in §1(vi).

**(vi) Enumeration and history rank.** Subject to the one-step classification in §1(v) and the sequence comparison in §2(v), taking successive sectors gives a bijection
\[
\Lambda^k
\ \cong\
\{\text{grade-}k\text{ local frames obtained from the unit corner}\}/\sim .
\]
Thus there are \(4^k\) leaves, enumerable by \(1,\ldots,4^k\). The local information is the length-\(k\) prefix. A complete history has an infinite sequence of labels. A padded prefix represents its class of compatible tails. At any finite comparison grade \(K\ge k\), precisely \(4^{K-k}\) extensions share that prefix.

For each \(j\in\Lambda^k\), let \(\pi_k^{(j)}\in B(B(\mathcal H_k))\) be the orthogonal projector onto the span of its prefix history. Start with \(\pi_0=\mathcal C_0\). In the ordered two-copy coordinates let \(E_{00}\in B(\mathbb C^2)\) project onto the first copy. Zero extension sends \(X\in B(\mathcal H_k)\) to \(X\otimes E_{00}\in B(\mathcal H_{k+1})\). The next history has range
\[
\operatorname{Ran}\pi_{k+1}^{(j,\mu)}
=\{X\otimes E_{00}:X\in\operatorname{Ran}\pi_k^{(j)}\}
  +\mathbb C Q_{k+1}^{(j,\mu)}.
\]
An operator in the first summand has its square supported on the first copy. The new involution squares to \(P_{k+1}\), which projects onto both copies. Its line therefore adds one dimension. Zero extension preserves the dimension of the old span because it is injective. For each length-\(k\) Pauli prefix,
\[
\boxed{\displaystyle
\operatorname{rank}\mathcal C_k^{(j)}=1,\qquad
\operatorname{rank}\pi_k^{(j)}=k+1,\qquad
\operatorname{rank}P_k=2^k.
}
\]
At grade one, take the identity label \(\mu=0\). Zero extension sends \(Q_0\) to \(E_{00}\), and the first child is \(Q_1^{(0)}=I_2\). Compare the grade-one reference corner \(\mathcal C_0^{(1)}\) to this child in a single step. Its reference line is \(\operatorname{Ran}\mathcal C_0^{(1)}=\mathbb C I_2\). The prefix span and the span of these two fixed-grade endpoints have dimensions
\[
\begin{aligned}
\dim_{\mathbb C}\operatorname{Ran}\pi_1^{(0)}
  &=\dim_{\mathbb C}\operatorname{span}\{E_{00},I_2\}=2,\\
\dim_{\mathbb C}(\operatorname{Ran}\mathcal C_0^{(1)}+\mathbb C Q_1^{(0)})
  &=\dim_{\mathbb C}(\mathbb C I_2)=1.
\end{aligned}
\]
The \(k+1\) theorem concerns the zero-extended prefix history. A fixed-grade Krylov description of that history must specify how it carries each earlier operator line into the comparison grade. In particular, it must recover \(\mathbb C E_{00}\) at this first step. [Lean prefix-history theorem](../../Solution/Original/part-i-lean-v2/PartIV2.lean#L196) · [Identity-child comparison in grade-one coordinates](../../Solution/Original/part-i-lean-v2/PartIV2.lean#L543)

For steps 1–4, Lean proves whole-frame doubling, detects a growing elementary relation by recompressing that same relation, and counts four members in any complete disjoint rank-one resolution of the generated parent. For the Pauli resolution in the matched frame, Lean proves \(4^k\) gauge classes with ranks \(1\), \(k+1\), and \(2^k\) for the corner, prefix history, and physical support, respectively. For every compatible unitary on the generated two-copy support, commutation with the complete inherited matrix algebra first forces the form \(I\otimes W\), with \(W\in U(2)\); every nonzero component of this arbitrary \(W\) is then resolved by exactly one of the four Pauli lines. No Pauli label is assumed in the input outcome. [Whole-frame doubling](../../Solution/Original/part-i-lean-v2/BoundaryV2/WholeFrame.lean#L77) · [Compatible two-copy Pauli classification](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean)

