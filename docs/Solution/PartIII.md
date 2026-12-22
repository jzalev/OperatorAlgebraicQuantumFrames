## S.III · Forced event reduction of boundary curvature

### S.III.1. Future state, event positions, and one-unit forward distance

Fix
\[
k\geq0,
\qquad
j\in\Lambda^k,
\qquad
\Delta k\geq0,
\qquad
\Lambda=\{t,x,y,z\}.
\]
The compatible future labels are
\[
J_{\Delta k|j}
=
\{(j,\eta):\eta\in\Lambda^{\Delta k}\}.
\]

Let \(\omega_{\Delta k|j}^{\mathrm{glob}}\) be the normalized positive state functional obtained after the corresponding \(\Delta k\) globally unitary forward steps. The diagonal forward-record algebra is
\[
\mathcal D\!\left(J_{\Delta k|j}\right)
:=
\left\{
\sum_{\ell\in J_{\Delta k|j}}
d_\ell E_{\ell\ell}^{J}:d_\ell\in\mathbb C
\right\}
\subseteq
B\!\left(\ell^2(J_{\Delta k|j})\right).
\]
Show from the stationary whole-frame factorization of S.I and S.II that it has a unital adjoint-preserving representation
\[
\iota_j:
\mathcal D\!\left(J_{\Delta k|j}\right)
\longrightarrow
B\!\left(\operatorname{HS}(\widetilde{\mathcal H}_\infty)\right),
\qquad
\iota_j(I_J)=I.
\]
In the matched forward-step factorization this representation is
\[
\boxed{
\iota_j(D)=D\otimes I
}
\]
on the unresolved closed complement. Thus \(\iota_j\) is derived from the same stationary forward-step construction rather than introduced as an unrelated tensor embedding. For each \(\ell\in J_{\Delta k|j}\), let
\[
\iota_j\!\left(E_{\ell\ell}^{J}\right)
\]
be the global-algebra representative of the forward-record projector \(E_{\ell\ell}^{J}\); it acts as that record projector on the local record algebra and as the identity on the unresolved closed complement. Define
\[
\boxed{
p_{\ell|j}
:=
\omega_{\Delta k|j}^{\mathrm{glob}}
\!\left(
\iota_j\!\left(E_{\ell\ell}^{J}\right)
\right).
}
\]
Show directly from positivity, normalization, and the partition of the forward-record identity that
\[
p_{\ell|j}\geq0,
\qquad
\sum_{\ell\in J_{\Delta k|j}}p_{\ell|j}=1.
\]
No partial trace and no equal-weight branch distribution are assumed here.

The state representing the restriction of the global functional to the forward-record algebra is therefore derived as
\[
\boxed{
\rho_{\Delta k|j}
:=
\sum_{\ell\in J_{\Delta k|j}}
p_{\ell|j}E_{\ell\ell}^{J}
\in
B\!\left(\ell^2(J_{\Delta k|j})\right).
}
\]
Show
\[
\rho_{\Delta k|j}\geq0,
\qquad
\operatorname{Tr}\rho_{\Delta k|j}=1.
\]
More precisely, for every diagonal forward-record observable
\[
D=\sum_{\ell}d_\ell E_{\ell\ell}^{J},
\]
show the restriction identity
\[
\boxed{
\operatorname{Tr}\!\left(\rho_{\Delta k|j}D\right)
=
\omega_{\Delta k|j}^{\mathrm{glob}}\!\left(\iota_j(D)\right).
}
\]
Thus the local record state is a representation of the globally closed forward-step expectation, not an independently imposed reduction operation. No separate event-space probability distribution is introduced.

For \(s,\eta\in\Lambda^{\Delta k}\), define the Pauli–Fourier kernel
\[
\boxed{
\widehat Q_{\Delta k}^{(s\cdot\eta)}
:=
2^{-\Delta k}
\operatorname{Tr}
\!\left(
Q_\eta^\dagger Q_sQ_\eta Q_s^\dagger
\right).
}
\]
Show that it factors into the one-step Pauli commutation characters and satisfies
\[
\boxed{
\sum_{\eta\in\Lambda^{\Delta k}}
\widehat Q_{\Delta k}^{(s\cdot\eta)}
\widehat Q_{\Delta k}^{(r\cdot\eta)}
=
4^{\Delta k}\,\delta_{sr}.
}
\]

Let \(a_{s|j}^{\alpha}\) be the Pauli–Fourier coefficients of the established event observable. No second event-position map is supplied. For every
\[
\ell=(j,\eta)\in J_{\Delta k|j},
\]
define its position relative to the local frame \(j\) by
\[
\boxed{
x_{(j,\eta)|j}^{\alpha}
:=
\sum_{s\in\Lambda^{\Delta k}}
a_{s|j}^{\alpha}
\widehat Q_{\Delta k}^{(s\cdot\eta)}.
}
\]
Show the inverse identity
\[
\boxed{
a_{s|j}^{\alpha}
=
4^{-\Delta k}
\sum_{\eta\in\Lambda^{\Delta k}}
x_{(j,\eta)|j}^{\alpha}
\widehat Q_{\Delta k}^{(s\cdot\eta)}.
}
\]
Consequently the coefficient array and event-position array determine one another uniquely. Write
\[
x_{\ell|j}
=
\left(
x_{\ell|j}^{t},
x_{\ell|j}^{x},
x_{\ell|j}^{y},
x_{\ell|j}^{z}
\right)
\in\mathbb R^4.
\]
For \(\alpha\in\Lambda\), define the event-position observable
\[
\boxed{
A_{k+\Delta k}^{(j|\alpha)}
:=
\sum_{\ell\in J_{\Delta k|j}}
x_{\ell|j}^{\alpha}E_{\ell\ell}^{J}.
}
\]
Show that the four operators \(A_{k+\Delta k}^{(j|\alpha)}\) are self-adjoint and commute, and that their joint eigenvalue on \(E_{\ell\ell}^{J}\) is \(x_{\ell|j}\). Write
\[
A_{k+\Delta k}^{(j)}
=
\left(
A_{k+\Delta k}^{(j|t)},
A_{k+\Delta k}^{(j|x)},
A_{k+\Delta k}^{(j|y)},
A_{k+\Delta k}^{(j|z)}
\right)
\]
for this commuting family. Show that two labels occupy the same event exactly when their four joint eigenvalues agree.

For finite words \(a,b\in\bigcup_{m\geq0}\Lambda^m\), let \(|a|\) be the word length and let \(a\wedge b\) be their longest common prefix. Define the tree-edge relational distance by
\[
\boxed{
d_{\mathrm{edge}}(a,b)
:=
|a|+|b|-2|a\wedge b|.
}
\]
For \(\mu\in\Lambda\), the forward step is
\[
S_\mu(j)=j\mu.
\]
Fix a future label \(\ell=j\eta\). Define its distance change under this forward step by
\[
\Delta_\mu d(\ell|j)
:=
d_{\mathrm{edge}}(j\mu,\ell)
-
d_{\mathrm{edge}}(j,\ell).
\]
Show the exact identity
\[
\boxed{
\Delta_\mu d(\ell|j)
=
1-2\mathbf 1_{\{j\mu\preceq\ell\}},
}
\]
where \(j\mu\preceq\ell\) means that \(j\mu\) is a prefix of \(\ell\). Consequently,
\[
\boxed{
\left|\Delta_\mu d(\ell|j)\right|=1.
}
\]
More precisely, when \(\eta\) is nonempty,
\[
\Delta_\mu d(\ell|j)=-1
\quad\Longleftrightarrow\quad
j\mu\preceq\ell
\quad\Longleftrightarrow\quad
\eta_1=\mu,
\]
and
\[
\Delta_\mu d(\ell|j)=+1
\quad\Longleftrightarrow\quad
j\mu\npreceq\ell
\quad\Longleftrightarrow\quad
\eta_1\neq\mu.
\]
In particular,
\[
d_{\mathrm{edge}}(j,j\mu)=1.
\]
Thus every forward step changes relational distance by exactly one unit; the sign is fixed by prefix membership.

### S.III.2. Forced event reduction of marginal curvature

#### (i) The event projector as the forced spectral pushforward

For a set of future labels \(S\subseteq J_{\Delta k|j}\), define the label projector
\[
E^J(S)
:=
\sum_{\ell\in S}E_{\ell\ell}^{J}.
\]
For an event region \(M\subseteq\mathbb R^4\), show by the joint spectral calculus of the four commuting event-position observables that
\[
\boxed{
\begin{aligned}
\mathsf P_j^J(M)
&=
\mathbf 1_M\!\left(A_{k+\Delta k}^{(j)}\right)\\
&=
E^J\!\left(
\{\ell\in J_{\Delta k|j}:x_{\ell|j}\in M\}
\right)\\
&=
\sum_{\ell:\,x_{\ell|j}\in M}
E_{\ell\ell}^{J}.
\end{aligned}
}
\]
In particular, show for every \(\ell\in J_{\Delta k|j}\) that
\[
\mathbf 1_M\!\left(A_{k+\Delta k}^{(j)}\right)
E_{\ell\ell}^{J}
=
\mathbf 1_M(x_{\ell|j})E_{\ell\ell}^{J}.
\]
Show the finite spectral-projector laws
\[
\boxed{
\begin{aligned}
\mathsf P_j^J(\varnothing)&=0,
&
\mathsf P_j^J(\mathbb R^4)&=I_J,\\
\mathsf P_j^J(M\cap N)&=\mathsf P_j^J(M)\mathsf P_j^J(N),
&
\mathsf P_j^J(M\cup N)&=\mathsf P_j^J(M)+\mathsf P_j^J(N)
\quad(M\cap N=\varnothing).
\end{aligned}
}
\]
Conclude from its action on every joint eigenline and these finite spectral laws that \(\mathsf P_j^J\) is the unique finite joint spectral projector map whose four coordinate observables are \(A_{k+\Delta k}^{(j|\alpha)}\). Hence the operator-level pushforward is forced:
\[
\boxed{
\mathsf P_j^J(M)
=
E^J\!\left(x_{\cdot|j}^{-1}(M)\right).
}
\]

#### (ii) The event-space probability induced by the configuration weights

The configuration weight of a future label was already derived from the globally closed forward-step state in S.III.1. Show that its record-state representation satisfies
\[
p_{\ell|j}
=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}E_{\ell\ell}^{J}
\right].
\]
Applying the future state to the forced spectral projector, show
\[
\boxed{
\begin{aligned}
\mathbb P_j^{\Delta k}(M)
&:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}\mathsf P_j^J(M)
\right]\\
&=
\sum_{\ell:\,x_{\ell|j}\in M}
p_{\ell|j}.
\end{aligned}
}
\]
Therefore the event probability is not a separately selected law; it is the pushforward of the configuration probability by the joint spectral map:
\[
\boxed{
\mathbb P_j^{\Delta k}
=
(x_{\cdot|j})_*
\mathbb P_{\mathrm{configuration}|j}^{\Delta k}.
}
\]

#### (iii) The represented marginal curvature

For every future leaf \(\ell=(j,\eta)\in J_{\Delta k|j}\), S.II supplies the boundary-curvature operator and its complete component array. Construct the shared-root-to-leaf window alignment recursively from the same forward path:
\[
\mathcal T_{j\to j}=I_4,
\qquad
\mathcal T_{j\to(j,\eta,\sigma)}
=
U_{\mathrm{win}}^{(j,\eta)\sigma}
\mathcal T_{j\to(j,\eta)}.
\]
The leaf-to-root alignment is
\[
\mathcal T_{\ell\to j}
=
\mathcal T_{j\to\ell}^{\dagger}.
\]
Show from S.II that every factor in this product is the boundary alignment recovered from the stationary frame recursion and that \(\mathcal T_{\ell\to j}\) is unitary.

Transport the curvature operator, not the future state, into the common \(j\)-conditioned component basis:
\[
\boxed{
\overline{\mathfrak R}_{\ell|j}^{\mu\nu}
:=
\operatorname{Ad}_{\overline{\mathcal T}_{\ell\to j}}
\!\left(
\overline{\mathfrak R}_{\Pi}^{(\ell)\mu\nu}
\right).
}
\]
Retain the window-component indices \(\alpha,\beta\) established in S.II.4. Writing \(E_\alpha^{\mathrm{win}}\) and \(E_\beta^{\mathrm{win}}\) for the corresponding window matrix units, define the exact Hilbert–Schmidt component by
\[
\mathcal R_{\alpha\beta;\ell|j}^{\mu\nu}
:=
\operatorname{Tr}
\!\left[
\left(E_\alpha^{\mathrm{win}}\right)^\dagger
\overline{\mathfrak R}_{\ell|j}^{\mu\nu}
\!\left[E_\beta^{\mathrm{win}}\right]
\right].
\]
Thus the representation acts on the curvature object before its components are extracted; it is not a relabelling of an unchanged coefficient, and it does not transport \(\rho_{\Delta k|j}\).

#### (iv) Canonical restriction to the local record algebra

Retain the window-component indices \(\alpha,\beta\) established in S.II.4. For each future label
\[
(j,\eta),
\qquad
\eta\in\{t,x,y,z\}^{\Delta k},
\]
and each \(\mu,\nu\in\{t,x,y,z\}\), S.III.2(iii) gives the represented marginal-curvature operator
\[
\overline{\mathfrak R}_{(j,\eta)|j}^{\mu\nu}
\]
and its complete component array
\[
\mathcal R_{\alpha\beta;(j,\eta)|j}^{\mu\nu}.
\]

Let \(E_\alpha^{\mathrm{win},(j,\eta)}\) be the ordered window matrix unit at the future leaf \((j,\eta)\), and let \(E_\alpha^{\mathrm{win},j}\) be its representative in the common \(j\)-conditioned window basis. Using the shared-root transport constructed in S.III.2(iii), show
\[
\boxed{
\overline{\mathcal T}_{(j,\eta)\to j}
\left[
E_\alpha^{\mathrm{win},(j,\eta)}
\right]
=
E_\alpha^{\mathrm{win},j}.
}
\]

On the component carrier with ordered basis
\[
\left\{E_\alpha^{\mathrm{win},j}\right\}_\alpha,
\]
define the record-line projector \(D_\alpha^j\) by its complete action
\[
\boxed{
D_\alpha^j\left[E_\beta^{\mathrm{win},j}\right]
=
\delta_{\alpha\beta}E_\beta^{\mathrm{win},j}.
}
\]
Equivalently, \(D_\alpha^j\) is the diagonal matrix unit \(T_{\alpha\alpha}\) in the component matrix algebra. Show
\[
\boxed{
\begin{aligned}
\left(D_\alpha^j\right)^\dagger&=D_\alpha^j,\\
D_\alpha^j\circ D_\beta^j&=\delta_{\alpha\beta}D_\alpha^j,\\
\sum_\alpha D_\alpha^j&=I.
\end{aligned}
}
\]
These projectors are fixed by the ordered matrix-unit record already used to define the components in S.III.2(iii); they do not select an additional basis. For any component operator \(S\), define its restriction to the algebra made definite by that record by
\[
\boxed{
\mathbb E_{\mathrm{rec}}^j(S)
:=
\sum_\alpha D_\alpha^j\circ S\circ D_\alpha^j.
}
\]
Show directly from the matrix-unit multiplication law that
\[
\boxed{
\left[\mathbb E_{\mathrm{rec}}^j(S)\right]_{\alpha\beta}
=
\begin{cases}
S_{\alpha\alpha},&\alpha=\beta,\\[2mm]
0,&\alpha\ne\beta,
\end{cases}
}
\]
and hence
\[
\boxed{
\begin{aligned}
\mathbb E_{\mathrm{rec}}^j(I)&=I,\\
\mathbb E_{\mathrm{rec}}^j\circ\mathbb E_{\mathrm{rec}}^j
&=\mathbb E_{\mathrm{rec}}^j,\\
\operatorname{Tr}\!\left(\mathbb E_{\mathrm{rec}}^j(S)\right)
&=\operatorname{Tr}(S),\\
D_\alpha^j\circ\mathbb E_{\mathrm{rec}}^j(S)\circ D_\alpha^j
&=D_\alpha^j\circ S\circ D_\alpha^j.
\end{aligned}
}
\]
Also show uniqueness in the form needed here: if \(Y\) belongs to the diagonal record algebra and
\[
D_\alpha^j\circ Y\circ D_\alpha^j
=
D_\alpha^j\circ S\circ D_\alpha^j
\qquad\text{for every }\alpha,
\]
then
\[
\boxed{
Y=\mathbb E_{\mathrm{rec}}^j(S).
}
\]
Thus the record restriction is forced by the already fixed record projectors and their definite corners. It is not an assumption that \(S\) was diagonal.

Apply this map to the represented marginal curvature:
\[
\boxed{
\overline{\mathfrak R}_{\mathrm{rec};(j,\eta)|j}^{\mu\nu}
:=
\mathbb E_{\mathrm{rec}}^j\!\left(
\overline{\mathfrak R}_{(j,\eta)|j}^{\mu\nu}
\right).
}
\]

Define its surviving exact complex component by
\[
\boxed{
\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu}
:=
\mathcal R_{\alpha\alpha;(j,\eta)|j}^{\mu\nu}.
}
\]

Then show that the record-restricted curvature, rather than the unrestricted represented curvature, preserves every definite record line:
\[
\boxed{
\overline{\mathfrak R}_{\mathrm{rec};(j,\eta)|j}^{\mu\nu}
\left[
E_\beta^{\mathrm{win},j}
\right]
=
\mathcal R_{\beta;(j,\eta)|j}^{\mu\nu}
E_\beta^{\mathrm{win},j}.
}
\]

Its Hilbert–Schmidt components therefore satisfy
\[
\boxed{
\operatorname{Tr}\!\left[
\left(E_\alpha^{\mathrm{win},j}\right)^\dagger
\overline{\mathfrak R}_{\mathrm{rec};(j,\eta)|j}^{\mu\nu}
\!\left[E_\beta^{\mathrm{win},j}\right]
\right]
=
\begin{cases}
\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu},
&\alpha=\beta,\\[2mm]
0,
&\alpha\ne\beta.
\end{cases}
}
\]

The unrestricted components \(\mathcal R_{\alpha\beta;(j,\eta)|j}^{\mu\nu}\) remain part of the complete transported curvature and need not vanish when \(\alpha\ne\beta\). They are not silently discarded or asserted to be zero. The single-index observable is the unique restriction of that full curvature to the algebra of information made definite in the local record. The surviving index \(\alpha\) is carried into the event observable; its identification with the event-coordinate basis must follow from the transported Pauli basis rather than from an independently chosen correspondence.

Define the represented marginal-curvature observable by
\[
\boxed{
\mathsf R_{\alpha|j}^{J,\mu\nu;\Delta k}
:=
\sum_{\eta\in\{t,x,y,z\}^{\Delta k}}
\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu}
E_{(j,\eta),(j,\eta)}^J.
}
\]

Show, for every event region \(M\), that
\[
\boxed{
\mathsf P_j^J(M)
\mathsf R_{\alpha|j}^{J,\mu\nu;\Delta k}
=
\mathsf R_{\alpha|j}^{J,\mu\nu;\Delta k}
\mathsf P_j^J(M).
}
\]
Thus the marginal curvature restricted to \(M\) is the joint observable
\[
\mathsf P_j^J(M)
\mathsf R_{\alpha|j}^{J,\mu\nu;\Delta k},
\]
with no independently selected rule for combining leaves.

No real-part operation is applied. The coefficients remain complex unless a separate result proves that their imaginary parts vanish. Because \(\mathbb E_{\mathrm{rec}}^j\) is trace-preserving, the trace-zero result of S.II.4(iii) passes to the record restriction. The quadratic-curvature condition remains the operator-level result of S.II.4(iii); neither condition is used to assume or define the restriction.

#### (v) The forced curvature pushforward

Evaluate that joint observable in the future state. Show
\[
\boxed{
\begin{aligned}
\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}(M)
&:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}
\mathsf P_j^J(M)
\mathsf R_{\alpha|j}^{J,\mu\nu;\Delta k}
\right]\\
&=
\sum_{\eta:\,x_{(j,\eta)|j}\in M}
p_{(j,\eta)|j}
\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu}.
\end{aligned}
}
\]
Consequently,
\[
\boxed{
\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}
=
(x_{\cdot|j})_*
\left(
\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu}
\mathbb P_{\mathrm{configuration}|j}^{\Delta k}
\right).
}
\]
This pushforward follows from the spectral event projector, the marginal-curvature observable in the same label resolution, and evaluation by the existing future state. It is not an additional curvature-combination assumption.

Show that \(\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}\) is additive on disjoint event regions. Also show the absolute-continuity implication
\[
\boxed{
\mathbb P_j^{\Delta k}(M)=0
\quad\Longrightarrow\quad
\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}(M)=0.
}
\]
At finite depth, this follows because the nonnegative weights in the sum for \(\mathbb P_j^{\Delta k}(M)\) must each vanish.

#### (vi) Reduced curvature as the unique conditional value

Define the reduced curvature from the already constructed finite probability and curvature measures, and prove that it reproduces the forced curvature measure on every event region:
\[
\boxed{
\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}(M)
=
\int_M
\overline R_{\alpha|j}^{\mu\nu;\Delta k}(x)
\,d\mathbb P_j^{\Delta k}(x).
}
\]
Using the absolute continuity proved in S.III.2(v), show that the reduced curvature is the Radon–Nikodym derivative
\[
\boxed{
\overline R_{\alpha|j}^{\mu\nu;\Delta k}(x)
=
\frac{
d\mathbb R_{\alpha|j}^{\mu\nu;\Delta k}
}{
d\mathbb P_j^{\Delta k}
}(x).
}
\]
At an event \(x\in\mathbb R^4\) with positive event probability, show the finite atomic formula
\[
\boxed{
\overline R_{\alpha|j}^{\mu\nu;\Delta k}(x)
=
\frac{
\displaystyle
\sum_{\eta:\,x_{(j,\eta)|j}=x}
p_{(j,\eta)|j}\mathcal R_{\alpha;(j,\eta)|j}^{\mu\nu}
}{
\displaystyle
\sum_{\eta:\,x_{(j,\eta)|j}=x}
p_{(j,\eta)|j}
}.
}
\]
This is the probability-weighted integral of the represented marginal curvature over all configuration leaves at zero event distance from \(x\). Show that the requirement for all event regions determines this value uniquely at every positive-probability event; values on zero-probability events are not determined and do not affect the measure.

Only after the marginal components have been represented in the same \(j\)-conditioned basis and reduced to event space, define their six-plaquette sum by
\[
\boxed{
\overline R_{\alpha|j}^{\Delta k}(x)
:=
\sum_{\mu<\nu}
\overline R_{\alpha|j}^{\mu\nu;\Delta k}(x).
}
\]
Thus S.III derives the chain
\[
\boxed{
\begin{aligned}
&\text{S.II boundary curvature at every future leaf}\\
&\quad\longrightarrow
\text{common }j\text{-represented marginal curvature}\\
&\quad\longrightarrow
\text{canonical restriction to the local record algebra}\\
&\quad\longrightarrow
\text{derived event-position observable}\\
&\quad\longrightarrow
\text{its unique joint spectral projector}\\
&\quad\longrightarrow
\text{forced probability and curvature pushforwards}\\
&\quad\longrightarrow
\text{unique reduced curvature by conditional expectation}.
\end{aligned}
}
\]

### S.III.3. One-hop event geometry and the exact local field equation

No limit \(\Delta k\to\infty\) or vanishing lattice spacing is used in this section. The pointwise event fiber and its one-hop forward region already contain the four local basis directions, their six plaquettes, and the reduced curvature established above.

#### (i) The Bures ray fixes the temporal Pauli line

Fix a parent word \(j\in\Lambda^k\), an arbitrary unitary direction \(W\in U(2)\), and one of the nonzero measured components selected in Part S.I. In the common grade-\((k+1)\) comparison frame, write the complete stationary update and its selected component as
\[
\boxed{
\begin{aligned}
Q_{k\uparrow}^{(j;W)}
&:=
B_{k+1}^{(j)}
\bigl(Q_k^{(j)}\otimes W\bigr)
\bigl(B_{k+1}^{(j)}\bigr)^\dagger
=
\sum_{\nu\in\Lambda}
K_{\nu,W}^{(j)}[Q_k^{(j)}],\\
Q_{k+1}^{(j,\mu;W)}
&:=
K_{\mu,W}^{(j)}[Q_k^{(j)}]
\neq0.
\end{aligned}
}
\]
Here \(Q_{k\uparrow}^{(j;W)}\) is the predecessor after its already derived stationary embedding into the child comparison grade; it is not an additional state. The Pauli-line projections are mutually Hilbert–Schmidt orthogonal. Consequently show
\[
\boxed{
\begin{aligned}
\bigl(Q_{k+1}^{(j,\mu;W)}\bigm|Q_{k\uparrow}^{(j;W)}\bigr)
&=
\bigl(Q_{k+1}^{(j,\mu;W)}\bigm|Q_{k+1}^{(j,\mu;W)}\bigr)
>0.
\end{aligned}
}
\]
Thus nonzero overlap is a consequence of selecting an actual nonzero outcome of the closed Pauli refinement; it is not an extra hypothesis.

Define the two positive rank-one corners on this common carrier by
\[
\mathcal C_{k\uparrow}^{(j;W)}
:=
\left|Q_{k\uparrow}^{(j;W)}\right)
\left(Q_{k\uparrow}^{(j;W)}\right|,
\qquad
\mathcal C_{k+1}^{(j,\mu;W)}
:=
\left|Q_{k+1}^{(j,\mu;W)}\right)
\left(Q_{k+1}^{(j,\mu;W)}\right|.
\]
For a finite matrix \(A\), let \(\operatorname{Pol}(A)\) denote the canonical partial isometry in
\[
A=\operatorname{Pol}(A)\sqrt{A^\dagger A},
\]
with zero action on \(\ker A\). The Bures polar step is
\[
\boxed{
T_t^{(j,\mu;W)}
:=
\operatorname{Pol}\!\left(
\sqrt{\mathcal C_{k+1}^{(j,\mu;W)}}
\sqrt{\mathcal C_{k\uparrow}^{(j;W)}}
\right).
}
\]
The positive rescalings carried by the unscaled corners do not change this polar factor. Derive the rank-one formula
\[
\boxed{
T_t^{(j,\mu;W)}
=
\frac{
\left|Q_{k+1}^{(j,\mu;W)}\right)
\left(Q_{k\uparrow}^{(j;W)}\right|
}{
\left\|Q_{k+1}^{(j,\mu;W)}\right\|_{\rm HS}
\left\|Q_{k\uparrow}^{(j;W)}\right\|_{\rm HS}
},
}
\]
where the normally present overlap phase equals one because the displayed overlap is strictly positive. Hence
\[
\boxed{
\begin{aligned}
\left(T_t^{(j,\mu;W)}\right)^\dagger T_t^{(j,\mu;W)}
&=
\operatorname{supp}\mathcal C_{k\uparrow}^{(j;W)},\\
T_t^{(j,\mu;W)}\left(T_t^{(j,\mu;W)}\right)^\dagger
&=
\operatorname{supp}\mathcal C_{k+1}^{(j,\mu;W)},\\
T_t^{(j,\mu;W)}
\operatorname{supp}\mathcal C_{k\uparrow}^{(j;W)}
\left(T_t^{(j,\mu;W)}\right)^\dagger
&=
\operatorname{supp}\mathcal C_{k+1}^{(j,\mu;W)}.
\end{aligned}
}
\]
For the realized outcome \(\mu\), the final support of \(T_t^{(j,\mu;W)}\) is represented by \(\Pi_\mu\) in the ordered Pauli basis \((\sigma_a)_{a\in\Lambda}\) used for the four children of \(j\). Express that support in the ordered basis \((\mathscr K_\mu^\dagger[\sigma_a])_{a\in\Lambda}\) of \(B(\mathbb C^2)\). In this basis its projector is \(\overline{\mathscr K}_\mu[\Pi_\mu]=\Pi_t\). The three spatial lines in the same basis are \(\mathbb C\mathscr K_\mu^\dagger[\sigma_a]\) for \(a\in\{x,y,z\}\).

The local gauge is now rooted and oriented rather than independently chosen. For every \(\ell=(j,\eta_1,\ldots,\eta_{\Delta k})\), the endpoint \(\ell\) is the current local state at the center, the ordered prefix chain
\[
j
\preceq
(j,\eta_1)
\preceq
\cdots
\preceq
(j,\eta_1,\ldots,\eta_{\Delta k})
=
\ell
\]
is its historical tail, and the four \((\ell,\mu)\), \(\mu\in\Lambda\), are its forward one-hop incidences. The ordered predecessor-to-endpoint polar above fixes the forward temporal ray; its adjoint has the reverse orientation.

The unitary factor at this rooted center is the same minimal \(U(2)\) factor derived in Part S.I. Its operator space has the Pauli resolution
\[
\boxed{
B(\mathbb C^2)
=
\bigoplus_{\mu\in\Lambda}
\mathbb C\sigma_\mu,
\qquad
\sigma_t=I_2.
}
\]
In the local Pauli coordinates of \(j'=(j,\mu)\), where \(\mu\in\Lambda=\{t,x,y,z\}\) is the branch on which we condition, the temporal line is \(\mathbb C\sigma_t\). To see how this line arises, recall that the final support of the Bures polar step is the orthogonal projector \(T_t^{(j,\mu;W)}(T_t^{(j,\mu;W)})^\dagger\) onto its range. On the boundary this projector is represented by \(\Pi_\mu\) in the coordinates of \(j\) and by \(\Pi_t\) in those of \(j'\). The Hilbert–Schmidt orthogonal complement of the temporal line is
\[
\left(\mathbb C\sigma_t\right)^\perp
=
\operatorname{span}_{\mathbb C}\{\sigma_x,\sigma_y,\sigma_z\}.
\]
The Bures polar \(T_t^{(j,\mu;W)}\) orients the step from the predecessor to the child. The three remaining Pauli lines resolve the spatial complement. Their coordinates come from the same two-copy construction as the temporal line. In S.I.1 the inherited algebra acts by \(A\otimes I_2\), and the unitaries commuting with every such action are \(I_{\operatorname{Ran}P_k}\otimes U(2)\). The four projectors \(\Pi_a\), \(a\in\Lambda\), resolve the operator space of this copy factor in its Pauli basis. The six pairs of distinct branches, indexed by \(\nu<\xi\), specify the six plaquettes of the \(U(4)\) boundary window.

Here **discrete Newman–Unti-like gauge** means the choice of coordinates rooted at the current frame, with the predecessor fixing the temporal direction and the Pauli resolution fixing the forward directions. This uses the \(U(2)\) of S.I.1 throughout. It introduces neither a second copy symmetry nor a continuum null-coordinate condition. The event bases, curvature components, contractions, source components and overlap transformations below use these coordinates on the Hermitian light-cone carrier. Their defining equalities still require proof.

#### (ii) The point fiber and its one-hop basis

Fix an event \(x\in\mathbb R^4\) with positive probability and define its zero-distance configuration fiber by
\[
\boxed{
J_{x|j}^{\Delta k}
:=
\{\ell\in J_{\Delta k|j}:x_{\ell|j}=x\}.
}
\]
Its complete one-hop forward label region and its event-space image are
\[
\boxed{
\begin{aligned}
J_{1,x|j}^{\Delta k}
&:=
J_{x|j}^{\Delta k}
\cup
\{(\ell,\mu):\ell\in J_{x|j}^{\Delta k},\ \mu\in\Lambda\},\\
M_{1,x|j}^{\Delta k}
&:=
\{x\}
\cup
\{x_{(\ell,\mu)|j}:\ell\in J_{x|j}^{\Delta k},\ \mu\in\Lambda\}.
\end{aligned}
}
\]
Thus the point contribution includes every configuration at event distance zero from \(x\), and the local region adds exactly their four forward incidences.

For each \(\ell\in J_{x|j}^{\Delta k}\) and \(\mu\in\Lambda\), define the represented one-hop displacement in the common \(j\)-conditioned event basis by
\[
\boxed{
D_\mu x_{\ell|j}^{\alpha}
:=
x_{(\ell,\mu)|j}^{\alpha}
-
x_{\ell|j}^{\alpha}.
}
\]
With \(\sigma_t=I_2\), form
\[
D_\mu X_{\ell|j}
:=
\sum_{\alpha\in\Lambda}
D_\mu x_{\ell|j}^{\alpha}\sigma_\alpha.
\]
Show directly from the Pauli identities that
\[
\boxed{
\det D_\mu X_{\ell|j}
=
\left(D_\mu x_{\ell|j}^{t}\right)^2
-
\left(D_\mu x_{\ell|j}^{x}\right)^2
-
\left(D_\mu x_{\ell|j}^{y}\right)^2
-
\left(D_\mu x_{\ell|j}^{z}\right)^2.
}
\]
More generally, the Hermitian Pauli carrier at the rooted center is
\[
B(\mathbb C^2)_{\mathrm{sa}}
\cong
\mathbb R^{1,3},
\qquad
X(v)
:=
\sum_{\alpha\in\Lambda}v^\alpha\sigma_\alpha.
\]
Show
\[
\boxed{
X(v)\succeq0,
\quad
\operatorname{rank}X(v)=1
\quad\Longleftrightarrow\quad
\det X(v)=0,
\quad
v^t\geq0,
\quad
v\neq0.
}
\]
Thus the positive rank-one boundary of the Pauli carrier is the local future light cone selected by the rooted forward orientation. The assertion is not that the group manifold \(U(2)\) is itself a cone. S.III uses the displayed Hermitian carrier and its determinant identity; it does not assume an additional \(SL(2,\mathbb C)\) action.

The one-hop basis matrix is
\[
e^\alpha{}_{\mu;\ell|j}
:=
D_\mu x_{\ell|j}^{\alpha}.
\]

Two steps determine the event coordinates in the construction of G029. First, the Pauli components of the child operators [D032] give the columns of the local basis matrix. This matrix is the identity by orthogonality [C026]. Second, the ordered spatial directions of the embedding \(\iota_j^{\mathrm{ev}}\) are obtained from the coherent recording operators in the fixed Pauli basis. With these axes fixed, the same coherent recording columns give the same signed squared intervals for every continuation of the local history [G025(a), G026(a)]. The existence statement of G029 alone does not imply this uniqueness. ([FrameReadings.lean](../../Solution/FrameReadings.lean#L412))

The Bures polar step of S.III.3(i) fixes the temporal direction at each occurrence \(\ell\). In its own ordered Pauli basis this is the temporal column \(\delta^\beta_t\). Write \(L^\alpha{}_\beta(\ell\to j)\) for the matrix of the event-basis transformation induced by the shared-root alignment \(\mathcal T_{\ell\to j}\) of S.III.2(iii), with input components in the basis at \(\ell\) and output components in the \(j\)-conditioned event basis, as in S.IV.3(vii). Prove the component identities
\[
\boxed{
\begin{aligned}
e^\beta{}_{\nu;\ell|\ell}
&=\delta^\beta_\nu,\\
e^\alpha{}_{\nu;\ell|j}
=D_\nu x_{\ell|j}^{\alpha}
&=\sum_{\beta\in\Lambda}
L^\alpha{}_\beta(\ell\to j)
e^\beta{}_{\nu;\ell|\ell}
=L^\alpha{}_\nu(\ell\to j).
\end{aligned}
}
\]
Consequently, show that
\[
\boxed{
\det e_{\ell|\ell}=1,
\qquad
\det e_{\ell|j}=\det L(\ell\to j).
}
\]
Thus the four independent one-hop basis directions follow from the rooted forward record rather than from merely counting four labels. Define
\[
\mathfrak m_{\mu\nu}
:=
\operatorname{diag}(1,-1,-1,-1)_{\mu\nu},
\qquad
g_{\alpha\beta;\ell|j}
:=
\left(e^{-1}\right)^\mu{}_{\alpha;\ell|j}
\mathfrak m_{\mu\nu}
\left(e^{-1}\right)^\nu{}_{\beta;\ell|j}.
\]
Construct its diagonal forward-record observable and apply the same spectral projector and state used in S.III.2. At every positive-probability event, show the forced point value
\[
\boxed{
\overline g_{\alpha\beta|j}^{\Delta k}(x)
=
\frac{
\displaystyle
\sum_{\ell\in J_{x|j}^{\Delta k}}
p_{\ell|j}g_{\alpha\beta;\ell|j}
}{
\displaystyle
\sum_{\ell\in J_{x|j}^{\Delta k}}
p_{\ell|j}
}.
}
\]

#### (iii) Finite holonomy, Riemann components, and Einstein contraction

Show that transporting the four one-hop bases around each of the six oriented \((\mu,\nu)\) plaquettes gives exactly the represented boundary-window holonomy of Part S.II. In the common \(j\)-conditioned basis this is the finite compatibility identity
\[
\boxed{
\operatorname{Hol}_{\mu\nu}
\!\left(e_{\ell|j}\right)
=
\widetilde{\overline W}_{\ell|j}^{\mu\nu}.
}
\]
Both sides are to be written as actions on the same four-dimensional boundary basis; this identification is part of what must be proved.

For every \(\ell\in J_{\Delta k|j}\), derive from that identification the change-of-basis map from the record-restricted represented marginal components \(\mathcal R_{\alpha;\ell|j}^{\mu\nu}\) of S.III.2(iv) to leaf-level event-coordinate components
\[
R^{\alpha}{}_{\beta\gamma\delta;\ell|j}.
\]
Prove the Riemann symmetries and the finite plaquette Bianchi identity directly from the six oriented plaquettes. Define the leaf-level contractions
\[
\begin{aligned}
R_{\alpha\beta;\ell|j}
&:=
R^{\gamma}{}_{\alpha\gamma\beta;\ell|j},\\
R_{\ell|j}
&:=
g^{\alpha\beta}_{\ell|j}
R_{\alpha\beta;\ell|j},\\
G_{\alpha\beta;\ell|j}
&:=
R_{\alpha\beta;\ell|j}
-
\frac12
g_{\alpha\beta;\ell|j}R_{\ell|j},
\end{aligned}
\]
where \(g^{\alpha\beta}_{\ell|j}\) is the inverse of \(g_{\alpha\beta;\ell|j}\), and form the forward-record observable
\[
\boxed{
\mathsf G_{\alpha\beta|j}^{J;\Delta k}
:=
\sum_{\ell\in J_{\Delta k|j}}
G_{\alpha\beta;\ell|j}E_{\ell\ell}^{J}.
}
\]
Its forced pointwise reduction is
\[
\boxed{
\overline G_{\alpha\beta|j}^{\Delta k}(x)
=
\frac{
\displaystyle
\sum_{\ell\in J_{x|j}^{\Delta k}}
p_{\ell|j}G_{\alpha\beta;\ell|j}
}{
\displaystyle
\sum_{\ell\in J_{x|j}^{\Delta k}}
p_{\ell|j}
}.
}
\]

Apply the same conditional reduction to \(R^{\alpha}{}_{\beta\gamma\delta;\ell|j}\). Prove from the common event-fiber basis supplied by the shared-root representation that contraction is compatible with reduction. In symbols, with \(\overline g^{\alpha\beta|j}_{\Delta k}(x)\) denoting the inverse of \(\overline g_{\alpha\beta|j}^{\Delta k}(x)\), show
\[
\boxed{
\begin{aligned}
\overline R_{\alpha\beta|j}^{\Delta k}(x)
&:=
\overline R^{\gamma}{}_{\alpha\gamma\beta|j}^{\Delta k}(x),\\
\overline R_{|j}^{\Delta k}(x)
&:=
\overline g^{\alpha\beta|j}_{\Delta k}(x)
\overline R_{\alpha\beta|j}^{\Delta k}(x),\\
\overline G_{\alpha\beta|j}^{\Delta k}(x)
&:=
\overline R_{\alpha\beta|j}^{\Delta k}(x)
-
\frac12
\overline g_{\alpha\beta|j}^{\Delta k}(x)
\overline R_{|j}^{\Delta k}(x).
\end{aligned}
}
\]
and show that the final line agrees with the conditional value of \(\mathsf G_{\alpha\beta|j}^{J;\Delta k}\) displayed above. This equality is to be proved; it is not inferred merely by separately averaging the metric and curvature. Finally show that the finite Einstein contraction is symmetric and obeys the finite one-hop conservation identity obtained from the plaquette Bianchi identity. No differential or continuum identity is used to establish it.

#### (iv) The operator identity and its forced pointwise pushforward

For the spatial pairs \(\mu\nu=xy,xz,yz\), the remaining direction \(c\) is \(z,y,x\), respectively. In the intrinsic Pauli basis, apply the defect for each pair to the matrix unit \(E_{tc}^{\mathrm{win}}\) and take the magnitude of the \(tc\) entry of the result [D052(a)]. Writing this magnitude as \(d_{\mu\nu;\ell}\), we obtain the following source in the order \(t,x,y,z\) [G028(a)].
\[
\begin{gathered}
d_{\mu\nu;\ell}:=\left|\bigl(X_{\mu\nu;tc}^{(\ell)}\bigr)_{tc}\right|,\\[3pt]
T_\ell=\operatorname{diag}\!\left(
-d_{xy;\ell}-d_{xz;\ell}-d_{yz;\ell},\,
d_{yz;\ell},\,d_{xz;\ell},\,d_{xy;\ell}
\right).
\end{gathered}
\]

To normalize the source, use the reference window at the root with \(u=(3+4i)/5\). It sends \(\sigma_x\) to \(u\sigma_y\) and \(\sigma_y\) to \(\sigma_x\), fixing \(\sigma_t\) and \(\sigma_z\). We divide the \(xy\) magnitude at the root by the positive square root of the \(tz\) sector weight for this window. Both equal \(\lvert u^4-1\rvert=48/25\), so \(\kappa=1\) [G028(a)].

Apply D064(a) to express this source in the coordinates of frame \(j\) and form the observable
\[
\mathsf T_{\alpha\beta|j}^{J;\Delta k}
\]
that is defined independently of \(\overline G_{\alpha\beta|j}^{\Delta k}\). With this normalization, prove at the forward-record level
\[
\boxed{
\mathsf G_{\alpha\beta|j}^{J;\Delta k}
=
\kappa
\mathsf T_{\alpha\beta|j}^{J;\Delta k}.
}
\]
The source is not defined by rearranging this equation. No cosmological term is inserted; a central identity term may be added only if the finite operator construction produces it and determines its coefficient.

For every event region \(M\subseteq\mathbb R^4\), define
\[
\begin{aligned}
\mathbb G_{\alpha\beta|j}^{\Delta k}(M)
&:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}
\mathsf P_j^J(M)
\mathsf G_{\alpha\beta|j}^{J;\Delta k}
\right],\\
\mathbb T_{\alpha\beta|j}^{\Delta k}(M)
&:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}
\mathsf P_j^J(M)
\mathsf T_{\alpha\beta|j}^{J;\Delta k}
\right].
\end{aligned}
\]
By linearity of the already forced pushforward, show
\[
\boxed{
\mathbb G_{\alpha\beta|j}^{\Delta k}(M)
=
\kappa
\mathbb T_{\alpha\beta|j}^{\Delta k}(M)
}
\]
for every \(M\), and hence, at every positive-probability event,
\[
\boxed{
\overline G_{\alpha\beta|j}^{\Delta k}(x)
=
\kappa
\overline T_{\alpha\beta|j}^{\Delta k}(x).
}
\]
In particular this holds both for the point fiber \(J_{x|j}^{\Delta k}\) and for its one-hop event region \(M_{1,x|j}^{\Delta k}\). The local field equation is therefore an exact fundamental-resolution statement; it is not created by a later macroscopic average.

#### (v) Continuous discretization of the one-hop bases

A continuous discretization about \(x\) is a continuous basis field
\[
e^\alpha{}_{\mu|j}(y)
\]
on a neighborhood of \(M_{1,x|j}^{\Delta k}\) that agrees with the exact one-hop bases at the event points and reproduces their six finite plaquette holonomies. It must preserve the rooted orientation: the endpoint remains the center, the prefix chain remains the historical tail, and the four successors remain the forward incidences. It introduces no new physical state, no additional averaging, and no limit \(\Delta k\to\infty\).

For two one-hop regions with nonempty event-space overlap, use the shared-root frame transformation already derived in S.II as the transition between their rooted basis fields. Writing its induced action on the four Pauli basis lines as \(\mathcal T_{x\to y}\), show on every overlap that
\[
\boxed{
e_{|y}
=
\mathcal T_{x\to y}\!\cdot e_{|x},
\qquad
\mathcal T_{x\to x}=I,
\qquad
\mathcal T_{y\to z}\circ\mathcal T_{x\to y}
=
\mathcal T_{x\to z}.
}
\]
Here \(\mathcal T_{x\to y}\!\cdot e_{|x}\) means the basis obtained by applying the already established shared-root transformation to each of the four Pauli basis directions; it is not a newly selected coordinate transformation. Prove that nondegeneracy of the one-hop basis, continuous interpolation inside each one-hop region, and these overlap identities give a compatible continuous four-dimensional atlas of rooted local gauges. This is the continuum structure required here.

Let \(L^\alpha{}_{\beta}(x\to y)\) be the \(4\times4\) matrix of the induced shared-root action on the Pauli basis. Show that the reduced Einstein and source tensors use the same covariant rank-two transformation on an overlap:
\[
\boxed{
\begin{aligned}
\overline G_{\alpha\beta|y}^{\Delta k}
&=
\left(L^{-1}\right)^\gamma{}_{\alpha}(x\to y)
\left(L^{-1}\right)^\delta{}_{\beta}(x\to y)
\overline G_{\gamma\delta|x}^{\Delta k},\\
\overline T_{\alpha\beta|y}^{\Delta k}
&=
\left(L^{-1}\right)^\gamma{}_{\alpha}(x\to y)
\left(L^{-1}\right)^\delta{}_{\beta}(x\to y)
\overline T_{\gamma\delta|x}^{\Delta k}.
\end{aligned}
}
\]
Consequently,
\[
\boxed{
\overline G_{\alpha\beta|x}^{\Delta k}
=
\kappa\overline T_{\alpha\beta|x}^{\Delta k}
\quad\Longrightarrow\quad
\overline G_{\alpha\beta|y}^{\Delta k}
=
\kappa\overline T_{\alpha\beta|y}^{\Delta k}.
}
\]
The continuous rooted gauge therefore represents the exact one-hop field equation at every center and on every overlap. It does not rederive that equation and does not require a scaling limit.

#### (vi) The event metric determined by the local path

The local path \(j\in\Lambda^k\) determines the rank-one local corner \(\mathcal C_k^{(j)}\). This subsection establishes how the closed refinement of its compatible ensemble determines the event observable, its Pauli–Fourier coefficients, and the metric relative to \(j\).

Fix a finite represented horizon \(L\geq0\), with
\[
\Lambda=\{t,x,y,z\},
\qquad
J_{L|j}=\{(j,\eta):\eta\in\Lambda^L\}.
\]
The weights \(p_{\ell|j}\) are the restrictions of the closed forward-step state to the record projections, as in S.III.1. The temporal directions are fixed by the Bures polar comparisons of S.III.3(i).

**(a) The event observable obtained from the closed refinement**

For a continuation
\[
\eta=(\eta_1,\ldots,\eta_L)\in\Lambda^L,
\]
write its successive prefixes as
\[
\ell_0=j,
\qquad
\ell_n=(j,\eta_1,\ldots,\eta_n)
\quad(1\leq n\leq L).
\]

From the stationary frame recursion and the shared-root comparisons
\(\mathcal T_{\ell_n\to j}\) of S.III.2(iii), derive the real event-basis matrices \(L(\ell_n\to j)\) of S.III.3(ii). Show that
\[
\boxed{
L(j\to j)=I_4,
\qquad
L(\ell_n\to j)\in GL_4(\mathbb R).
}
\]
Use the ordered Bures–Pauli bases of S.III.3(ii) for the frame comparisons. To see what fixes the unit displacement in each frame, let \(F_{\mu|j}\) be the measurement effect of C028 for outcome \(\sigma_\mu\). In the local frame \(j\), the four extensions of \(Q_k^{(j)}\) in D032 are orthogonal and have squared Hilbert–Schmidt norm \(2^{k+1}\) [D008, C026–C027]. Expanding the child operator in this basis gives
\[
x^\alpha_{(j,\mu)|j}
=\frac{\operatorname{Tr}\!\left[(Q_{k+1}^{(j,\alpha)})^\dagger Q_{k+1}^{(j,\mu)}\right]}{2^{k+1}}
=\delta_{\alpha\mu}.
\]
Consequently the one-step coordinate observables reproduce the four measurement effects [C028, S.III.3(ii)]. For each \(\alpha\in\Lambda\), we obtain
\[
\sum_{\mu\in\Lambda}x^\alpha_{(j,\mu)|j}F_{\mu|j}=F_{\alpha|j}.
\]
Conversely, by the orthogonality of the effects, multiplication by \(F_{\nu|j}\) gives \(x^\alpha_{(j,\nu)|j}F_{\nu|j}=\delta_{\alpha\nu}F_{\nu|j}\). Since each projection is nonzero, the unique solution is \(x_{(j,\nu)|j}=e_\nu\), the corresponding unit Pauli coordinate vector. For a continuation \(\eta=(\mu,\xi)\) and \(j'=(j,\mu)\), the update of G025(a) then gives
\[
x_{(j,\eta)|j}=e_\mu+\Lambda_{\mu|j}^{-1}x_{(j',\xi)|j'}.
\]

The origin of the event coordinates relative to \(j\) is
\[
x_{j|j}=0.
\]
Iterating this update expresses each displacement in frame \(j\). Show that their sum gives the event observable of S.III.1 in the form
\[
\boxed{
A_{k+L}^{(j|\alpha)}
=
\sum_{\eta\in\Lambda^L}
\left(
\sum_{n=0}^{L-1}
L^\alpha{}_{\eta_{n+1}}(\ell_n\to j)
\right)
E^J_{(j,\eta),(j,\eta)},
\qquad \alpha\in\Lambda .
}
\]
At \(L=0\), the inner sum is zero.

In particular, prove that its joint spectral coordinates satisfy
\[
\boxed{
x^\alpha_{(j,\eta)|j}
=
\sum_{n=0}^{L-1}
L^\alpha{}_{\eta_{n+1}}(\ell_n\to j).
}
\]
This equality identifies the event observable produced by the closed refinement with the accumulated, aligned one-hop displacements along the continuation.

**(b) Pauli–Fourier reconstruction of those same coordinates**

On the record space \(\ell^2(J_{L|j})\), define
\[
Z_s^{(j)}
:=
\sum_{\eta\in\Lambda^L}
\widehat Q_L^{(s\cdot\eta)}
E^J_{(j,\eta),(j,\eta)},
\qquad s\in\Lambda^L,
\]
using the kernel of S.III.1. Write \(\operatorname{Tr}_J\) for the trace on this record space.

Show that the coefficients of the derived event observable are
\[
\boxed{
\begin{aligned}
a_{s|j}^{\alpha}
&=
4^{-L}\operatorname{Tr}_J
\left(Z_s^{(j)}A_{k+L}^{(j|\alpha)}\right)\\
&=
4^{-L}\sum_{\eta\in\Lambda^L}
\left(
\sum_{n=0}^{L-1}
L^\alpha{}_{\eta_{n+1}}(\ell_n\to j)
\right)
\widehat Q_L^{(s\cdot\eta)} .
\end{aligned}
}
\]

Using Pauli–Fourier orthogonality, prove
\[
\boxed{
A_{k+L}^{(j|\alpha)}
=
\sum_{s\in\Lambda^L}a_{s|j}^{\alpha}Z_s^{(j)},
\qquad
x^\alpha_{(j,\eta)|j}
=
\sum_{s\in\Lambda^L}
a_{s|j}^{\alpha}\widehat Q_L^{(s\cdot\eta)}.
}
\]
Show that these coefficients are unique for the derived observable.

Apply the same construction at horizons \(L\) and \(L+1\). For every \(\ell=(j,\eta)\in J_{L|j}\) and \(\nu\in\Lambda\), prove
\[
\boxed{
\begin{aligned}
D_\nu x^\alpha_{\ell|j}
&=
x^\alpha_{(\ell,\nu)|j}-x^\alpha_{\ell|j}\\
&=
L^\alpha{}_\nu(\ell\to j).
\end{aligned}
}
\]
Consequently, the basis constructed from the Pauli–Fourier coordinates is the basis induced by the stationary frame comparison:
\[
\boxed{
e_{\ell|j}=L(\ell\to j),
\qquad
\det e_{\ell|j}\ne0.
}
\]

**(c) The metric fixed by the derived displacement basis**

The Pauli determinant of S.III.3(ii) gives the quadratic form
\[
\mathfrak m=\operatorname{diag}(1,-1,-1,-1).
\]
Show that the derived event basis determines a unique real symmetric metric satisfying
\[
e_{\ell|j}^{\mathsf T}g_{\ell|j}e_{\ell|j}
=\mathfrak m.
\]
Its value is
\[
\boxed{
g_{\ell|j}
=
e_{\ell|j}^{-\mathsf T}\mathfrak m\,e_{\ell|j}^{-1}.
}
\]

For every event-coordinate displacement \(v\in\mathbb R^4\), prove the interval identity
\[
\boxed{
v^{\mathsf T}g_{\ell|j}v
=
\det\left(
\sum_{\nu\in\Lambda}
\left(e_{\ell|j}^{-1}v\right)^\nu\sigma_\nu
\right).
}
\]
Thus the metric evaluates the Pauli determinant on the components of the actual displacement in its derived one-hop basis.

**(d) The reduced metric and its dependence on \(j\)**

Represent each metric component on the same forward-record algebra by
\[
\mathsf g_{\alpha\beta|j}^{J;L}
:=
\sum_{\ell\in J_{L|j}}
g_{\alpha\beta;\ell|j}E_{\ell\ell}^{J}.
\]
For every event \(x\) of positive weight, show that its conditional value is
\[
\boxed{
\overline g_{\alpha\beta|j}^{L}(x)
=
\frac{
\operatorname{Tr}\left[
\rho_{L|j}\,
\mathsf P_j^J(\{x\})\,
\mathsf g_{\alpha\beta|j}^{J;L}
\right]
}{
\operatorname{Tr}\left[
\rho_{L|j}\mathsf P_j^J(\{x\})
\right]
}
=
\frac{
\displaystyle\sum_{\ell\in J_{x|j}^{L}}
p_{\ell|j}g_{\alpha\beta;\ell|j}
}{
\displaystyle\sum_{\ell\in J_{x|j}^{L}}p_{\ell|j}
}.
}
\]

Prove from the derived event-fiber compatibility that this reduced matrix is Lorentzian. In precise terms, show that
\[
\boxed{
\exists B\in GL_4(\mathbb R),
\qquad
\overline g_{|j}^{L}(x)=B^{\mathsf T}\mathfrak m B.
}
\]
This property must be established for the conditional metric itself.

Finally, prove independence from the coordinate representatives used for the full compatible ensemble. If two representations have the same definite local path \(j\), represent the same complete compatible ensemble, and are expressed in the same ordered local event basis, denote their results by primes and show
\[
\boxed{
A_{k+L}^{\prime\,(j|\alpha)}
=
A_{k+L}^{(j|\alpha)},
\qquad
\overline g_{\alpha\beta|j}^{\prime\,L}(x)
=
\overline g_{\alpha\beta|j}^{L}(x).
}
\]
The weights in this comparison must be derived from the corresponding representations of the same closed ensemble through S.III.1.

For the selected advance
\[
j'=(j,\mu)\in\Lambda^{k+1},
\]
apply this construction to the incoming and receiving representations of S.V.4(iii), at the common total grade
\[
k+L=(k+1)+(L-1).
\]
The resulting metric fields are
\[
\boxed{
\overline g_{|j}^{L}(x),
\qquad
\overline g_{|j'}^{L-1}(x),
}
\]
with the incoming evaluation restricted to the same selected \(\mu\)-block. These are the two conditional metric snapshots used in the incremental event-space comparison of Part S.V.

#### (vii) Continuous interpolation of the derived ray and its local temporal direction

The discrete ray \((C_{k,r}^{(j)})_{r=0}^{k}\) and its orthogonal history projector \(\pi_{k,k}^{(j)}\) are defined in S.II.1(ii–iii). This ray admits the continuous unitary interpolation derived below. The local temporal direction of any frame is defined as the unit step using the Hermitian generator \(\mathsf H_{\mathrm{ray},k}^{(j)}\) constructed in a).

**(a) The interpolation uses the already derived history subspace.**

For \(j=(j_1,\ldots,j_k)\in\Lambda^k\), the projectors \(C_{k,r}^{(j)}\) and \(\pi_{k,k}^{(j)}\), and the cumulative maps \(\mathcal U_{k,0\to r}^{(j)}\), are those of S.II.1(ii–iii). Define
\[
\boxed{
\begin{aligned}
\mathcal S_{\mathrm{ray},k}^{(j)}:={}&
\sum_{r=0}^{k-1}U_r^{(j_1,\ldots,j_{r+1})}\circ C_{k,r}^{(j)}\\
&+\left(\mathcal U_{k,0\to k}^{(j)}\right)^\dagger\circ C_{k,k}^{(j)}
+I-\pi_{k,k}^{(j)}.
\end{aligned}
}
\]
Each term advances one of the existing orthogonal history directions. The second term completes the finite cycle, and the last term is the identity on the orthogonal complement.

Show that this is a unitary superoperator on \(B(\mathcal H_k)\), and that
\[
\boxed{
\overline{\left(\mathcal S_{\mathrm{ray},k}^{(j)}\right)^r}[C_{k,0}^{(j)}]
=\overline{\mathcal U}_{k,0\to r}^{(j)}[C_{k,0}^{(j)}]
=C_{k,r}^{(j)},
\qquad 0\leq r\leq k.
}
\]
The proof uses the orthogonal initial and final supports of the displayed summands and the corner-transport identities of S.II.1(ii).

Let \(\mathsf H_{\mathrm{ray},k}^{(j)}\) be the Hermitian generator obtained by the spectral construction of S.II.1(iv)(c). Define
\[
C_k^{(j)}(t):=\overline{e^{-it\mathsf H_{\mathrm{ray},k}^{(j)}}}[C_{k,0}^{(j)}].
\]
Show that
\[
\boxed{C_k^{(j)}(r)=C_{k,r}^{(j)},\qquad 0\leq r\leq k.}
\]
This is a continuous interpolation through the ordered discrete ray. The equality concerns those ray corners; the actual complete forward maps remain the ordered maps of S.II.1(iii).

**(b) The actual forward step fixes the Bures direction used for the curvature.**

The temporal direction at a realized hop is obtained from its actual predecessor and child, rather than from the orthogonal history increments used in a).

For \(j\in\Lambda^k\), \((j,\mu)\in\Lambda^{k+1}\), and \(W\in U(2)\), the common-grade predecessor corner \(\mathcal C_{k\uparrow}^{(j;W)}\) and selected child corner \(\mathcal C_{k+1}^{(j,\mu;W)}\) are defined in S.III.3(i). Their ordered polar comparison is
\[
\boxed{
T_t^{(j,\mu;W)}
=\operatorname{Pol}\!\left(
\sqrt{\mathcal C_{k+1}^{(j,\mu;W)}}
\sqrt{\mathcal C_{k\uparrow}^{(j;W)}}
\right).
}
\]
Using the positive overlap proved there, show that its initial and final supports are
\[
\boxed{
\begin{aligned}
\left(T_t^{(j,\mu;W)}\right)^\dagger T_t^{(j,\mu;W)}
&=\operatorname{supp}\mathcal C_{k\uparrow}^{(j;W)},\\
T_t^{(j,\mu;W)}\left(T_t^{(j,\mu;W)}\right)^\dagger
&=\operatorname{supp}\mathcal C_{k+1}^{(j,\mu;W)}.
\end{aligned}
}
\]
As established in S.III.3(i), the final support becomes \(\Pi_t\) in the child's own ordered Pauli basis.

The boundary curvature of S.II.4(i),
\[
\boxed{
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
=\overline U_\Pi^\mu\circ\overline U_\Pi^\nu
-\overline U_\Pi^\nu\circ\overline U_\Pi^\mu,
}
\]
is evaluated in the rooted bases fixed by these temporal directions, with the shared-root comparisons of S.III.2(iii).

Thus the continuous interpolation passes through the discrete history ray, while the actual one-step polar comparison supplies the local arrow used in the curvature components. This specifies their connection without identifying the interpolation parameter, a choice of Hermitian logarithm, and the Bures temporal direction with one another.

[Lean: the intrinsic ray and its explicit sum](../../SolutionExtensions/PartIIIRayUnitary.lean) · [Lean: interpolation and the actual Bures component](../../SolutionExtensions/PartIIIRayInterpolation.lean)

