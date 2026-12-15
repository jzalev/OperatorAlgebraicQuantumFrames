## S.IV · The defect bimodule and its orthogonal sectors

Fix
\[
k\geq0,
\qquad
j\in\Lambda^k=\{t,x,y,z\}^k.
\]

Parts S.II.3–S.II.5 establish the four-dimensional boundary support
\[
\Pi_{U(4)}^{(j)}
\]
and the boundary matrix algebra
\[
\boxed{
\mathfrak M_j
:=
B\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right)
\cong M_4(\mathbb C).
}
\]

Use the Hilbert–Schmidt pairing
\[
(X\mid Y)
=
\operatorname{Tr}(X^\dagger Y),
\qquad
X,Y\in\mathfrak M_j.
\]

For each \(\mu<\nu\), Part II supplies the non-closure defect
\[
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\in B(\mathfrak M_j),
\]
with reversed orientation
\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\nu\mu}
=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu\dagger}.
}
\]

### S.IV.0. The four window restrictions of one stationary refinement

Fix

\[
k\geq0,
\qquad
j=(j_1,\ldots,j_k)\in\Lambda^k,
\qquad
\Lambda=\{t,x,y,z\}.
\]

At \(k=0\), use

\[
j=(0),
\qquad
\widetilde{\mathcal U}_{0}^{(0)}=I.
\]

For every \(k\geq0\), the compatible-completion result of Parts I and II supplies one arbitrary outgoing parent direction

\[
V_{k+1}^{(j)}\in U(4).
\]

Take the four grade-\((k+1)\) endpoints

\[
\boxed{
\mathcal U_{k+1}^{(j,\mu)},
\qquad
\mu\in\Lambda,
}
\]

from one complete stationary refinement of the parent \(j\). Express all four endpoints in the same parent boundary coordinates. For every \(\mu\in\Lambda\), define the restricted relative operator exactly as in S.II.3:

\[
\boxed{
\begin{aligned}
U_\Pi^{(j,\mu)}
:=
\operatorname{res}_{
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\to
\operatorname{Ran}\Pi_{U(4)}^{(j)}
}
\Bigg(
&\Pi_{U(4)}^{(j)}
\mathcal U_{k+1}^{(j,\mu)}\\
&\left[
\left(
I_{B(\mathcal H_k)}
\otimes
\mathscr K_\mu
\right)
\left(
\widetilde{\mathcal U}_{k}^{(j)}
\otimes I_4
\right)
\right]^\dagger
\Pi_{U(4)}^{(j)}
\Bigg).
\end{aligned}
}
\]

Part II gives

\[
\boxed{
U_\Pi^{(j,\mu)}
\in
U\!\left(
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\right)
\cong U(4).
}
\]

The family

\[
\boxed{
\left(
U_\Pi^{(j,t)},
U_\Pi^{(j,x)},
U_\Pi^{(j,y)},
U_\Pi^{(j,z)}
\right)
}
\]

is obtained from that one complete stationary refinement. Its four members are not selected independently from \(U(4)\); they are the four Pauli-resolved records of the one direction \(V_{k+1}^{(j)}\).

**(i) Joint construction from the closed dilation.** Use the single closed block unitary

\[
\left(
\Pi_{\mu-\nu}
\right)_{\mu,\nu\in\Lambda}
\]

of Part I, the single parent endpoint

\[
\widetilde{\mathcal U}_{k}^{(j)},
\]

and the stationary identity insertion to construct all four operators

\[
\mathcal U_{k+1}^{(j,\mu)}
\]

in one unitary action. Show that the four restriction equations above are the four boundary restrictions of this same action. At the barred level, compose the corresponding adjoint actions with \(\circ\), with the rightmost operation applied first.

In particular, the construction must determine

\[
\boxed{
\left(
U_\Pi^{(j,\mu)}
\right)_{\mu\in\Lambda}
}
\]

from the one outgoing direction attached to the parent

\[
V_{k+1}^{(j)}
\]

and the one closed four-way dilation. It must give
\[
\boxed{
U_\Pi^{(j,\mu)}
=
\mathscr K_\mu
V_{k+1}^{(j)}
\mathscr K_\mu^\dagger
\qquad
(\mu\in\Lambda).
}
\]
No additional \(U(4)\) element is supplied independently for any \(\mu\).

**(ii) Independence of the ordered boundary coordinates.** Suppose two ordered boundary-coordinate descriptions of this same complete stationary refinement give

\[
U_{\Pi,1}^{(j,\mu)},
\qquad
U_{\Pi,2}^{(j,\mu)},
\qquad
\mu\in\Lambda,
\]

and corresponding Pauli-line projectors

\[
\Pi_{\eta,1},
\qquad
\Pi_{\eta,2},
\qquad
\eta\in\Lambda.
\]

Let

\[
F\in
U\!\left(
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\right)
\cong U(4)
\]

be the unitary matching the two ordered boundary bases. Show that there are phases

\[
z_\mu\in U(1),
\qquad
\mu\in\Lambda,
\]

such that the same \(F\) satisfies

\[
\boxed{
U_{\Pi,2}^{(j,\mu)}
=
z_\mu
F
U_{\Pi,1}^{(j,\mu)}
F^\dagger
\qquad
(\mu\in\Lambda)
}
\]

and

\[
\boxed{
\Pi_{\eta,2}
=
F\Pi_{\eta,1}F^\dagger
\qquad
(\eta\in\Lambda).
}
\]

Define the corresponding barred adjoint actions by
\[
\overline U_{\Pi,a}^{(j,\mu)}[X]
:=
U_{\Pi,a}^{(j,\mu)}
X
U_{\Pi,a}^{(j,\mu)\dagger},
\qquad
a\in\{1,2\},
\]
and define the common frame conjugation by
\[
\overline F[X]
:=
FXF^\dagger,
\qquad
\overline F^\dagger[X]
:=
F^\dagger XF.
\]
Show that the scalar phases disappear and that
\[
\boxed{
\overline U_{\Pi,2}^{(j,\mu)}
=
\overline F
\circ
\overline U_{\Pi,1}^{(j,\mu)}
\circ
\overline F^\dagger
\qquad
(\mu\in\Lambda).
}
\]

Thus all four boundary restrictions are compared by the same frame conjugation.

**(iii) Covariance of the derived plaquettes and defects.** For either coordinate description, define the unbarred implementing plaquette by
\[
W_{\Pi,a}^{(j)\mu\nu}
:=
U_{\Pi,a}^{(j,\mu)}
U_{\Pi,a}^{(j,\nu)}
U_{\Pi,a}^{(j,\mu)\dagger}
U_{\Pi,a}^{(j,\nu)\dagger},
\qquad
a\in\{1,2\}.
\]

Define its barred adjoint action, using \(\circ\) for operator composition, by
\[
\boxed{
\begin{aligned}
\overline W_{\Pi,a}^{(j)\mu\nu}
:={}&
\overline U_{\Pi,a}^{(j,\mu)}
\circ
\overline U_{\Pi,a}^{(j,\nu)}
\circ
\left(
\overline U_{\Pi,a}^{(j,\mu)}
\right)^\dagger
\circ
\left(
\overline U_{\Pi,a}^{(j,\nu)}
\right)^\dagger .
\end{aligned}
}
\]

Show, for every \(X\in\mathfrak M_j\), that
\[
\boxed{
\overline W_{\Pi,a}^{(j)\mu\nu}[X]
=
W_{\Pi,a}^{(j)\mu\nu}
X
W_{\Pi,a}^{(j)\mu\nu\dagger}.
}
\]

Show at the implementing-unitary level that
\[
\boxed{
W_{\Pi,2}^{(j)\mu\nu}
=
F
W_{\Pi,1}^{(j)\mu\nu}
F^\dagger.
}
\]

At the barred level, show the covariance equation
\[
\boxed{
\overline W_{\Pi,2}^{(j)\mu\nu}
\circ
\overline F
=
\overline F
\circ
\overline W_{\Pi,1}^{(j)\mu\nu}.
}
\]

Equivalently,
\[
\overline W_{\Pi,2}^{(j)\mu\nu}
\left[
FXF^\dagger
\right]
=
F
\overline W_{\Pi,1}^{(j)\mu\nu}[X]
F^\dagger.
\]

Define
\[
\boxed{
\overline{\mathfrak D}_{\Pi,a}^{(j)\mu\nu}
:=
\overline W_{\Pi,a}^{(j)\mu\nu}
-
\overline I_\Pi,
\qquad
\overline I_\Pi[X]=X.
}
\]

Show that the defect obeys the same covariance relation:
\[
\boxed{
\overline{\mathfrak D}_{\Pi,2}^{(j)\mu\nu}
\circ
\overline F
=
\overline F
\circ
\overline{\mathfrak D}_{\Pi,1}^{(j)\mu\nu}.
}
\]

Equivalently,
\[
\boxed{
\overline{\mathfrak D}_{\Pi,2}^{(j)\mu\nu}
\left[
FXF^\dagger
\right]
=
F
\overline{\mathfrak D}_{\Pi,1}^{(j)\mu\nu}[X]
F^\dagger
\qquad
(X\in\mathfrak M_j).
}
\]

Consequently, the defect bimodule and its left and right projector resolutions are carried between coordinate descriptions by this same unitary transformation.

For corresponding eigenvalues in the two ordered boundary-coordinate descriptions, show that the left and right spectral projectors of S.IV.1(vi) satisfy
\[
\mathsf P_{i,2}^L=F\mathsf P_{i,1}^L F^\dagger,
\qquad
\mathsf P_{n,2}^R=F\mathsf P_{n,1}^R F^\dagger.
\]
Deduce that \(\overline F\) intertwines the corner projectors and the defect maps between them in S.IV.2(i). Show that corresponding sector projectors satisfy

\[
\mathsf P_{c,2}^{(j)}
=
\overline F\circ\mathsf P_{c,1}^{(j)}\circ\overline F^\dagger.
\]

For the enumeration in S.IV.1–S.IV.4, vary the single outgoing direction at the parent

\[
V_{k+1}^{(j)}\in U(4)
\]

through the compatible parent ensemble and derive the complete four-window family anew from the stationary dilation each time. Do not replace this construction by four independently chosen elements of \(U(4)\).

**(iii) The receiving boundary coordinates of a realized branch.** The four children \((j,a)\), \(a\in\Lambda\), belong to the same closed refinement of \(j\). Fix the realized child \(j'=(j,\mu)\). The polar \(T_t^{(j,\mu;W)}\) of S.III.3(i) carries the predecessor line to the child line. In the parent's ordered boundary coordinates, show that its final support is represented by the projector \(\Pi_\mu\) onto \(\mathbb C\sigma_\mu\).

For each \(a\in\Lambda\), let \(a_\mu\in\Lambda\) be the unique label satisfying
\[
\mathbb C\sigma_{a_\mu}=\mathbb C(\sigma_\mu\sigma_a).
\]
Show that \(\mu_\mu=t\) and that the other three parent labels are sent bijectively to \(x,y,z\). Using the action \(\mathscr K_\mu\) of S.II.2(ii), show
\[
\begin{aligned}
\overline{\mathscr K}_\mu[\Pi_a]&=\Pi_{a_\mu},\\
\overline{\mathscr K}_\mu[U_\Pi^{(j,a)}]&=U_\Pi^{(j,a_\mu)},\\
\overline{\mathscr K}_\mu\circ\overline W_\Pi^{(j)ab}
&=\overline W_\Pi^{(j)a_\mu b_\mu}\circ\overline{\mathscr K}_\mu
\qquad(a,b\in\Lambda).
\end{aligned}
\]
Use the same equality for the non-closure maps by subtracting the identity action. If the relabelling reverses a pair in the chosen order of the six faces, use the reversed adjoint action from S.II.3(ii).

Thus the child's temporal projector is \(\Pi_\mu\) in the parent's ordered Pauli basis and \(\Pi_t\) in the ordered basis \((\mathscr K_\mu^\dagger[\sigma_a])_{a\in\Lambda}\). The three siblings give its spatial complement. The equations above express the same four-window family of \(j\) in that ordered basis. The next departure from \(j'\) uses the four-window family determined by \(V_{k+2}^{(j')}\).

### S.IV.1. The complete defect bimodule

#### (i) The boundary algebra and the plaquette fixed algebra

Define

\[
\boxed{
\mathfrak M_j
:=
B\!\left(
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\right)
\cong M_4(\mathbb C).
}
\]

Use the Hilbert–Schmidt pairing

\[
(X\mid Y)
:=
\operatorname{Tr}(X^\dagger Y),
\qquad
X,Y\in\mathfrak M_j.
\]

Let

\[
\boxed{
\mathfrak A_j
:=
C^*
\left(
W_{\Pi}^{(j)\mu\nu}
:
\mu<\nu
\right)
\subseteq\mathfrak M_j
}
\]

be the unital \(C^*\)-algebra generated by the six plaquette unitaries. Define its commutant in the boundary algebra by

\[
\boxed{
\mathfrak N_j
:=
\mathfrak A_j'
\cap
\mathfrak M_j
=
\left\{
X\in\mathfrak M_j:
XW_{\Pi}^{(j)\mu\nu}
=
W_{\Pi}^{(j)\mu\nu}X
\text{ for every }\mu<\nu
\right\}.
}
\]

For one plaquette \(W\in U(4)\), show

\[
\boxed{
\operatorname{Ran}
\left(
\operatorname{Ad}_W-I
\right)^\perp
=
\left\{
X\in\mathfrak M_j:WX=XW
\right\}.
}
\]

Deduce

\[
\boxed{
\sum_{\mu<\nu}
\operatorname{Ran}
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
=
\mathfrak N_j^\perp.
}
\]

Thus \(\mathfrak N_j\) is the fixed algebra of the six plaquette adjoint actions. Its Hilbert–Schmidt orthogonal complement is the initial defect space of (ii). The neutral group preserving the signature projectors is derived in (vi).

#### (ii) Closure of the defect images under \(XY^\dagger Z\)

Define

\[
\boxed{
\mathcal E_j^{(0)}
:=
\operatorname{span}_{\mathbb C}
\left\{
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]
:
X\in\mathfrak M_j,\ \mu<\nu
\right\}
=
\mathfrak N_j^\perp.
}
\]

For \(r\geq0\), define

\[
\boxed{
\mathcal E_j^{(r+1)}
:=
\operatorname{span}_{\mathbb C}
\left(
\mathcal E_j^{(r)}
\cup
\left\{
XY^\dagger Z:
X,Y,Z\in\mathcal E_j^{(r)}
\right\}
\right).
}
\]

Since

\[
\dim_{\mathbb C}\mathfrak M_j=16,
\]

show that this increasing sequence stabilizes after finitely many steps. Let \(r_j\) be the least integer satisfying

\[
\mathcal E_j^{(r_j+1)}
=
\mathcal E_j^{(r_j)},
\]

and define

\[
\boxed{
\mathcal E_j
:=
\mathcal E_j^{(r_j)}.
}
\]

Show that \(\mathcal E_j\) is the smallest complex subspace of \(\mathfrak M_j\) satisfying

\[
\mathcal E_j^{(0)}\subseteq\mathcal E_j
\]

and

\[
\boxed{
X,Y,Z\in\mathcal E_j
\quad\Longrightarrow\quad
XY^\dagger Z\in\mathcal E_j.
}
\]

Show also

\[
\boxed{
\mathcal E_j=0
\quad\Longleftrightarrow\quad
W_{\Pi}^{(j)\mu\nu}
=
e^{i\theta_{\mu\nu}}I_4
\text{ for every }\mu<\nu.
}
\]

This is the zero-defect case.

#### (iii) The derived left and right algebras

Define

\[
\boxed{
\begin{aligned}
\mathsf L_j
&:=
\operatorname{span}_{\mathbb C}
\left\{
XY^\dagger:X,Y\in\mathcal E_j
\right\},\\
\mathsf R_j
&:=
\operatorname{span}_{\mathbb C}
\left\{
X^\dagger Y:X,Y\in\mathcal E_j
\right\}.
\end{aligned}
}
\]

Show

\[
\mathsf L_j^\dagger=\mathsf L_j,
\qquad
\mathsf L_j\mathsf L_j\subseteq\mathsf L_j,
\]

\[
\mathsf R_j^\dagger=\mathsf R_j,
\qquad
\mathsf R_j\mathsf R_j\subseteq\mathsf R_j.
\]

Conclude that \(\mathsf L_j\) and \(\mathsf R_j\) are finite-dimensional \(C^*\)-algebras on their supports.

Show

\[
\boxed{
\mathsf L_j\mathcal E_j\mathsf R_j
\subseteq
\mathcal E_j.
}
\]

Let

\[
\mathsf P_j^L,
\mathsf P_j^R\in\mathfrak M_j
\]

be their identity projectors on their respective supports. Show

\[
\boxed{
\mathsf P_j^LX=X=X\mathsf P_j^R
\qquad
(X\in\mathcal E_j).
}
\]

Define the linking algebra by

\[
\boxed{
\operatorname{Link}(\mathcal E_j)
:=
\begin{pmatrix}
\mathsf L_j&\mathcal E_j\\
\mathcal E_j^\dagger&\mathsf R_j
\end{pmatrix}.
}
\]

For each \(\mu<\nu\) and each \(X\in\mathfrak M_j\), form the block operator
\[
\begin{pmatrix}
0 & \overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]\\
0 & 0
\end{pmatrix}
\in B\!\left(
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\oplus
\operatorname{Ran}\Pi_{U(4)}^{(j)}
\right).
\]
Show that the smallest complex linear subspace containing all these block operators and closed under multiplication and adjoint is \(\operatorname{Link}(\mathcal E_j)\).

For \(X,Y,Z\in\mathcal E_j\), show
\[
\begin{pmatrix}0&X\\0&0\end{pmatrix}
\begin{pmatrix}0&Y\\0&0\end{pmatrix}^{\dagger}
=
\begin{pmatrix}XY^\dagger&0\\0&0\end{pmatrix},
\]
\[
\begin{pmatrix}0&X\\0&0\end{pmatrix}^{\dagger}
\begin{pmatrix}0&Y\\0&0\end{pmatrix}
=
\begin{pmatrix}0&0\\0&X^\dagger Y\end{pmatrix},
\]
and
\[
\begin{pmatrix}0&X\\0&0\end{pmatrix}
\begin{pmatrix}0&Y\\0&0\end{pmatrix}^{\dagger}
\begin{pmatrix}0&Z\\0&0\end{pmatrix}
=
\begin{pmatrix}0&XY^\dagger Z\\0&0\end{pmatrix}.
\]

Together with the minimality established in (ii), prove that these products generate both diagonal algebras and the entire off-diagonal space appearing in \(\operatorname{Link}(\mathcal E_j)\).

Show directly from ternary closure that

\[
\operatorname{Link}(\mathcal E_j)
\operatorname{Link}(\mathcal E_j)
\subseteq
\operatorname{Link}(\mathcal E_j)
\]

and

\[
\operatorname{Link}(\mathcal E_j)^\dagger
=
\operatorname{Link}(\mathcal E_j).
\]

Thus \(\operatorname{Link}(\mathcal E_j)\) is a finite-dimensional \(C^*\)-algebra.

#### (iv) Left and right projector resolutions of the defect bimodule

The projectors in this item decompose \(\mathcal E_j\), the defect bimodule obtained in (ii) by closing the span of the defect images under \(XY^\dagger Z\).

Let

\[
\{\mathsf P_i^L\}_{i\in I_j}
\subseteq\mathsf L_j,
\qquad
\{\mathsf P_n^R\}_{n\in N_j}
\subseteq\mathsf R_j
\]

be the nonzero minimal central projectors of the two derived algebras. Show

\[
\boxed{
\mathsf P_i^L\mathsf P_{i'}^L
=
\delta_{ii'}\mathsf P_i^L,
\qquad
\sum_{i\in I_j}\mathsf P_i^L
=
\mathsf P_j^L,
}
\]

\[
\boxed{
\mathsf P_n^R\mathsf P_{n'}^R
=
\delta_{nn'}\mathsf P_n^R,
\qquad
\sum_{n\in N_j}\mathsf P_n^R
=
\mathsf P_j^R.
}
\]

For \(i\in I_j\) and \(n\in N_j\), define

\[
\boxed{
\mathsf E_{in}^{(j)}[X]
:=
\mathsf P_i^LX\mathsf P_n^R,
\qquad
X\in\mathcal E_j.
}
\]

Show

\[
\boxed{
\left(\mathsf E_{in}^{(j)}\right)^\dagger
=
\mathsf E_{in}^{(j)},
}
\]

\[
\boxed{
\mathsf E_{in}^{(j)}
\circ
\mathsf E_{i'n'}^{(j)}
=
\delta_{ii'}\delta_{nn'}
\mathsf E_{in}^{(j)},
}
\]

and

\[
\boxed{
\sum_{i\in I_j}
\sum_{n\in N_j}
\mathsf E_{in}^{(j)}
=
I_{\mathcal E_j}.
}
\]

Consequently,

\[
\boxed{
\mathcal E_j
=
\bigoplus_{i\in I_j}
\bigoplus_{n\in N_j}
\mathsf P_i^L\mathcal E_j\mathsf P_n^R.
}
\]

For every nonzero corner, determine whether

\[
\boxed{
\mathsf P_i^L\mathcal E_j\mathsf P_n^R
=
\mathsf P_i^L\mathfrak M_j\mathsf P_n^R.
}
\]

Only a corner for which this equality has been proved is a complete rectangular matrix space.

#### (v) Exhaustive square-bimodule alternatives

Using

\[
\mathcal E_j^{(0)}=\mathfrak N_j^\perp
\]

and the finite-dimensional block decomposition of \(\mathfrak A_j\), prove the following exhaustive alternatives.

First,

\[
\boxed{
\mathfrak A_j=\mathbb CI_4
\quad\Longleftrightarrow\quad
\mathcal E_j=0.
}
\]

Second, suppose there is a nonzero proper orthogonal projector \(P\in\mathfrak M_j\) such that

\[
\boxed{
\mathfrak A_j
=
\left\{
aP+bP^\perp:
a,b\in\mathbb C
\right\}.
}
\]

Show

\[
\boxed{
\mathfrak N_j
=
P\mathfrak M_jP
\oplus
P^\perp\mathfrak M_jP^\perp
}
\]

and

\[
\boxed{
\mathcal E_j
=
P\mathfrak M_jP^\perp
\oplus
P^\perp\mathfrak M_jP.
}
\]

Show that this space is already closed under \(XY^\dagger Z\).

Finally, show that every remaining non-scalar case gives

\[
\boxed{
\mathcal E_j=\mathfrak M_j.
}
\]

The proof must use the matrix units of the finite-dimensional block decomposition. With at least three scalar blocks, show that ternary products of the off-diagonal matrix units generate the missing diagonal blocks. With a non-scalar block, show that its traceless matrix units and the cross-block units generate the complete matrix algebra.

This gives the exact square-bimodule alternatives

\[
\boxed{
\mathcal E_j
=
0,
\qquad
\mathcal E_j
=
P\mathfrak M_jP^\perp
\oplus
P^\perp\mathfrak M_jP,
\qquad
\mathcal E_j
=
\mathfrak M_j.
}
\]

#### (vi) Commuting left and right observables and their multiplicities

For \(A,B\in\mathfrak M_j\), define the left and right actions on \(\mathfrak M_j\) by
\[
\mathsf L_A[X]=AX,\qquad
\mathsf R_B[X]=XB,\qquad X\in\mathfrak M_j.
\]
Show that the Hilbert–Schmidt adjoints on \(\mathfrak M_j\) are \(\mathsf L_{A^\dagger}\) and \(\mathsf R_{B^\dagger}\), respectively. Using S.IV.1(iii), show that when \(A\in\mathsf L_j\) and \(B\in\mathsf R_j\), both actions preserve \(\mathcal E_j\). For every \(X\in\mathfrak M_j\), show that
\[
\boxed{
(\mathsf L_A\circ\mathsf R_B)[X]
=A(XB)=(AX)B
=(\mathsf R_B\circ\mathsf L_A)[X].
}
\]
Thus every left action commutes with every right action on the defect bimodule.

For each \(\mu<\nu\), use the Hilbert–Schmidt orthonormal window matrix units \(E_{ab}^{\mathrm{win}}\in\mathfrak M_j\), \(0\leq a,b<4\), and put
\[
X_{\mu\nu;ab}^{(j)}
=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[E_{ab}^{\mathrm{win}}],
\qquad
Y_{\mu\nu;ab}^{(j)}
=
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}[E_{ab}^{\mathrm{win}}].
\]
Here \(\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}\) is the difference of the two ordered adjoint actions in S.II.4. Using the relation between the defect and the ordered difference, show that the left and right quadratic observables satisfy
\[
\boxed{
\begin{aligned}
A
&=\sum_{a,b} X_{\mu\nu;ab}^{(j)}X_{\mu\nu;ab}^{(j)\dagger}
 =\sum_{a,b} Y_{\mu\nu;ab}^{(j)}Y_{\mu\nu;ab}^{(j)\dagger}
 \in\mathsf L_j,\\
B
&=\sum_{a,b} X_{\mu\nu;ab}^{(j)\dagger}X_{\mu\nu;ab}^{(j)}
 =\sum_{a,b} Y_{\mu\nu;ab}^{(j)\dagger}Y_{\mu\nu;ab}^{(j)}
 \in\mathsf R_j.
\end{aligned}
}
\]
Show that \(A,B\succeq0\) and that the sums are independent of the Hilbert–Schmidt orthonormal basis. Summed over \(\mu<\nu\), these are the two diagonal blocks of \(\mathsf K_j\) in S.IV.3(ii).

Let \(L\) and \(R\) be the complete spectral resolutions of a left and a right quadratic observable obtained above. The two observables may come from different plaquettes of the same parent \(j\). Write \(\{\mathsf P_i^L\}_i\) and \(\{\mathsf P_n^R\}_n\) for their nonzero spectral projectors on the full window, including the projector for eigenvalue zero when present. Define their carrier multiplicities by
\[
m_i^L=\operatorname{rank}\mathsf P_i^L,\qquad
m_n^R=\operatorname{rank}\mathsf P_n^R.
\]
Show that the joint spectral projector of the left and right actions is
\[
\boxed{
\mathsf E_{in}^{(j;L,R)}[X]
=
(\mathsf L_{\mathsf P_i^L}\circ\mathsf R_{\mathsf P_n^R})[X]
=
\mathsf P_i^L X\mathsf P_n^R .
}
\]
Show that these maps are self-adjoint and satisfy
\[
\begin{aligned}
\mathsf E_{in}^{(j;L,R)}\circ\mathsf E_{i'n'}^{(j;L,R)}
&=\delta_{ii'}\delta_{nn'}\mathsf E_{in}^{(j;L,R)},\\
\sum_{i,n}\mathsf E_{in}^{(j;L,R)}&=I_{\mathfrak M_j},\\
\operatorname{Ran}\mathsf E_{in}^{(j;L,R)}
&=\mathsf P_i^L\mathfrak M_j\mathsf P_n^R,\\
\operatorname{rank}\mathsf E_{in}^{(j;L,R)}
&=m_i^L m_n^R .
\end{aligned}
\]
For a corner used as a complete rectangular **defect** space, show separately that
\[
\mathsf P_i^L\mathcal E_j\mathsf P_n^R
=
\mathsf P_i^L\mathfrak M_j\mathsf P_n^R.
\]
Show that the unitary group preserving every \(\mathsf P_i^L\) is \(\prod_i U(m_i^L)\), and that the group preserving every \(\mathsf P_n^R\) is \(\prod_n U(m_n^R)\). The compatibility of these actions with the defect maps between corners is tested in S.IV.2.

If a carrier resolution consists of sums of projectors onto the four Pauli lines, assign distinct sign pairs \(\gamma\in\{-1,1\}^2\) to its nonzero block projectors \(\Pi_\gamma\). With unused \(\Pi_\gamma=0\), set \(Z_r=\sum_\gamma\gamma_r\Pi_\gamma\) for \(r=1,2\). Show that
\[
\Pi_\gamma
=
\tfrac14(I_4+\gamma_1 Z_1)(I_4+\gamma_2 Z_2).
\]

### S.IV.2. Orthogonal sectors, orientation, and derived symmetries

#### (i) Orthogonal sectors of the signature and defect actions

For every ordered pair \(L,R\) of the complete left and right spectral resolutions of S.IV.1(vi) and every \(\mu<\nu\), form

\[
\mathsf E_{in}^{(j;L,R)}
\circ
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\circ
\mathsf E_{i'n'}^{(j;L,R)}.
\]

The rightmost projector selects the source \((i',n')\), and the leftmost projector selects the target \((i,n)\). For each complete pair of resolutions, show

\[
\sum_{i,n,i',n'}
\mathsf E_{in}^{(j;L,R)}
\circ
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\circ
\mathsf E_{i'n'}^{(j;L,R)}
=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}.
\]

Let \(\mathcal B_j\subseteq B(\mathfrak M_j)\) be the unital \(C^*\)-algebra generated by the corner projectors \(\mathsf E_{in}^{(j;L,R)}\) and the displayed maps, using all the ordered pairs and plaquettes. Show that

\[
\mathcal B_j=
C^*\!\left(\mathsf E_{in}^{(j;L,R)},\ \overline W_\Pi^{(j)\mu\nu}\right).
\]

Using the actual defect samples \(X_{\mu\nu;ab}^{(j)}\) of S.IV.1(vi), show also that
\[
\boxed{
\begin{aligned}
\mathcal B_j=C^*\Bigg(
&\mathsf L_{
 \sum_{a,b=0}^{3}
 X_{\mu\nu;ab}^{(j)}
 X_{\mu\nu;ab}^{(j)\dagger}
},\\
&\mathsf R_{
 \sum_{a,b=0}^{3}
 X_{\mu\nu;ab}^{(j)\dagger}
 X_{\mu\nu;ab}^{(j)}
},\
\overline W_{\Pi}^{(j)\mu\nu}
:\mu<\nu
\Bigg)
\subseteq B(\mathfrak M_j).
\end{aligned}
}
\]

All the samples and plaquette actions in this equality are those derived from the same parent refinement in S.IV.0. Prove both inclusions: recover every spectral corner and defect transition from these quadratic actions and plaquette actions, and recover the listed generators from the complete spectral corners and their defect transitions.

Thus \(\mathcal B_j'\) is the simultaneous commutant of the corner projectors and the six plaquette adjoint actions.

Let \(\mathsf P_c^{(j)}\) range over the nonzero minimal central projections of \(\mathcal B_j\). Show

\[
\mathsf P_c^{(j)}\circ\mathsf P_{c'}^{(j)}
=\delta_{cc'}\mathsf P_c^{(j)},
\qquad
\sum_c\mathsf P_c^{(j)}=I_{\mathfrak M_j},
\qquad
\mathfrak M_j=\bigoplus_c\operatorname{Ran}\mathsf P_c^{(j)}.
\]

Retain \(c\) in the defect table if

\[
\mathsf P_c^{(j)}\circ\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}\ne0
\]

for at least one \(\mu<\nu\). For every retained \(c\), set \(\mathcal E_{j,c}=\operatorname{Ran}\mathsf P_c^{(j)}\). Show that

\[
\mathcal E_{j,c}
=
\operatorname{span}_{\mathbb C}
\left\{
T[X]:
T\in\mathcal B_j,\ 
X\in\operatorname{Ran}\!\left(
\mathsf P_c^{(j)}\circ\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right),\ \mu<\nu
\right\}.
\]

Determine the simple matrix size and its representation multiplicity in the action of \(\mathcal B_j\) on \(\mathcal E_{j,c}\).

#### (ii) Orientation reversal

Define

\[
\boxed{
J:\mathfrak M_j\to\mathfrak M_j,
\qquad
J[X]=X^\dagger.
}
\]

Show

\[
J\circ J=I,
\qquad
(J[X]\mid J[Y])=(Y\mid X).
\]

Using the orientation identity from S.II.5, show

\[
\boxed{
J\left[
\operatorname{Ran}
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right]
=
\operatorname{Ran}
\overline{\mathfrak D}_{\Pi}^{(j)\nu\mu}.
}
\]

Show that closure under \(XY^\dagger Z\) preserves this relation. In the two-block case of S.IV.1(v), show

\[
J[P\mathfrak M_jP^\perp]=P^\perp\mathfrak M_jP.
\]

On the full window, show

\[
J\circ\mathsf E_{in}^{(j;L,R)}\circ J
=
\mathsf E_{ni}^{(j;R,L)},
\qquad
J\circ\overline W_\Pi^{(j)\mu\nu}\circ J
=
\overline W_\Pi^{(j)\mu\nu}.
\]

The reversed plaquette action satisfies
\(\overline W_\Pi^{(j)\nu\mu}=(\overline W_\Pi^{(j)\mu\nu})^\dagger\).
Use this identity and the exchange of the left and right resolutions to show that \(J\) carries the generated algebra of the ordered comparison onto that of the reversed comparison. For the corresponding sector projectors in the matched coordinates, show

\[
\mathsf P_{c^\dagger}^{(j)}
=
J\circ\mathsf P_c^{(j)}\circ J.
\]

Write \(c_{\mu\nu}\) for a retained sector of the \(\mu\nu\) defect and \(c_{\nu\mu}\) for its conjugate sector in the reversed comparison. A pair gives two distinct conjugate orientations when

\[
c_{\nu\mu}\ne c_{\mu\nu},
\qquad
\mathsf P_{c_{\mu\nu}}^{(j)}\circ\mathsf P_{c_{\nu\mu}}^{(j)}=0.
\]

#### (iii) Compatibility of plaquette orientation with the Part III distance sign and event localization

Continue with

\[
k\geq0,
\qquad
j\in\Lambda^k,
\qquad
\Delta k\geq2,
\qquad
\Lambda=\{t,x,y,z\}.
\]

Fix

\[
\mu,\nu,\alpha\in\Lambda,
\qquad
\mu\neq\nu.
\]

The words \(\mu\nu\) and \(\nu\mu\) are distinct ordered elements of \(\Lambda^2\). No ordering of the alphabet \(\Lambda\) is imposed.

For every \(\zeta\in\Lambda^{\Delta k-2}\), Part III gives

\[
\boxed{
\Delta_\alpha d((j,\mu\nu\zeta)|j)
=
\begin{cases}
-1,&\alpha=\mu,\\[2mm]
+1,&\alpha\neq\mu,
\end{cases}
}
\]

and

\[
\boxed{
\Delta_\alpha d((j,\nu\mu\zeta)|j)
=
\begin{cases}
-1,&\alpha=\nu,\\[2mm]
+1,&\alpha\neq\nu.
\end{cases}
}
\]

Show that

\[
\boxed{
\Delta_\alpha d((j,\nu\mu\zeta)|j)
=
-\Delta_\alpha d((j,\mu\nu\zeta)|j)
\quad\Longleftrightarrow\quad
\alpha=\mu\ \text{or}\ \alpha=\nu.
}
\]

Define the two ordered cylinder projectors on the future-label space by

\[
\boxed{
\mathsf P_{j,\mu\nu}^{J;\Delta k}
:=
\sum_{\zeta\in\Lambda^{\Delta k-2}}
E_{(j,\mu\nu\zeta),(j,\mu\nu\zeta)}^J,
}
\]

\[
\boxed{
\mathsf P_{j,\nu\mu}^{J;\Delta k}
:=
\sum_{\zeta\in\Lambda^{\Delta k-2}}
E_{(j,\nu\mu\zeta),(j,\nu\mu\zeta)}^J.
}
\]

Show

\[
\boxed{
\begin{aligned}
\left(\mathsf P_{j,\mu\nu}^{J;\Delta k}\right)^\dagger
&=
\mathsf P_{j,\mu\nu}^{J;\Delta k},\\
\mathsf P_{j,\mu\nu}^{J;\Delta k}
\mathsf P_{j,\mu\nu}^{J;\Delta k}
&=
\mathsf P_{j,\mu\nu}^{J;\Delta k},
\end{aligned}
}
\]

with the corresponding identities for
\(\mathsf P_{j,\nu\mu}^{J;\Delta k}\), and show

\[
\boxed{
\mathsf P_{j,\mu\nu}^{J;\Delta k}
\mathsf P_{j,\nu\mu}^{J;\Delta k}
=0.
}
\]

Their sum is the unordered two-orientation sector:

\[
\boxed{
\mathsf P_{j,\{\mu,\nu\}}^{J;\Delta k}
:=
\mathsf P_{j,\mu\nu}^{J;\Delta k}
+
\mathsf P_{j,\nu\mu}^{J;\Delta k}.
}
\]

Regard the integer distance changes as complex scalars and define the Part III sign observable on the complete future-label space by

\[
\boxed{
\mathsf S_{\alpha|j}^{J;\Delta k}
:=
\sum_{\eta\in\Lambda^{\Delta k}}
\Delta_\alpha d((j,\eta)|j)
E_{(j,\eta),(j,\eta)}^J.
}
\]

Show

\[
\boxed{
\left(
\mathsf S_{\alpha|j}^{J;\Delta k}
\right)^\dagger
=
\mathsf S_{\alpha|j}^{J;\Delta k},
\qquad
\mathsf S_{\alpha|j}^{J;\Delta k}
\mathsf S_{\alpha|j}^{J;\Delta k}
=
I_J.
}
\]

Show its complete action on the two ordered cylinder projectors:

\[
\boxed{
\mathsf S_{\alpha|j}^{J;\Delta k}
\mathsf P_{j,\mu\nu}^{J;\Delta k}
=
\begin{cases}
-\mathsf P_{j,\mu\nu}^{J;\Delta k},
&\alpha=\mu,\\[2mm]
+\mathsf P_{j,\mu\nu}^{J;\Delta k},
&\alpha\neq\mu,
\end{cases}
}
\]

\[
\boxed{
\mathsf S_{\alpha|j}^{J;\Delta k}
\mathsf P_{j,\nu\mu}^{J;\Delta k}
=
\begin{cases}
-\mathsf P_{j,\nu\mu}^{J;\Delta k},
&\alpha=\nu,\\[2mm]
+\mathsf P_{j,\nu\mu}^{J;\Delta k},
&\alpha\neq\nu.
\end{cases}
}
\]

In particular, for the propagation axis \(\alpha=\mu\),

\[
\boxed{
\mathsf P_{j,\{\mu,\nu\}}^{J;\Delta k}
\mathsf S_{\mu|j}^{J;\Delta k}
\mathsf P_{j,\{\mu,\nu\}}^{J;\Delta k}
=
-\mathsf P_{j,\mu\nu}^{J;\Delta k}
+
\mathsf P_{j,\nu\mu}^{J;\Delta k}.
}
\]

The same transposition of the two branch indices reverses the plaquette orientation. Using S.II.5, show simultaneously

\[
\boxed{
\overline W_\Pi^{(j)\nu\mu}
=
\left(
\overline W_\Pi^{(j)\mu\nu}
\right)^\dagger,
}
\]

and

\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\nu\mu}
=
\left(
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right)^\dagger.
}
\]

Thus the transposition

\[
(\mu,\nu)\ \leftrightarrow\ (\nu,\mu)
\]

has the following two consequences:

\[
\boxed{
\begin{aligned}
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
&\leftrightarrow
\overline{\mathfrak D}_{\Pi}^{(j)\nu\mu}
=
\left(
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right)^\dagger,\\[2mm]
\Delta_\alpha d((j,\mu\nu\zeta)|j)
&\leftrightarrow
\Delta_\alpha d((j,\nu\mu\zeta)|j).
\end{aligned}
}
\]

When \(\alpha=\mu\) or \(\alpha=\nu\), the second line exchanges \(-1\) and \(+1\). These two consequences arise from the same transposition; neither is used as an assumption from which the other is inferred.

For every event region \(M\subseteq\mathbb R^4\), Part III supplies the event projector \(\mathsf P_j^J(M)\). Show that all three operators are diagonal in the same future-label basis and therefore satisfy

\[
\boxed{
\begin{aligned}
\mathsf P_j^J(M)
\mathsf P_{j,\mu\nu}^{J;\Delta k}
&=
\mathsf P_{j,\mu\nu}^{J;\Delta k}
\mathsf P_j^J(M),\\
\mathsf P_j^J(M)
\mathsf P_{j,\nu\mu}^{J;\Delta k}
&=
\mathsf P_{j,\nu\mu}^{J;\Delta k}
\mathsf P_j^J(M),\\
\mathsf P_j^J(M)
\mathsf S_{\alpha|j}^{J;\Delta k}
&=
\mathsf S_{\alpha|j}^{J;\Delta k}
\mathsf P_j^J(M).
\end{aligned}
}
\]

Define the event-localized orientation projectors by

\[
\boxed{
\mathsf P_{j,\mu\nu}^{J;\Delta k}(M)
:=
\mathsf P_j^J(M)
\mathsf P_{j,\mu\nu}^{J;\Delta k},
}
\]

\[
\boxed{
\mathsf P_{j,\nu\mu}^{J;\Delta k}(M)
:=
\mathsf P_j^J(M)
\mathsf P_{j,\nu\mu}^{J;\Delta k}.
}
\]

Show that they remain orthogonal projectors:

\[
\boxed{
\mathsf P_{j,\mu\nu}^{J;\Delta k}(M)
\mathsf P_{j,\nu\mu}^{J;\Delta k}(M)
=0.
}
\]

For \(\alpha=\mu\), show that event localization preserves their opposite signs:

\[
\boxed{
\mathsf S_{\mu|j}^{J;\Delta k}
\mathsf P_{j,\mu\nu}^{J;\Delta k}(M)
=
-\mathsf P_{j,\mu\nu}^{J;\Delta k}(M),
}
\]

\[
\boxed{
\mathsf S_{\mu|j}^{J;\Delta k}
\mathsf P_{j,\nu\mu}^{J;\Delta k}(M)
=
+\mathsf P_{j,\nu\mu}^{J;\Delta k}(M).
}
\]

Define their separately localized event weights by

\[
\boxed{
\mathbb P_{j,\mu\nu}^{\Delta k}(M)
:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}
\mathsf P_{j,\mu\nu}^{J;\Delta k}(M)
\right],
}
\]

\[
\boxed{
\mathbb P_{j,\nu\mu}^{\Delta k}(M)
:=
\operatorname{Tr}
\left[
\rho_{\Delta k|j}
\mathsf P_{j,\nu\mu}^{J;\Delta k}(M)
\right].
}
\]

Show that the weight of the unordered two-orientation sector is

\[
\boxed{
\mathbb P_{j,\{\mu,\nu\}}^{\Delta k}(M)
=
\mathbb P_{j,\mu\nu}^{\Delta k}(M)
+
\mathbb P_{j,\nu\mu}^{\Delta k}(M).
}
\]

No equality between the two summands is assumed. Even when the two ordered future labels have the same event position, their orientation projectors remain orthogonal in the future-label space.

For every nonzero simple-sector component of the \(\mu\nu\) defect, denote its class subscript by \(c_{\mu\nu}\). Denote the corresponding component of the reversed defect by the class subscript \(c_{\nu\mu}\). These are class labels; no adjoint operation is applied to a class subscript.

Using the adjoint map \(J[X]=X^\dagger\) from S.IV.2(ii), show

\[
\boxed{
J\circ
\mathsf P_{c_{\mu\nu}}^{(j)}
=
\mathsf P_{c_{\nu\mu}}^{(j)}
\circ J,
}
\]

and

\[
\boxed{
J\circ
\mathsf P_{c_{\nu\mu}}^{(j)}
=
\mathsf P_{c_{\mu\nu}}^{(j)}
\circ J.
}
\]

When the two class subscripts are distinct, show

\[
\boxed{
\mathsf P_{c_{\mu\nu}}^{(j)}
\circ
\mathsf P_{c_{\nu\mu}}^{(j)}
=0.
}
\]

Hence

\[
c_{\mu\nu}
\leftrightarrow
c_{\nu\mu}
\]

is an involutive bijection between the distinct realized orientation classes. Therefore the two orientation families have equal cardinality. In particular, if the derived grade-one enumeration contains \(24\) realized class subscripts of the form \(c_{\mu\nu}\), then it contains \(24\) corresponding class subscripts of the form \(c_{\nu\mu}\).

The two families may then be identified as particle and antiparticle representation classes. The gauge-generator directions derived from the faithful symmetry group remain the separate generator sector established elsewhere in Part IV.

#### (iv) The temporal line, the neutral record, and the marked compressions

At a frame \(j\) reached by a forward step, use the ordered Pauli basis for the realized branch of the step into \(j\), as specified in S.IV.0 (“The receiving boundary coordinates of a realized branch”). At the global unit corner use the reference Pauli basis of S.II.2(i). In these coordinates put
\[
\boxed{
\Pi_{\mathrm{sp}}=\Pi_x+\Pi_y+\Pi_z=I_4-\Pi_t,
\qquad
\mathcal G_j=\operatorname{Ran}\Pi_{\mathrm{sp}}.
}
\]

Show that the permutations of the relative Pauli labels preserving multiplication of Pauli lines are exactly those fixing \(t\). For a diagonal record observable \(D=\sum_{a\in\Lambda}d_a\Pi_a\), call \(D\) **neutral** if its coefficients are invariant under these permutations. Show
\[
D\text{ is neutral}
\quad\Longleftrightarrow\quad
D=d_t\Pi_t+d_{\mathrm{sp}}\Pi_{\mathrm{sp}},
\qquad d_t,d_{\mathrm{sp}}\in\mathbb C.
\]
Show that the unitaries commuting with all such \(D\) act independently on \(\operatorname{Ran}\Pi_t\) and \(\mathcal G_j\), giving \(U(1)\times U(3)\). With the action on \(\operatorname{Ran}\Pi_t\) fixed to the identity, show that the determinant-one action on \(\mathcal G_j\) gives a faithful \(SU(3)\) adjoint action on the boundary operators.

For \(s\in\{x,y,z\}\), define

\[
\boxed{
\mathsf P_s^+
:=
\Pi_t+\Pi_s,
\qquad
\operatorname{rank}\mathsf P_s^+=2.
}
\]

Define the two marked defect compressions

\[
\boxed{
\begin{aligned}
\mathcal E_{j,t|s}
&:=
\Pi_t\mathcal E_j\mathsf P_s^+,\\
\mathcal E_{j,{\rm sp}|s}
&:=
\Pi_{\mathrm{sp}}\mathcal E_j\mathsf P_s^+.
\end{aligned}
}
\]

Show, for every fixed \(s\),

\[
\boxed{
\left(
\mathcal E_{j,t|s}
\mid
\mathcal E_{j,{\rm sp}|s}
\right)=0
}
\]

because

\[
\Pi_t\Pi_{\mathrm{sp}}=0.
\]

For a retained sector \(c\) of (i), let \(P_L\) project onto the span of the ranges of \(X\in\mathcal E_{j,c}\), and \(P_R\) onto the span of the ranges of \(X^\dagger\) for the same \(X\). To identify \(c\) with the complete rectangle on these supports, show
\[
\mathsf P_c^{(j)}[X]=P_LXP_R
\qquad\text{for every }X\in\mathfrak M_j.
\]
For either marked compression, test the corresponding pair \((\Pi_t,\mathsf P_s^+)\) or \((\Pi_{\mathrm{sp}},\mathsf P_s^+)\) by this equality and the nonzero-defect criterion of (i). Use the transition equations of (v) to determine the represented action on the retained sector.

In the full-square case

\[
\mathcal E_j=\mathfrak M_j,
\]

show

\[
\boxed{
\begin{aligned}
\mathcal E_{j,t|s}
&=
\Pi_t\mathfrak M_j\mathsf P_s^+
\cong M_{1,2}(\mathbb C),\\
\mathcal E_{j,{\rm sp}|s}
&=
\Pi_{\mathrm{sp}}\mathfrak M_j\mathsf P_s^+
\cong M_{3,2}(\mathbb C).
\end{aligned}
}
\]

For the zero and two-block alternatives, determine these compressions directly from the derived projector \(P\). No complete rectangular equality is to be assumed.

For distinct \(s,s'\in\{x,y,z\}\), the right projectors \(\mathsf P_s^+\) and \(\mathsf P_{s'}^+\) overlap on \(\Pi_t\). Therefore no orthogonality between different \(s\)-compressions may be claimed without a further derived projector resolution.

#### (v) Complete rectangular symmetries and their generators

Let

\[
P_L,P_R\in\mathfrak M_j
\]

be derived orthogonal projectors for which

\[
\boxed{
P_L\mathcal E_jP_R
=
P_L\mathfrak M_jP_R.
}
\]

Set

\[
r:=\operatorname{rank}P_L,
\qquad
s:=\operatorname{rank}P_R.
\]

For

\[
G_L\in U(\operatorname{Ran}P_L)\cong U(r),
\qquad
G_R\in U(\operatorname{Ran}P_R)\cong U(s),
\]

define

\[
\boxed{
\rho_{LR}(G_L,G_R)[X]
:=
G_LXG_R^\dagger.
}
\]

Show that this action preserves the Hilbert–Schmidt pairing.

Show that

\[
\rho_{LR}(G_L,G_R)[X]=X
\quad
\text{for every }X\in P_L\mathfrak M_jP_R
\]

if and only if there is one \(z\in U(1)\) such that

\[
G_L=zI_r,
\qquad
G_R=zI_s.
\]

Consequently, the faithful group is

\[
\boxed{
K_{LR}
\cong
\frac{U(r)\times U(s)}
{U(1)_{\mathrm{diag}}}.
}
\]

For a source \((i',n')\) and target \((i,n)\) in a fixed pair of signature resolutions, let \(G_i^L\) and \(G_n^R\) be the proposed unitary actions on their respective left and right supports. Extend these actions by zero for the matrix products below. For every \(X=\mathsf P_{i'}^L X\mathsf P_{n'}^R\) and every plaquette, show that compatibility with the corresponding map between corners is the equality

\[
\begin{aligned}
G_i^L \mathsf P_i^L
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]
\mathsf P_n^R(G_n^R)^\dagger
&=
\mathsf P_i^L
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
[G_{i'}^L X(G_{n'}^R)^\dagger]
\mathsf P_n^R.
\end{aligned}
\]

Determine which actions on the represented corners are restrictions of one unitary action on \(\mathfrak M_j\) induced by a symmetry of the fixed stationary refinement. For this common action, prove commutation with the corner projectors and all the maps in (i). Restrict to \(\operatorname{Ran}\mathsf P_c^{(j)}\) to obtain the faithful action on sector \(c\).

The Lie algebra of \(K_{LR}\) on the complete rectangle is

\[
\boxed{
\mathfrak k_{LR}
\cong
\frac{
\mathfrak u(r)\oplus\mathfrak u(s)
}{
\mathbb R(iI_r,iI_s)
}.
}
\]

For Hermitian generators \(H_L,H_R\), show

\[
\boxed{
\frac{d}{d\epsilon}
\left[
e^{i\epsilon H_L}
X
e^{-i\epsilon H_R}
\right]_{\epsilon=0}
=
iH_LX-iXH_R.
}
\]

The common scalar pair

\[
(H_L,H_R)=(\theta I_r,\theta I_s)
\]

has zero action. Hence

\[
\boxed{
\dim_{\mathbb R}\mathfrak k_{LR}
=
r^2+s^2-1.
}
\]

The relative central direction is the class represented by

\[
\boxed{
H_{0;LR}
:=
\left(
sI_r,-rI_s
\right).
}
\]

Show that it is orthogonal to the removed diagonal scalar with respect to the direct-sum Hilbert–Schmidt pairing. Its eigenvalues on any later derived irreducible sector are the central charges of that sector. They must be calculated from the derived representation.

For a complete rectangular sector of the receiving frame with the derived ranks \((r,s)=(3,2)\), show that the faithful group of the full left and right action on the rectangle is

\[
\boxed{
K_{LR}
\cong
\frac{U(3)\times U(2)}
{U(1)_{\mathrm{diag}}}
\cong
\frac{
SU(3)\times SU(2)\times U(1)
}{
\mathbb Z_6
}
}
\]

and

\[
\boxed{
\dim_{\mathbb R}\mathfrak k_{LR}
=
3^2+2^2-1
=
12.
}
\]

For the represented action on a retained defect sector, take the image under \(\rho_{LR}\) of the actions satisfying the transition equations above in the ordered basis of the realized branch.

The temporal and spatial marked compressions share the same right projector \(\mathsf P_s^+\). Determine from the common stationary refinement whether the left action on \(\Pi_t\mathfrak M_j\mathsf P_s^+\) is a character of the same derived left action on \(\Pi_{\mathrm{sp}}\mathfrak M_j\mathsf P_s^+\). More precisely, construct the character, if it is forced,

\[
\chi_{j,s}:U(3)\to U(1),
\]

and prove

\[
\boxed{
\rho_{t|s}(G_L,G_R)[X]
=
\chi_{j,s}(G_L)\,XG_R^\dagger.
}
\]

Only after this equation has been derived may the temporal compression be counted without introducing an additional independent \(U(1)\).

### S.IV.3. The common sector-and-spectrum construction

#### (i) The defect and curvature generate the same space

For fixed \(\mu<\nu\), write

\[
A_\mu:=\overline U_\Pi^{(j,\mu)},
\qquad
A_\nu:=\overline U_\Pi^{(j,\nu)}.
\]

Using S.II.4 and S.II.5, show

\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
=
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\circ
A_\mu^\dagger
\circ
A_\nu^\dagger.
}
\]

Since the right factor is unitary and invertible, show

\[
\boxed{
\operatorname{Ran}
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
=
\operatorname{Ran}
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}.
}
\]

Thus the defect and curvature images generate the same ternary-closed space \(\mathcal E_j\).

#### (ii) The positive quadratic defect element

Choose Hilbert–Schmidt orthonormal matrix units

\[
E_{ab}^{\mathrm{win}}\in\mathfrak M_j,
\qquad
0\leq a,b<4.
\]

Define

\[
\boxed{
X_{\mu\nu;ab}^{(j)}
:=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\left[
E_{ab}^{\mathrm{win}}
\right]
\in\mathcal E_j.
}
\]

Define their self-adjoint representatives in the linking algebra by

\[
\widehat X_{\mu\nu;ab}^{(j)}
:=
\begin{pmatrix}
0&X_{\mu\nu;ab}^{(j)}\\
X_{\mu\nu;ab}^{(j)\dagger}&0
\end{pmatrix}.
\]

Set

\[
\boxed{
\mathsf K_j
:=
\sum_{\mu<\nu}
\sum_{a,b=0}^{3}
\left(
\widehat X_{\mu\nu;ab}^{(j)}
\right)^2.
}
\]

Show

\[
\boxed{
\mathsf K_j
=
\begin{pmatrix}
\displaystyle
\sum_{\mu<\nu}\sum_{a,b}
X_{\mu\nu;ab}^{(j)}
X_{\mu\nu;ab}^{(j)\dagger}
&0\\[8pt]
0&
\displaystyle
\sum_{\mu<\nu}\sum_{a,b}
X_{\mu\nu;ab}^{(j)\dagger}
X_{\mu\nu;ab}^{(j)}
\end{pmatrix}
\succeq0.
}
\]

Define the trace of a linear map \(T\in B(\mathfrak M_j)\) by

\[
\boxed{
\operatorname{Tr}_{B(\mathfrak M_j)}T
:=
\sum_{a,b=0}^{3}
\left(
E_{ab}^{\mathrm{win}}
\mid
T[E_{ab}^{\mathrm{win}}]
\right).
}
\]

Show that \(\mathsf K_j\) is unchanged when the matrix units are replaced by any other Hilbert–Schmidt orthonormal basis.

Show

\[
\boxed{
\begin{aligned}
\frac12\operatorname{Tr}\mathsf K_j
&=
\sum_{\mu<\nu}
\operatorname{Tr}_{B(\mathfrak M_j)}
\left[
\left(
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right)^\dagger
\circ
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\right]\\
&=
\sum_{\mu<\nu}
\operatorname{Tr}_{B(\mathfrak M_j)}
\left[
\left(
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right)^\dagger
\circ
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right].
\end{aligned}
}
\]

Thus \(\mathsf K_j\) is a matrix-valued form of the quadratic curvature already obtained in S.II.4.

#### (iii) Sector selection before forming the quadratic

For every derived orthogonal sector \(c\), define

\[
\boxed{
X_{c;\mu\nu;ab}^{(j)}
:=
\mathsf P_c^{(j)}
\left[
X_{\mu\nu;ab}^{(j)}
\right].
}
\]

Since \(\mathsf P_c^{(j)}\) commutes with the defect, show

\[
\begin{aligned}
X_{c;\mu\nu;ab}^{(j)}
&=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
\!\left[\mathsf P_c^{(j)}[E_{ab}^{\mathrm{win}}]\right]\\
&\in
\operatorname{Ran}\mathsf P_c^{(j)}
\cap
\operatorname{Ran}\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}.
\end{aligned}
\]

Use the selected sample in both products before compressing their sum to \(\mathcal G_j=\operatorname{Ran}\Pi_{\mathrm{sp}}\).

For \(v\in\mathcal G_j\), define

\[
\boxed{
q_{j,c}(v)
:=
\sum_{\mu<\nu}
\sum_{a,b=0}^{3}
\left(
\left\|
X_{c;\mu\nu;ab}^{(j)}v
\right\|^2
+
\left\|
X_{c;\mu\nu;ab}^{(j)\dagger}v
\right\|^2
\right).
}
\]

Define

\[
\boxed{
\begin{aligned}
A_{j,c}
:=
\left.
\Pi_{\mathrm{sp}}
\left[
\sum_{\mu<\nu}
\sum_{a,b=0}^{3}
\left(
X_{c;\mu\nu;ab}^{(j)\dagger}
X_{c;\mu\nu;ab}^{(j)}
+
X_{c;\mu\nu;ab}^{(j)}
X_{c;\mu\nu;ab}^{(j)\dagger}
\right)
\right]
\Pi_{\mathrm{sp}}
\right|_{\mathcal G_j}.
\end{aligned}
}
\]

The levels used in (v) and (vi) are the eigenvalues of \(A_{j,c}\) on \(\mathcal G_j\). Both ordered products are summed over all sixteen input matrix units and all six plaquettes before spatial compression. A unitary change of the orthonormal input basis preserves each sum by orthogonality. If the window coordinates change, the spatial projector must be carried with the samples.

Show

\[
\boxed{
q_{j,c}(v)
=
(v\mid A_{j,c}v),
\qquad
A_{j,c}=A_{j,c}^\dagger,
\qquad
A_{j,c}\succeq0.
}
\]

This is a compression to \(\mathcal G_j\). Invariance of \(\mathcal G_j\) under the uncompressed quadratic is not required unless it is separately proved.

#### (iv) Explicit matrix-unit sums

Let

\[
W\in U(4),
\qquad
P,Q\in\mathfrak M_j
\]

be orthogonal projectors with ranks

\[
p:=\operatorname{rank}P,
\qquad
q:=\operatorname{rank}Q.
\]

Define

\[
\boxed{
X_{ab}^{P,Q}(W)
:=
P
\left(
WE_{ab}^{\mathrm{win}}W^\dagger
-
E_{ab}^{\mathrm{win}}
\right)
Q.
}
\]

Show directly from the matrix-unit identities that

\[
\boxed{
\begin{aligned}
\sum_{a,b}
X_{ab}^{P,Q}(W)
X_{ab}^{P,Q}(W)^\dagger
={}&
2qP
-
\overline{\operatorname{Tr}(QW)}\,PWP\\
&-
\operatorname{Tr}(QW)\,PW^\dagger P,
\end{aligned}
}
\]

and

\[
\boxed{
\begin{aligned}
\sum_{a,b}
X_{ab}^{P,Q}(W)^\dagger
X_{ab}^{P,Q}(W)
={}&
2pQ
-
\overline{\operatorname{Tr}(PW)}\,QWQ\\
&-
\operatorname{Tr}(PW)\,QW^\dagger Q.
\end{aligned}
}
\]

For \(W=W_\Pi^{(j)\mu\nu}\), the displayed sums evaluate the contribution to \(A_{j,c}\) when \(P,Q\) satisfy

\[
\mathsf P_c^{(j)}
[WE_{ab}^{\mathrm{win}}W^\dagger-E_{ab}^{\mathrm{win}}]
=
P(WE_{ab}^{\mathrm{win}}W^\dagger-E_{ab}^{\mathrm{win}})Q
\quad\text{for every }a,b.
\]

For the marked calculations below, use \(Q=\mathsf P_s^+\), with \(P=\Pi_t\) for \(A_{j,t|s}\) and \(P=\Pi_{\mathrm{sp}}\) for \(A_{j,\mathrm{sp}|s}\). For each of the two off-diagonal spaces of S.IV.1(v), use the pair \((P,P^\perp)\) or \((P^\perp,P)\) that specifies it. For a joint sector whose samples require a different projection, use the selected samples of (iii).

For a fixed \(s\in\{x,y,z\}\), define

\[
w_a^{\mu\nu}
:=
\operatorname{Tr}
\left(
\Pi_aW_{\Pi}^{(j)\mu\nu}
\right),
\qquad
a\in\Lambda,
\]

and

\[
W_{{\rm sp}}^{\mu\nu}
:=
\left.
\Pi_{\mathrm{sp}}
W_{\Pi}^{(j)\mu\nu}
\Pi_{\mathrm{sp}}
\right|_{\mathcal G_j}.
\]

For the temporal marked compression, show

\[
\boxed{
A_{j,t|s}
=
\gamma_{j,s}\Pi_s
}
\]

with

\[
\boxed{
\gamma_{j,s}
=
\sum_{\mu<\nu}
\left[
2
-
2\operatorname{Re}
\left(
\overline{w_t^{\mu\nu}}
w_s^{\mu\nu}
\right)
\right].
}
\]

Consequently,

\[
\boxed{
\det
\left(
\lambda I_{\mathcal G_j}
-
A_{j,t|s}
\right)
=
\lambda^2
\left(
\lambda-\gamma_{j,s}
\right).
}
\]

For the spatial marked compression, show

\[
\boxed{
\begin{aligned}
A_{j,{\rm sp}|s}
=
\sum_{\mu<\nu}
\Big[
&4I_{\mathcal G_j}
-
\overline{
\left(
w_t^{\mu\nu}+w_s^{\mu\nu}
\right)
}
W_{\rm sp}^{\mu\nu}\\
&-
\left(
w_t^{\mu\nu}+w_s^{\mu\nu}
\right)
W_{\rm sp}^{\mu\nu\dagger}\\
&+
\left(
6
-
2\operatorname{Re}
\left(
\overline{
\operatorname{Tr}W_{\rm sp}^{\mu\nu}
}
w_s^{\mu\nu}
\right)
\right)
\Pi_s
\Big].
\end{aligned}
}
\]

This equation determines its characteristic polynomial from the six actual plaquettes.

In the two-block square-bimodule case, write

\[
W_{\Pi}^{(j)\mu\nu}
=
a_{\mu\nu}P
+
b_{\mu\nu}P^\perp,
\qquad
|a_{\mu\nu}|=|b_{\mu\nu}|=1,
\]

and let

\[
r=\operatorname{rank}P.
\]

Show that the samples on \(P\mathfrak M_jP^\perp\) and \(P^\perp\mathfrak M_jP\) give the same positive quadratic for these two complete spaces and that, before compression to \(\mathcal G_j\), it is

\[
\boxed{
\left(
\sum_{\mu<\nu}
\left|
a_{\mu\nu}\overline{b_{\mu\nu}}-1
\right|^2
\right)
\left[
(4-r)P+rP^\perp
\right].
}
\]

In the full-matrix case \(\mathcal E_j=\mathfrak M_j\), use the six plaquettes of S.IV.0 to calculate the operator of each sector selected in S.IV.2(i), using the samples of (iii).

#### (v) The three-root symbolic problem

For every derived sector \(c\), define

\[
\boxed{
\chi_{j,c}(\lambda)
:=
\det
\left(
\lambda I_{\mathcal G_j}
-
A_{j,c}
\right).
}
\]

Since \(\dim_{\mathbb C}\mathcal G_j=3\), show

\[
\boxed{
\begin{aligned}
\chi_{j,c}(\lambda)
={}&
\lambda^3
-
\operatorname{Tr}(A_{j,c})\lambda^2\\
&+
\frac{
\left(
\operatorname{Tr}A_{j,c}
\right)^2
-
\operatorname{Tr}
\left(
A_{j,c}^2
\right)
}{2}\lambda
-
\det A_{j,c}.
\end{aligned}
}
\]

Show that its root multiset is

\[
\boxed{
\operatorname{Roots}(\chi_{j,c})
=
\{\!\{
\lambda_{j,c,1},
\lambda_{j,c,2},
\lambda_{j,c,3}
\}\!\},
\qquad
\lambda_{j,c,g}\geq0,
}
\]

with algebraic multiplicity retained. No distinctness assumption is made.

In particular,

\[
\boxed{
A_{j,c}=0
\quad\Longrightarrow\quad
\operatorname{Roots}(\chi_{j,c})
=
\{\!\{0,0,0\}\!\}.
}
\]

Define the joint finite output by

\[
\boxed{
\mathscr S_j
:=
\bigsqcup_c
\{\!\{
(c,\lambda_{j,c,1}),
(c,\lambda_{j,c,2}),
(c,\lambda_{j,c,3})
\}\!\}.
}
\]

Thus both the sector label and its three quadratic levels arise from the same six plaquette defects.

#### (vi) Mass ratios and the generalized Koide datum

For each nonnegative root \(\lambda_{j,c,g}\) from S.IV.3(v), define

\[
m_{j,c,g}:=\sqrt{\lambda_{j,c,g}}.
\]

For \(\lambda_{j,c,h}>0\), show

\[
\boxed{
\frac{
m_{j,c,g}
}{
m_{j,c,h}
}
=
\sqrt{
\frac{
\lambda_{j,c,g}
}{
\lambda_{j,c,h}
}
}.
}
\]

For any finite nonzero spectral family \(\{\lambda_a\}_{a\in A}\), define

\[
r_a:=\lambda_a^{1/4},
\qquad
R:=\sum_{a\in A}r_a.
\]

When \(R>0\), define

\[
x_a:=\frac{r_a}{R}
\]

and the complete scale-free polynomial

\[
\boxed{
\mathcal K_{\rm gen}(z)
:=
\prod_{a\in A}(z-x_a).
}
\]

Show that \(\mathcal K_{\rm gen}\) is unchanged by a common positive rescaling of all masses and determines the unordered normalized amplitude multiset \(\{x_a\}_{a\in A}\).

For one three-root family, show

\[
\boxed{
\frac{
\sum_{g=1}^{3}m_{j,c,g}
}{
\left(
\sum_{g=1}^{3}
\sqrt{m_{j,c,g}}
\right)^2
}
=
\sum_{g=1}^{3}x_g^2
=
1-2\sum_{1\leq g<h\leq3}x_gx_h.
}
\]

Consequently, the standard Koide value is equivalent to

\[
\boxed{
\frac{
\sum_gm_{j,c,g}
}{
\left(
\sum_g\sqrt{m_{j,c,g}}
\right)^2
}
=
\frac23
\quad\Longleftrightarrow\quad
\sum_{g<h}x_gx_h
=
\frac16.
}
\]

This is one special equation inside the complete scale-free polynomial \(\mathcal K_{\rm gen}\). If every \(\lambda_a=0\), retain the all-zero multiset directly and do not divide by \(R\).

#### (vii) Conjugate spectra and the rest-mass comparison

Write \(c^\dagger\) for the conjugate sector of \(c\) from S.IV.2(ii). Its projector satisfies

\[
\boxed{
\mathsf P_{c^\dagger}^{(j)}[X]
=
\left(\mathsf P_c^{(j)}[X^\dagger]\right)^\dagger,
\qquad X\in\mathfrak M_j.
}
\]

Use this projector in S.IV.3(iii) to form \(q_{j,c^\dagger}\) and \(A_{j,c^\dagger}\), and set \(\chi_{j,c^\dagger}(z)=\det(zI_{\mathcal G_j}-A_{j,c^\dagger})\) as in S.IV.3(v).

Show that the projected defect samples satisfy

\[
\begin{aligned}
X_{c^\dagger;\mu\nu;ba}^{(j)}
&=\left(X_{c;\mu\nu;ab}^{(j)}\right)^\dagger\\
&\in
\operatorname{Ran}\mathsf P_{c^\dagger}^{(j)}
\cap
\operatorname{Ran}\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}.
\end{aligned}
\]

Since the quadratic sums both products of each sample with its adjoint, show in the common spatial carrier that

\[
\boxed{
q_{j,c^\dagger}(v)=q_{j,c}(v),
\qquad
A_{j,c^\dagger}=A_{j,c}
\qquad(v\in\mathcal G_j).
}
\]

Deduce

\[
\chi_{j,c^\dagger}=\chi_{j,c},
\qquad
\operatorname{Roots}(\chi_{j,c^\dagger})
=
\operatorname{Roots}(\chi_{j,c}).
\]

For each distinct spectral level \(\lambda\), let \(\mathsf P_{j,c,\lambda}^{\mathrm{sp}}:=\mathbf 1_{\{\lambda\}}(A_{j,c})\) be the projector onto its entire eigenspace. For positive \(\rho\in B(\mathcal G_j)\), define the **spectral weight** \(\mathbb N\) and the **weighted quadratic value** \(\mathbb K\) by

\[
\begin{aligned}
\mathbb N_{j,c,\lambda}(\rho)
&:=\operatorname{Tr}\!\left(\rho\mathsf P_{j,c,\lambda}^{\mathrm{sp}}\right),\\
\mathbb K_{j,c,\lambda}(\rho)
&:=\operatorname{Tr}\!\left(
\rho\mathsf P_{j,c,\lambda}^{\mathrm{sp}}A_{j,c}
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}\right).
\end{aligned}
\]

These are scalar expectations. The operator evaluated in \(\mathbb N\) is the spectral projector. Show \(\mathbb K_{j,c,\lambda}(\rho)=\lambda\mathbb N_{j,c,\lambda}(\rho)\).

For each future label \(\ell\in J_{\Delta k|j}\), the four commuting observables \(A_{k+\Delta k}^{(j|\alpha)}\) of S.III.1 give the joint event coordinate \(x_{\ell|j}\in\mathbb R^4\). An event region \(M\) is a subset of this coordinate space. Use the projector of S.III.2(i),

\[
\mathsf P_j^J(M)=\sum_{\ell:\,x_{\ell|j}\in M}E_{\ell\ell}^J.
\]

Write \(\rho_\ell\in B(\mathcal G_\ell)\) for the diagonal block of the represented future state at \(\ell\), with its weight included. Applying the same event pushforward as in S.III.2(v) gives

\[
\begin{aligned}
\mathbb N_{c,\lambda|j}^{\Delta k}(M)
&:=\sum_{\ell:\,x_{\ell|j}\in M}\mathbb N_{\ell,c,\lambda}(\rho_\ell),\\
\mathbb K_{c,\lambda|j}^{\Delta k}(M)
&:=\sum_{\ell:\,x_{\ell|j}\in M}\mathbb K_{\ell,c,\lambda}(\rho_\ell).
\end{aligned}
\]

A missing sector or spectral level contributes zero. Show

\[
\mathbb K_{c,\lambda|j}^{\Delta k}(M)
=\lambda\,\mathbb N_{c,\lambda|j}^{\Delta k}(M).
\]

At each future label \(\ell\), take the child-window restrictions \(U_\Pi^{(\ell,\mu)}\) of S.IV.0(i). The two orders being compared are \(U_\Pi^{(\ell,\mu)}U_\Pi^{(\ell,\nu)}\) and \(U_\Pi^{(\ell,\nu)}U_\Pi^{(\ell,\mu)}\). Apply their adjoint-action difference from S.II.4(i) to the boundary matrix units of S.IV.3(ii) and select the sector \(c\) by forming

\[
Y_{c;\mu\nu;ab}^{(\ell)}
:=
\mathsf P_c^{(\ell)}
\left[
\left(
\overline U_\Pi^{(\ell,\mu)}\circ\overline U_\Pi^{(\ell,\nu)}
-
\overline U_\Pi^{(\ell,\nu)}\circ\overline U_\Pi^{(\ell,\mu)}
\right)[E_{ab}^{\mathrm{win}}]
\right].
\]

At each future record \(\ell\), let \(\Pi_t^{(\ell)}\) be the represented final support of the Bures polar step from the predecessor of \(\ell\) to \(\ell\), as in S.III.3(i). At the global unit corner use the reference Pauli basis of S.II.2(i). Form \(A_{\ell,c}\) on \(\mathcal G_\ell=\operatorname{Ran}(I_4-\Pi_t^{(\ell)})\), and extend its spectral projector \(\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}\) by zero on \(\operatorname{Ran}\Pi_t^{(\ell)}\).

Let \(e^\beta{}_{t;\ell|\ell}\) be the components of the resulting temporal column in the event basis at \(\ell\). For each \(\ell\) used in the event sum, show that the shared-root alignment \(\mathcal T_{\ell\to j}\) of S.III.2(iii) induces the event-basis transformation of S.III.3(v). Write its matrix as \(L^\alpha{}_\beta(\ell\to j)\), with input components in the event basis at \(\ell\) and output components in the \(j\)-conditioned event basis.

Use the four one-hop directions in the ordered basis of \(\ell\) from S.III.3(i). For each direction \(\nu\in\Lambda\), represent both \(\ell\) and its forward incidence \((\ell,\nu)\) in the same \(j\)-conditioned event basis using the shared-root alignment of S.III.2(iii). Show that
\[
\sum_{\beta\in\Lambda}
L^\alpha{}_\beta(\ell\to j)e^\beta{}_{\nu;\ell|\ell}
=
x^\alpha_{(\ell,\nu)|j}-x^\alpha_{\ell|j}.
\]
The four source directions determine \(L(\ell\to j)\). For a nonzero spectral projector, the rest-momentum component in the \(j\)-conditioned basis is
\[
\boxed{
p^\alpha_{c,\lambda;\ell|j}
:=
\left(
\sum_{\beta\in\Lambda}L^\alpha{}_\beta(\ell\to j)
e^\beta{}_{t;\ell|\ell}
\right)
\sqrt{
\frac{
\displaystyle\sum_{\mu<\nu}\sum_{a,b=0}^{3}
\left(
\left\|\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}Y_{c;\mu\nu;ab}^{(\ell)}\right\|_{\mathrm{HS}}^2
+
\left\|Y_{c;\mu\nu;ab}^{(\ell)}\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}\right\|_{\mathrm{HS}}^2
\right)
}{
\operatorname{Tr}\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}
}
}.
}
\]

Use the unitary composition identity of S.IV.3(i) to compare the ordered-frame samples with the non-closure samples. Show that the sum in the numerator is

\[
\operatorname{Tr}\!\left(
\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}} A_{\ell,c}
\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}\right)
=
\lambda\,\operatorname{Tr}\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}.
\]

Using the temporal direction \(\nu=t\) of \(\ell\) and the spectral value \(\lambda\) of \(A_{\ell,c}\), deduce
\[
p^\alpha_{c,\lambda;\ell|j}
=
\sqrt{\lambda}\left(x^\alpha_{(\ell,t)|j}-x^\alpha_{\ell|j}\right).
\]

For \(\mathbb N_{c,\lambda|j}^{\Delta k}(M)>0\), form the event momentum using the same spectral weights,

\[
\overline p^\alpha_{c,\lambda|j}(M)
:=
\frac{
\displaystyle\sum_{\ell:\,x_{\ell|j}\in M}
\mathbb N_{\ell,c,\lambda}(\rho_\ell)\,p^\alpha_{c,\lambda;\ell|j}
}{
\mathbb N_{c,\lambda|j}^{\Delta k}(M)
},
\]

where only occurrences of positive spectral weight enter the sum. Write \(\widehat e_t=(1,0,0,0)^T\) in the ordered Pauli basis of each occurrence. In the event basis of the local frame \(j\), the temporal direction of \(\ell\) is \(u_\ell=L(\ell\to j)\widehat e_t\) by S.III.3(ii,v). The weighted mean of these directions over \(M\) is
\[
 \overline u_M=
 \frac{\displaystyle\sum_{\ell:\,x_{\ell|j}\in M}
       \mathbb N_{\ell,c,\lambda}(\rho_\ell)\,u_\ell}
      {\mathbb N_{c,\lambda|j}^{\Delta k}(M)} .
\]
**Theorem — The spectral level and the mean momentum.** Whenever the denominator is positive, the two averages satisfy
\[
 \overline p_{c,\lambda|j}(M)=\sqrt{\lambda}\,\overline u_M,
 \qquad
 \frac{\mathbb K_{c,\lambda|j}^{\Delta k}(M)}
      {\mathbb N_{c,\lambda|j}^{\Delta k}(M)}=\lambda .
\]
**Proof.** The first equality follows by substituting the temporal displacement of each occurrence. The second follows by applying the eigenspace identity before the sum.

In its own rooted basis each occurrence has momentum \(\sqrt{\lambda}\,\widehat e_t\). In the common basis, for \(\lambda>0\), the mean has this value precisely when \(\overline u_M=\widehat e_t\). For a region with the metric \(\overline g_{|j}(M)\) defined, the two quadratic expressions are
\[
\begin{aligned}
 \overline p^T\overline g_{|j}(M)\overline p
    &=\lambda\,\overline u_M^T\overline g_{|j}(M)\overline u_M,\\
 \det\!\left(\sum_\alpha\overline p^\alpha\sigma_\alpha\right)
    &=\lambda\,\det\!\left(\sum_\alpha\overline u_M^\alpha\sigma_\alpha\right).
\end{aligned}
\]
The determinant scales by \(\lambda\) since the Pauli matrices are of size two. At a positive level each expression equals the level precisely when its respective factor is one. At the zero level both expressions vanish. No conditional mean is formed when the spectral weight vanishes.

### S.IV.4. Composite sectors and generator spectra

#### (i) The finite fusion carriers

**The four children of one refinement**

Fix \(j=(j_1,\ldots,j_k)\in\Lambda^k\), where \(\Lambda=\{t,x,y,z\}\), and take one admissible parent direction \(V_{k+1}^{(j)}\in U(4)\) as in S.IV.0. Write \(j'=(j,\mu)\) for a receiving child. All four children \((j,a)\), \(a\in\Lambda\), occur in the same refinement.

In \(B(\mathbb C^2)\), let \(\Pi_a\in B(B(\mathbb C^2))\) project onto \(\mathbb C\sigma_a\), with \(\sigma_t=I_2\). Here and below these projectors are carried to the boundary window using the identification of S.II.2(iv). Part I §1(v)–(vi) gives the Pauli–Kraus decomposition on this factor. In particular, for \(W\in U(\mathbb C^2)\),

\[
W=\sum_{a\in\Lambda}\Pi_a[W],
\qquad
\Pi_a[W]=\frac{\operatorname{Tr}(\sigma_a^\dagger W)}{2}\,\sigma_a,
\qquad
\sum_{a\in\Lambda}\Pi_a=I_4.
\]

Use these same projectors in the closed block unitary \(\mathcal D=(\Pi_{\nu-\xi})_{\nu,\xi\in\Lambda}\) of Part I, with the register indices ordered \(t,x,y,z\) and subtraction modulo four. For \(X\in B(B(\mathbb C^2))\), show that

\[
\left(\overline{\mathcal D}[E_{tt}^J\otimes X]\right)_{\nu\xi}
=\Pi_\nu X\Pi_\xi.
\]

Here \(E_{tt}^J\in B(\mathbb C^\Lambda)\) is the projector onto the blank register label \(t\). Thus the four lines in the boundary operator space are orthogonal, and the closed recording operation also specifies the blocks with \(\nu\ne\xi\).

For each \(\mu\in\Lambda\), the child unitary on \(B(\mathcal H_{k+1})\cong B(\mathcal H_k)\otimes B(\mathbb C^2)\) is

\[
\mathcal U_{k+1}^{(j,\mu)}
=
\left(I_{B(\mathcal H_k)}\otimes
\mathscr K_\mu V_{k+1}^{(j)}\right)
\left(\widetilde{\mathcal U}_k^{(j)}\otimes I_4\right),
\qquad
\mathscr K_\mu[X]=\sigma_\mu X,
\quad X\in B(\mathbb C^2).
\]

The operator \(\widetilde{\mathcal U}_k^{(j)}=\mathcal G_k^{(j)}\mathcal U_k^{(j)}\) uses the parent alignment of S.II.2(i). Show that the relative window and the comparison of two child unitaries are

\[
\begin{aligned}
U_\Pi^{(j,\mu)}
&=U_{{\rm win},k+1}^{(j,\mu)}
=\mathscr K_\mu V_{k+1}^{(j)}\mathscr K_\mu^\dagger,\\
\mathcal U_{k+1}^{(j,\nu)}
\bigl(\mathcal U_{k+1}^{(j,\mu)}\bigr)^\dagger
&=I_{B(\mathcal H_k)}
\otimes \mathscr K_\nu\mathscr K_\mu^\dagger.
\end{aligned}
\]

**One arbitrary window determines the four child windows.**

The calculation of the six plaquettes can start with a single arbitrary window in \(U(4)\). To specify which window is used, fix a child label \(\mu\in\Lambda\). The incoming alignment \(U_{{\rm win},k}^{(j)}\) of S.II.2(i) puts the six plaquettes in common coordinates. The window \(U_{{\rm win},k+1}^{(j,\mu)}\) of S.II.2(iii) determines the outgoing direction and hence the other three child windows.

**Theorem — Recovery from any one of the four children.**
For each \(k\geq0\), \(j\in\Lambda^k\) and \(\mu\in\Lambda\), show that \(U_{{\rm win},k+1}^{(j,\mu)}\) ranges over \(U(4)\) as the compatible completion varies. For every \(a\in\Lambda\), the four windows satisfy
\[
\boxed{\begin{aligned}
V_{k+1}^{(j)}
&=\mathscr K_\mu^\dagger\,
  U_{{\rm win},k+1}^{(j,\mu)}\,\mathscr K_\mu,\\
U_\Pi^{(j,a)}
&=U_{{\rm win},k+1}^{(j,a)}\\
&=(\mathscr K_a\mathscr K_\mu^\dagger)
  U_{{\rm win},k+1}^{(j,\mu)}
  (\mathscr K_a\mathscr K_\mu^\dagger)^\dagger .
\end{aligned}}
\]

Indeed, conjugation by \(\mathscr K_\mu\) is a bijection of \(U(4)\). For any prescribed unitary on the chosen child, the first equality gives its unique outgoing direction. The compatible completions of Part I supply that direction, and substitution in S.II.2(iii) gives the second equality. In particular, in the parent coordinates \(\mathscr K_t=I_4\), so \(U_{{\rm win},k+1}^{(j,t)}=V_{k+1}^{(j)}\).

By S.II.3, the relative action is the identity on the inherited factor. In consequence, the four windows above suffice to compute the six plaquettes and the ordered defect actions of S.IV.1. For the event comparison of S.IV.5(ii), the receiving history \(j'=(j,\mu)\) specifies the local temporal line and the history blocks on which the event projector acts.

An event in the event space of \(j\) is a joint value of the four commuting event-position observables of S.III.2(i). For a region \(M\), their joint spectral projector \(\mathsf P_j^J(M)\) selects the histories whose observable coordinates lie in \(M\). The four children \((j,a)\) determine the six plaquettes of one refinement. To compute a contribution at an event, S.IV.5(ii) also requires the density operator of the history comparison and the corresponding event projector. Successive symbols in a path sequence describe successive refinements.

For each \(a\in\Lambda\), define \(a_\mu\) by \(\mathbb C\sigma_{a_\mu}=\mathbb C(\sigma_\mu\sigma_a)\). Show that

\[
\overline{\mathscr K}_\mu[\Pi_a]=\Pi_{a_\mu},
\qquad
a_\mu=t\ \Longleftrightarrow\ a=\mu.
\]

By S.III.3(i), \(\Pi_\mu\) in the parent basis is the final support of the Bures polar for the step into \(j'\). In the receiving basis \((\mathscr K_\mu^\dagger[\sigma_a])_{a\in\Lambda}\), this support is \(\Pi_t\). Put \(\Pi_{\mathrm{sp}}=I_4-\Pi_t\) in that basis. Its three lines correspond to the other three children. Thus each of the four children has its own temporal line.

Write \(F_{\nu\mu}=\mathscr K_\nu\mathscr K_\mu^\dagger\). Show that \(\overline F_{\nu\mu}\) carries the ordered Pauli lines, relative windows, signature projectors, and plaquette actions together, with the relabeling of S.IV.0 (“The receiving boundary coordinates of a realized branch”). In particular, the local pair \((t,x)\) in the receiving description for \(\mu\) corresponds to \((\mu,x_\mu)\) in the parent description. A further forward step from \(j'\) uses \(V_{k+2}^{(j')}\) and the four windows derived from it.

**Ordered signature multiplicities**

Use the complete left and right spectral resolutions \(L,R\) of S.IV.1(vi), with projectors \(\mathsf P_i^L,\mathsf P_n^R\in\mathfrak M_j\). For \(X\in\mathfrak M_j\), put

\[
\mathsf E_{in}^{(j;L,R)}[X]
=\mathsf P_i^L X\mathsf P_n^R.
\]

Its full range is \(\mathsf P_i^L\mathfrak M_j\mathsf P_n^R\), of dimension \(\operatorname{rank}(\mathsf P_i^L)\operatorname{rank}(\mathsf P_n^R)\). Its defect contribution is \(\mathsf P_i^L\mathcal E_j\mathsf P_n^R\). Use the dimension of the full range for the defect contribution when the two ranges are equal.

For each ordered face \(a<b\) and every source and target pair, show that

\[
\begin{aligned}
&\left(
\mathsf E_{in}^{(j;L,R)}
\circ \overline{\mathfrak D}_{\Pi}^{(j)ab}
\circ \mathsf E_{i'n'}^{(j;L,R)}
\right)[X]\\
&\qquad =
\mathsf P_i^L\left(
\overline W_\Pi^{(j)ab}
   [\mathsf P_{i'}^L X\mathsf P_{n'}^R]
-
\mathsf P_{i'}^L X\mathsf P_{n'}^R
\right)\mathsf P_n^R .
\end{aligned}
\]

For a resolution by sums of the four Pauli branch projectors, let \(\gamma_a\in\{-1,1\}^2\) be the sign pair on branch \(a\). Each class has projector \(\Pi_\gamma=\sum_{\gamma_a=\gamma}\Pi_a\). Its size is its rank. Before conditioning, the class sizes form one of the five partitions of four. Conditioning on \(j'=(j,\mu)\) identifies branch \(\mu\) in parent coordinates with \(t\) in child coordinates. Record the size of its class first, followed by the sorted sizes of the remaining nonempty classes. The possible profiles are

\[
(4;()),\quad (3;(1)),\quad (2;(2)),\quad (2;(1,1)),
\quad (1;(3)),\quad (1;(1,2)),\quad (1;(1,1,1)).
\]

Using this resolution on both sides recovers its multiplicities on each side. For the general bimodule retain the two ordered resolutions, their actual defect contributions, and the maps between those contributions.

**The linked \((3,2)\) action**

Use the linking algebra \(\operatorname{Link}(\mathcal E_j)\) of S.IV.1(iii). Its two off-diagonal blocks contain \(X\in\mathcal E_j\) and the opposite orientation \(X^\dagger\in\mathcal E_j^\dagger\), respectively. On these blocks the adjoint action of \(G_L\oplus G_R\) has the two expressions

\[
X\mapsto G_LXG_R^\dagger,
\qquad
X^\dagger\mapsto G_RX^\dagger G_L^\dagger.
\]

The orthogonality of the two block spaces is with respect to the Hilbert–Schmidt inner product on the linking algebra. The two copies of the window in S.IV.1(iii) have distinct roles in this calculation.

In the receiving frame, the neutral record observables of S.IV.2(iv) are \(d_t\Pi_t+d_{\mathrm{sp}}\Pi_{\mathrm{sp}}\). Show that their unitary commutant acts by \(U(1)\times U(3)\) on \(\operatorname{Ran}\Pi_t\oplus\operatorname{Ran}\Pi_{\mathrm{sp}}\). With the action on \(\operatorname{Ran}\Pi_t\) fixed to the identity, the determinant-one action on \(\operatorname{Ran}\Pi_{\mathrm{sp}}\) is faithful on the three columns \(E_{at}^{\mathrm{win}}\), \(a\in\{x,y,z\}\).

**The represented sectors and their common action**

Use the full closed recording operation and the matched history blocks of S.IV.5(ii). Establish the represented grade-one carrier by matching the ordered defect generators of S.IV.1(iii), their adjoints, and their corner maps to those blocks. The incoming and receiving embeddings must reproduce the projected full-record operators in S.IV.5(ii). On a nonzero complete rectangle the test for matching the sector is

\[
\begin{aligned}
&\bigl(\mathsf L_{P_{L,+}}\circ\mathsf R_{P_{R,+}}\bigr)
 \circ\overline U_\Pi^{(j,\mu)}
=
\overline U_\Pi^{(j,\mu)}
 \circ\bigl(\mathsf L_{P_{L,-}}\circ\mathsf R_{P_{R,-}}\bigr)\\
&\quad\Longleftrightarrow\quad
\overline U_\Pi^{(j,\mu)}[P_{L,-}]=P_{L,+}
\quad\text{and}\quad
\overline U_\Pi^{(j,\mu)}[P_{R,-}]=P_{R,+}.
\end{aligned}
\]

The four \(P_{L,\pm},P_{R,\pm}\) in this equality are the window projectors obtained from the corresponding ordered responses of the two descriptions. For the upper and lower linking spaces, apply the equality to their respective ordered supports and compare the resulting embeddings with the full record.

On the represented operator space, use the corner projectors and the maps between corners obtained by this comparison. Let \(\mathsf P_c^{\mathrm{rec}}\) be the nonzero minimal central projectors of the unital algebra they generate under composition and adjoint. Retain the sectors on which an actual projected defect is nonzero. Write \(\mathcal E_{j,c}^{\mathrm{rec}}=\operatorname{Ran}\mathsf P_c^{\mathrm{rec}}\). Show that the represented grade-one defect carrier is the orthogonal sum

\[
\mathcal F_j^{(1)}
=\bigoplus_{c\ {\rm retained}}\mathcal E_{j,c}^{\mathrm{rec}} .
\]

This carrier is formed before the selection of an event and a particular density matrix. The occupation of a grade-one or composite type is evaluated in its own joint record.

For one closed unitary adjoint symmetry \(\overline{\mathcal U}\), its incoming and receiving actions \(G_-\) and \(G_+\) on the represented spaces must satisfy

\[
\overline{\mathcal U}\circ\Phi_\pm=\Phi_\pm\circ G_\pm,
\qquad
G_\pm\circ\mathsf P_\pm=\mathsf P_\pm\circ G_\pm,
\qquad
G_+\circ\mathcal U_\mu=\mathcal U_\mu\circ G_-
\]

on the matched comparison spaces of S.IV.5(ii). Here \(\Phi_\pm\) are the embeddings established by the full-record equalities there, and \(\mathsf P_\pm\) are the incoming and receiving event projections on the represented spaces. Show these equalities on the ordered signature contributions and the actual transition maps. In particular, to put the linked \((3,2)\) action on an observed row, establish these equalities with \(G_\pm\) given by the two-sided action on the matched rectangle and by its adjoint action on the opposite orientation.

Let \(K_j\subseteq U(\mathcal F_j^{(1)})\) be the image of the common closed symmetries on this represented grade-one carrier. Establish the image and its kernel from the same comparison. Show that the action is closed under composition and inverse and that it preserves the represented sector projectors. A product formula for \(K_j\) requires that the actions in that formula be induced together by one closed symmetry.

**The action on a fixed refinement and a change of boundary coordinates**

To determine the action of a symmetry on a represented type, distinguish two equalities involving the six plaquettes. The first compares two coordinate descriptions. The second tests an action on the fixed operators of one description.

For a face \(p=(\nu,\xi)\), \(\nu<\xi\), the subscripts \(1\) and \(2\) in S.IV.0 (“Covariance of the derived plaquettes and defects”) distinguish the two descriptions of the same plaquette in the boundary coordinates of S.IV.0(ii). In description \(s\in\{1,2\}\), the plaquette non-closure defect of S.II.5(ii) acts on \(X\in\mathfrak M_j\) by
\[
\overline{\mathfrak D}_{\Pi,s}^{(j)\nu\xi}[X]
=\overline W_{\Pi,s}^{(j)\nu\xi}[X]-X
=W_{\Pi,s}^{(j)\nu\xi}X
 \bigl(W_{\Pi,s}^{(j)\nu\xi}\bigr)^\dagger-X.
\]
By S.IV.0 (“Covariance of the derived plaquettes and defects”), the common change of boundary coordinates \(F\) of S.IV.0(ii) satisfies
\[
\overline F\circ\overline{\mathfrak D}_{\Pi,1}^{(j)\nu\xi}
=\overline{\mathfrak D}_{\Pi,2}^{(j)\nu\xi}\circ\overline F .
\]
The corresponding equality holds for each ordered corner projector of S.IV.1(vi), with the same correspondence of the labels. Thus the entire family is carried to the second description.

For a fixed description, S.IV.2(v) requires commutation with each corner projector and each map between corners. By S.IV.2(i) these generate \(\mathcal B_j\). The following test specifies what this requirement implies on the complete ordered block of the dilation.

In the parent coordinates let \(\mathcal J_{LR}^{(j)}\) denote the inclusion of a window operator \(X\in\mathfrak M_j\) into the \(LR\) block of the two copies of the dilation in S.IV.1(iii) and S.IV.4(vi). For \(a,b\in\Lambda\), its \((a,b)\) register block has the explicit form
\[
\bigl(\mathcal J_{LR}^{(j)}[X]\bigr)_{ab}
=
\begin{pmatrix}
0&\Pi_a\overline{V_{k+1}^{(j)}}[X]\Pi_b\\
0&0
\end{pmatrix}.
\]
The \(RL\) contribution of \(X^\dagger\) is \(\mathcal J_{LR}^{(j)}[X]^\dagger\). The sum of the four \(\Pi_a\) is \(I_4\), so \((\mathcal J_{LR}^{(j)})^\dagger\circ\mathcal J_{LR}^{(j)}\) is the identity in the Hilbert–Schmidt inner product. The receiving coordinates of S.IV.0 (“The receiving boundary coordinates of a realized branch”) transport this inclusion and every operator acting on it together.

For a unitary \(\mathcal U\) on the two copies of the dilation, the fixed action on this complete block is tested by
\[
\boxed{\begin{aligned}
\overline{\mathcal U}\circ\mathcal J_{LR}^{(j)}
 \circ T\circ(\mathcal J_{LR}^{(j)})^\dagger
={}&\mathcal J_{LR}^{(j)}\circ T
 \circ(\mathcal J_{LR}^{(j)})^\dagger\circ\overline{\mathcal U}
\qquad(T\in\mathcal B_j).
\end{aligned}}
\]
Taking \(T=I_{\mathfrak M_j}\) gives preservation of the included space. Restriction to this space then gives the commutation equations of S.IV.2(v). Conversely, those equations on the included space, together with its preservation by the unitary action, give the displayed equality.

**Lemma — The two possible spectral resolutions of one face.**
The four child windows of S.II.2(iii) force the quadratic operators of S.IV.1(vi) on the two sides of any one face to agree. Their complete spectral resolution is either \(I_4\) alone or a pair of orthogonal rank-two projections.

Indeed, for \(p=(\nu,\xi)\), the unitary \(\mathscr K_\xi\mathscr K_\nu^\dagger\) interchanges the child windows \(U_\Pi^{(j,\nu)}\) and \(U_\Pi^{(j,\xi)}\) by conjugation. Its square is scalar by Pauli multiplication. In consequence, it carries \(W_\Pi^{(j)\nu\xi}\) to \(W_\Pi^{(j)\nu\xi\dagger}\). Nonreal eigenvalues occur in conjugate pairs with equal multiplicities. The determinant of the commutator is one, so the multiplicity of \(-1\) is even, and the remaining multiplicity of \(1\) is even as well.

Write \(D=W_\Pi^{(j)\nu\xi}\) in the next identity. Its trace is real. Expanding the two sums of S.IV.1(vi) with \(\sum_{r,s}E_{rs}^{\rm win}T E_{sr}^{\rm win}=(\operatorname{Tr}T)I_4\) gives
\[
\sum_{r,s}X_{\nu\xi;rs}^{(j)}X_{\nu\xi;rs}^{(j)\dagger}
=
\sum_{r,s}X_{\nu\xi;rs}^{(j)\dagger}X_{\nu\xi;rs}^{(j)}
=8I_4-(\operatorname{Tr}D)(D+D^\dagger).
\]
Each conjugate pair gives the same eigenvalue on the right. Every eigenspace therefore has even dimension, which proves the two alternatives.

**Theorem — The complete \((3,2)\) rectangle under the fixed action.**

The group calculated in S.IV.2(v) acts on a complete rectangle by left and right multiplication. The following calculation tests whether the entire action can occur on a rectangle contained in the retained sectors of S.IV.2(i).

Let \(B:\mathbb C^3\to B(\mathbb C^2)\) and \(C:\mathbb C^2\to B(\mathbb C^2)\) be isometries. The corresponding rectangle consists of the operators \(BYC^\dagger\), \(Y\in M_{3\times2}(\mathbb C)\). Show that, for every outgoing direction \(V_{k+1}^{(j)}\), at least one of the following statements holds.

1. Some \(Y\) satisfies
\[
\sum_{c\ {\rm retained}}\mathsf P_c^{(j)}[BYC^\dagger]\ne BYC^\dagger .
\]
2. There is a \(G_L\in U(3)\) for which no unitary \(\mathcal U\) satisfying the displayed fixed-action equation gives
\[
\overline{\mathcal U}
 \bigl[\mathcal J_{LR}^{(j)}[BYC^\dagger]\bigr]
=\mathcal J_{LR}^{(j)}[B G_LY C^\dagger]
\quad\text{for every }Y\in M_{3\times2}(\mathbb C).
\]

**Proof.** When the six left quadratic operators of S.IV.1(vi) are scalar, the right operators are scalar as well. The only corner projector in each resolution is the identity. The common fixed space of the six plaquette actions contains \(I_4\). The orthogonal projection onto this fixed space is the zero-eigenvalue projector of the sum of the six squared defect operators \(\sum_{\nu<\xi}(\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi})^\dagger\circ\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}\). It belongs to \(\mathcal B_j\) and commutes with its generators. Every retained sector is orthogonal to this fixed space, so every operator in their sum has trace zero. Yet \(BB^\dagger CC^\dagger\) belongs to the rectangle and
\[
\operatorname{Tr}(BB^\dagger CC^\dagger)=\|B^\dagger C\|_{\rm HS}^2>0,
\]
since subspaces of dimensions three and two in dimension four cannot be orthogonal.

Otherwise the complete spectral resolution of a nonscalar face has two rank-two projections. For either projection \(E\), summing the ordered corners over the right resolution gives the left action \(X\mapsto EX\) in \(\mathcal B_j\). Its compression to the rectangle acts by \(Y\mapsto B^\dagger E B Y\). The intersection of \(\operatorname{Ran}B\) and \(\operatorname{Ran}E\) has dimension at least one and \(E\) has rank two. Hence
\[
1\leq\operatorname{rank}(B^\dagger E B)\leq2 .
\]
If every \(G_L\) in the second statement were implemented, the compression would commute with every left unitary. Commutation with diagonal signs makes \(B^\dagger E B\) diagonal, and commutation with permutations makes all three diagonal entries equal. This contradicts the rank bound.

Thus the neutral spatial \(U(3)\) of S.IV.2(iv) and the full rectangular group of S.IV.2(v) have different tests from the represented action on a retained sector. An identification with a particle row must specify the inclusion and the operators preserved by that action.

For the charge calculation, use the neutral commutant of all six represented signature-projector families. A phase circle on one pair of resolutions acts by \(u^{a_i}\) on the left block \(i\) and \(u^{b_n}\) on the right block \(n\), where the weights are integers. Its operator action on their corner is \(u^{a_i-b_n}\). For a fixed represented map between corners, show that this circle commutes with that map for every \(u\in U(1)\) exactly when

\[
\mathsf E_{in}^{(j;L,R)}
\circ\overline{\mathfrak D}_{\Pi}^{(j)ab}
\circ\mathsf E_{i'n'}^{(j;L,R)}
\ne 0
\quad\Longrightarrow\quad
a_i-b_n=a_{i'}-b_{n'}.
\]

**The relative phase of the ordered linking spaces**

The two copies in \(\operatorname{Link}(\mathcal E_j)\) of S.IV.1(iii) give a relative phase even when no complete \((3,2)\) rectangle has been identified. Its action on the represented operators follows from the two positions of \(X\) and \(X^\dagger\) in the linking algebra.

For \(u\in U(1)\), let \(\mathcal U_{\rm rel}(u)\) act as \(uI\) on the left copy of the complete dilation and as \(I\) on the right copy. This action implements the relative phase of \((uI_4,I_4)\) on the two window copies. For every \(X\in\mathfrak M_j\), show that
\[
\boxed{\begin{aligned}
\overline{\mathcal U_{\rm rel}(u)}
 \bigl[\mathcal J_{LR}^{(j)}[X]\bigr]
 &=u\,\mathcal J_{LR}^{(j)}[X],\\
\overline{\mathcal U_{\rm rel}(u)}
 \bigl[\mathcal J_{LR}^{(j)}[X]^\dagger\bigr]
 &=u^{-1}\,\mathcal J_{LR}^{(j)}[X]^\dagger.
\end{aligned}}
\]
Indeed, left and right multiplication on the two blocks give the phase ratios \(u/1\) and \(1/u\). The product law follows from \(\mathcal U_{\rm rel}(uv)=\mathcal U_{\rm rel}(u)\mathcal U_{\rm rel}(v)\). On every nonzero ordered contribution the relative phase acts faithfully.

The two displayed scalar actions commute with every complex-linear action preserving the respective ordered spaces. In the comparison of S.IV.5(ii) the inclusions \(\Phi_{-,\xi}\) and \(\Phi_{+,\eta}\) carry each scalar on its corresponding block. The event selections act on the history indices. Transporting the phase with these inclusions therefore gives the same two exponents on the corresponding incoming and receiving contributions. A single relative phase acts on all the retained \(LR\) contributions and its inverse acts on their adjoints.

Apply the comparisons of S.IV.0 and S.IV.5(ii) to all the independent phase directions of the represented center. Establish the common relative phase \(G_Y:U(1)\to Z(K_j)\) on the whole carrier by comparing its restrictions with the ordered actions above. The comparison on every nonzero contribution of one character must give the same integer \(n_P\) of S.IV.4(v)(i). On an ordered contribution where \(G_Y\) is the relative phase just computed the exponents are \(+1\) on \(LR\) and \(-1\) on \(RL\). This includes the normalization on a complete \((3,2)\) rectangle if such a rectangle is represented. When there are several independent central directions, give the character on each and establish which common homomorphism the comparison selects. The normalization on a rectangle alone imposes no condition on a carrier on which that rectangle is absent.

**The ordered product of represented sectors**

The four labels \(a\in\Lambda\) distinguish the children of one refinement. An ordered list of \(n\) distinct particle occurrences within a history has a different index, \(r=1,\ldots,n\). The inclusion \(\iota_{\ell,r}\) of S.IV.5(ii) specifies where occurrence \(r\) acts in the history \(\ell\). The number of represented occurrences in a completed history \(\ell_\eta\) is denoted by \(m_\eta\) in S.V.5(ii).

Set \(\mathcal F_j^{(0)}=\mathbb C\). For \(n\geq1\), the representation space for the ordered tensor product of \(n\) copies of \(\mathcal F_j^{(1)}\) has the orthogonal decomposition
\[
\mathcal F_j^{(n)}
=\bigoplus_{c_1,\ldots,c_n}
\mathcal E_{j,c_1}^{\mathrm{rec}}
\otimes\cdots\otimes\mathcal E_{j,c_n}^{\mathrm{rec}} .
\]
Here each \(c_r\) ranges over the retained sectors of the corresponding factor. The direct sum follows by distributing the tensor product over the grade-one resolution. For an occurrence of \(n\) distinct factors in \(\ell_\eta\), one must have \(n\leq m_\eta\). Establish their disjoint inclusions and the common action on their images using Parts I–II and S.IV.5(ii). The positive joint weight of these factors is evaluated in S.IV.4(v)(iii) and (viii)(g).

For the inclusion \(\iota_{j,r}\) of factor \(r\) into the closed operator algebra, show that

\[
\Phi_j^{(n)}[X_1\otimes\cdots\otimes X_n]
=\iota_{j,1}(X_1)\cdots\iota_{j,n}(X_n)
\]

extends to an injective Hilbert–Schmidt isometry. For the same \(G\in K_j\) on every factor show

\[
\begin{aligned}
\left.\varrho_j^{(n)}(G)\right|_{\mathcal E_{j,c_1}^{\mathrm{rec}}\otimes\cdots\otimes
\mathcal E_{j,c_n}^{\mathrm{rec}}}
&=
\bigotimes_{r=1}^n G|_{\mathcal E_{j,c_r}^{\mathrm{rec}}},\\
\overline{\mathcal U}\circ\Phi_j^{(n)}
&=\Phi_j^{(n)}\circ\varrho_j^{(n)}(G).
\end{aligned}
\]

The second equality follows from the same closed adjoint action on each embedded factor.

On fixed tensor slots, adjunction gives \(X_1^\dagger\otimes\cdots\otimes X_n^\dagger\). Let \(S\) be the unitary taking the tensor product with slot order \((1,\ldots,n)\) to the product with order \((n,\ldots,1)\), carrying the factor labels with the slots. Show that

\[
\overline S[(X_1\otimes\cdots\otimes X_n)^\dagger]
=X_n^\dagger\otimes\cdots\otimes X_1^\dagger.
\]

Use this comparison when recording the conjugate type in reversed order.

#### (ii) Orthogonal composite types

Define

\[
\boxed{
\mathsf C_j^{(n)}
:=
\left\{
T\in B(\mathcal F_j^{(n)}):
T\varrho_j^{(n)}(G)
=
\varrho_j^{(n)}(G)T
\text{ for every }G\in K_j
\right\}.
}
\]

Show that \(\mathsf C_j^{(n)}\) is a finite-dimensional \(C^*\)-algebra.

Let

\[
\left\{
\mathsf Z_{j,d}^{(n)}
\right\}_{d\in D_j^{(n)}}
\]

be its nonzero minimal central projectors. Show

\[
\boxed{
\mathsf Z_{j,d}^{(n)}
\mathsf Z_{j,d'}^{(n)}
=
\delta_{dd'}
\mathsf Z_{j,d}^{(n)},
\qquad
\sum_{d\in D_j^{(n)}}
\mathsf Z_{j,d}^{(n)}
=
I_{\mathcal F_j^{(n)}}.
}
\]

Define

\[
\boxed{
\mathcal F_{j,d}^{(n)}
:=
\operatorname{Ran}
\mathsf Z_{j,d}^{(n)}.
}
\]

Then

\[
\boxed{
\mathcal F_j^{(n)}
=
\bigoplus_{d\in D_j^{(n)}}
\mathcal F_{j,d}^{(n)}.
}
\]

For the fixed window at \(j\), let \(K_j\) be the group of common symmetry actions represented on \(\mathcal F_j^{(1)}\) in (i). At grade \(n\) the group acts on \(n\) ordered tensor factors. Let \(\mathsf Z_{j,d}^{(n)}\) be the orthogonal projector defined above onto the sum of all copies of the irreducible type \(d\), taking this projector to be zero when \(d\) is absent. For a type that occurs, its **fusion grade** is
\[
n_{\min}(d):=\min\{n\geq0:\mathsf Z_{j,d}^{(n)}\ne0\}.
\]
The empty tensor product is \(\mathbb C\) with the trivial action. The trivial type therefore has grade zero. A type with \(n_{\min}(d)\ge2\) is composite. For the conjugate type take adjoints on each factor and use the reversal of (i) when recording the factors in reverse order. Section S.IV.4(viii) gives the separate test for joint occurrence.

For irreducible representatives \(V_a,V_b,V_d\), define

\[
\boxed{
N_{ab}^{\ d}
:=
\dim_{\mathbb C}
\operatorname{Hom}_{K_j}
\left(
V_d,
V_a\otimes V_b
\right).
}
\]

Show

\[
\boxed{
V_a\otimes V_b
\cong
\bigoplus_d
N_{ab}^{\ d}V_d,
\qquad
N_{ab}^{\ d}\in\mathbb N.
}
\]

Thus the composite types are obtained from the derived bimodule representation rather than from a prescribed signature list.

#### (iii) Projection before the composite quadratic

For every grade \(n\), derive the six restricted plaquette unitaries

\[
W_{\Pi,n}^{(j)\mu\nu}
\in
U(\mathcal F_j^{(n)})
\]

from the globally stationary action. Define

\[
\boxed{
\overline{\mathfrak D}_{\Pi,n}^{(j)\mu\nu}
:=
\operatorname{Ad}_{W_{\Pi,n}^{(j)\mu\nu}}
-
I.
}
\]

Let \(Z=\mathsf Z_{j,d}^{(n)}\) be a derived composite projector and let

\[
X
=
\overline{\mathfrak D}_{\Pi,n}^{(j)\mu\nu}[E]
\]

be one defect sample. The selected sample is

\[
\boxed{
X_d:=ZXZ.
}
\]

Show the exact positive difference identities

\[
\boxed{
ZX^\dagger XZ
-
X_d^\dagger X_d
=
ZX^\dagger(I-Z)XZ
\succeq0,
}
\]

\[
\boxed{
ZXX^\dagger Z
-
X_dX_d^\dagger
=
ZX(I-Z)X^\dagger Z
\succeq0.
}
\]

Therefore projecting a completed quadratic is generally different from projecting each defect sample first and then forming the quadratic. The composite construction must use the latter order.

At tensor grade \(n=1\) the operator selected in S.IV.4(v)(i) is \(P[\overline{\mathfrak D}_{\Pi}^{(j)ab}[E_{rs}^{\rm win}]]\), with \(E_{rs}^{\rm win}\) acting on the window. Here \(E\) acts on the space of represented occurrences \(\mathcal F_j^{(n)}\). A conjugation on the latter space takes a difference of operators between its subspaces. Even at \(n=1\) these two selections have different domains.

**Lemma — A plaquette acting by a phase on a selected subspace.** For this plaquette put \(W=W_{\Pi,n}^{(j)ab}\). If \(Z_1,Z_2\) are orthogonal projections that reduce \(W\) and \(WZ_i=z_i Z_i\) with \(|z_i|=1\), then
\[
 Z_1\bigl(\overline W[E]-E\bigr) Z_2
     =(z_1\overline{z_2}-1)Z_1 E Z_2 .
\]
**Proof.** \(Z_1 W=z_1 Z_1\) and \(W^\dagger Z_2=\overline{z_2}Z_2\). In particular, when each of the six plaquettes acts by a scalar on \(\operatorname{Ran} Z\), every selected sample \(X_d=ZXZ\) in (iii) vanishes. Any quadratic built from these samples on a nonzero neutral space is then zero. Whether the type has nonzero event weight is a separate question answered in (viii)(g). The terms between distinct subspaces do not enter the displayed definition of \(X_d\).

Repeat S.IV.3 with the selected samples \(X_d\). Derive the composite neutral carrier

\[
\mathcal G_{j,d}^{(n)}
\]

from the represented action and define

\[
\boxed{
A_{j,d}^{(n)}
\in
B\!\left(
\mathcal G_{j,d}^{(n)}
\right).
}
\]

Show

\[
\boxed{
A_{j,d}^{(n)}
=
A_{j,d}^{(n)\dagger},
\qquad
A_{j,d}^{(n)}\succeq0.
}
\]

Calculate

\[
\boxed{
\chi_{j,d}^{(n)}(\lambda)
:=
\det
\left(
\lambda I_{\mathcal G_{j,d}^{(n)}}
-
A_{j,d}^{(n)}
\right)
}
\]

and retain every root with algebraic multiplicity.

Apply the scale-free construction of S.IV.3(vi) to each resulting family. Apply the rest-mass comparison only after deriving the corresponding event-space projector and momentum from the same composite type projector.

#### (iv) Generator directions and their quadratic response

For one complete rectangular sector

\[
\mathcal E_{j,c}
=
P_L\mathfrak M_jP_R
\]

with ranks \(r\) and \(s\), define

\[
\boxed{
\mathfrak k_{j,c}
:=
\frac{
\operatorname{Herm}(\operatorname{Ran}P_L)
\oplus
\operatorname{Herm}(\operatorname{Ran}P_R)
}{
\mathbb R(I_r,I_s)
}.
}
\]

Let \(X_a\) range over all projected defect samples of this sector. For a class represented by \((H_L,H_R)\), define

\[
\boxed{
q_{j,c}^{B}(H_L,H_R)
:=
\sum_a
\left\|
H_LX_a-X_aH_R
\right\|_{\mathrm{HS}}^2.
}
\]

Show that this is unchanged after

\[
(H_L,H_R)
\to
(H_L+\theta I_r,H_R+\theta I_s).
\]

Hence it is well-defined on \(\mathfrak k_{j,c}\).

For the numerical spectrum use the quotient inner product induced by the sum of the two real Hilbert–Schmidt products. The representative orthogonal to \((I_r,I_s)\) satisfies \(\operatorname{Tr}H_L+\operatorname{Tr}H_R=0\). For two such representatives the inner product is
\[
 \langle (H_L,H_R),(K_L,K_R)\rangle
 =\operatorname{Re}\operatorname{Tr}(H_LK_L)
  +\operatorname{Re}\operatorname{Tr}(H_RK_R).
\]
Polarization of \(q_{j,c}^{B}\) in this inner product determines the operator below. The nullspace is independent of this numerical convention.

Show that there is a unique positive self-adjoint real-linear operator

\[
\boxed{
B_{j,c}
\in
\operatorname{End}_{\mathbb R}
\left(
\mathfrak k_{j,c}
\right)
}
\]

satisfying

\[
\boxed{
q_{j,c}^{B}(H_L,H_R)
=
\left\langle
(H_L,H_R),
B_{j,c}(H_L,H_R)
\right\rangle.
}
\]

Show

\[
\boxed{
\ker B_{j,c}
=
\left\{
(H_L,H_R):
H_LX_a=X_aH_R
\text{ for every }a
\right\}.
}
\]

Thus the zero modes are exactly the infinitesimal symmetries preserving all defect samples. The positive eigenvalues measure the response of the derived generator directions to the same defect background.

#### (v) Spectral levels and their occurrence at an event

Let \(j\) be the path sequence of a parent and \(j'=(j,\mu)\) the receiving child. The six plaquette actions determine the retained sectors of S.IV.2(i). We first resolve each sector under the common symmetry action of S.IV.4(i). We then test which spectral levels have positive weight at the receiving event.

**(i) Spectral levels of a represented type**

Let \(K_j\) be the common symmetry group acting on the grade-one space of S.IV.4(i). For a retained sector \(c\) and a continuous character \(\omega\) of the center \(Z(K_j)\), let \(\mathsf P_{c,\omega}^{(j)}\) project orthogonally onto
\[
\{X\in\operatorname{Ran}\mathsf P_c^{\mathrm{rec}}:
G[X]=\omega(G)X\text{ for all }G\in Z(K_j)\}.
\]
Let \(\mathsf Z_{j,d}^{(1)}\) be the projector of S.IV.4(ii) onto all copies of type \(d\). The common action preserves the sector and commutes with the action of the center. Hence the character subspace is invariant and its orthogonal projector commutes with the type projectors. The nonzero products
\[
P=\mathsf P_{c,\omega}^{(j)}\circ\mathsf Z_{j,d}^{(1)}
\]
therefore resolve \(\mathsf P_c^{\mathrm{rec}}\) orthogonally. Indeed, the commuting central unitaries admit a simultaneous orthogonal eigenspace decomposition, and the type projectors resolve the identity on each eigenspace. If the common circle \(G_Y\) of S.IV.4(i) is established, its action on this range is \(G_Y(u)\circ P=\omega(G_Y(u))P=u^{n_P}P\) for an integer \(n_P\). The generator \(Y_j:=-\mathrm i\,\left.\frac{d}{d\theta}G_Y(e^{\mathrm i\theta})\right|_{\theta=0}\) then satisfies \(Y_j\circ P=n_PP\).

In the ordered representation of the sector, apply \(P\) to each defect sample. Sum both ordered products over the six plaquettes and the sixteen input matrix units before compressing to the spatial subspace, as in S.IV.3(iii). Let \(A_{j,P}\) denote the resulting spatial operator. For each distinct eigenvalue \(\lambda\), use its entire eigenspace. Its spectral mass is \(m=\sqrt{\lambda}\) by S.IV.3(vi). At the origin \(M=\{0\}\) of \(j'\), the level occurs precisely when the matched spectral weight \(\mathbb N_{P,\lambda|j'}^{\Delta k}(M)\) of S.IV.3(vii) is positive. The matching uses S.IV.5(ii). For positive weight the mean momentum is \(\sqrt{\lambda}\,\overline u_M\), with \(\overline u_M\) the weighted mean of the transported temporal directions in S.IV.3(vii).

**(ii) Comparison of represented contributions**

For a nonzero \(P\) of (i), compare the ordered left and right actions, the full central character, the multiplicity of the type and the rank of the spectral projector at \(\lambda\). In the ordered sector the contribution to a corner \((i,n)\) has dimension \(\operatorname{rank}(\mathsf E_{in}^{(j;L,R)}\circ P)\), as in S.IV.4(viii)(c). In receiving coordinates let \(\Pi_t\) be the temporal projector and \(\Pi_{\mathrm{sp}}=I_4-\Pi_t\). The four temporal and spatial ranks are
\[
r_{ab}(P)=\operatorname{rank}\bigl(X\mapsto\Pi_a P[X]\Pi_b\bigr),
\qquad a,b\in\{t,\mathrm{sp}\}.
\]

Two descriptions are equivalent when one admissible change of coordinates of S.IV.0 carries their branch projectors, ordered actions, corner maps, type and spectral projectors, levels and event data into one another. The four children belong to a single refinement. Distinct occurrences require the inclusions of S.IV.5(ii).

**(iii) Joint occurrence of a composite type**

Let \(d\) have fusion grade \(n_{\min}(d)\ge2\) as in S.IV.4(ii). In a history \(\ell_\eta=(j',\eta)\) with \(m_\eta\) represented factors, choose \(n\) distinct positions in a specified order, where \(n_{\min}(d)\le n\le m_\eta\). The type projector \(\mathsf Z_{j,d}^{(n)}\) acts on these factors and the identity acts on the others.

The constituents occur together in type \(d\) at the event if the joint projection of S.IV.4(viii)(g) has positive weight for at least one such assignment in a single history at that event. Separate positive weights can come from different histories. To determine which levels contribute, form the quadratic of S.IV.4(iii) from the type-selected samples and test each level with its matched spectral weight.

The forward comparison \(\mathcal U_\mu\) of S.IV.5(ii) matches the incoming and receiving occurrences. If a plaquette unitary \(W\) of S.IV.4(iii) is used to compare their projections, first represent both sets of projections on its space. Let \(P_-,P_+\) denote the incoming and receiving event projections there, and \(Z_-,Z_+\) the corresponding type projections. The required matching by \(W\) is then equivalent to
\[
 P_-=W^\dagger P_+W,\qquad Z_-=W^\dagger Z_+W .
\]
Unitarity determines the two pullbacks uniquely. Their agreement with the independently represented incoming projections must be checked.

#### (vi) The unitary dilation and its outer-product components

Fix a parent \(j\), and write
\[
V=V_{k+1}^{(j)}\in U(4)
\]
for its direction in S.IV.0. Use the identification
\[
\mathfrak M_j\cong B(B(\mathbb C^2))
\]
of S.II.2(iv). Let \(I_J\) be the identity on the register \(\mathbb C^\Lambda\), where \(\Lambda=\{t,x,y,z\}\). The projector \(E_{tt}^J\) selects its blank register label \(t\). The superscript \(\mathrm{rec}\) below labels the local record information in this subsection.

**(i) The operators determined by the closed unitary dilation**

For every \(X\in\mathfrak M_j\) and \(a,b\in\Lambda\), show that
\[
\boxed{
\left(
\overline{\mathcal D(I_J\otimes V)}
[E_{tt}^J\otimes X]
\right)_{ab}
=
\Pi_a VXV^\dagger\Pi_b.
}
\]

Here \((\,\cdot\,)_{ab}\) denotes the window operator in register block \((a,b)\).

For every \(A\in\mathfrak M_j\), show that its adjoint pullback has blank-register block
\[
\boxed{
\left(
\overline{(\mathcal D(I_J\otimes V))^\dagger}
[I_J\otimes A]
\right)_{tt}
=
\sum_{a\in\Lambda}
\operatorname{Tr}(\Pi_a A)\,
\overline{V^\dagger}[\Pi_a].
}
\]

Show that the four projectors occurring on the right satisfy
\[
\left(\overline{V^\dagger}[\Pi_a]\right)^\dagger
=
\overline{V^\dagger}[\Pi_a],
\]
\[
\overline{V^\dagger}[\Pi_a]\,
\overline{V^\dagger}[\Pi_b]
=
\begin{cases}
\overline{V^\dagger}[\Pi_a],&a=b,\\
0,&a\ne b,
\end{cases}
\]
and
\[
\boxed{
\sum_{a\in\Lambda}\overline{V^\dagger}[\Pi_a]=I_4,
\qquad
\operatorname{rank}\overline{V^\dagger}[\Pi_a]=1.
}
\]

**(ii) The value classes of two actual plaquettes**

For an actual plaquette \(p=(\mu,\nu)\), with \(\mu<\nu\), define
\[
\boxed{
f_p^{(j)}(a)
=
\operatorname{Tr}\!\left(
\Pi_a\,
\overline W_\Pi^{(j)\mu\nu}[\Pi_t]
\right)
\in\mathbb C,
\qquad a\in\Lambda.
}
\]
These are the coefficients in (i) for
\[
A=\overline W_\Pi^{(j)\mu\nu}[\Pi_t].
\]

Choose two actual plaquettes \(p,q\) of this same parent. For \(z,w\in\mathbb C\), define their class projectors by
\[
\boxed{
\mathsf P_z^{L,\mathrm{rec}}
=
\sum_{\substack{a\in\Lambda\\f_p^{(j)}(a)=z}}
\overline{V^\dagger}[\Pi_a],
\qquad
\mathsf P_w^{R,\mathrm{rec}}
=
\sum_{\substack{b\in\Lambda\\f_q^{(j)}(b)=w}}
\overline{V^\dagger}[\Pi_b].
}
\]
Both belong to \(\mathfrak M_j\). Define the corresponding class sizes by
\[
m_z^{L,\mathrm{rec}}
=
\#\{a\in\Lambda:f_p^{(j)}(a)=z\},
\qquad
m_w^{R,\mathrm{rec}}
=
\#\{b\in\Lambda:f_q^{(j)}(b)=w\}.
\]

Show that
\[
\boxed{
\operatorname{rank}\mathsf P_z^{L,\mathrm{rec}}
=m_z^{L,\mathrm{rec}},
\qquad
\operatorname{rank}\mathsf P_w^{R,\mathrm{rec}}
=m_w^{R,\mathrm{rec}}.
}
\]
Show that each family consists of mutually orthogonal projectors whose sum over the values actually taken by its function is \(I_4\). Include the class for value zero whenever zero occurs.

**(iii) The outer-product components**

Use the unscaled Pauli outer products
\[
\boxed{
E_{ab}^{\mathrm{rec}}
:=
\overline{V^\dagger}
[\,|\sigma_a)(\sigma_b|\,]
\in\mathfrak M_j,
\qquad a,b\in\Lambda.
}
\]

Show that
\[
\boxed{
\operatorname{Tr}\!\left(
(E_{ab}^{\mathrm{rec}})^\dagger
E_{cd}^{\mathrm{rec}}
\right)
=
4\,\delta_{ac}\delta_{bd}.
}
\]
Consequently, these sixteen operators form a basis of \(\mathfrak M_j\).

Show that their dilation blocks are
\[
\boxed{
\left(
\overline{\mathcal D(I_J\otimes V)}
[E_{tt}^J\otimes E_{ab}^{\mathrm{rec}}]
\right)_{cd}
=
\begin{cases}
|\sigma_a)(\sigma_b|,&c=a,\ d=b,\\
0,&\text{otherwise}.
\end{cases}
}
\]

For the class projectors of (ii), show that
\[
\boxed{
\mathsf P_z^{L,\mathrm{rec}}\,
E_{ab}^{\mathrm{rec}}\,
\mathsf P_w^{R,\mathrm{rec}}
=
\begin{cases}
E_{ab}^{\mathrm{rec}},
&f_p^{(j)}(a)=z,\ f_q^{(j)}(b)=w,\\
0,&\text{otherwise}.
\end{cases}
}
\]

**(iv) The rectangular components of the full window**

Using the left and right actions of S.IV.1(vi), define
\[
\boxed{
\mathsf E_{zw}^{\mathrm{rec}}
:=
\mathsf L_{\mathsf P_z^{L,\mathrm{rec}}}
\circ
\mathsf R_{\mathsf P_w^{R,\mathrm{rec}}}
\in B(\mathfrak M_j).
}
\]

Show that
\[
\boxed{
\begin{aligned}
\operatorname{Ran}\mathsf E_{zw}^{\mathrm{rec}}
&=
\mathsf P_z^{L,\mathrm{rec}}\,
\mathfrak M_j\,
\mathsf P_w^{R,\mathrm{rec}}\\
&=
\operatorname{span}_{\mathbb C}
\left\{
E_{ab}^{\mathrm{rec}}:
f_p^{(j)}(a)=z,\ 
f_q^{(j)}(b)=w
\right\},
\end{aligned}
}
\]
and hence
\[
\boxed{
\operatorname{rank}\mathsf E_{zw}^{\mathrm{rec}}
=
m_z^{L,\mathrm{rec}}m_w^{R,\mathrm{rec}}.
}
\]

In particular,
\[
\boxed{
\operatorname{Ran}\mathsf E_{zw}^{\mathrm{rec}}\ne\{0\}
\quad\Longleftrightarrow\quad
m_z^{L,\mathrm{rec}}>0
\ \text{and}\ 
m_w^{R,\mathrm{rec}}>0.
}
\]

These statements concern the full window \(\mathfrak M_j\). Its rectangular components are determined by the actual class assignments on the two sides. A claim that one of these components is a complete rectangular **defect** contribution still requires
\[
\mathsf P_z^{L,\mathrm{rec}}\,
\mathcal E_j\,
\mathsf P_w^{R,\mathrm{rec}}
=
\mathsf P_z^{L,\mathrm{rec}}\,
\mathfrak M_j\,
\mathsf P_w^{R,\mathrm{rec}}.
\]
The comparison of these class projectors with the quadratic spectral projectors of S.IV.1(vi) remains a separate identification.

#### (vii) The actual defect space in the closed unitary dilation

Use \(V=V_{k+1}^{(j)}\), \(\mathcal D\), \(E_{tt}^J\), and \(\Pi_a\) from (vi).

**(a) The complete image and its inverse**

For a block array
\[
(X_{ab})_{a,b\in\Lambda}
\in B(\mathbb C^\Lambda\otimes B(\mathbb C^2)),
\qquad X_{ab}\in\mathfrak M_j,
\]
show that
\[
\begin{aligned}
&\exists X\in\mathcal E_j:\quad
(X_{ab})_{a,b\in\Lambda}
=
\overline{\mathcal D(I_J\otimes V)}
[E_{tt}^J\otimes X]
\\[2mm]
&\quad\Longleftrightarrow\quad
\begin{cases}
X_{ab}
=
\Pi_a
\left(\displaystyle\sum_{c,d\in\Lambda}X_{cd}\right)
\Pi_b,
& a,b\in\Lambda,
\\[2mm]
\overline{V^\dagger}
\left[\displaystyle\sum_{c,d\in\Lambda}X_{cd}\right]
\in\mathcal E_j.
\end{cases}
\end{aligned}
\]

Show that the element \(X\) is unique and is recovered by
\[
\boxed{
X=
\overline{V^\dagger}
\left[\sum_{a,b\in\Lambda}X_{ab}\right].
}
\]

The blocks therefore represent one element of the actual defect space, with their relations retained by the displayed conditions.

**(b) The plaquette transitions between the blocks**

For an actual face \(\mu<\nu\), and the element \(X\) recovered in (a), let \(Y_{ab}\in\mathfrak M_j\) be the blocks
\[
Y_{ab}
=
\left(
\overline{\mathcal D(I_J\otimes V)}
\left[
E_{tt}^J\otimes
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]
\right]
\right)_{ab}.
\]

Show that
\[
\boxed{
\begin{aligned}
Y_{ab}
={}&
\sum_{c,d\in\Lambda}
\left(
\Pi_a\,
\overline V[W_{\Pi}^{(j)\mu\nu}]
\,\Pi_c
\right)
X_{cd}
\\
&\qquad\cdot
\left(
\Pi_d\,
\left(\overline V[W_{\Pi}^{(j)\mu\nu}]\right)^\dagger
\,\Pi_b
\right)
-X_{ab}.
\end{aligned}
}
\]

Show that the resulting array again satisfies the image conditions in (a), with
\[
\boxed{
\overline{V^\dagger}
\left[\sum_{a,b\in\Lambda}Y_{ab}\right]
=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]
\in\mathcal E_j.
}
\]

This gives the transitions between all source and target blocks from the same parent plaquette action.

#### (viii) The constituents of one boundary-window dilation and their joint occurrence

When the local frame \(j\in\Lambda^k\) advances to \(j'=(j,\mu)\in\Lambda^{k+1}\), the four children \((j,a)\), \(a\in\Lambda=\{t,x,y,z\}\), arise together. The six plaquettes of this refinement determine which orthogonal defect sectors contribute and how each contribution is distributed over the four children. The first question is whether the entire defect can be recovered from these contributions. The second is which of the resulting particle types occur together at the event at zero distance from \(j'\).

The first question concerns the defect bimodule \(\mathcal E_j\) of S.IV.1 and the sector projectors \(\mathsf P_c^{(j)}\) of S.IV.2(i). The second requires the represented occurrences of S.IV.5(ii) and their joint density operator in S.V.5(i). In particular, one defect can have nonzero components on several children. To count several particles together one must identify several occurrences in the same history.

**(a) The four children and their common defect space**

The four child windows are determined by any one of them with its label, as shown in S.IV.4(i). The following calculation identifies the arrays of operators on the four children belonging to this refinement. The outgoing direction \(V_{k+1}^{(j)}\in U(4)\) of S.II.2(iii) determines the four windows of S.IV.0(i) by
\[
U_\Pi^{(j,a)}
=\mathscr K_a V_{k+1}^{(j)}\mathscr K_a^\dagger,
\qquad \mathscr K_a[u]=\sigma_a u,\quad u\in B(\mathbb C^2).
\]
For the step into \(j'=(j,\mu)\), the Bures polar \(T_t^{(j,\mu;W)}\) of S.III.3(i) gives the oriented step. The projector onto its range is represented on the boundary by the branch projector \(\Pi_\mu\) in the coordinates of \(j\). In the coordinates of \(j'\) the temporal sector has projector \(\Pi_t\). The other three branches span the spatial sector with projector \(\Pi_{\mathrm{sp}}=I_4-\Pi_t\).

Let \(X\in\mathfrak M_j=B(B(\mathbb C^2))\). In the dilation of S.IV.4(vi), \(a,b\in\Lambda\) specify the row and column of \(X_{ab}\). The block maps from the branch \(b\) to the branch \(a\) of this refinement. Its expression in the parent coordinates is
\[
X_{ab}=\Pi_a\,\overline{V_{k+1}^{(j)}}[X]\,\Pi_b .
\]
By S.IV.4(vii), the array belongs to the image of the defect bimodule \(\mathcal E_j\) precisely when each block has the indicated left and right supports and the recovered operator satisfies
\[
X=\overline{(V_{k+1}^{(j)})^\dagger}
 \left[\sum_{a,b\in\Lambda}X_{ab}\right]\in\mathcal E_j .
\]

**Theorem — The four children preserve the complete inner product of the defect operators.**
Show that for every \(X,Y\in\mathcal E_j\) the inner product of their arrays is
\[
\boxed{\displaystyle
\sum_{a,b\in\Lambda}\operatorname{Tr}(X_{ab}^\dagger Y_{ab})
=\operatorname{Tr}(X^\dagger Y).}
\]
Indeed, the two sums insert \(\sum_a\Pi_a=\sum_b\Pi_b=I_4\) on the two sides of the operator, and the trace is invariant under the common unitary conjugation. Thus orthogonality can be tested on the complete dilation even when a particular child does not distinguish the two contributions.

**(b) The orthogonal constituents supplied by the six plaquettes**

The next step is to separate the contributions that the six plaquette actions distinguish. For \(p=(\nu,\xi)\), \(\nu<\xi\), and \(0\le r,s<4\), the samples of S.IV.1(vi) and their projections in S.IV.3(iii) are
\[
\begin{aligned}
X_{p;rs}^{(j)}
 &=\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}[E_{rs}^{\rm win}],\\
X_{c;p;rs}^{(j)}
 &=\mathsf P_c^{(j)}[X_{p;rs}^{(j)}].
\end{aligned}
\]
Here \(\mathsf P_c^{(j)}\) is a minimal central projector of \(\mathcal B_j\) in S.IV.2(i). That algebra uses the ordered spectral corner projectors of S.IV.1(vi) and the maps between their ranges induced by all six defects. A sector \(c\) is retained precisely when at least one of its displayed samples is nonzero.

**Definition — The composition of one boundary window.**
For \(j\in\Lambda^k\) and \(j'=(j,\mu)\), the composition of the boundary window is the family \((X_{ab,c;p;rs}^{(j)})_{a,b,c,p,r,s}\) over all retained sectors \(c\) and all four branches on each side. The pair \(p=(\nu,\xi)\), \(\nu<\xi\), specifies one of the six plaquette walks. The indices \(r,s\) specify the matrix unit \(E_{rs}^{\rm win}\) to which the defect operator is applied. The contribution of sector \(c\) to block \((a,b)\) is
\[
\boxed{
X_{ab,c;p;rs}^{(j)}
:=
\Pi_a\,\overline{V_{k+1}^{(j)}}
   [X_{c;p;rs}^{(j)}]\,\Pi_b .}
\]
The constituent at this stage is the entire family for \(c\), with its sector action. Its diagonal blocks give its contributions on the individual children. Its off-diagonal blocks give its contributions between distinct children. The represented particle types within a sector are resolved in d).

**Theorem — The constituent families recover all six defect actions.**
Show that each sample is recovered on every block by
\[
\boxed{\displaystyle
\Pi_a\,\overline{V_{k+1}^{(j)}}[X_{p;rs}^{(j)}]\,\Pi_b
=\sum_{c\ {\rm retained}} X_{ab,c;p;rs}^{(j)} .}
\]
For \(c\ne c'\), show that the two complete arrays are orthogonal for any two samples, so that
\[
\sum_{a,b\in\Lambda}
\operatorname{Tr}\!\left(
 (X_{ab,c;p;rs}^{(j)})^\dagger
 X_{ab,c';q;uv}^{(j)}
\right)=0 .
\]
The first equality follows by resolving the identity of S.IV.2(i) before dilation. The second follows from a) and \(\mathsf P_c^{(j)}\circ\mathsf P_{c'}^{(j)}=0\). Applying the inverse in a) and using the matrix-unit basis recovers the action on every input. In particular, a constituent may be omitted from this decomposition exactly when all its contributions vanish.

**(c) What the signature multiplicities determine**

Two plaquettes can give the same class sizes while assigning different siblings to those classes. The common labels in the dilation distinguish these possibilities. For the recorded values \(f_p^{(j)}(a)\) and \(f_q^{(j)}(a)\) of S.IV.4(vi), let
\[
N_{zw}^{(j;p,q)}
:=\#\{a\in\Lambda:f_p^{(j)}(a)=z,\ f_q^{(j)}(a)=w\}.
\]
The entry containing the child \(\mu\) is distinguished in both assignments by that same child. Show that the two marginal multiplicities and the common branch count satisfy
\[
\sum_w N_{zw}^{(j;p,q)}=m_z^{L,\mathrm{rec}},
\qquad
\sum_z N_{zw}^{(j;p,q)}=m_w^{R,\mathrm{rec}},
\qquad
\sum_{z,w}N_{zw}^{(j;p,q)}=4.
\]
The dimensions of the full operator rectangles in S.IV.4(vi) satisfy
\[
\sum_{z,w}m_z^{L,\mathrm{rec}}m_w^{R,\mathrm{rec}}=16.
\]
The first count uses one branch label \(a\) in both assignments. The second uses an ordered pair \((a,b)\) of branch labels. When the two assignments coincide, the common counts are diagonal and recover the marked multiplicities of S.IV.4(i).

For the actual quadratic spectral resolutions \(L,R\) of S.IV.1(vi), show that the contribution of sector \(c\) to the ordered corner \((i,n)\) has dimension
\[
\operatorname{rank}\!\left(
\mathsf E_{in}^{(j;L,R)}\circ\mathsf P_c^{(j)}\right),
\qquad
\sum_{i,n}\operatorname{rank}\!\left(
\mathsf E_{in}^{(j;L,R)}\circ\mathsf P_c^{(j)}\right)
=\operatorname{rank}\mathsf P_c^{(j)} .
\]
Indeed, centrality gives commutation with each corner projector in this resolution. Their restrictions to the sector are therefore orthogonal projectors summing to its identity. The recorded value classes in the first calculation do not by themselves identify these spectral projectors.

**Equality patterns under branch conditioning.** Forgetting the values of the classes but keeping their sizes gives the five partitions of four,
\[
4,\quad 3+1,\quad 2+2,\quad 2+1+1,\quad 1+1+1+1 .
\]
Conditioning on \(j'=(j,\mu)\) identifies the class containing \(\mu\). Its size is fixed once the branch and its values are given. In the shapes \(3+1\) and \(2+1+1\) this size can take two values as the conditioned branch varies. In each other shape it can take only one. Thus \(1+2+1+2+1=7\) size profiles occur. In the count below, “marked” refers to this class alone. Both faces use the same \(\mu\).

These profiles describe equalities among branch values. The ordered blocks in S.IV.4(viii)(b) retain both branch indices and the sector actions. The ambient space \(\mathfrak M_j=B(B(\mathbb C^2))\) always has complex dimension sixteen. Its defect bimodule \(\mathcal E_j\) is determined by the six plaquettes and can even be zero. Section S.IV.4(ix) gives a decomposition of the ambient space under the spectral hypotheses stated there. Neither the 49 pairs of size profiles nor the 65 classes of joint membership below count defect sectors.

For the branch values of S.IV.4(vi), all 49 ordered pairs of marked patterns occur as the parent and the two faces vary. The assertion for each pair requires one parent producing both patterns, with the same marked child on each side. The finite verification in [MarkedFaceSurjectivity.all_pairs](../../Solution/Original/marked-signature-check/MarkedFaceSurjectivity.lean#L74) supplies these common-parent comparisons with the distinguished line labelled \(t\).

If class membership is kept, the two partitions of four labels must be compared under one permutation of the three siblings. The number of combinatorial possibilities is
\[
\frac{15^2+3\cdot7^2+2\cdot3^2}{6}=65.
\]
Indeed, the identity fixes all 15 partitions of four labelled elements. A transposition fixes five partitions in which the exchanged labels belong to one class and two in which they form separate singleton classes. A three-cycle fixes the indiscrete partition, the discrete partition, and the partition separating the marked singleton from its three siblings. Squaring these fixed-point counts counts ordered pairs fixed by the same permutation. Averaging over the six permutations counts the orbits. This last calculation concerns joint membership only. Part f) shows why even retaining all six functions gives insufficient information for the sector table.

**(d) The fundamental particle types within the boundary window**

The sector decomposition in b) determines which defect contributions the parent supplies. For the action of S.IV.4(i), the change of boundary coordinates in S.IV.0(ii) compares descriptions of these contributions. Membership in \(K_j\) requires the specified common action on the represented sectors and the matched comparisons of S.IV.5(ii). The represented symmetry and the event selection determine which particle types and levels occur in the receiving frame.

For each retained sector use its matched representation \(\mathsf P_c^{\mathrm{rec}}\) of S.IV.4(i) and S.IV.5(ii). The central character \(\omega\) and irreducible type \(d\) of the common action \(K_j\) select the nonzero projector
\[
P=\mathsf P_{c,\omega}^{(j)}\circ\mathsf Z_{j,d}^{(1)}
\]
of S.IV.4(v)(i). Apply \(P\) to the represented samples before forming either quadratic product. The resulting operator is \(A_{j,P}\) of S.IV.4(v)(i). For each distinct root \(\lambda\) use its entire spectral projector \(\mathbf 1_{\{\lambda\}}(A_{j,P})\).

For the weighted history blocks at horizon \(\Delta k\) in the event coordinates of \(j'\), the level contributes at the origin precisely when
\[
\mathbb N_{P,\lambda\mid j'}^{\Delta k}(\{0\})>0 .
\]
Use the matched representations of S.IV.5(ii) in the contributing histories. Compare their actions, central characters, ranks and multiplicities as in S.IV.4(v)(ii). The spectral mass \(m=\sqrt{\lambda}\) is defined in S.IV.3(vi). Its contribution to momentum uses the transported temporal direction of S.IV.3(vii). The unitary response is given in S.IV.5 and S.V.6(iv).

All four child contributions in b) belong to one refinement. The selection of the receiving child and the event acts on that joint description. A claim of simultaneous occupation of several particle types requires their joint occurrence in S.IV.5(ii) and S.V.5(ii). Separate positive marginal weights alone do not establish this claim.

**(e) Recovery of the boundary-window quadratic from the constituents**

The six plaquettes determine a quadratic operator on the three spatial lines before any sector is selected. There is also a separate quadratic operator \(A_{j,c}\) for every retained sector \(c\) of S.IV.2(i). Comparing these two calculations gives a necessary check that the spectral contributions of a window have been accounted for.

Let \(A_{j,\mathrm{all}}\) be the operator of S.IV.3(iii) evaluated on the unprojected samples \(X_{p;rs}^{(j)}\) of b). In the coordinates of one receiving frame this is
\[
A_{j,\mathrm{all}}
=\left.\Pi_{\mathrm{sp}}
\sum_{p}\sum_{r,s\in\Lambda}
\left(
X_{p;rs}^{(j)\dagger}X_{p;rs}^{(j)}
+X_{p;rs}^{(j)}X_{p;rs}^{(j)\dagger}
\right)\Pi_{\mathrm{sp}}\right|_{\mathcal G_j},
\qquad
\mathcal G_j=\operatorname{Ran}\Pi_{\mathrm{sp}} .
\]
Here \(p=(\nu,\xi)\) runs over the six faces \(\nu<\xi\) of this parent. Every term is expressed in the same receiving coordinates as \(\Pi_{\mathrm{sp}}\).

**Theorem — The sector quadratics sum to the quadratic of the full refinement.**
Show that the following equality holds for every admissible parent direction and every choice of receiving child.
\[
\boxed{\displaystyle
\sum_{c\ {\rm retained}} A_{j,c}=A_{j,\mathrm{all}} .}
\]

For each face \(p=(\nu,\xi)\), centrality of \(\mathsf P_c^{(j)}\) in \(\mathcal B_j\) and the reconstruction in b) give
\[
\begin{aligned}
&\sum_{c\ {\rm retained}}
\bigl(\mathsf P_c^{(j)}\circ\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}\bigr)
\circ
\bigl(\mathsf P_c^{(j)}\circ\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}\bigr)^\dagger\\
&\qquad =
\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}
\circ
\bigl(\overline{\mathfrak D}_{\Pi}^{(j)\nu\xi}\bigr)^\dagger .
\end{aligned}
\]
To see why this identity gives both matrix products in the quadratic, let \(T\in B(\mathfrak M_j)\) and write \(T_{ab,rs}=(T[E_{rs}^{\rm win}])_{ab}\) in one orthonormal basis of the window. Summing over the input matrix units gives
\[
\begin{aligned}
\left(\sum_{r,s}T[E_{rs}^{\rm win}]T[E_{rs}^{\rm win}]^\dagger\right)_{ih}
 &=\sum_b(T\circ T^\dagger)_{ib,hb},\\
\left(\sum_{r,s}T[E_{rs}^{\rm win}]^\dagger T[E_{rs}^{\rm win}]\right)_{ih}
 &=\sum_b(T\circ T^\dagger)_{bh,bi}.
\end{aligned}
\]
Both expressions are linear in \(T\circ T^\dagger\). Applying them to the preceding identity, summing the six faces and compressing to \(\mathcal G_j\) proves the theorem. Orthogonality of individual samples in the trace pairing alone would not justify eliminating operator cross terms.

In consequence, for the distinct eigenvalues \(\lambda\) of each \(A_{j,c}\), the spectral multiplicities satisfy
\[
\boxed{\displaystyle
\sum_{c\ {\rm retained}}
\sum_{\lambda\in\operatorname{spec}(A_{j,c})}
\lambda\,\operatorname{rank}\mathbf 1_{\{\lambda\}}(A_{j,c})
=\operatorname{Tr}(A_{j,\mathrm{all}}).}
\]
This is the trace of the preceding operator equality. It counts all sector levels before an event is selected. It does not assert that the spectra add entry by entry or that the positive-weight rows of a single event exhaust those levels.

**A retained sector has at least one positive quadratic level.** For a minimal central projector \(\mathsf P_c^{(j)}\) of S.IV.2(i), show that
\[
\boxed{\displaystyle
 c\text{ is retained}
 \quad\Longleftrightarrow\quad
 A_{j,c}\ne0
 \quad\Longleftrightarrow\quad
 \operatorname{spec}(A_{j,c})\cap(0,\infty)\ne\varnothing .}
\]
If \(A_{j,c}=0\), the sum of squared norms in S.IV.3(iii) forces every selected sample and its adjoint to vanish on \(\mathcal G_j\). Thus each sample is supported on the temporal line on both sides. Each has trace zero, since the sector projector commutes with the face defect and the difference of a unitary conjugation and the identity has trace-zero outputs. A scalar multiple of the rank-one temporal projector has trace zero only when it is zero. The recovery result in b) now excludes the sector. The converse follows from the definition of the quadratic, and positivity proves the last equivalence. This does not exclude a zero level alongside positive levels.

**The four contributions to one spectral level.** A single level can contribute to several children. To identify which contributions belong to that level, let \(\iota_j\) be the isometry of S.V.6(iv)(a) obtained by restricting the closed step to its blank register. Its component on child \(a\), restricted to the spatial space of S.IV.3(iii), is
\[
J_{j,a}
:=\left.(\langle a|\otimes I_4)\iota_j\right|_{\mathcal G_j}
=\left.\mathscr K_a^\dagger\Pi_a V_{k+1}^{(j)}\right|_{\mathcal G_j}.
\]
The factor \(\mathscr K_a^\dagger\) expresses the component in the receiving coordinates of child \(a\). The parent coordinates of a) omit this final coordinate change. Orthogonality and completeness of the four Pauli lines give
\[
\sum_{a\in\Lambda}J_{j,a}^\dagger J_{j,a}=I_{\mathcal G_j}.
\]

For a distinct eigenvalue \(\lambda\) of \(A_{j,c}\), let \(\mathsf P_{j,c,\lambda}^{\mathrm{sp}}\) be the projector onto its whole eigenspace, as in S.IV.3(vii). The \((a,b)\) block of this projector in the complete dilation is
\[
J_{j,a}\mathsf P_{j,c,\lambda}^{\mathrm{sp}}J_{j,b}^\dagger .
\]
Show that for every positive operator \(\rho\) on \(\mathcal G_j\) the four diagonal contributions to its spectral weight satisfy
\[
\boxed{\displaystyle
\sum_{a\in\Lambda}
\operatorname{Tr}\!\left(
J_{j,a}\mathsf P_{j,c,\lambda}^{\mathrm{sp}}\rho
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}J_{j,a}^\dagger
\right)
=\mathbb N_{j,c,\lambda}(\rho).}
\]
Trace cyclicity inserts the displayed sum of \(J_{j,a}^\dagger J_{j,a}\) between the spectral projections. Their idempotence then gives the weight of S.IV.3(vii). For an event comparison, \(\rho\) is the corresponding weighted block of the density operator specified there. The four terms divide the weight of one level among the children. If several terms are positive, interpreting each term as a separate particle would count the same level several times.

**(f) Which distinctions are lost by retaining only the signature multiplicities?**

The values \(f_p^{(j)}(a)\) measure how the plaquette acts on the temporal projector \(\Pi_t\). The sector decomposition uses its action on all of \(\mathfrak M_j\). The distinction persists even when every \(f_p^{(j)}(a)\) and both quadratic observables are known.

**Theorem — Identical branch values can give different constituent sectors and different quadratic spectra.**

Show that there are admissible parent directions for which all six functions \(f_p^{(j)}\) of S.IV.4(vi), both quadratic observables of S.IV.1(vi) for each face, the bimodule \(\mathcal E_j\), and the total quadratic \(A_{j,\mathrm{all}}\) agree, while the numbers of retained sectors of S.IV.2(i) differ. Even at a fixed number of retained sectors, their quadratic spectra can vary continuously.

**Proof.** The arbitrary-direction result of S.II.2(iii) and S.IV.0 allows the assertion to be tested on a family of unitary directions on \(B(\mathbb C^2)\). Put
\[
Q_{z,\pm}=\tfrac12(I_2\pm\sigma_z),\qquad
S(\phi)=\cos\phi\,\sigma_x+\sin\phi\,\sigma_y.
\]
For \(0<\theta\leq\pi/2\) consider the parent direction
\[
V_{k+1}^{(j)}(\theta)[u]
=S(\theta/4)\,uQ_{z,+}
+S((\pi-\theta)/4)\,uQ_{z,-}.
\]
The two terms act on orthogonal column spaces. On each space the left multiplier is a self-adjoint unitary, so the displayed operator is a self-adjoint unitary on the whole window.

Conjugation by \(\mathscr K_x\) negates each angle, and conjugation by \(\mathscr K_z\) negates the whole operator. Thus \(U_\Pi^{(j,z)}=-U_\Pi^{(j,t)}\) and \(U_\Pi^{(j,y)}=-U_\Pi^{(j,x)}\). Since \(S(\phi)S(-\phi)=\exp(-2i\phi\sigma_z)\), the six implementing unitaries of S.II.3(ii) satisfy
\[
\begin{aligned}
 W_\Pi^{(j)tx}=W_\Pi^{(j)ty}&=W(\theta),\\
 W_\Pi^{(j)xz}=W_\Pi^{(j)yz}&=W(\theta)^\dagger,\\
 W_\Pi^{(j)tz}=W_\Pi^{(j)xy}&=I_4.
\end{aligned}
\]
In the ordered matrix-unit basis \(E_{00},E_{01},E_{10},E_{11}\) of \(B(\mathbb C^2)\), the diagonal of \(W(\theta)\) is
\[
(w_0,w_1,w_2,w_3)
=(e^{-i\theta},-e^{i\theta},e^{i\theta},-e^{-i\theta}).
\]
In particular \(W(\theta)[I_2]=e^{-i\theta}\sigma_z\), and its adjoint sends \(I_2\) to \(e^{i\theta}\sigma_z\). In the order \(t,x,y,z\), the branch values of S.IV.4(vi) are therefore
\[
(f_p^{(j)}(a))_{a\in\Lambda}=
\begin{cases}
(1,0,0,0),&p=tz,xy,\\
(0,0,0,1),&p=tx,ty,xz,yz .
\end{cases}
\]
These values are independent of \(\theta\), including the value at whichever child is taken as the local frame.

For a face with implementing unitary \(D\), expansion of the two matrix-unit sums in S.IV.1(vi) gives the same operator on the two copies of the window,
\[
8I_4-\overline{\operatorname{Tr}D}\,D
      -(\operatorname{Tr}D)D^\dagger .
\]
Indeed, the two square terms each contribute \(4I_4\), and the cross terms use
\(\sum_{i,h}E_{ih}^{\rm win}T E_{hi}^{\rm win}=(\operatorname{Tr}T)I_4\).
Since \(\operatorname{Tr}W(\theta)=0\), each of the four nonidentity faces gives \(8I_4\) and the other two give zero. Each complete quadratic resolution has only the identity projector, and \(A_{j,\mathrm{all}}=64I_{\mathcal G_j}\).

The distinction between the parents is in the action on **all** the window matrix units. The algebra of S.IV.2(i) now reduces to
\[
\mathcal B_j=C^*(\overline{W(\theta)}),\qquad
\overline{W(\theta)}[E_{ih}^{\rm win}]
=w_i\overline{w_h}\,E_{ih}^{\rm win}.
\]
As this algebra is generated by one unitary, its minimal central projectors are the spectral projectors for the distinct ratios \(\gamma=w_i\overline{w_h}\). The sector for \(\gamma=1\) gives zero on every defect. Every other ratio gives a retained sector. On its matrix units the four nonzero face defects have coefficients \(\gamma-1\) or \(\overline{\gamma}-1\). Hence the operator before spatial compression in S.IV.3(iii) is
\[
4|\gamma-1|^2
\sum_{i,h:\,w_i\overline{w_h}=\gamma}
(E_{ii}^{\rm win}+E_{hh}^{\rm win}).
\]
The ratio \(\gamma\) is fixed by this plaquette action.

The following table gives **every retained central sector in this family**. The last column gives the scalar by which \(A_{j,c}\) acts on the three-dimensional spatial space. Every displayed level has spectral multiplicity three.

| Range of the parent parameter | Eigenvalue of the plaquette action | Sector rank | Quadratic level before event selection |
|---|---|---:|---:|
| \(0<\theta<\pi/2,\ \theta\ne\pi/4\) | \(-1\) | 4 | \(32\) |
| Same range | \(e^{2i\theta}\) | 2 | \(16\sin^2\theta\) |
| Same range | \(e^{-2i\theta}\) | 2 | \(16\sin^2\theta\) |
| Same range | \(-e^{2i\theta}\) | 2 | \(16\cos^2\theta\) |
| Same range | \(-e^{-2i\theta}\) | 2 | \(16\cos^2\theta\) |
| \(\theta=\pi/4\) | \(-1\) | 4 | \(32\) |
| \(\theta=\pi/4\) | \(i\) | 4 | \(16\) |
| \(\theta=\pi/4\) | \(-i\) | 4 | \(16\) |
| \(\theta=\pi/2\) | \(-1\) | 8 | \(64\) |

For \(0<\theta<\pi/2\) the four entries \(w_i\) are distinct and occur in two opposite pairs. The ratio \(-1\) uses both orders of each opposite pair. Each other nontrivial ratio uses two ordered pairs, with each index occurring once, until two ratios coincide. At \(\pi/4\) the coincident ratios combine into the two eigenspaces for \(i\) and \(-i\). At \(\pi/2\) there are two distinct entries, each repeated twice, and the eight ordered pairs between them give \(-1\). This proves the table by the displayed matrix-unit sum.

In particular, throughout \(0<\theta<\pi/2\) the implementing algebra \(\mathfrak A_j\) has four scalar blocks and S.IV.1(v) gives \(\mathcal E_j=\mathfrak M_j\). The choice \(\theta=\pi/4\) gives three retained sectors, whereas \(0<\theta<\pi/4\) gives five with a strictly increasing smallest quadratic level. In each case the sum in e) is \(64I_{\mathcal G_j}\).

Thus even the complete branch values and the total quadratic leave distinctions that the plaquette action on \(\mathfrak M_j\) detects. The table proves this assertion about the sector decomposition. A rest-mass row still requires the represented type, spectral weight and event comparison of d).

**(g) Which constituents occur together at the event?**

Two distinct orthogonal types on the same factor have projectors with zero product. On distinct factors their projectors can have a nonzero product. The joint weight tests whether the state contributes to this common range at the event.

First consider the one-step comparison \(j\to j'=(j,\mu)\). In S.V.5(i) this is \(L=1\), so the only suffix \(\eta\in\Lambda^0\) is empty and \(\ell_\eta=j'\). The four child contributions of b) have all been used to obtain the window decomposition. For the event comparison in \(j'\) there is one selected history. The number \(m_\eta\) of represented occurrences in that history is the number of factors in its actual inclusion \(\Phi_{+,\eta}\) of S.IV.5(ii) and S.V.5(ii).

For \(n\) specified factors within a history with \(m_\eta\geq n\), the identity acts on the other \(m_\eta-n\) factors. The same calculation applies when the event is evaluated over a longer horizon \(L\geq1\). The completed history then has the form \(\ell_\eta=(j',\eta)\), with \(\eta\in\Lambda^{L-1}\). For \(M\subseteq\mathbb R^4_{|j'}\), let \(f_M(\eta)\) be one when \(x_{\ell_\eta|j'}\in M\) and zero otherwise, as in S.V.5(i). The event at zero distance from the local frame \(j'\) uses \(M=\{0\}\). The outgoing joint density operator is \(\boldsymbol\rho_+=\boldsymbol\rho_{L-1|j'}\) of S.V.5(i).

For an ordered list \(\mathbf c=(c_1,\ldots,c_{m_\eta})\) of the represented defect types in \(\ell_\eta\), the joint projector of S.V.5(ii) is
\[
\mathsf P_{+,(\eta,\mathbf c)}
=\Phi_{+,\eta}\circ
\left(\bigotimes_{r=1}^{m_\eta}
\mathsf P_{c_r,+}^{\mathrm{rec}}(\ell_\eta)\right)
\circ\Phi_{+,\eta}^\dagger.
\]
Its weight in \(M\) is
\[
\boxed{\displaystyle
f_M(\eta)\operatorname{Tr}\!\left(
\boldsymbol\rho_+\circ\mathsf P_{+,(\eta,\mathbf c)}
\right).}
\]
The inclusion already contains the history projection, so the event selection on this range acts by the scalar \(f_M(\eta)\). This is why the formula uses one common suffix for all the factors.

**Theorem — A joint particle count has positive weight precisely when one compatible assignment supplies it.**

Fix the types to be compared using the identifications of S.IV.5(ii). Let \(\boldsymbol n=(n_c)_c\) be their prescribed nonnegative integer counts. For a complete label \(\xi\in\Xi_+\) of S.V.5(ii) the count of type \(c\) at \(M\) is
\[
n_{+,c}(\xi;M)=
\begin{cases}
f_M(\eta)\displaystyle\sum_{r=1}^{m_\eta}\delta_{c,c_r},
   &\xi=(\eta,\mathbf c),\\
0,&\xi=\perp .
\end{cases}
\]
A type absent from a history has count zero. Where types have not been identified between histories, the calculation is made separately in each history.

Show that the joint spectral projector of the regional count operators \(\mathsf N_{+,c}(M)\) of S.V.5(ii) is
\[
\boxed{\displaystyle
\mathsf J_{\boldsymbol n}(M)
=\prod_c\mathbf 1_{\{n_c\}}\!\left(\mathsf N_{+,c}(M)\right)
=\sum_{\substack{\xi\in\Xi_+\\
 n_{+,c}(\xi;M)=n_c\ \text{for every }c}}\mathsf P_{+,\xi}.}
\]
For \(\boldsymbol n\ne0\) show, in particular, that
\[
\begin{aligned}
&\operatorname{Tr}\!\left(\boldsymbol\rho_+
  \circ\mathsf J_{\boldsymbol n}(M)\right)>0\\
&\quad\Longleftrightarrow\quad
\text{there exist }\eta,\mathbf c\text{ such that}\\
&\qquad x_{\ell_\eta|j'}\in M,\qquad
\sum_{r=1}^{m_\eta}\delta_{c,c_r}=n_c
 \ \text{for every }c,\qquad
\operatorname{Tr}\!\left(\boldsymbol\rho_+
  \circ\mathsf P_{+,(\eta,\mathbf c)}\right)>0 .
\end{aligned}
\]
Every count operator is diagonal in the complete resolution of S.V.5(ii). Multiplication of its spectral projectors retains exactly the labels giving all the required counts. The trace of each summand against \(\boldsymbol\rho_+\) is nonnegative, since it is the trace of a positive compression. The finite sum is positive precisely when one summand is positive. For the zero count, the complement and the histories outside \(M\) also contribute to the displayed projector.

The sum groups ordered assignments by their counts. To resolve the irreducible types within one assignment, let
\[
\mathsf Z_{+,\eta,d}=
\Phi_{+,\eta}\circ\mathsf Z_{\ell_\eta,d}^{(m_\eta)}
\circ\Phi_{+,\eta}^{\dagger}
\]
be the occurrence representation of the type projector of S.IV.4(ii). The common action of S.IV.4(i) preserves the ordered tensor product for \(\mathbf c\). Its orthogonal projector therefore belongs to the commutant of that action. Centrality of the type projector in that commutant gives
\[
\mathsf Z_{+,\eta,d}\circ\mathsf P_{+,(\eta,\mathbf c)}
=\mathsf P_{+,(\eta,\mathbf c)}\circ\mathsf Z_{+,\eta,d}.
\]
In consequence, the contribution of this assignment to type \(d\) is positive precisely when
\[
f_M(\eta)\operatorname{Tr}\!\left(
\boldsymbol\rho_+\circ\mathsf Z_{+,\eta,d}\circ
\mathsf P_{+,(\eta,\mathbf c)}\right)>0.
\]
Summing over \(d\) recovers the weight of the assignment. A type is composite in the sense of S.IV.4(ii) when its least tensor grade is at least two. The type-selected samples of S.IV.4(iii) and the matched event comparison of S.IV.4(v)(iii) determine its levels. For a selected subset of \(n\) occurrences, the type projector acts on the indicated \(n\) factors in their order, tensored with the identity on the other factors. Summation over the omitted sector labels gives this identity by S.V.5(ii). The count alone cannot specify the irreducible type or its mass.

**(h) When two boundary windows give the same description**

The comparison of S.IV.0(ii) uses one unitary \(F\) to match all four Pauli lines and all four child windows. This requirement gives a finite way to decide whether two ordered descriptions agree. It prevents a separate change of basis for each plaquette or each constituent.

First express the two descriptions in their respective receiving coordinates of S.IV.0 (“The receiving boundary coordinates of a realized branch”). For a proposed correspondence of the four labels, match the temporal lines and relabel the three siblings together, carrying all face orientations as in S.II.3(ii). In each description \(s=1,2\), let \(\widehat e_{i,s}\) denote the unit Pauli vector spanning the corresponding line \(\Pi_{i,s}\), with normalization as in S.V.6(iv)(a). Write
\[
u_{s,a;ih}
=(\widehat e_{i,s}\mid U_{\Pi,s}^{(j,a)}\widehat e_{h,s}),
\qquad a,i,h\in\Lambda.
\]

**Theorem — A common comparison of the four windows.**
Show that the two ordered descriptions admit the unitary and phases of S.IV.0(ii) precisely when the following conditions hold.

1. For every \(a,i,h\), the moduli \(|u_{1,a;ih}|\) and \(|u_{2,a;ih}|\) agree. In particular the entries have the same support.
2. On that support there are four phases \(z_a\) and four phases \(d_i\) in \(U(1)\) such that
\[
\boxed{\displaystyle
\frac{u_{2,a;ih}}{u_{1,a;ih}}=z_a d_i\overline{d_h}
\quad\text{on every nonzero entry}.}
\]

Indeed, matching a pair of rank-one projectors requires \(F\widehat e_{i,1}=d_i\widehat e_{i,2}\). Substitution in \(U_{\Pi,2}^{(j,a)}=z_a F U_{\Pi,1}^{(j,a)}F^\dagger\) gives both conditions. Conversely, the four \(d_i\) define a unitary on the ordered bases, and the entry equations give all four required operator equalities.

The second condition has a finite test. Form the integer matrix with one row for each nonzero entry \((a,i,h)\). Its first four columns contain the exponent of each \(z_b\), namely \(\delta_{ab}\), and its last four contain the exponent of each \(d_b\), namely \(\delta_{ib}-\delta_{hb}\). For each vector \(m\) in an integer basis of the kernel of the transpose, the required equality is
\[
\prod_{(a,i,h):\,u_{1,a;ih}\ne0}
\left(\frac{u_{2,a;ih}}{u_{1,a;ih}}\right)^{m_{a,ih}}=1 .
\]
To prove sufficiency, reduce the integer matrix to Smith normal form. The invertible integer row and column operations give invertible products of phases on the two sides of the equations. A nonzero diagonal entry \(d\) requires a \(d\)-th root of a phase, which always exists in \(U(1)\). The remaining zero rows require exactly the kernel equalities above.

Under this comparison the phases \(z_a\) cancel from the six plaquettes. The common \(\overline F\) transports the corner projectors and the six defect actions by S.IV.0 (“Covariance of the derived plaquettes and defects”). It therefore carries their generated algebra, its minimal central projectors, and the projected samples of b) to the corresponding ones in the second description. In particular, when the input matrix units are also transported, the corresponding blocks satisfy
\[
X_{ab,c';p;rs,2}^{(j)}
=\overline F[X_{ab,c;p;rs,1}^{(j)}],
\qquad
\mathsf P_{c',2}^{(j)}
=\overline F\circ\mathsf P_{c,1}^{(j)}
                 \circ\overline F^\dagger .
\]
The quadratic spectra and multiplicities of e) are preserved. Thus the strictly varying smallest level in f) distinguishes continuously many inequivalent boundary windows under this comparison.

**The entries belonging to a single refinement.** Each boundary-window entry retains the temporal branch \(\mu\), the four child actions under this common comparison, the defect bimodule, and the families in b) for all retained central projectors. For each family, the ordered corner ranks of c), the spectral levels of e), and the four contributions to each level are attached to that entry. If \(\mathcal E_j=0\), the four children still occur in this refinement. The list of retained sectors is empty by S.IV.1(ii) and S.IV.2(i). The arrays recover the full defect actions by b). The comparison just proved identifies exactly the changes of ordered boundary coordinates allowed by S.IV.0(ii).

For an individual contribution use the represented data and event weight of (d). For several occurrences use the joint test of (g). For a specified composite type also apply the type projection of S.IV.4(v)(iii). A comparison of contributions must carry all the data of S.IV.4(v)(ii) together. Inequivalence of the whole windows alone does not decide whether two contributions are equivalent.

**Mass and coupling entries.** The spectral mass is \(m=\sqrt{\lambda}\) by S.IV.3(vi). The occurrence contributes at the receiving event when the corresponding weight in S.IV.3(vii) is nonzero. Its momentum in the common event basis uses the temporal direction in that basis. The rest comparison for that occurrence uses its own temporal basis.

For each represented symmetry direction, identify the matched unitary variation of S.IV.5(vi) and S.V.6(iv)(d–e). Let \(B_3=H_{\mathrm{left}}\), \(B_2=H_{\mathrm{right}}\), \(B_1=H_{\mathrm{relative}}\) on the complete rectangular sector where these terms are defined. Record the direction, its normalization and the residual \(B_i-g_iH_i\) with any reported coefficient. The only candidate scalar on a prescribed nonzero Hermitian direction \(H_i\) is
\[
g_i=\frac{\operatorname{Tr}(H_i B_i)}{\operatorname{Tr}(H_i^2)} .
\]
It is a scalar coupling of that factor precisely when \(B_i-g_iH_i=0\) for every prescribed direction with the same value of \(g_i\). A zero direction requires \(B_i=0\) and supplies no value. Thus a multiplicity or an eigenvalue cannot by itself supply a scalar coupling.

#### (ix) Charge constraints on the branch decomposition of a boundary window

One boundary window gives four children. An operator on that window has two branch indices, one for its row and one for its column. We shall see how conditioning on one child distinguishes a row, how the spectrum of a plaquette operator can pair the columns, and which distinctions the neutral commutant preserves.

**(a) Resolving the row and column branches by Pauli conjugation**

Let \(j=(j_1,\ldots,j_k)\in\Lambda^k\) be the path sequence of the local frame, where \(\Lambda=\{t,x,y,z\}\). The four children are \((j,a)\), \(a\in\Lambda\). As in S.IV.4(i), use one \(U_{\rm win}\in U(4)\) in the aligned parent coordinates. Here \(U_{\rm win}\) denotes the unitary on the new boundary factor of S.II.2(iii), written \(V_{k+1}^{(j)}\) there.

Let \(\sigma_t:=I_2\) and let \(\sigma_x,\sigma_y,\sigma_z\) be the Pauli matrices. The \(2\times2\) matrices \(\widehat\sigma_a:=\sigma_a/\sqrt2\) form an orthonormal basis of \(B(\mathbb C^2)\). With the inner product \((u|v):=\operatorname{Tr}(u^\dagger v)\), the four \(4\times4\) branch projectors are
\[
 \Pi_a:=|\widehat\sigma_a)(\widehat\sigma_a| .
\]
For a \(4\times4\) window operator \(X\in\mathfrak M_j=B(B(\mathbb C^2))\), write \(\overline U_{\rm win}[X]:=U_{\rm win}XU_{\rm win}^\dagger\). The part in row \(a\) and column \(b\) of the dilation of S.IV.4(viii)(a) is
\[
 \boxed{\Pi_a\overline U_{\rm win}[X]\Pi_b}.
\]

Recall that the barred Pauli matrices act on \(2\times2\) matrices by \(\overline\sigma_a[u]=\sigma_a u\sigma_a^\dagger\). The phase in the Pauli product disappears in the conjugation. In particular,
\[
 \overline\sigma_x\circ\overline\sigma_z
 =\overline\sigma_z\circ\overline\sigma_x
 =\overline\sigma_y .
\]
Commutation and anticommutation give the following signs.

| | \(\widehat\sigma_t\) | \(\widehat\sigma_x\) | \(\widehat\sigma_y\) | \(\widehat\sigma_z\) |
|---|---|---|---|---|
| \(\overline\sigma_t\) | 1 | 1 | 1 | 1 |
| \(\overline\sigma_x\) | 1 | 1 | −1 | −1 |
| \(\overline\sigma_y\) | 1 | −1 | 1 | −1 |
| \(\overline\sigma_z\) | 1 | −1 | −1 | 1 |

For instance, the signs in rows \(x,z\) are \((+,+),(+,-),(-,-),(-,+)\) in column order. Any two distinct nonidentity rows distinguish all four columns. Left multiplication by \(\overline\sigma_x,\overline\sigma_z\) resolves the row branch and right multiplication by these two operators resolves the column branch. These four actions commute.

**(b) Row and column projections from branch conditioning and the plaquette spectrum**

Conditioning on the child \(j'=(j,\mu)\) identifies the branch \(\mu\) that the local frame \(j'\) takes as temporal. To separate its row from the three sibling rows, we use the projector onto the range of the Bures polar step \(T_t^{(j,\mu;W)}\) of S.III.3(i). This projector, called the final support of the step, is \(\Pi_t\) in the coordinates of \(j'\) and \(\Pi_\mu\) in the parent coordinates of (a). Indeed, the unitary \(u\mapsto\sigma_\nu\sigma_\mu^\dagger u\) on \(B(\mathbb C^2)\) carries \(\widehat\sigma_\mu\) to \(\widehat\sigma_\nu\). Taking \(\nu=t\) expresses the conditioned branch in the child coordinates. We therefore write \(P:=\Pi_\mu\) for the row projector and \(I_4-P\) for the projector onto the three siblings.

We now determine a second direction from the plaquette operators. Fix a plaquette operator whose quadratic observable in S.IV.1(vi) has two distinct eigenvalues. By S.IV.4(i) its left and right quadratic observables have the same two rank-two spectral projectors \(P_A,P_B\). Put
\[
 Z:=P_B-P_A .
\]
Then \(Z=Z^\dagger\) and \(Z^2=I_4\). Consider the case \(PZP=0\), in which \(\widehat\sigma_\mu\) has equal squared projection lengths in the two eigenspaces.

**Theorem — The conditioned branch generates a two-dimensional invariant subspace of the plaquette quadratic.** The least \(Z\)-invariant subspace containing \(\widehat\sigma_\mu\) has projector
\[
 \boxed{R:=P+ZPZ=2(P_A P P_A+P_B P P_B).}
\]

**Proof.** The vectors \(\widehat\sigma_\mu\) and \(Z\widehat\sigma_\mu\) are orthogonal unit vectors. The operator \(Z\) interchanges them. Their span is therefore the required subspace. Expanding \(P=(P_A+P_B)P(P_A+P_B)\) gives the second equality.

Use \(P\) to group the rows of \(X\) and \(R\) to group its columns. The four blocks in the parent coordinates are
\[
 \boxed{\begin{pmatrix}
 PXR & PX(I_4-R)\\
 (I_4-P)XR & (I_4-P)X(I_4-R)
 \end{pmatrix}.}
\]
Their sum is \(X\). Any two blocks are Hilbert–Schmidt orthogonal because either their row projectors or their column projectors are orthogonal. Their complex dimensions are
\[
 \begin{pmatrix}1\cdot2&1\cdot2\\3\cdot2&3\cdot2\end{pmatrix}
 =\begin{pmatrix}2&2\\6&6\end{pmatrix}.
\]
Applying the formula in (a) to each block gives its contribution to all sixteen entries of the dilation.

**(c) Unitary correspondence between the column pairs within each block**

We can also arrange the columns so that the first two correspond to the last two under \(Z\). To do so, take a unit vector from each of the two eigenspaces of \(Z\) perpendicular to the range of \(R\). Let \(f\) be their sum divided by \(\sqrt2\). Then \(f\) and \(Zf\) are orthogonal. The four vectors in the order
\[
 \widehat\sigma_\mu,\quad f,\quad Z\widehat\sigma_\mu,\quad Zf
\]
form an orthonormal basis. We use this order for the columns of \(X\). Let \(D:=P+|f)(f|\) project onto the first pair. We have
\[
 ZDZ=I_4-D,\qquad DR=RD=P .
\]
The choice of \(f\) allows different \(D\). The projector \(R\) was determined in (b) before making that choice.

To see the column order explicitly, consider the special form \(Z[u]=u\sigma_z\) on \(2\times2\) matrices. With \(\mu=t\) we may take \(f=\widehat\sigma_y\). The sign table gives
\[
 D=\tfrac12(I_4+\overline\sigma_y),\qquad
 R=\tfrac12(I_4+\overline\sigma_z).
\]
In this case the columns are Pauli branches up to phase.

| Column | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| Projector | \(DR\) | \(D(I_4-R)\) | \((I_4-D)R\) | \((I_4-D)(I_4-R)\) |
| Branch in the example | \(t\) | \(y\) | \(z\) | \(x\) |

**Theorem — Recovery of the plaquette eigenspace contributions from the two column pairs.** Let
\[
 \boxed{\Phi:=DZ(I_4-D).}
\]
The operator \(\Phi\) maps the third and fourth basis vectors to the first and second, respectively, preserving the distinction between \(R\) and \(I_4-R\). Comparing the two pairs of columns on the range of \(D\) gives
\[
 \boxed{\begin{aligned}
 XD&=XP_BD+XP_AD,\\
 X(I_4-D)\Phi^\dagger&=XP_BD-XP_AD .
 \end{aligned}}
\]

**Proof.** Since \(Z\) exchanges the two planes, \(\Phi=DZ\) and \(\Phi^\dagger=ZD\). Hence \(\Phi^\dagger\Phi=I_4-D\) and \(\Phi\Phi^\dagger=D\). Both \(D\) and \(Z\) commute with \(R\), so \(\Phi R=R\Phi\). Substitution of \(I_4=P_B+P_A\) and \(Z=P_B-P_A\) gives the two equations.

Adding the two equations recovers \(2XP_BD\). Subtracting the second from the first recovers \(2XP_AD\). Since \(P_BZ=P_B\) and \(P_AZ=-P_A\), the full contributions are \(XP_B=XP_BD(I_4+\Phi)\) and \(XP_A=XP_AD(I_4-\Phi)\).

**(d) Determinants of the three sibling rows and their relation to the conditioned row**

Write the matrix of \(X\) with the conditioned branch first in the row basis and the columns in the order of (c). Let \(s_i\) be the first entry of column \(i\) and let \(v_i\in\mathbb C^3\) contain its three sibling entries. In block form the matrix is
\[
 M=\begin{pmatrix}
 s_1&s_2&s_3&s_4\\
 v_1&v_2&v_3&v_4
 \end{pmatrix}.
\]
Two of the minors in the first-row expansion of \(\det M\) contain the first pair of columns. They are invariant under determinant-one changes of basis on those two columns and on the three sibling rows.

**Theorem — Two sibling minors of a unitary window determine the last two entries of its conditioned row up to the determinant phase.** If \(M\) is unitary, then
\[
 \boxed{\begin{aligned}
 \det[v_1,v_2,v_3]&=-\det(M)\,\overline{s_4},\\
 \det[v_1,v_2,v_4]&=\phantom{-}\det(M)\,\overline{s_3}.
 \end{aligned}}
\]

**Proof.** Deleting the first row and column four or three gives the indicated minors with cofactor signs minus and plus. Apply \(\operatorname{adj}(M)=\det(M)M^\dagger\).

For arbitrary \(X\), both minors vanish if either \(XP_A=0\) or \(XP_B=0\), since \(X\) then has rank at most two. A nonzero minor therefore requires contributions from both eigenspaces.

**(e) Charge as a weight of the neutral symmetry action**

The neutral record observables of S.IV.2(iv) have the form \(d_tP+d_{\rm sp}(I_4-P)\). Their unitary commutant acts by \(U(1)\times U(3)\) on the conditioned branch and its three siblings. The charge calculation of S.IV.4(i) also requires commutation with the spectral corner projectors and the six plaquette conjugations. These generate the algebra \(\mathcal B_j\) of S.IV.2(i).

Let \(G_Y\) be a phase circle in the centre of the common represented symmetry group \(K_j\) of S.IV.4(i). A nonzero represented component \(X\) has weight \(m\) when \(G_Y(u)[X]=u^m X\) for every \(u\in U(1)\), as in S.IV.4(v)(i).

**Theorem — Equality of the charge weights on conditioned and sibling blocks with common column support.** Every \(G\) in the commutant \(\mathcal B_j'\) satisfies
\[
 G[ZX]=ZG[X],\qquad G[XZ]=G[X]Z .
\]
In particular, a phase action of this commutant having one weight on each entire block of (b) has at most two distinct weights. The upper and lower blocks in each column of the block array have equal weights.

**Proof.** Summing the spectral corner projectors of S.IV.1(vi) over their right index gives left multiplication by \(P_A\) and \(P_B\). Subtracting gives left multiplication by \(Z\). Summing over the left index gives the corresponding right actions. Thus both multiplications by \(Z\) belong to \(\mathcal B_j\), which proves the commutation identities.

Take a nonzero \(X=PXR\). Then \(ZX\) lies in the lower block \((I_4-P)\mathfrak M_jR\) because \(PZP=0\). If a phase \(G\in\mathcal B_j'\) acts on the upper block by \(u^m\), the first identity gives \(G[ZX]=u^m ZX\). Since \(Z^2=I_4\), \(ZX\ne0\). The two scalar actions therefore agree for every \(u\), and their integer weights coincide. Replacing \(R\) by \(I_4-R\) gives the other equality.

This conclusion concerns an action by scalars on the four full blocks of the window. A represented component of S.IV.4(viii)(d) can occupy a smaller subspace. Its weight must be computed from the action on that subspace.

**Definition — Lepton and quark charges.** Use the subscript \(L\) for the first two column directions, which span the range of \(D\), and the subscript \(R\) for the last two, which span the range of \(I_4-D\). The projector \(R\) of (b) groups the directions differently. Its range contains directions 1 and 3, and its kernel contains directions 2 and 4. Number the three sibling rows by \(i=1,2,3\). We define the labels \(\nu,e,u,d\) by their positions in the matrix of (d),
\[
 M=\begin{pmatrix}
 \nu_L & e_L & \nu_R & e_R\\
 u_L^1 & d_L^1 & u_R^1 & d_R^1\\
 u_L^2 & d_L^2 & u_R^2 & d_R^2\\
 u_L^3 & d_L^3 & u_R^3 & d_R^3
 \end{pmatrix}.
\]
Thus \(u_L\), for example, denotes the vector \(v_1\) of the three sibling entries in the first column. The subscripts record the two planes exchanged by \(Z\). In the example of (c) the column order is \(t,y,z,x\), up to phase.

The following table compares two assignments. The symbols \(m_1,m_2\) record the equalities required by the theorem when the phase acts by a scalar on each full block. Further commutation conditions may constrain their values. The charges in the last column identify the labels \(\nu,e,u,d\) with those of the neutrino, electron, up quark and down quark, respectively.

| Block | Complex dimension | Entries | Weight on a full block | Charge for comparison |
|---|---:|---|---:|---:|
| \(PXR\) | 2 | \(\nu_L,\nu_R\) | \(m_1\) | \(0\) |
| \(PX(I_4-R)\) | 2 | \(e_L,e_R\) | \(m_2\) | \(-1\) |
| \((I_4-P)XR\) | 6 | \(u_L,u_R\) | \(m_1\) | \(2/3\) |
| \((I_4-P)X(I_4-R)\) | 6 | \(d_L,d_R\) | \(m_2\) | \(-1/3\) |

No common choice of units makes these columns agree. For example, the comparison assigns \(0\) to \(X=PXR\) and \(2/3\) to \(ZX\) for nonzero \(X\). The commutant requires equality. Equivalently, multiplying each block by the number in the last column and summing gives the comparison map
\[
 X\longmapsto XR-\tfrac13 X-\tfrac23 PX ,
\]
which fails to commute with left multiplication by \(Z\). A charge assignment on the represented sectors must therefore be checked there, as in S.IV.4(viii)(d).

This form suggests an analogy with a Higgs coupling. The map \(\Phi\) of (c) carries column directions \(3,4\) to \(1,2\), respectively, and \(\Phi^\dagger\) carries them back. Each pair has one comparison charge in a given row. This establishes the pairing. Identifying a field that induces it would require a further construction.

With these labels the two identities of (d) for unitary \(M\) read
\[
 \begin{aligned}
 \det[u_L,d_L,u_R]&=-\det(M)\,\overline{e_R},\\
 \det[u_L,d_L,d_R]&=\phantom{-}\det(M)\,\overline{\nu_R}.
 \end{aligned}
\]
The abbreviations \(uud\) and \(udd\) count the column labels in these determinants. Whether the three constituents occur together is the distinct question answered by the joint weight in S.IV.4(viii)(g).

#### (x) Reproducing the Koide relation in the spectrum of one boundary window

The Koide relation for the electron, muon and tau compares the sum of their masses with the square of the sum of their square roots. It assigns the quotient the value \(2/3\). In the notation of S.IV.3(vi) it reads
\[
 \boxed{K(m_1,m_2,m_3):=
 \frac{m_1+m_2+m_3}{(\sqrt{m_1}+\sqrt{m_2}+\sqrt{m_3})^2}
 =\frac23.}
\]

Multiplying all three masses by a common positive number leaves \(K\) unchanged. The relation therefore tests mass ratios.

In (ix) the label \(e\) identifies entries in a matrix. The three numbers in the Koide relation have a different origin. Once we condition on a child, the three sibling branches span the spatial subspace of that frame. Each retained sector supplies a positive operator on this three-dimensional space. Its three eigenvalues \(\lambda_i\) give \(m_i=\sqrt{\lambda_i}\). We can therefore ask whether the plaquette operators of a single \(U_{\rm win}\) can produce a triple satisfying the relation exactly.

We shall construct such windows and see how much the relation determines. Two sectors of each window share their spatial eigenvectors. On each eigenvector the two eigenvalues add to a common number. This lets us solve for one triple and read off the other. The first triple can have quotient \(2/3\) for a continuous range of mass ratios. The second then has a smaller quotient.

This is a local existence result. We give the construction in (a)–(e) and test its compatibility with the event geometry in (f). That test excludes this particular family from the compact realization. The calculation therefore establishes a spectral relation without identifying the three levels with observed particles.

**(a) How one sector gives three spectral levels**

Let \(j\) be the path sequence of the parent and \(j'=(j,\mu)\) that of the child. Recall from (ix)(a) that the four normalized Pauli matrices \(\widehat\sigma_a=\sigma_a/\sqrt2\), \(a\in\Lambda=\{t,x,y,z\}\), form an orthonormal basis of the window space \(\mathcal H_{\rm win}=B(\mathbb C^2)\). Each ordered pair of branches gives a \(4\times4\) operator
\[
 E_{\alpha\beta}^{\rm win}:=|\widehat\sigma_\alpha)(\widehat\sigma_\beta|,\qquad
 \alpha,\beta\in\Lambda .
\]
These sixteen operators form an orthonormal basis of \(\mathfrak M_j=B(\mathcal H_{\rm win})\).

Let \(c\) be a retained sector with orthogonal projector \(\mathsf P_c\) as in S.IV.4(viii)(b). For \(p=(a,b)\), \(a<b\) in the order \(t,x,y,z\), let \(W_p\) be the plaquette operator defined in S.IV.0 under “Covariance of the derived plaquettes and defects”. The part of the defect in sector \(c\) is
\[
 X_{c;p;\alpha\beta}:=\mathsf P_c\big[
 W_p E_{\alpha\beta}^{\rm win} W_p^\dagger-E_{\alpha\beta}^{\rm win}\big] .
\]
Each such matrix acts on a window vector \(v\) in two ways in the quadratic of S.IV.3(iii). We add the squared lengths of \(X_{c;p;\alpha\beta}v\) and \(X_{c;p;\alpha\beta}^\dagger v\). Summing over all six plaquette operators and all sixteen ordered pairs gives the positive \(4\times4\) operator
\[
 H_c:=\sum_{p,\alpha,\beta}\big(
 X_{c;p;\alpha\beta}^\dagger X_{c;p;\alpha\beta}
 +X_{c;p;\alpha\beta}X_{c;p;\alpha\beta}^\dagger\big).
\]

The conditioned branch \(\widehat\sigma_\mu\) is temporal in \(j'\). To express the remaining three directions in parent coordinates, let \(J_\mu:\mathbb C^3\to\mathcal H_{\rm win}\) have columns \(\sigma_\mu\widehat\sigma_i\), \(i=x,y,z\). Left multiplication by \(\sigma_\mu\) carries \(\widehat\sigma_t\) to \(\widehat\sigma_\mu\) and preserves the Hilbert–Schmidt inner product. Hence
\[
 J_\mu^\dagger J_\mu=I_3,\qquad J_\mu J_\mu^\dagger=I_4-\Pi_\mu .
\]
The \(3\times3\) spatial operator whose eigenvalues enter the relation is
\[
 \boxed{A_{j,c}^{(\mu)}:=J_\mu^\dagger H_cJ_\mu.}
\]
Both products in \(H_c\) are formed before restriction. Under a change of boundary coordinates by \(U\), the pair \((H_c,J_\mu)\) becomes \((UH_cU^\dagger,UJ_\mu)\), leaving \(A_{j,c}^{(\mu)}\) unchanged. Rotating \(H_c\) alone would change the subspace tested on the original operator to the range of \(U^\dagger J_\mu\).

**The coefficient tested by the Koide relation.** Let the three eigenvalues be \(\lambda_1,\lambda_2,\lambda_3\), counted with multiplicity. Since the quotient uses \(\sqrt{m_i}\), the quantities to normalize are the fourth roots of the eigenvalues. When at least one eigenvalue is positive, S.IV.3(vi) gives
\[
 x_i:=\frac{\lambda_i^{1/4}}{\sum_k\lambda_k^{1/4}},\qquad
 \mathcal K_{\rm gen}(z)=\prod_{i=1}^3(z-x_i).
\]
Now \(\sum_i x_i=1\), so \(K=\sum_i x_i^2=1-2\sum_{i<k}x_ix_k\). The relation \(K=2/3\) fixes the coefficient of \(z\) in \(\mathcal K_{\rm gen}\) at \(1/6\). It leaves the constant term \(-x_1x_2x_3\) to be determined by the spectrum. We shall see in (e) that this freedom persists even for windows of the form constructed below. For the zero triple the quotient is undefined.

**(b) A Pauli window with two distinct defect sectors**

To construct an example, we need a window for which we can follow the action of all six plaquette operators. We use the fact that left and right multiplication on \(B(\mathbb C^2)\) commute. A projection on the right splits the window space into two orthogonal planes. On each plane we can then specify the unitary by a \(2\times2\) matrix acting on the left.

Let \(0<s<1/50\) and define the \(2\times2\) projection
\[
 Q_s:=\tfrac12\big(I_2+(1-2s)\sigma_z\big)
            +\sqrt{s(1-s)}\,\sigma_x .
\]
Indeed, \(\sigma_z\) and \(\sigma_x\) anticommute, so \((2Q_s-I_2)^2=I_2\). Also \(Q_s^\dagger=Q_s\) and \(\operatorname{Tr}Q_s=1\). The two rank-two projectors on the window space are therefore
\[
 P_A[u]:=uQ_s,\qquad P_B[u]:=u(I_2-Q_s),\qquad u\in B(\mathbb C^2).
\]
Denote their ranges by \(\mathcal H_A,\mathcal H_B\). For every branch \(\mu\),
\[
 \|P_A[\widehat\sigma_\mu]\|_{\rm HS}^2
 =\tfrac12\operatorname{Tr}(Q_s\sigma_\mu^\dagger\sigma_\mu Q_s)
 =\tfrac12 .
\]
The other half lies in \(\mathcal H_B\). Thus \(P=\Pi_\mu\) and \(Z=P_B-P_A\) satisfy \(PZP=0\), the hypothesis of (ix)(b). We shall verify below that the plaquette spectrum recovers these two planes.

Let \(0<r<1/400\) and define two \(2\times2\) matrices
\[
\begin{aligned}
 B&:=\cos(\pi/8)\sigma_x+\sin(\pi/8)\sigma_y,\\
 A&:=\sqrt{1-r}\,B+\sqrt r\,\sigma_z
     =a_x\sigma_x+a_y\sigma_y+a_z\sigma_z .
\end{aligned}
\]
Both are Hermitian and \(A^2=B^2=I_2\). We take the \(4\times4\) window unitary to be
\[
 \boxed{U_{\rm win}[u]:=AuQ_s+Bu(I_2-Q_s).}
\]
It acts by \(A\) on \(\mathcal H_A\) and by \(B\) on \(\mathcal H_B\). The two actions preserve their respective planes. In particular \(U_{\rm win}\) is a Hermitian involution. By S.IV.4(i), the four child windows in parent coordinates act by
\[
 U_a[u]=(\sigma_a A\sigma_a^\dagger)uQ_s+
         (\sigma_a B\sigma_a^\dagger)u(I_2-Q_s).
\]
The parameter \(r\) controls how the two left actions differ. The parameter \(s\) controls the positions of the planes relative to the Pauli branches. The bounds on \(r,s\) specify the range used in the existence proof in (e).

We next distinguish the two possible signs of left multiplication by \(\sigma_z\) within each plane. Let \(p_\pm:=(I_2\pm\sigma_z)/2\). The four rank-one projectors
\[
 P_{A,\pm}[u]:=p_\pm uQ_s,\qquad
 P_{B,\pm}[u]:=p_\pm u(I_2-Q_s)
\]
resolve the identity on the window space. These are spectral directions within the two planes. The four branches of the local frame retain the labels \(t,x,y,z\).

**Theorem — The plaquette operators distinguish two irreducible sectors of maps from \(\mathcal H_B\) to \(\mathcal H_A\).** Their sector projectors on \(\mathfrak M_j\) are
\[
 \boxed{\mathsf P_\pm[X]=P_A X P_{B,\pm}.}
\]
Each sector has complex dimension two. Its maps have range in \(\mathcal H_A\) and vanish on the orthogonal complement of the indicated one-dimensional source.

**Proof.** Each \(U_a\) is a Hermitian involution, so \(W_{ab}=(U_aU_b)^2\). On either plane we need only multiply the \(2\times2\) matrices acting from the left. Write \(W_p^A,W_p^B\) for these matrices. On \(\mathcal H_B\) the six matrices, in the order \(tx,ty,tz,xy,xz,yz\), are
\[
 -\mathrm i\sigma_z,\quad-\mathrm i\sigma_z,\quad I_2,\quad I_2,
 \quad\mathrm i\sigma_z,\quad\mathrm i\sigma_z .
\]
This is the reason for the angle \(\pi/8\) in \(B\). For example, \(B\sigma_x B\sigma_x=\exp(-\mathrm i\pi\sigma_z/4)\). Squaring gives \(W_{tx}^B=-\mathrm i\sigma_z\), with opposite phases on the two sources.

On \(\mathcal H_A\), write \(d_i:=2a_i^2-1\) and \(\ell_i:=2d_i^2-1\) for \(i=x,y,z\). Pauli multiplication gives
\[
\begin{aligned}
 W_{tx}^A&=\ell_x I_2+4\mathrm i d_x a_x(a_z\sigma_y-a_y\sigma_z),\\
 W_{ty}^A&=\ell_y I_2+4\mathrm i d_y a_y(-a_z\sigma_x+a_x\sigma_z).
\end{aligned}
\]
For \(W=W_{tx}\), either ordered sum over the sixteen operators in (a) gives the quadratic observable of S.IV.1(vi),
\[
 8I_4-\overline{\operatorname{Tr}W}\,W-(\operatorname{Tr}W)W^\dagger .
\]
It acts by \(8-4\ell_x^2\) on \(\mathcal H_A\) and by \(8\) on \(\mathcal H_B\). The values differ since \(0<d_x=(1-r)/\sqrt2-r<1/\sqrt2\). This recovers \(P_A,P_B\) as spectral projectors and places the corner map \(\mathsf E[X]:=P_A XP_B\) in the algebra \(\mathcal B_j\) of S.IV.2(i).

To distinguish the sources within this corner, let \(\mathsf T:=\mathsf E\circ\overline W_{tx}\circ\mathsf E\), where \(\overline W_{tx}[X]=W_{tx}XW_{tx}^\dagger\). On the plus and minus sources the target actions are respectively \(\mathrm iW_{tx}^A\) and \(-\mathrm iW_{tx}^A\). Taking the difference with the adjoint therefore gives
\[
 \mathsf P_\pm=\frac12\left(\mathsf E\ \pm
                  \frac{\mathsf T-\mathsf T^\dagger}{2\mathrm i\ell_x}\right).
\]
Both projectors belong to \(\mathcal B_j\). They commute with its generators because each plaquette operator preserves the two planes and acts by a scalar on each source, and its quadratic observables preserve these subspaces as well. Finally the Pauli coefficient vectors of \(W_{tx}^A,W_{ty}^A\) are nonparallel since \(a_xa_ya_zd_xd_y\ne0\). These two normal matrices have no common one-dimensional invariant subspace on the target. Each sector is therefore irreducible. On these sectors the \(tx\) actions have traces \(2\mathrm i\ell_x\) and \(-2\mathrm i\ell_x\), respectively. Neither trace equals \(2\), the trace of the identity on a two-dimensional sector. The \(tx\) defect is therefore nonzero on each sector, so both are retained in S.IV.2(i).

**(c) Complementary eigenvalues on each spatial eigenvector**

The source sign distinguishes the two sectors. To see how that sign affects the three spatial eigenvalues, first compare their \(4\times4\) operators \(H_+,H_-\) from (a). The product \(XX^\dagger\) acts on the target plane, while \(X^\dagger X\) acts on the source. Together they give the following identity.

**Theorem — The two spatial quadratics sum to a scalar operator.** Put
\[
 S:=16+64r(1-r),\qquad h:=48r-40r^2,\qquad g:=S-h .
\]
For each child \(\mu\), the operators of (a) on the two sectors of (b) satisfy
\[
 \boxed{A_{j,+}^{(\mu)}+A_{j,-}^{(\mu)}=SI_3.}
\]
If one operator has eigenvalue \(\lambda\) on a vector, the other has eigenvalue \(S-\lambda\) on that vector. In increasing order, the lists pair first with last, middle with middle and last with first.

**Proof.** Let \(b_\pm\) be a unit vector in the range of \(P_{B,\pm}\), and write \(W_p[b_\pm]=w_p^\pm b_\pm\). On the map \(|v)(b_\pm|\), \(v\in\mathcal H_A\), the defect replaces \(v\) by \(M_{p,\pm}v\), where
\[
 M_{p,\pm}:=\overline{w_p^\pm}W_p^A-I_2 .
\]
In (a) we may sum over any orthonormal basis of \(\mathfrak M_j\). Indeed, expanding a new basis in the original one gives a product of two change-of-basis coefficients in each summand. Summing over the new basis cancels the cross terms by unitarity.

Choose an orthonormal basis \(v_1,v_2\) of \(\mathcal H_A\). In sector \(\pm\) only the two basis maps \(|v_i)(b_\pm|\) are needed, since the other basis maps can be chosen perpendicular to the sector and the defect commutes with its projector. Write \(Y_i=|M_{p,\pm}v_i)(b_\pm|\) for the two resulting samples. Summing \(Y_iY_i^\dagger\) gives \(M_{p,\pm}M_{p,\pm}^\dagger\) acting from the left on \(\mathcal H_A\). Summing \(Y_i^\dagger Y_i\) gives \(\operatorname{Tr}(M_{p,\pm}M_{p,\pm}^\dagger)P_{B,\pm}\).

By unitarity the first product is
\[
 2I_2-\overline{w_p^\pm}W_p^A-w_p^\pm(W_p^A)^\dagger .
\]
For the plus sector the \(tx,yz\) pair contributes \(4I_2-16a_xa_y d_x\sigma_z\), and \(ty,xz\) contributes \(4I_2+16a_xa_y d_y\sigma_z\). Each of \(tz,xy\) contributes \(16r(1-r)I_2\). The coefficient of \(\sigma_z\) is therefore \(16a_xa_y(d_y-d_x)=-8(1-r)^2\). Changing the source sign reverses this coefficient. The target eigenvalues are therefore \(h,g\) for the plus sector and \(g,h\) for the minus sector. The reverse product contributes their sum \(S\) on the corresponding source. Thus
\[
\begin{aligned}
 H_+&=hP_{A,+}+gP_{A,-}+S P_{B,+},\\
 H_-&=gP_{A,+}+hP_{A,-}+S P_{B,-}.
\end{aligned}
\]
The four rank-one projectors sum to \(I_4\), so \(H_++H_-=SI_4\). Compressing both operators by \(J_\mu\) proves the assertion.

**(d) How conditioning on the branch \(x\) determines the three roots**

Fix \(j'=(j,x)\). The spatial subspace is the orthogonal complement of \(\widehat\sigma_x\). We know the four eigenvalues of \(H_+\) from (c). To find the three that result from restriction to this subspace, we also need the squared length of the projection of \(\widehat\sigma_x\) onto each eigenspace.

Let \(q:=h/S\), so \(0<q<1/2\). Divide both operators by the common scale \(S\). For each rank-one projector in the following array, \(\delta_i\) denotes the eigenvalue of \(H_+/S\) and \(w_i\) denotes the squared projection length.
\[
\begin{array}{c|cccc}
 &P_{A,-}&P_{B,-}&P_{A,+}&P_{B,+}\\ \hline
 \delta_i &1-q&0&q&1\\
 w_i &(1-s)/2&s/2&s/2&(1-s)/2
\end{array}
\]
For example, \(\sigma_x p_-\sigma_x=p_+\) by anticommutation. Hence
\[
 \|P_{A,-}[\widehat\sigma_x]\|_{\rm HS}^2
 =\tfrac12\operatorname{Tr}(p_+Q_s)=\tfrac{1-s}{2}.
\]
Changing the sign interchanges \(p_+\) and \(p_-\). Changing from \(A\) to \(B\) replaces \(Q_s\) by \(I_2-Q_s\). This gives the other three entries.

The cofactor calculation in (ix)(d) has a second use here. Complete the three spatial columns of \(J_x\) by the vector \(\widehat\sigma_x\). In this basis the characteristic polynomial of \(A_{j,+}^{(x)}/S\) is the last diagonal cofactor of \(vI_4-H_+/S\). Equivalently it is the expectation of the adjugate in \(\widehat\sigma_x\). In the spectral resolution above the adjugate has eigenvalues \(\prod_{k\ne i}(v-\delta_k)\). Thus
\[
\begin{aligned}
 f(v)&:=\det(vI_3-A_{j,+}^{(x)}/S)\\
 &=\sum_{i=1}^4 w_i\prod_{k\ne i}(v-\delta_k)\\
 &=v^3-\big[1+q/2+(1-q)s\big]v^2\\
 &\quad+\big[q-q^2/2+(1-q)s\big]v-qs(1-q)/2 .
\end{aligned}
\]
At \(0,q,1-q,1\) only one summand survives at each point. Its sign is successively \(-,+,-,+\). Hence the three roots \(v_1,v_2,v_3\) lie in \((0,q),(q,1-q),(1-q,1)\), respectively. Restoring the scale \(S\) gives both triples on the common eigenvectors,
\[
 \boxed{\lambda_{+,i}=Sv_i,\qquad\lambda_{-,i}=S(1-v_i).}
\]

**(e) Exact Koide triples and the remaining freedom in the ratios**

We now reverse the calculation. In (d) we started from \(r,s\) and found the three roots. Here we choose the ratio \(m_1/m_2\), use the Koide relation to determine \(m_3/m_2\), and solve for a window that gives those ratios. This last step is necessary because the three roots must come from one cubic with only two adjustable parameters.

**Theorem — A continuum of boundary windows reproduces the Koide relation.** For every \(0<u\le1/2\), set
\[
 \zeta:=2(1+u)+\sqrt{3(u^2+4u+1)} .
\]
There are \(r,s\) in the ranges of (b) for which the plus sector of the child \(x\) has
\[
 \boxed{m_1:m_2:m_3=u^2:1:\zeta^2,\qquad
      K=\frac{u^2+1+\zeta^2}{(u+1+\zeta)^2}=\frac23.}
\]
As \(u\) varies, the ratio \(m_1/m_2\) changes while the coefficient of \(z\) in \(\mathcal K_{\rm gen}(z)\) stays equal to \(1/6\).

**Proof.** Put \(u=\sqrt{m_1/m_2}\) and \(\zeta=\sqrt{m_3/m_2}\). The displayed \(\zeta\) is the larger root of \(3(u^2+1+\zeta^2)=2(u+1+\zeta)^2\). It remains to realize the ratios by the cubic of (d). Since \(m_i=\sqrt{Sv_i}\), its three roots must be proportional to \(u^4,1,\zeta^4\). Put
\[
 \varepsilon:=\zeta^{-4},\qquad l:=u^4.
\]
Then \(0<\varepsilon\le1/100\) and \(0<l\le1/16\). Write the desired roots as \(y\varepsilon l,y\varepsilon,y\), with \(y>0\). Comparing coefficients gives three equations for \(q,s,y\),
\[
\begin{aligned}
 1+q/2+(1-q)s&=y(1+\varepsilon+\varepsilon l),\\
 q-q^2/2+(1-q)s&=y^2(\varepsilon+\varepsilon l+\varepsilon^2 l),\\
 qs(1-q)/2&=y^3\varepsilon^2 l .
\end{aligned}
\]
The first equation is linear in \(s\). After eliminating \(s\), both remaining equations are quadratic in \(q\). Subtracting suitable multiples eliminates \(q^2\), leaving one equation for the largest root \(y\). To locate this root near one, write its distance from one as \(\varepsilon t\). For \(0\le t\le1/4\) put
\[
 y:=1-\varepsilon t,\qquad n:=y(1+l)-t .
\]
The first equation now gives \((1-q)s=\varepsilon n-q/2\). The third becomes \(q(2\varepsilon n-q)=4\varepsilon^2ly^3\). Eliminating \(q^2\) from the second gives \(q\rho=\varepsilon b\), where
\[
 \rho:=1-2\varepsilon n,\qquad
 b:=2t\big(1-y\varepsilon(1+l)\big)+2\varepsilon l y^2(1-2y).
\]
It therefore suffices to find a zero of
\[
 H(t):=b(2n\rho-b)-4ly^3\rho^2 .
\]
The bounds on \(\varepsilon,l,t\) give
\[
 \begin{aligned}
 0.99&\le y\le1,& 0.74&\le n\le1.1,\\
 0.97&\le \rho\le1,& 1.96t-0.002&\le b\le0.5 .
 \end{aligned}
\]
Throughout the interval \(2n\rho-b>0.9\). At \(t=0\) we have \(b<0\), so \(H(0)<0\). At \(t=1/4\) we have \(b>0.48\) and \(4ly^3\rho^2\le1/4\), so \(H(1/4)>0\). Continuity gives a zero, at which \(b>0\). Set
\[
 q:=\frac{\varepsilon b}{\rho},\qquad
 s:=\frac{\varepsilon n-q/2}{1-q}.
\]
The bounds give \(0<q<3/500\), \(q<\varepsilon\) and \(0<s<1/50\). The continuous function
\[
 r\longmapsto \frac{48r-40r^2}{16+64r(1-r)}
\]
is zero at \(0\) and exceeds \(3/500\) at \(1/400\). Hence it attains this \(q\) in the required open interval. The three coefficient identities now give
\[
 f(v)=(v-y\varepsilon l)(v-y\varepsilon)(v-y).
\]
Restoring the factor \(S\) and taking fourth roots gives the three amplitudes \((Sy)^{1/4}(u,1,\zeta)/\zeta\). The common factor cancels in \(K\), giving \(2/3\).

**Corollary — The complementary triple has quotient strictly below \(2/3\).** For the child \(x\), if either quotient is at least \(2/3\), the other is strictly smaller than \(2/3\).

**Proof.** Put \(a_i=v_i^{1/4}\) and \(b_i=(1-v_i)^{1/4}\). The common scale cancels from both quotients. For either triple \(w=a,b\), every entry lies strictly between zero and one, whence
\[
 \frac{\sum_i w_i^2}{(\sum_i w_i)^2}\sum_i w_i<1.
\]
If both quotients were at least \(2/3\), each sum of fourth roots would be less than \(3/2\). Yet \(a_i+b_i\ge a_i^4+b_i^4=1\) for each of the three eigenvectors. Summing gives a contradiction.

**Example — The two spectra of one window.** For \(u=1/4\) the theorem gives
\[
 m_1:m_2:m_3=1:16:(10+\sqrt{99})^2 .
\]
Solving the scalar equation in the proof gives one choice of parameters, rounded here to eight significant figures,
\[
 r\simeq 4.2253693\times10^{-6},\qquad
 s\simeq 1.6097885\times10^{-3}.
\]
For the exact parameters the plus sector has \(K=2/3\). Using the complementary eigenvalues \(S(1-v_i)\) from (d) gives \(K\simeq0.47642\) in the minus sector. Both values come from the child \(x\) of this one window.

**(f) Compatibility with the tangent map of the event geometry**

The proof in (e) specifies one local \(U_{\rm win}\). To use this example in the event geometry, the four child actions must also arise from transport of one tangent space. A realization of the compact challenge also requires a real-linear tangent map \(F_j:\mathbb R^4\to\mathfrak M_j\) at each path sequence \(j\). Write \(\widehat e_t=(1,0,0,0)^{\mathsf T}\) and let \(T_{j,a}\) denote the transport for branch \(a\). The temporal and transport identities in the geometry requirement are
\[
 F_j(\widehat e_t)=\Pi_t,\qquad F_j(T_{j,a}v)=U_aF_j(v)U_a^\dagger .
\]

**Theorem — The local family in (b) cannot satisfy both tangent identities.** If these identities hold, then \(\Pi_t\) and the four matrices \(U_a\Pi_t U_a^\dagger\) lie in the range of \(F_j\). They must be linearly dependent over \(\mathbb R\). For the family in (b) the five matrices are independent.

**Proof.** Let \(C:=I_2+(\sqrt{1-r}-1)Q_s\). Expanding the action in (b) gives, for \(V\in B(\mathbb C^2)\),
\[
\begin{aligned}
 U_{\rm win}[V]
 &=\cos(\pi/8)\sigma_x V C+\sin(\pi/8)\sigma_y V C\\
 &\quad+\sqrt r\,\sigma_z V Q_s .
\end{aligned}
\]
Let \(u,v,w\) be the three terms on the right at \(V=\widehat\sigma_t\). We first check that \(\widehat\sigma_t,u,v,w\) are independent. Multiplication on the right by \(C^{-1}\) preserves independence. Since \(Q_s C^{-1}=Q_s/\sqrt{1-r}\), it gives nonzero multiples of
\[
 C^{-1},\qquad \sigma_x,\qquad \sigma_y,\qquad \sigma_z Q_s .
\]
Taking traces against \(p_+\) and \(p_-\) annihilates both \(\sigma_x\) and \(\sigma_y\). These two traces are positive for \(C^{-1}\), whereas for \(\sigma_z Q_s\) they are \(1-s\) and \(-s\). The resulting pairs are independent. The remaining matrices \(\sigma_x,\sigma_y\) are orthogonal.

The four vectors \(U_a[\widehat\sigma_t]\) are \(u+v+w,\ u-v-w,\ -u+v-w,\ -u-v+w\) by the Pauli signs of (ix)(a). Apply the dual basis of \(\widehat\sigma_t,u,v,w\) on both sides of a linear relation among the five projectors. The first diagonal entry forces the coefficient of \(\Pi_t\) to vanish. The \(uu,vw,uw,uv\) entries give the four rows of the sign table in (ix)(a) acting on the remaining four coefficients. The rows are mutually orthogonal, so these coefficients vanish as well.

Thus the exact Koide relation in (e) is a property of the local spatial spectrum. This family cannot supply a realization of that relation under both tangent identities. An identification with an occupied particle level also requires the represented type and positive weight of S.IV.4(viii)(d).

### S.IV.5. Forces and couplings at hop zero

Fix \(k\geq1\), \(j\in\Lambda^{k-1}\), and a realized outcome \(\mu\in\Lambda=\{t,x,y,z\}\) of the forward step of S.II.1 and S.II.2(iii). Write \(j'=(j,\mu)\) for the receiving local frame. Use the four window restrictions \(U_\Pi^{(j,\nu)}\), \(\nu\in\Lambda\), obtained from the single parent direction \(V_k^{(j)}\) in S.IV.0. The event under consideration is \((0,0,0,0)\) in the coordinates of \(j'\).

A **carrier** here is a propagating excitation that carries information from a nonlocal event, including correlations with another excitation. Its history-dependent propagation determines whether it reaches the event origin of the receiving frame. The operator space used to represent the local frame and the arriving carriers together is called the **joint comparison space**.

#### (i) The hop-zero momentum observable

Fix a finite horizon \(\Delta k\) in the receiving frame. For \(\ell=(j',\eta)\in J_{\Delta k|j'}\), define
\[
f_0(\eta)=\mathbf 1_{\{(0,0,0,0)\}}(x_{\ell|j'}),
\qquad
\chi_s(\eta)=\widehat Q_{\Delta k}^{(s\cdot\eta)}.
\]
Use the Pauli–Fourier inversion of S.III.1 to show
\[
\widehat f_0(s)
=
4^{-\Delta k}
\sum_{\eta:\,x_{(j',\eta)|j'}=(0,0,0,0)}\chi_s(\eta),
\qquad
f_0(\eta)=\sum_{s\in\Lambda^{\Delta k}}\widehat f_0(s)\chi_s(\eta).
\]
Recover the event projector of S.III.2(i) in the form
\[
\mathsf P_{j'}^J(\{(0,0,0,0)\})
=
\sum_\eta f_0(\eta)E^J_{(j',\eta),(j',\eta)}.
\]

For \(\alpha\in\Lambda\), use the sector momenta \(p^\alpha_{c,\lambda;\ell|j'}\) and the spectral weights \(\mathbb N_{\ell,c,\lambda}(\rho_\ell)\) of S.IV.3(vii). In each represented leaf block place the momentum operator
\[
\sum_{c,\lambda}
p^\alpha_{c,\lambda;\ell|j'}\,
\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}.
\]
Restrict the resulting operator by \(\mathsf P_{j'}^J(\{(0,0,0,0)\})\) acting on the record indices. Show that the outgoing incident momentum operator \(\widehat p^\alpha_{\mathrm{inc},+}\) satisfies
\[
\operatorname{Tr}\!\left(\rho\,\widehat p^\alpha_{\mathrm{inc},+}\right)
=
\sum_\eta f_0(\eta)
\sum_{c,\lambda}
p^\alpha_{c,\lambda;(j',\eta)|j'}\,
\mathbb N_{(j',\eta),c,\lambda}(\rho_{(j',\eta)}).
\]
Here \(\rho\) is the represented joint density matrix and its diagonal block \(\rho_\ell\) includes the weight of the history \(\ell\). Evaluate the momentum of an occupied composite on its derived sector from S.IV.4(iii). For several occupied carriers within one history, add the momentum observables of those occupations before evaluating the joint density matrix. The sum over \(\eta\) then weights the different compatible histories.

#### (ii) The same occurrence on the two sides of the step

At the fixed horizon, the incoming description uses the records \((j,\nu,\eta)\) with \(\nu\in\Lambda\). On the realized branch \(\mu\), identify the matrix unit from \((j,\mu,\xi)\) to \((j,\mu,\eta)\) with the matrix unit from \((j',\xi)\) to \((j',\eta)\). This moves the selected symbol into the definite prefix and leaves the suffix \(\eta\) in the receiving frame's description. In this comparison the two event projections, extended by the identity on the represented occupation spaces, are
\[
\mathsf P_-=\sum_\eta f_0(\eta)E^J_{(j,\mu,\eta),(j,\mu,\eta)},
\qquad
\mathsf P_+=\sum_\eta f_0(\eta)E^J_{(j',\eta),(j',\eta)}.
\]
In particular, the incoming projection selects the records incident with the origin of \(j'\).

Use the closed block unitary \(\mathcal D=(\Pi_{\nu-\xi})_{\nu,\xi\in\Lambda}\) of Part I and S.IV.0(i). For an input operator \(X\) at the blank record \(t\), its output record block at \((\nu,\xi)\) is
\[
\overline{\mathcal D}[E_{tt}^J\otimes X]_{\nu\xi}
=
\Pi_\nu X\Pi_\xi .
\]
Use the full joint density matrix on these blocks before restricting to a realized record.

Take the relative operator of S.II.2(iii) at grade \(k\),
\[
\begin{aligned}
R_k^{(j,\mu)}
&=\mathcal U_k^{(j,\mu)}
\left[
(I_{B(\mathcal H_{k-1})}\otimes\mathscr K_\mu)
(\widetilde{\mathcal U}_{k-1}^{(j)}\otimes I_4)
\right]^\dagger\\
&=I_{B(\mathcal H_{k-1})}\otimes U_\Pi^{(j,\mu)}.
\end{aligned}
\]
In the second line use the coordinates of S.IV.0, where \(U_\Pi^{(j,\mu)}=\mathscr K_\mu V_k^{(j)}\mathscr K_\mu^\dagger\). The restriction used to obtain \(U_\Pi^{(j,\mu)}\) from \(R_k^{(j,\mu)}\) is the compression by \(\Pi_{U(4)}^{(j)}\) followed by restriction from \(\operatorname{Ran}\Pi_{U(4)}^{(j)}\) to itself.

For each incoming or outgoing record, use the sector inclusion in the boundary coordinates of that record. For a sector of S.IV.2(i), use the inclusion of \(\mathcal E_{j,c}=\operatorname{Ran}\mathsf P_c^{(j)}\). For a linked sector of S.IV.4(i), use the inclusion of \(\mathcal E_{j,c}^{\mathrm{rec}}=\operatorname{Ran}\mathsf P_c^{\mathrm{rec}}\) given by its ordered block of the linking algebra. For jointly occupied factors use the product embedding of S.IV.4(i), which sends \(X_1\otimes\cdots\otimes X_n\) to \(\iota_{\ell,1}(X_1)\cdots\iota_{\ell,n}(X_n)\) in the corresponding history block. Write \(\Phi_{-,\xi}\) for this embedding in the block \((j,\mu,\xi)\) and \(\Phi_{+,\eta}\) for the embedding in \((j',\eta)\), including their respective record projections. The domain of each embedding is the direct sum of the represented sector spaces for its record, with Hilbert–Schmidt inner product. The two joint comparison spaces \(\mathcal H_{\mathrm{joint},-}\) and \(\mathcal H_{\mathrm{joint},+}\) are the direct sums of these domains over the incoming and outgoing records. The images lie in the operator space of the same closed dilation. Construct the comparison \(\mathcal U_\mu:\mathcal H_{\mathrm{joint},-}\to\mathcal H_{\mathrm{joint},+}\) using the blocks
\[
(\mathcal U_\mu)_{\eta\xi}
=
\Phi_{+,\eta}^{\dagger}
\circ
\overline{R_k^{(j,\mu)}}
\circ
\Phi_{-,\xi}.
\]
Here \(\overline{R_k^{(j,\mu)}}\) acts in the complete comparison furnished by S.IV.0(i) before the output restriction \(\Phi_{+,\eta}^{\dagger}\). Show that this transports the matched incoming occupation spaces onto the outgoing ones and induces a unitary between those joint comparison spaces. For a composite, the required action on the embedded factors is given by
\[
\overline{R_k^{(j,\mu)}}\!
\left[\iota_{\ell,1}(X_1)\cdots\iota_{\ell,n}(X_n)\right]
=
\overline{R_k^{(j,\mu)}}[\iota_{\ell,1}(X_1)]
\cdots
\overline{R_k^{(j,\mu)}}[\iota_{\ell,n}(X_n)] .
\]
Prove that the support of the same hop-zero occurrence is carried by this comparison,
\[
\boxed{\mathsf P_+\mathcal U_\mu=\mathcal U_\mu\mathsf P_- .}
\]

For the linked comparison, fix a suffix \(\eta\in\Lambda^{\Delta k}\) and put \(\ell=(j',\eta)\). Compare the ordered incoming factors \(X_{r,-}\in\mathcal E_{\ell,c_r}^{\mathrm{rec}}\) in record \((j,\mu,\eta)\) with the ordered receiving factors \(X_{r,+}\in\mathcal E_{\ell,d_r}^{\mathrm{rec}}\) in record \((j',\eta)\), for \(r=1,\ldots,n\). The sector labels on each side come from its own ordered responses in S.IV.4(i). For slot \(r\), the two operators being compared are \(\overline{R_k^{(j,\mu)}}[\iota_{\ell,r}(X_{r,-})]\) and \(\iota_{\ell,r}(X_{r,+})\), with each inclusion evaluated in its indicated record. For \(n=1\) this compares one linked sector. For \(n\geq2\) the joint operators are the ordered products of these factors under \(\Phi_\ell^{(n)}\) of S.IV.4(i), with the composite type projection of S.IV.4(ii).

Let \(\rho_{\rm in}\) of (iv) be the joint density matrix of the closed input at the blank label \(t\). Its matrix indices are on the full operator space of the compared factors, including the local window factor of S.II.2(iii), and the suffix register \(\Lambda^{\Delta k}\). Write \((\rho_{\rm in})_{\eta\xi}\) for its block between suffixes \(\xi\) and \(\eta\). Before the event and sector restrictions, the incoming and receiving blocks of the same occurrence are
\[
\begin{aligned}
(\rho_-^{\mathrm{full}})_{\eta\xi}
&=
\left(\overline{\mathcal D}[E^J_{tt}\otimes\rho_{\rm in}]\right)_{(\mu,\eta),(\mu,\xi)}
=
(\Pi_\mu\otimes I)(\rho_{\rm in})_{\eta\xi}(\Pi_\mu\otimes I),\\
(\rho_+^{\mathrm{full}})_{\eta\xi}
&=
\overline{R_k^{(j,\mu)}}\circ
(\rho_-^{\mathrm{full}})_{\eta\xi}\circ
\left(\overline{R_k^{(j,\mu)}}\right)^\dagger .
\end{aligned}
\]
Here \(\Pi_\mu\otimes I\) acts on the recorded \(B(\mathbb C^2)\) factor and leaves the other matrix indices of each block in place. On a window operator amplitude \(X\), this projection acts by \(X\mapsto\Pi_\mu X\). In the second equation, the two barred maps act on the full operator space before output restriction and the records are labeled \((j',\eta),(j',\xi)\).

Write \(\Phi_\pm=\bigoplus_\eta\Phi_{\pm,\eta}\). Show that the density matrices of (iv) have the blocks
\[
(\rho_\pm)_{\eta\xi}
=
f_0(\eta)f_0(\xi)\,
\Phi_{\pm,\eta}^{\dagger}\circ
(\rho_\pm^{\mathrm{full}})_{\eta\xi}\circ
\Phi_{\pm,\xi}.
\]
For an orthogonal projector \(P\) on the history block indexed by \(\eta\), its weight at the selected event on side \(\pm\) is
\[
f_0(\eta)\operatorname{Tr}\!\left(
(\rho_\pm^{\mathrm{full}})_{\eta\eta}\circ P
\right).
\]
This weight is nonnegative. A sector has nonzero weight when this expression is nonzero for its sector projector.

The direct sum of the selected density supports is
\[
\mathsf P_\pm^{\mathrm{supp}}
=
\bigoplus_{\eta\in\Lambda^{\Delta k}}
\operatorname{supp}\!\left(
f_0(\eta)(\rho_\pm^{\mathrm{full}})_{\eta\eta}
\right).
\]
With \(\overline{R_k^{(j,\mu)}}\) acting separately on each suffix, show that
\[
\overline{R_k^{(j,\mu)}}\circ\mathsf P_-^{\mathrm{supp}}
\circ\left(\overline{R_k^{(j,\mu)}}\right)^\dagger
=
\mathsf P_+^{\mathrm{supp}}.
\]
Using the sector inclusions constructed above, show that their images on the two event supports contain the ranges of \(\mathsf P_\pm^{\mathrm{supp}}\),
\[
\left(\Phi_\pm\circ\mathsf P_\pm\circ\Phi_\pm^\dagger\right)
\circ\mathsf P_\pm^{\mathrm{supp}}
=
\mathsf P_\pm^{\mathrm{supp}}.
\]
Deduce the reconstruction for every pair of history indices,
\[
\left(\Phi_\pm\circ\rho_\pm\circ\Phi_\pm^\dagger\right)_{\eta\xi}
=
f_0(\eta)f_0(\xi)(\rho_\pm^{\mathrm{full}})_{\eta\xi}.
\]

For each selected history, verify that the range of its uncompressed density block lies in the image of the corresponding sector inclusion. Compression and reinclusion recover the full selected density operator precisely under this support condition. Indeed, if \(Q\) projects onto the represented image, a positive operator \(T\) satisfies \(QTQ=T\) exactly when \(\operatorname{Ran}T\subseteq\operatorname{Ran}Q\). The diagonal support test suffices since positivity forces the off-diagonal blocks to vanish on the corresponding kernels.
For the projectors \(P_{c,-}\) and \(P_{c,+}\) obtained from the incoming and receiving ordered responses of S.IV.4(i), show that the corresponding sector comparison satisfies
\[
P_{c,+}\circ\mathcal U_\mu=\mathcal U_\mu\circ P_{c,-}.
\]

For a complete rectangular sector of S.IV.2(v), write \(P_{L,-},P_{R,-}\) and \(P_{L,+},P_{R,+}\) for its left and right projectors in the matched descriptions. Determine the sector comparisons for which
\[
\overline{U_\Pi^{(j,\mu)}}[P_{L,-}]=P_{L,+},
\qquad
\overline{U_\Pi^{(j,\mu)}}[P_{R,-}]=P_{R,+}.
\]
On these sectors \(G_L\) and \(G_R\) are the restrictions of \(U_\Pi^{(j,\mu)}\) from the incoming ranges to the outgoing ranges. With those ranges identified in the comparison, show that the finite action on \(X\in P_{L,-}\mathfrak M_jP_{R,-}\) is \(G_L X G_R^\dagger\) and satisfies
\[
\begin{aligned}
G_LXG_R^\dagger-X
={}&(G_L-I_r)X
+X(G_R^\dagger-I_s)\\
&+(G_L-I_r)X(G_R^\dagger-I_s),
\end{aligned}
\]
where \(r=\operatorname{rank}P_{L,-}\) and \(s=\operatorname{rank}P_{R,-}\).

#### (iii) Momentum balance of the forward step

Below, \(\mathrm{loc}\) denotes the contribution of the local frame's advance and \(\mathrm{inc}\) denotes the combined momentum of the occupied carriers incident with \((0,0,0,0)\) in \(j'\). The signs \(-\) and \(+\) refer to the incoming and outgoing sides of the same occurrence.

For the local contribution, the incoming temporal column is fixed by the Bures polar step from the predecessor of \(j\) to \(j\). When \(j\) is the global unit corner, use the reference Pauli basis of S.II.2(i). The outgoing temporal column is fixed by \(T_t^{(j,\mu;W)}\) for the advance from \(j\) to \(j'=(j,\mu)\). Its final support is the line \(\Pi_\mu\) in the parent's ordered Pauli basis.

For the outgoing local contribution of \(j\to j'=(j,\mu)\), take the four windows \(U_\Pi^{(j,a)}\), \(a\in\Lambda\), of the completed forward step. In the receiving boundary basis of S.IV.0 (“The receiving boundary coordinates of a realized branch”), the window labeled \(a_\mu\) is \(\overline{\mathscr K}_\mu[U_\Pi^{(j,a)}]\), the sector projector is \(\overline{\mathscr K}_\mu\circ\mathsf P_c^{(j)}\circ\overline{\mathscr K_\mu^\dagger}\), and the final support of \(T_t^{(j,\mu;W)}\) is represented by \(\Pi_t\).

Form the ordered-window quadratic of S.IV.3(vii) from these windows and sector projector on \(\operatorname{Ran}(I_4-\Pi_t)\). Let \(\mathsf P_{\mathrm{loc},+,c,\lambda}^{\mathrm{sp}}\) be its spectral projector at \(\lambda\), extended by zero on \(\operatorname{Ran}\Pi_t\) and represented as in (ii). Write \(e^\alpha{}_{t;j'|j'}\) for the components of the outgoing temporal column of this hop in the receiving event basis.

For the incident contribution, write \(\ell_-=(j,\mu,\eta)\) and \(\ell_+=(j',\eta)\) for the two representations of the same record. Evaluate the spectral projections and the momentum of S.IV.3(vii) using the window data on each side. Denote the incident spectral projections by \(\mathsf P_{\ell_\pm,c,\lambda}^{\mathrm{sp},\pm}\) and the incoming local projections by \(\mathsf P_{j,c,\lambda}^{\mathrm{sp}}\), with their representations from (ii). The matrix \(L^\alpha{}_\beta(j\to j')\) sends an incoming component in the event basis of \(j\) to its components in the event basis of \(j'\). In the event basis of \(j'\), show
\[
\begin{aligned}
\widehat p^\alpha_{\mathrm{inc},-}
&=
\sum_\eta f_0(\eta)E^J_{\ell_-\ell_-}\otimes
\sum_{c,\lambda}
\left(\sum_{\beta\in\Lambda}L^\alpha{}_\beta(j\to j')\,
p^\beta_{c,\lambda;\ell_-|j}\right)
\mathsf P_{\ell_-,c,\lambda}^{\mathrm{sp},-},\\
\widehat p^\alpha_{\mathrm{inc},+}
&=
\sum_\eta f_0(\eta)E^J_{\ell_+\ell_+}\otimes
\sum_{c,\lambda}
p^\alpha_{c,\lambda;\ell_+|j'}
\mathsf P_{\ell_+,c,\lambda}^{\mathrm{sp},+},\\
\widehat p^\alpha_{\mathrm{loc},-}
&=\mathsf P_- \left[
\sum_{c,\lambda}
\left(\sum_{\beta\in\Lambda}L^\alpha{}_\beta(j\to j')\,
p^\beta_{c,\lambda;j|j}\right)
\mathsf P_{j,c,\lambda}^{\mathrm{sp}}
\right]\mathsf P_-,\\
\widehat p^\alpha_{\mathrm{loc},+}
&=\mathsf P_+ \left[
\sum_{c,\lambda}e^\alpha{}_{t;j'|j'}\sqrt{\lambda}\,
\mathsf P_{\mathrm{loc},+,c,\lambda}^{\mathrm{sp}}
\right]\mathsf P_+ .
\end{aligned}
\]
Each spectral sum uses the levels on its own side of the step. The same \(f_0(\eta)\) identifies the incident records in both expressions.

For \(a\in\{\mathrm{loc},\mathrm{inc}\}\), define the change in momentum component \(\alpha\) by
\[
D_{\mu,a}^\alpha
=
\overline{\mathcal U_\mu^\dagger}
[\widehat p^\alpha_{a,+}]
-\widehat p^\alpha_{a,-}.
\]
These are operators on the incoming comparison space, supported on \(\mathsf P_-\) by (ii). The four components \(D_{\mu,a}^\alpha\), \(\alpha\in\Lambda\), give the momentum change of contribution \(a\). For the actual stationary step prove
\[
\boxed{
D_{\mu,\mathrm{loc}}^\alpha+
D_{\mu,\mathrm{inc}}^\alpha=0
\qquad(\alpha\in\Lambda).
}
\]

Regroup the full record of (ii) as
\[
\left(\bigoplus_{\eta\in\Lambda^{\Delta k}}
 B(B(\mathcal H_{k-1}))\right)\otimes B(B(\mathbb C^2)).
\]
In these coordinates the comparison \(\overline{R_k^{(j,\mu)}}\) acts as the identity on the first factor and as \(\overline{U_\Pi^{(j,\mu)}}\) on the second. For every operator \(A\) on the first factor, with \(I\) the identity on \(B(B(\mathbb C^2))\), show that
\[
\begin{aligned}
&\left(\overline{R_k^{(j,\mu)}}\right)^\dagger
\circ\mathsf P_+^{\mathrm{supp}}\circ(A\otimes I)
\circ\mathsf P_+^{\mathrm{supp}}\circ\overline{R_k^{(j,\mu)}}\\
&\qquad=
\mathsf P_-^{\mathrm{supp}}\circ(A\otimes I)\circ\mathsf P_-^{\mathrm{supp}}.
\end{aligned}
\]

The preceding equality concerns an inherited operator \(A\otimes I\). The two momentum totals in this comparison are computed on their respective supports from the contribution of the local frame and the contributions selected by the zero event projector. For each component \(\alpha\), multiplication by \(\mathcal U_\mu\) converts the balance in (iii) into the equality
\[
 \widehat p^\alpha_{\mathrm{tot},+}\mathcal U_\mu
 =\mathcal U_\mu\widehat p^\alpha_{\mathrm{tot},-}.
\]
From the incoming eigenspace at \(u\) to the outgoing eigenspace at \(v\), the difference of the two sides is \(v-u\) times the corresponding block of \(\mathcal U_\mu\). Thus the required comparison is exactly the vanishing of the unequal-level blocks below. Applying the inherited-operator identity to these totals would also require identifying both totals with the indicated compressions of one \(A\otimes I\).

For the momentum balance, evaluate the two incident sums from their respective represented occupations in (ii) and (iv), and the two local sums from the completed advance specified above. Using the total-momentum eigenspace blocks below, show, for each \(\alpha\in\Lambda\), that
\[
\begin{aligned}
\widehat p^\alpha_{\mathrm{inc},+}\circ\mathcal U_\mu
-\mathcal U_\mu\circ\widehat p^\alpha_{\mathrm{inc},-}
&=
\mathcal U_\mu\circ\widehat p^\alpha_{\mathrm{loc},-}
-\widehat p^\alpha_{\mathrm{loc},+}\circ\mathcal U_\mu
\end{aligned}
\]
as maps from \(\operatorname{Ran}\mathsf P_-\) to \(\operatorname{Ran}\mathsf P_+\).

For each \(\alpha\in\Lambda\), put
\[
\widehat p^\alpha_{\mathrm{tot},\pm}
=
\widehat p^\alpha_{\mathrm{loc},\pm}
+\widehat p^\alpha_{\mathrm{inc},\pm}.
\]
Let \(\mathsf P^\alpha_{\mathrm{tot},-,u}\) and \(\mathsf P^\alpha_{\mathrm{tot},+,v}\) be the full eigenspace projectors of these totals at levels \(u\) and \(v\) on \(\operatorname{Ran}\mathsf P_-\) and \(\operatorname{Ran}\mathsf P_+\), respectively, extended by zero. Using the two spectral sums above and the actual comparison blocks of (ii), show that
\[
\boxed{
\mathsf P^\alpha_{\mathrm{tot},+,v}
\circ\mathcal U_\mu
\circ\mathsf P^\alpha_{\mathrm{tot},-,u}
=0
\qquad(u\ne v).
}
\]
Deduce that
\[
\overline{\mathcal U_\mu^\dagger}
[\widehat p^\alpha_{\mathrm{tot},+}]
=\widehat p^\alpha_{\mathrm{tot},-},
\qquad
D_{\mu,\mathrm{loc}}^\alpha+D_{\mu,\mathrm{inc}}^\alpha=0.
\]

For histories \(b_0\preceq b_1\preceq b_2\), where \(\preceq\) is prefix inclusion, let \(D^\alpha_{b_i,b_j}\) be the transported change of one contribution for the same occurrence. Show
\[
D^\alpha_{b_0,b_2}
=
D^\alpha_{b_0,b_1}
+
\overline{\mathcal T}_{b_1\to b_0}[D^\alpha_{b_1,b_2}],
\]
using the ordered comparisons of S.II.3(i) and S.III.2(iii) on the matched supports. For two admissible orders \(T_1,T_2\) representing the same occurrence on the same comparison space, show that the pullbacks agree on total momentum, such that
\[
\boxed{
\overline{T_1^\dagger}[\widehat p^\alpha_{\mathrm{tot},+}]
=
\overline{T_2^\dagger}[\widehat p^\alpha_{\mathrm{tot},+}].
}
\]
Equivalently the realized relative plaquette action \(\overline{T_1}\circ\overline{T_2^\dagger}\) fixes \(\widehat p^\alpha_{\mathrm{tot},+}\) on that support.

#### (iv) Window momentum change on the matched record

For a complete rectangular sector of (ii), let \(X:\operatorname{Ran}P_{R,-}\to\operatorname{Ran}P_{L,-}\). Represent \(X\) in the linking algebra of S.IV.1(iii) by the block operator that sends \((u,v)\) to \((Xv,0)\) on \(\operatorname{Ran}P_{L,-}\oplus\operatorname{Ran}P_{R,-}\). With \(G_L,G_R\) as in (ii), show that its image on the outgoing direct sum is
\[
\begin{pmatrix}G_L&0\\0&G_R\end{pmatrix}
\begin{pmatrix}0&X\\0&0\end{pmatrix}
\begin{pmatrix}G_L^\dagger&0\\0&G_R^\dagger\end{pmatrix}
=
\begin{pmatrix}0&G_LXG_R^\dagger\\0&0\end{pmatrix}.
\]

Let \(\rho_{\rm in}\) be the joint density matrix on the factors accompanying the blank record \(t\) in (ii). Select the realized outcome \(\mu\) and the event \((0,0,0,0)\) in \(j'\) by constructing the blocks
\[
(\rho_-)_{\eta\xi}
=
f_0(\eta)f_0(\xi)\,
\Phi_{-,\eta}^\dagger
\overline{\mathcal D}\!\left[E^J_{tt}\otimes\rho_{\rm in}\right]
\Phi_{-,\xi}.
\]
Show that \(\mathsf P_-\rho_-\mathsf P_-=\rho_-\) and that
\[
\rho_+=\overline{\mathcal U_\mu}[\rho_-],
\qquad
\mathsf P_+\rho_+\mathsf P_+=\rho_+.
\]
The trace of \(\rho_-\) includes the weight of the selected event. A sector \(c\) has nonzero weight in the record \(\ell_\pm\) when \(\operatorname{Tr}((\rho_\pm)_{\eta\eta}\circ \mathsf P_c^{(\ell_\pm)})\ne0\), with the sector projector represented on that record as in (ii). The transition operator from sector \(c\) in the incoming record \((j,\mu,\xi)\) to sector \(d\) in the outgoing record \((j',\eta)\) is
\[
\mathsf P_d^{(j',\eta)}
\circ(\mathcal U_\mu)_{\eta\xi}
\circ\mathsf P_c^{(j,\mu,\xi)}.
\]

For each record \(\ell\) used in the incident or incoming local terms of (iii), put \(\Pi_{\mathrm{sp}}^{(\ell)}=I_4-\Pi_t^{(\ell)}\), using the final support specified in S.IV.3(vii) for that record. With the ordered-window samples of S.IV.3(vii), show
\[
\left(
\left.
\Pi_{\mathrm{sp}}^{(\ell)}
\sum_{\mu<\nu}\sum_{a,b=0}^{3}
\left(
Y_{c;\mu\nu;ab}^{(\ell)}
Y_{c;\mu\nu;ab}^{(\ell)\dagger}
+
Y_{c;\mu\nu;ab}^{(\ell)\dagger}
Y_{c;\mu\nu;ab}^{(\ell)}
\right)
\Pi_{\mathrm{sp}}^{(\ell)}
\right|_{\mathcal G_\ell}
\right)^{1/2}
=
\sum_\lambda\sqrt{\lambda}\,\mathsf P_{\ell,c,\lambda}^{\mathrm{sp}}.
\]
Use the two-order composition identity of S.IV.3(i) and the sum over the full Hilbert–Schmidt matrix-unit basis to identify the compressed operator inside the square root with \(A_{\ell,c}\) of S.IV.3(iii). For the outgoing local term of (iii), use the same square-root identity with the completed-step samples and the spatial projector \(I_4-\Pi_t\) specified there. On extending by zero on \(\operatorname{Ran}\Pi_t\) and using the representation in (ii), the square root is
\[
\sum_\lambda\sqrt{\lambda}\,\mathsf P_{\mathrm{loc},+,c,\lambda}^{\mathrm{sp}}.
\]

#### (v) Change of a local observable on the realized branch

For the realized outcome \(\mu\) of (ii), use the event \((0,0,0,0)\) in the receiving frame \(j'=(j,\mu)\). For \(a\in\{\mathrm{loc},\mathrm{inc}\}\) and \(\alpha\in\Lambda\), use the momentum operators \(\widehat p^\alpha_{a,\pm}\in B(\mathcal H_{\mathrm{joint},\pm})\) of (iii), with both components expressed in the event basis of \(j'\). Show that the event-weighted change is
\[
\operatorname{Tr}\!\left(\rho_+\widehat p^\alpha_{a,+}\right)
-
\operatorname{Tr}\!\left(\rho_-\widehat p^\alpha_{a,-}\right)
=
\operatorname{Tr}\!\left(\rho_-D_{\mu,a}^\alpha\right).
\]
A positive value means an increase in that component of contribution \(a\), and a negative value means a decrease.

Let \(p\in B(\mathcal H_{\mathrm{joint},-})\) be an orthogonal rank-one projector satisfying \(\mathsf P_-p\mathsf P_-=p\). Define the change on this incoming ray by
\[
\Delta_{p,\mu,a}^{\alpha}
:=
\operatorname{Tr}\!\left[
p\left(
\overline{\mathcal U_\mu^\dagger}[\widehat p^\alpha_{a,+}]
-\widehat p^\alpha_{a,-}
\right)
\right].
\]
Show that
\[
\Delta_{p,\mu,a}^{\alpha}
=
\operatorname{Tr}\!\left(\overline{\mathcal U_\mu}[p]\widehat p^\alpha_{a,+}\right)
-\operatorname{Tr}\!\left(p\widehat p^\alpha_{a,-}\right).
\]
If \(\rho_-\) has range projector \(p\), show that
\[
\operatorname{Tr}\!\left(\rho_-D_{\mu,a}^\alpha\right)
=\operatorname{Tr}(\rho_-)\,\Delta_{p,\mu,a}^{\alpha}.
\]

For an incoming ray with definite component \(u\in\mathbb R\), so that \(\widehat p^\alpha_{a,-}\circ p=up\), let \(\mathsf P^\alpha_{a,+,v}\) be the projector onto the full eigenspace at level \(v\) of \(\widehat p^\alpha_{a,+}\) on \(\operatorname{Ran}\mathsf P_+\), extended by zero on its orthogonal complement. Sum over the distinct outgoing levels \(v\). Show that
\[
\boxed{
\Delta_{p,\mu,a}^{\alpha}
=
\sum_v (v-u)
\left\|
\mathsf P^\alpha_{a,+,v}\circ\mathcal U_\mu\circ p
\right\|_{\mathrm{HS}}^2,
\qquad
\sum_v
\left\|
\mathsf P^\alpha_{a,+,v}\circ\mathcal U_\mu\circ p
\right\|_{\mathrm{HS}}^2
=1.
}
\]

More generally, let \(O_\pm=O_\pm^\dagger\in B(\mathcal H_{\mathrm{joint},\pm})\) represent a local observable on the two sides of the same step. For the fixed comparison \(\mathcal U_\mu\) and this pair \(O_-,O_+\), write
\[
\Delta_p
:=
\operatorname{Tr}\!\left[p\left(
\overline{\mathcal U_\mu^\dagger}[O_+]-O_-
\right)\right].
\]
If \(O_-\circ p=up\) and the outgoing observable has distinct levels \(v_\gamma\) with full eigenspace projectors \(\mathsf P_\gamma\) on \(\operatorname{Ran}\mathsf P_+\), show that
\[
\boxed{
\Delta_p=\sum_\gamma(v_\gamma-u)w_{\gamma|p},
\qquad
w_{\gamma|p}
=\left\|\mathsf P_\gamma\circ\mathcal U_\mu\circ p\right\|_{\mathrm{HS}}^2.
}
\]
For a Pauli–Fourier event-coordinate observable, \(\Delta_p\) gives the change in expected position component. For a sector projector it gives the change in the probability of that sector. For a count operator it gives the change in expected count. For the momentum observables above it gives the change in expected momentum component on the realized branch.

#### (vi) Coupling coefficients of the symmetry directions

Vary the single parent direction by
\[
V_k^{(j)}(\epsilon)=e^{i\epsilon H_{\rm win}}V_k^{(j)},
\qquad
H_{\rm win}=H_{\rm win}^\dagger\in B(B(\mathbb C^2)).
\]
Using S.II.2(iii), show that the four windows vary as
\[
U_\Pi^{(j,\nu)}(\epsilon)
=
e^{i\epsilon\mathscr K_\nu H_{\rm win}\mathscr K_\nu^\dagger}
U_\Pi^{(j,\nu)}
\qquad(\nu\in\Lambda).
\]
Here \(\epsilon\) specifies a symmetry variation of the same one-hop step.

For each such direction, use the paired representations in (ii) to obtain the transport \(\mathcal U_\mu(\epsilon)\). In the differentiable comparison with fixed coordinates define
\[
H_{\rm eff}
=-i\,\mathcal U_\mu'(0)\mathcal U_\mu(0)^\dagger .
\]

The effective generator includes the changes of both representations used in the comparison. For the parent variation \(V_k^{(j)}(\epsilon)\), let
\[
\Phi_\pm(\epsilon)
=\bigoplus_\eta\Phi_{\pm,\eta}(\epsilon)
\]
be the incoming and outgoing inclusions of (ii), evaluated using that same parent variation. Thus
\[
\mathcal U_\mu(\epsilon)
=
\Phi_+(\epsilon)^\dagger
\circ\overline{R_k^{(j,\mu)}(\epsilon)}
\circ\Phi_-(\epsilon).
\]
In the differentiable comparison used to define \(H_{\rm eff}\), write a dot for the derivative at \(\epsilon=0\), and evaluate every undotted factor at \(\epsilon=0\). Show that
\[
\begin{aligned}
\dot{\mathcal U}_\mu
={}&
\dot\Phi_+^\dagger
\circ\overline{R_k^{(j,\mu)}}
\circ\Phi_-\\
&+\Phi_+^\dagger
\circ
\left.\frac{d}{d\epsilon}
\overline{R_k^{(j,\mu)}(\epsilon)}
\right|_{\epsilon=0}
\circ\Phi_-\\
&+\Phi_+^\dagger
\circ\overline{R_k^{(j,\mu)}}
\circ\dot\Phi_- .
\end{aligned}
\]
Consequently, \(H_{\rm eff}=-i\dot{\mathcal U}_\mu\mathcal U_\mu^\dagger\) includes the changes of the incoming inclusion, the global action, and the outgoing inclusion.

Show that \(H_{\rm eff}\) is Hermitian. On a complete rectangular sector carried by this variation, remove the action at \(\epsilon=0\) so that \(G_L(0)=I_r\) and \(G_R(0)=I_s\). Define \(H_L=-iG_L'(0)\) and \(H_R=-iG_R'(0)\) from the realized left and right actions. Show
\[
\left.
\frac{d}{d\epsilon}
\left(G_L(\epsilon)XG_R(\epsilon)^\dagger\right)
\right|_{\epsilon=0}
=i(H_LX-XH_R).
\]
In matrix-unit coordinates with the row index first, define the three parts of the effective generator on this sector by
\[
\begin{aligned}
H_{\mathrm{left}}&=H_L^0\otimes I_s,\\
H_{\mathrm{right}}&=-I_r\otimes(H_R^0)^{\mathsf T},\\
H_{\mathrm{relative}}&=(h_L-h_R)I_{rs},
\end{aligned}
\]
where \(h_L=\operatorname{Tr}(H_L)/r\), \(h_R=\operatorname{Tr}(H_R)/s\), \(H_L^0=H_L-h_LI_r\), and \(H_R^0=H_R-h_RI_s\). Show
\[
H_{\rm eff}^{LR}
=H_L\otimes I_s-I_r\otimes H_R^{\mathsf T}
=H_{\mathrm{left}}+H_{\mathrm{right}}+H_{\mathrm{relative}}.
\]
The first two terms act on \(X\) by \(H_L^0X\) and \(-XH_R^0\), respectively. The third acts by \((h_L-h_R)X\). Show that the exponential of \(H_{\rm eff}^{LR}\) acts by \(X\mapsto e^{i\epsilon H_L}Xe^{-i\epsilon H_R}\). A common scalar addition to \(H_L,H_R\) has zero action. The mixed term in the finite difference in (ii) vanishes to first order.

On a differentiable family of the same matched occurrence, let \(\mathsf P_-(\epsilon)\) and \(\mathsf P_+(\epsilon)\) be the incoming and outgoing hop-zero projections of (ii). The two momentum operators are compressed on those supports,
\[
\mathsf P_\pm(\epsilon)\,\widehat p_{a,\pm}^\alpha(\epsilon)\,
\mathsf P_\pm(\epsilon)=\widehat p_{a,\pm}^\alpha(\epsilon).
\]
In the next equation \(\partial_\epsilon\) denotes the derivative evaluated at \(\epsilon=0\). Differentiate the finite change in (iii) to show
\[
\begin{aligned}
\partial_\epsilon D_{\mu,a}^\alpha(0)
={}&
\overline{\mathcal U_\mu(0)^\dagger}
\left[i[\widehat p_{a,+}^\alpha(0),H_{\rm eff}]\right]\\
&+\overline{\mathcal U_\mu(0)^\dagger}
\left[\partial_\epsilon\widehat p_{a,+}^\alpha(0)\right]\\
&-\partial_\epsilon\widehat p_{a,-}^\alpha(0).
\end{aligned}
\]
For a variation with fixed event and momentum operators the last two observable derivatives vanish. In that case the response is the commutator term. When either observable varies, its derivative includes the corresponding event projection and spectral weights.

For a joint density matrix \(\rho\) supported on the matched incoming occurrence, define the momentum response in the specified symmetry direction by
\[
\delta_{H_{\rm eff}}p_{\mu,a}^\alpha
=
\operatorname{Tr}\!\left[
\rho\,\partial_\epsilon D_{\mu,a}^\alpha(0)
\right].
\]

The response above holds the incoming density matrix fixed. When the parent variation also changes the density matrices \(\rho_\pm(\epsilon)\) constructed in (ii), the derivative of the observed momentum change includes their variation. For \(a\in\{\mathrm{loc},\mathrm{inc}\}\), show that
\[
\begin{aligned}
&\left.\frac{d}{d\epsilon}
\left(
\operatorname{Tr}\!\left[
\rho_+(\epsilon)\widehat p^\alpha_{a,+}(\epsilon)
\right]
-
\operatorname{Tr}\!\left[
\rho_-(\epsilon)\widehat p^\alpha_{a,-}(\epsilon)
\right]
\right)\right|_{\epsilon=0}\\
&\qquad=
\operatorname{Tr}\!\left(
\dot\rho_-D_{\mu,a}^\alpha
\right)
+
\operatorname{Tr}\!\left(
\rho_-\dot D_{\mu,a}^\alpha
\right).
\end{aligned}
\]
The second term is the fixed-density response already defined above. The first term accounts for the change of the incoming density matrix produced by the same parent variation.

For fixed \(a,\mu,H_{\rm eff},\rho\), these four real scalars give the four components of the momentum response vector. When the observables vary, the response is evaluated along the specified family of window and momentum operators.

For a fixed-observable response on one rectangular sector, put \(\rho_+=\overline{\mathcal U_\mu(0)}[\rho]\) and restrict the density matrix and momentum operator to that sector. The three contributions to each component are
\[
\begin{aligned}
\delta_{H_{\mathrm{left}}}p_{\mu,a}^\alpha
&= i\,\operatorname{Tr}\!\left(
\rho_+[\widehat p_{a,+}^\alpha,H_{\mathrm{left}}]\right),\\
\delta_{H_{\mathrm{right}}}p_{\mu,a}^\alpha
&= i\,\operatorname{Tr}\!\left(
\rho_+[\widehat p_{a,+}^\alpha,H_{\mathrm{right}}]\right),\\
\delta_{H_{\mathrm{relative}}}p_{\mu,a}^\alpha
&= i\,\operatorname{Tr}\!\left(
\rho_+[\widehat p_{a,+}^\alpha,H_{\mathrm{relative}}]\right).
\end{aligned}
\]
Show that their sum is \(\delta_{H_{\rm eff}^{LR}}p_{\mu,a}^\alpha\) on that sector. The relative scalar contribution in this single-sector commutator is zero. For a response involving several occupied sectors, evaluate the relative scalar action on their joint comparison space. A separately applied direction uses the direction realized by the same parent-window construction.

For the complete \((3,2)\) sector of S.IV.2(v), let \(H_3,H_2,H_1\) denote generators of the \(SU(3)\) left action, the \(SU(2)\) right action, and the relative \(U(1)\) action, respectively, with their scales fixed by the construction of the symmetry directions before extracting coefficients. A scalar coupling for each factor is obtained if the realized generator satisfies
\[
H_{\mathrm{left}}=g_3 H_3,\qquad
H_{\mathrm{right}}=g_2 H_2,\qquad
H_{\mathrm{relative}}=g_1 H_1,
\qquad g_1,g_2,g_3\in\mathbb R .
\]

The coefficient in each nonzero direction is the trace quotient of S.IV.4(viii)(h). The vanishing of its residual there tests the proportionality required here.
For a common coupling of a factor, the same scalar must give the proportionality for its generator directions. When this factorization is established, show that the fixed-observable response contracts these scalar couplings with their generator responses:
\[
\delta_{H_{\rm eff}^{LR}}p_{\mu,a}^\alpha
=
g_3\,\delta_{H_3}p_{\mu,a}^\alpha
+
g_2\,\delta_{H_2}p_{\mu,a}^\alpha
+
g_1\,\delta_{H_1}p_{\mu,a}^\alpha .
\]

From (iii) derive
\[
\boxed{
\delta_{H_{\rm eff}}p_{\mu,\mathrm{loc}}^\alpha
=
-\delta_{H_{\rm eff}}p_{\mu,\mathrm{inc}}^\alpha
}.
\]
In each derived sector determine the directions with zero response. To establish a force in a sector, exhibit a nonzero response on an occupied incident support and show its equal and opposite contribution to the local advance. The finite transfer over the hop is \(\operatorname{Tr}(\rho D_{\mu,\mathrm{loc}}^\alpha)\).

#### (vii) Quadratic response of the same comparison

Let \(C_-\) and \(C_+\) be the orthogonal support projections of the two positive rank-one corners of S.III.3(i), expressed in the same comparison. For the symmetry variation on the forward side, show
\[
\left.\frac{d}{d\epsilon}
\left(1-\operatorname{Tr}
\left(C_-\,\overline{e^{i\epsilon H}}[C_+]\right)\right)\right|_0
=
\operatorname{Tr}\!\left(H\,i[C_-,C_+]\right).
\]

At a coincident corner \(C\), put \(D_H=i[H,C]\). Show that the quadratic term of the same overlap gives the Bures pairing
\[
g_{\mathrm B}(H,K)=\tfrac12\operatorname{Tr}(D_HD_K).
\]
Using \(CD_H+D_HC=D_H\), derive the symmetric logarithmic derivative \(2D_H\) on this pure-state comparison and the quantum Fisher pairing \(4g_{\mathrm B}(H,K)\). This quadratic pairing gives the sensitivity of the corner comparison. The momentum changes in (v) give the direction and amount of the transfer.

### S.IV.6. Bosonic generators and the rank-two spin case

#### (i) The generators of the neutral plaquette action

Fix a parent \(j\in\Lambda^k\). Use the boundary algebra \(\mathfrak M_j\) of S.IV.1(i), and let \(\mathcal E_{j,c}=\operatorname{Ran}\mathsf P_c^{(j)}\) be a retained defect sector of S.IV.2(i). The algebra \(\mathcal B_j\subseteq B(\mathfrak M_j)\) is generated by the corner projectors \(\mathsf E_{in}^{(j;L,R)}\) and the six plaquette adjoint actions \(\overline W_\Pi^{(j)\mu\nu}\). A unitary on \(\mathfrak M_j\) preserves the represented defect data when it commutes with these maps in the ordered basis of S.IV.0 (“The receiving boundary coordinates of a realized branch”). S.IV.2(iv) defines the neutral record observables of the realized branch, and S.IV.2(v) tests their symmetry actions against these defect maps.

For a Hermitian operator \(H\in B(\mathfrak M_j)\), show that
\[
\boxed{
\begin{aligned}
&e^{i\epsilon H}\circ A=A\circ e^{i\epsilon H}
&&\text{for every } \epsilon\in\mathbb R,\ A\in\mathcal B_j\\
&\qquad\Longleftrightarrow\quad
H\circ A=A\circ H
&&\text{for every }A\in\mathcal B_j .
\end{aligned}
}
\]
Differentiate at \(\epsilon=0\) for the forward implication. For the converse, every power of \(H\) commutes with \(A\), so the exponential does as well. In particular, \(H\) commutes with \(\mathsf P_c^{(j)}\) and acts within \(\mathcal E_{j,c}\).

Use the common stationary symmetries of S.IV.4(i) to obtain the represented group \(K_j\) on the sum of the retained sectors. For a differentiable family \(G(\epsilon)\in K_j\) with \(G(0)=I\), show that \(-iG'(0)\) is Hermitian. On a complete rectangular sector where the realized action is \(G_L(\epsilon)XG_R(\epsilon)^\dagger\), use \(H_L=-iG_L'(0)\) and \(H_R=-iG_R'(0)\) in identity coordinates. Show, for every \(X\in\mathcal E_{j,c}\), that
\[
\boxed{
\left.\frac{d}{d\epsilon}
\bigl(G_L(\epsilon)XG_R(\epsilon)^\dagger\bigr)
\right|_{\epsilon=0}
=i(H_LX-XH_R).
}
\]
This applies in particular to the defect samples
\(\bigl(\mathsf P_c^{(j)}\circ\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}\bigr)[Z]\)
with \(Z\in\mathfrak M_j\). **The bosonic gauge directions are the infinitesimal generators of the realized neutral action on those sectors.** A real basis of the represented generator space gives the independent directions.

#### (ii) Spin of the defect and of its generators

Consider the complete rectangular case of S.IV.2(v) with a two-dimensional right support \(S=\operatorname{Ran}P_R\). Let \(r=\operatorname{rank}P_L\) and use the Pauli matrices \(\sigma_a\), \(a\in\{x,y,z\}\), in an orthonormal basis of \(S\). For \(u\in SU(S)\), the right action on \(\mathcal E_{j,c}=P_L\mathfrak M_jP_R\) is \(\rho_{LR}(I_r,u)[X]=Xu^\dagger\). Its Hermitian generators are \(H_{\mathrm{right},a}[X]=-X\sigma_a/2\). Show
\[
\boxed{
\sum_{a\in\{x,y,z\}}
(H_{\mathrm{right},a}\circ H_{\mathrm{right},a})[X]
=\tfrac34 X,
\qquad
\rho_{LR}(I_r,-I_2)[X]=-X.
}
\]
Each row of \(X\) carries the dual of the two-dimensional defining representation. Its Casimir eigenvalue is \(\tfrac34=\tfrac12(\tfrac12+1)\), so it is a spin-\(\tfrac12\) doublet for this action.

Now let \(H_R=H_R^\dagger\in B(S)\) be a right generator. Conjugating its action \(X\mapsto-XH_R\) by \(\rho_{LR}(I_r,u)\) gives \(X\mapsto-X\overline u[H_R]\). Thus the generators themselves transform by \(H_R\mapsto uH_Ru^\dagger\). Show that
\[
\boxed{
\sum_{a\in\{x,y,z\}}
\left[\frac{\sigma_a}{2},
      \left[\frac{\sigma_a}{2},H_R\right]\right]
=
2\left(H_R-\frac{\operatorname{Tr}H_R}{2}I_2\right).
}
\]
The identity line has Casimir zero. The traceless Hermitian part has Casimir \(2=1(1+1)\) and is the spin-\(1\) triplet spanned by \(\sigma_x,\sigma_y,\sigma_z\). This gives the two spins from the action on the defect and the induced action on its generators.

For the spatial spin identification, use the rooted Pauli frame of S.III.3(i)–(ii). Its spatial rotation is given by
\[
\overline u[\sigma_b]=\sum_{a\in\{x,y,z\}}R(u)_{ab}\sigma_a .
\]
Compare the same rotation on the defect factor using the matched boundary coordinates of S.IV.0(ii). On a factor claimed to carry spatial spin \(\tfrac12\), show that the realized action \(G_L(u)XG_R(u)^\dagger\) agrees with \(Xu^\dagger\) in those coordinates. The matrix \(R(u)\) is also the spin-\(1\) action on the spatial components of a gauge field with a fixed internal generator label. For that identification, the represented spatial components must transform by this same \(R(u)\).

#### (iii) Fermionic exchange on the spinor factor

Use one copy of the dual spinor \(S^*\) in the defect sector. On its exterior space \(\mathbb C\oplus S^*\oplus\bigwedge^2 S^*\), define \(a_j^\dagger(\xi)[\omega]=\xi\wedge\omega\) for \(\xi\in S^*\), and let \(a_j(\xi)\) be its adjoint for the exterior inner product. For an orthonormal pair of modes \(\xi_1,\xi_2\), show
\[
\boxed{
\begin{aligned}
a_j^\dagger(\xi_p)a_j^\dagger(\xi_q)
+a_j^\dagger(\xi_q)a_j^\dagger(\xi_p)&=0,\\
a_j(\xi_p)a_j^\dagger(\xi_q)
+a_j^\dagger(\xi_q)a_j(\xi_p)&=\delta_{pq}I .
\end{aligned}
}
\]
The one-defect space is \(S^*\) and carries the spin-\(\tfrac12\) action of (ii). Alternation gives the exchange minus sign and makes two additions in the same mode vanish.

To identify this exterior action with the stationary defect sectors, compare it with the actual two-copy action in S.IV.4(i). On the copy \(S^*\otimes S^*\), the exterior two-defect projection sends \(\xi\otimes\eta\) to \(\tfrac12(\xi\otimes\eta-\eta\otimes\xi)\). Show that the stationary two-defect selection has this action under \(\Phi_j^{(2)}\), and that the represented addition maps agree with exterior multiplication. These are the comparisons that establish fermionic exchange for the spin-\(\tfrac12\) defect.

