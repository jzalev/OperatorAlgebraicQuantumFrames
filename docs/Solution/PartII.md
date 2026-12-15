## S.II · Boundary results following Part I

The next part constructs the discrete relative flow operators \(\overline{\mathcal U}[\cdot]\) from the frame and path sequence. Its challenge is to prove that their nontrivial boundary action is confined, up to frame gauge, to a \(U(4)\) window independently of the grade, and to derive the plaquette curvature and non-closure defect on that window. The prefix-history rank gives the order-zero Rényi entropy \(S_0(\pi_k^{(j)})=\log(k+1)\) while the complete ensemble action stays unitary. [Lean entropy theorem](../../Solution/Original/part-i-lean-v2/PartIV2.lean#L416)

### S.II.1. The branch flow and the discrete ray

**(i) Define the branch flow.** For a parent \(j\) at grade \(n\) and its child \((j,\mu)\), express the incoming and outgoing ordered operator frames of the same closed refinement in a common comparison grade \(k\ge n+1\). Write their unitary frame representatives as \(\mathcal F_\alpha^{(k)},\mathcal F_\beta^{(k)}\in U(B(\mathcal H_k))\), as in S.I.2(i). Define
\[
U_n^{(j,\mu)}
:=\mathcal F_\beta^{(k)}(\mathcal F_\alpha^{(k)})^\dagger,
\qquad
\boxed{\;
\overline U_n^{(j,\mu)}[X]
:=U_n^{(j,\mu)}X(U_n^{(j,\mu)})^\dagger,
\quad X\in\mathcal A_k=B(B(\mathcal H_k)).
\;}
\]
The order of the factors fixes the direction. For every matrix unit \(E_{ab}^{(k)}\) of Part I,
\[
U_n^{(j,\mu)}\!\left[\mathcal F_\alpha^{(k)}[E_{ab}^{(k)}]\right]
=\mathcal F_\beta^{(k)}[E_{ab}^{(k)}].
\]
For a fixed length-\(k\) word \(j=(\mu_1,\ldots,\mu_k)\), write \(\mathcal F_{k,n}^{(j)}\) for the complete ordered frame after its first \(n\) prefixes have been represented in comparison grade \(k\). Thus, at the \(n\)-th transition,
\[
\mathcal F_\alpha^{(k)}=\mathcal F_{k,n}^{(j)},
\qquad
\mathcal F_\beta^{(k)}=\mathcal F_{k,n+1}^{(j)},
\qquad
U_n^{(\mu_1,\ldots,\mu_{n+1})}
=\mathcal F_{k,n+1}^{(j)}
 \left(\mathcal F_{k,n}^{(j)}\right)^\dagger.
\]
The actual elementary block \(K\) enlarges the prefix history from grade \(n\) to grade \(n+1\). The new ray corner is the one-dimensional innovation in that enlarged history, not the cumulative line \(\mathbb C K[Q_n^{(j)}]=\mathbb C Q_{n+1}^{(j,\mu)}\) by itself. Order each frame so that its new innovation is the next matrix-unit coordinate. The full ordered frames then specify the unitary action on the remaining lines. This is where the choice of unitary completion enters.

**(ii) Define the successive corners from the prefix-history flag.** Fix the Part I word \(j=(\mu_1,\ldots,\mu_k)\). For \(0\le n\le k\), let \(\pi_{k,n}^{(j)}\in B(B(\mathcal H_k))\) be the orthogonal projector obtained by carrying the \(n\)-step prefix history of S.I.2(vi) into grade \(k\) by successive zero extensions. These projectors satisfy
\[
\operatorname{Ran}\pi_{k,0}^{(j)}
\subset
\operatorname{Ran}\pi_{k,1}^{(j)}
\subset\cdots\subset
\operatorname{Ran}\pi_{k,k}^{(j)},
\qquad
\operatorname{rank}\pi_{k,n}^{(j)}=n+1.
\]
Define the successive ray corners by
\[
\boxed{
C_{k,0}^{(j)}:=\pi_{k,0}^{(j)},
\qquad
C_{k,n+1}^{(j)}:=\pi_{k,n+1}^{(j)}-\pi_{k,n}^{(j)}
\quad(0\le n<k).
}
\]
Because consecutive members of this flag differ in rank by one, show that
\[
(C_{k,n}^{(j)})^2=C_{k,n}^{(j)},
\qquad
(C_{k,n}^{(j)})^\dagger=C_{k,n}^{(j)},
\qquad
\operatorname{rank}C_{k,n}^{(j)}=1,
\]
and
\[
C_{k,m}^{(j)}C_{k,n}^{(j)}
=\delta_{mn}C_{k,n}^{(j)},
\qquad
\pi_{k,n}^{(j)}=\sum_{r=0}^{n}C_{k,r}^{(j)}.
\]
Thus the grade and prefix position are algebraic matrix-unit positions of the frame, rather than extra labels attached to an untagged internal representative. At the first identity-labelled step, the cumulative history is
\[
\operatorname{span}\{E_{00},I_2\}
=\operatorname{span}\{E_{00},E_{11}\};
\]
the two ray corners are therefore the orthogonal \(E_{00}\)- and \(E_{11}\)-lines. The fact that the child involution is \(I_2\) in its own internal frame does not identify its innovation corner with the step-zero corner.

Choose the incoming and outgoing ordered frames in (i) with these innovation coordinates aligned. Then demonstrate
\[
C_{k,n+1}^{(j)}
=\overline U_n^{(\mu_1,\ldots,\mu_{n+1})}
 [C_{k,n}^{(j)}],
\qquad 0\le n<k.
\]

**(iii) Show that these steps form one discrete ray.** Retain the successive unitary frame changes from (i); do not replace them by powers of one cyclically completed operator. Because the incoming and outgoing frames are expressed in the same comparison grade \(k\), all the factors below belong to \(U(B(\mathcal H_k))\). Define their ordered cumulative product by
\[
\boxed{
\begin{aligned}
\mathcal U_{k,0\to0}^{(j)}&:=I_{B(\mathcal H_k)},\\
\mathcal U_{k,0\to n+1}^{(j)}
&:=U_n^{(\mu_1,\ldots,\mu_{n+1})}
   \mathcal U_{k,0\to n}^{(j)},
\qquad 0\le n<k.
\end{aligned}
}
\]
Equivalently,
\[
\mathcal U_{k,0\to n}^{(j)}
=
U_{n-1}^{(\mu_1,\ldots,\mu_n)}\cdots
U_1^{(\mu_1,\mu_2)}U_0^{(\mu_1)}.
\]
Each factor is unitary because it is the relative \(\mathcal F_\beta^{(k)}(\mathcal F_\alpha^{(k)})^\dagger\) of two complete ordered frames. Show inductively that
\[
\left(\mathcal U_{k,0\to n}^{(j)}\right)^\dagger
\mathcal U_{k,0\to n}^{(j)}
=
\mathcal U_{k,0\to n}^{(j)}
\left(\mathcal U_{k,0\to n}^{(j)}\right)^\dagger
=I_{B(\mathcal H_k)}.
\]
The adjacent frame factors telescope. Show
\[
\boxed{
\mathcal U_{k,0\to n}^{(j)}\mathcal F_{k,0}^{(j)}
=\mathcal F_{k,n}^{(j)}.
}
\]
Using (ii), prove by induction that
\[
\boxed{
C_{k,n}^{(j)}
=
\overline{\mathcal U}_{k,0\to n}^{(j)}[C_{k,0}^{(j)}],
\qquad 0\le n\le k.
}
\]
No map from \(C_{k,k}^{(j)}\) back to \(C_{k,0}^{(j)}\) is a forward step or is required for unitarity: unitarity follows from the ordered product of the stationary unitary steps. For the endpoint operator used below, write
\[
\boxed{
\mathcal U_k^{(j)}:=\mathcal U_{k,0\to k}^{(j)}.
}
\]
[S.I, prefix history](PartI.md#si2-the-global-unit-corner-frame-bases-and-the-frame-algebra) · [Lean cumulative unitary and telescoping ray](../../Solution/Original/part-i-lean-v2/PartIIV2.lean#L526) · [Lean specialization to the prefix-history corners](../../Solution/Original/part-i-lean-v2/PartIIV2.lean#L703)

**(iv) Boette–Rossignoli sequences and continuous unitary interpolation**

An ordered sequence of unitary superoperators can be combined with an ordered orthogonal basis so that one unitary applies its successive steps through the corresponding matrix blocks. This allows a description by a constant Hermitian generator and a continuous interpolation whose integer samples recover those steps. The construction of Section S.II.1(iv) is adapted from results proven by Boette–Rossignoli (2018), [History states of systems and operators](https://arxiv.org/abs/1806.00956).

**(a) Definition of a Boette–Rossignoli sequence.**

A **Boette–Rossignoli sequence**, abbreviated **Boette sequence**, on \(B(\mathcal H_K)\) is an ordered finite sequence
\[
U_0,\ldots,U_{m-1}\in U(B(\mathcal H_K)).
\]
Its cumulative unitary superoperators are
\[
\boxed{
G_0:=I_{B(\mathcal H_K)},
\qquad
G_{r+1}:=U_r\circ G_r,
\qquad 0\leq r<m.
}
\]
Thus each \(U_r\) acts on the operator Hilbert space \(B(\mathcal H_K)\). Its action on a corner \(C\in\mathcal A_K\) is
\[
\overline U_r[C]:=U_r\circ C\circ U_r^\dagger.
\]

**(b) The unitary shift on the ordered orthogonal basis.**

The purpose of the ordered basis is to place the prescribed transitions in successive blocks of one unitary operator.

Let \(N=m+1\), and let \(\{|r\rangle:0\leq r\leq m\}\) be the ordered orthonormal basis of \(\mathbb C^N\). Its shift components are
\[
S_r:=|r+1\rangle\langle r|,
\quad 0\leq r<m,
\qquad
S_m:=|0\rangle\langle m|.
\]
Each \(S_r\) specifies one basis transition; their sum is the unitary cyclic shift.

For the finite cyclic expression, define the closing block \(U_m:=G_m^\dagger\). Define the unitary transition operator
\[
\boxed{
\mathcal S_{\mathrm{BR}}:=\sum_{r=0}^{m}U_r\otimes S_r
}
\]
on \(B(\mathcal H_K)\otimes\mathbb C^N\).

**Theorem — Any Boette sequence has a unitary transition operator with the prescribed successive blocks.**

Show that
\[
\mathcal S_{\mathrm{BR}}^\dagger\circ\mathcal S_{\mathrm{BR}}
=\mathcal S_{\mathrm{BR}}\circ\mathcal S_{\mathrm{BR}}^\dagger=I,
\]
and that
\[
\boxed{
\mathcal S_{\mathrm{BR}}^{\,r}(|A)\otimes|0\rangle)
=|G_r[A])\otimes|r\rangle,
\qquad 0\leq r\leq m.
}
\]
Unitarity follows by multiplying the orthogonal basis matrix units and using \(U_r^\dagger U_r=I\). The second identity follows by applying the block \(U_r\otimes S_r\) at each successive basis position. The closing block completes this finite cyclic expression. It adds no forward step to the original sequence.

**(c) Any Boette sequence admits a constant Hermitian generator and a continuous interpolation.**

The purpose of this subitem is to exhibit \(e^{-it\mathsf H_{\mathrm{BR}}}\) explicitly as a continuous interpolation of the discrete transition operator.

Write its finite spectral decomposition as
\[
\mathcal S_{\mathrm{BR}}
=\sum_{\theta\in\Theta_{\mathrm{BR}}}e^{-i\theta}\mathsf P_\theta,
\qquad 0\leq\theta<2\pi,
\]
where \(\mathsf P_\theta\) is the orthogonal spectral projector for the displayed eigenvalue. Define
\[
\boxed{
\mathsf H_{\mathrm{BR}}:=\sum_{\theta\in\Theta_{\mathrm{BR}}}\theta\,\mathsf P_\theta,
\qquad
\mathcal S_{\mathrm{BR}}(t):=e^{-it\mathsf H_{\mathrm{BR}}},
\quad t\in\mathbb R.
}
\]
Show that
\[
\boxed{
\mathsf H_{\mathrm{BR}}^\dagger=\mathsf H_{\mathrm{BR}},
\qquad e^{-i\mathsf H_{\mathrm{BR}}}=\mathcal S_{\mathrm{BR}},
}
\]
and
\[
\boxed{
\mathcal S_{\mathrm{BR}}(t+s)
=\mathcal S_{\mathrm{BR}}(t)\circ\mathcal S_{\mathrm{BR}}(s).
}
\]
At every integer sample,
\[
\boxed{
e^{-ir\mathsf H_{\mathrm{BR}}}(|A)\otimes|0\rangle)
=|G_r[A])\otimes|r\rangle,
\qquad 0\leq r\leq m.
}
\]
These identities follow directly by exponentiating the mutually orthogonal spectral projectors. Here \(t\) is the real interpolation parameter. The sequence and its order are supplied by the original unitary superoperators.

[Lean: unitary sequences](../../SolutionExtensions/BoetteSequence.lean) · [Lean: Hermitian interpolation](../../SolutionExtensions/BoetteInterpolation.lean) · [Lean: finite spectral resolution](../../SolutionExtensions/BoetteSpectralResolution.lean)

### S.II.2. The \(U(4)\) boundary-window theorem

Let
\[
\Lambda=\{t,x,y,z\},\qquad
j=(j_1,\ldots,j_k)\in\Lambda^k,
\qquad
j_n\in\Lambda\quad(1\le n\le k),
\]
and let \(\mu\in\Lambda\). Define
\[
(j,\mu):=(j_1,\ldots,j_k,\mu)\in\Lambda^{k+1}.
\]

#### (i) The window factors to be determined

At the global unit-corner frame set
\[
\boxed{
U_{{\rm win},0}^{(0)}=I_4.
}
\]

For \(k\ge1\), define the gauge which cancels the boundary orientation of the parent \(j\) by
\[
\boxed{
\mathcal G_k^{(j)}
:=
I_{B(\mathcal H_{k-1})}
\otimes
\left(U_{{\rm win},k}^{(j)}\right)^\dagger
\in U(B(\mathcal H_k)).
}
\]
At grade zero take \(\mathcal G_0^{(0)}=I_{B(\mathcal H_0)}\). Its adjoint action is
\[
\overline{\mathcal G}_k^{(j)}[\mathcal X]
:=
\mathcal G_k^{(j)}\mathcal X
\mathcal G_k^{(j)\dagger},
\qquad \mathcal X\in\mathcal A_k.
\]
Define the cumulative endpoint operator in its aligned gauge by
\[
\boxed{
\widetilde{\overline{\mathcal U}}_{k}^{(j)}
:=
\overline{\mathcal G}_k^{(j)}
\circ
\overline{\mathcal U}_{k}^{(j)}.
}
\]
Equivalently, at the unbarred level,
\[
\widetilde{\mathcal U}_{k}^{(j)}
=
\mathcal G_k^{(j)}\mathcal U_k^{(j)}.
\]

#### (ii) The typed Pauli branch action

Let \(\sigma_\mu\in U(2)\) be the Pauli matrices of S.I.1(iv). Define their left operator-space actions by
\[
\boxed{
\mathscr K_\mu:B(\mathbb C^2)\to B(\mathbb C^2),
\qquad
\mathscr K_\mu[X]:=\sigma_\mu X.
}
\]
Show, using the trace pairing, that
\[
(\mathscr K_\mu[X]\mid\mathscr K_\mu[Y])
=(X\mid Y),
\qquad
\mathscr K_\mu^\dagger\mathscr K_\mu=I_{B(\mathbb C^2)}.
\]
Consequently,
\[
\mathscr K_\mu\in U(B(\mathbb C^2))\cong U(4).
\]
Thus \(\sigma_\mu\) is the \(U(2)\) Pauli matrix, while \(\mathscr K_\mu\) is its explicitly typed \(U(4)\) left action on the operator window. Its adjoint action on \(B(B(\mathbb C^2))\) is
\[
\overline{\mathscr K}_\mu[\mathcal X]
:=
\mathscr K_\mu\mathcal X\mathscr K_\mu^\dagger.
\]

#### (iii) Inductive cancellation of the preceding gauge

At each possible forward step from the parent \(j\), let
\[
V_{k+1}^{(j)}\in U(B(\mathbb C^2))\cong U(4)
\]
be the one unitary boundary direction supplied by the chosen compatible completion. There is no branch index on \(V_{k+1}^{(j)}\). Part I proves that the compatible-completion ensemble supplies an arbitrary unitary direction, and the complete closed dilation resolves that one direction into its four Pauli-labelled records. Construct the endpoint operators of S.II.1 recursively, beginning with \(\mathcal U_0^{(0)}=I\).

Use the derived identification
\[
B(\mathcal H_{k+1})
\cong
B(\mathcal H_k)\otimes B(\mathbb C^2),
\qquad
\dim B(\mathbb C^2)=4.
\]
Under this identification, the grade-\(k\) direction is represented at grade \(k+1\) by
\[
\mathcal U_k^{(j)}\otimes I_4,
\]
where \(I_4=I_{B(\mathbb C^2)}\).

Suppose the preceding alignment has already been recovered and cancelled as in (i). Using that aligned parent, the single direction \(V_{k+1}^{(j)}\), and the typed branch from (ii), define the four child endpoints by
\[
\boxed{
\begin{aligned}
\mathcal U_{k+1}^{(j,\mu)}
:={}&
\left(I_{B(\mathcal H_k)}\otimes\mathscr K_\mu\right)\\
&\cdot
\left(I_{B(\mathcal H_k)}\otimes V_{k+1}^{(j)}\right)
\left(\widetilde{\mathcal U}_{k}^{(j)}\otimes I_4\right).
\end{aligned}
}
\]
Each factor is unitary, so every \(\mathcal U_{k+1}^{(j,\mu)}\in U(B(\mathcal H_{k+1}))\). Define the child/branch-parent relative by
\[
\boxed{
\begin{aligned}
R_{k+1}^{(j,\mu)}
:={}&
\mathcal U_{k+1}^{(j,\mu)}
\left[
\left(I_{B(\mathcal H_k)}\otimes\mathscr K_\mu\right)
\left(\widetilde{\mathcal U}_{k}^{(j)}\otimes I_4\right)
\right]^\dagger .
\end{aligned}
}
\]

Substitute the recursive definition of the child into this expression. The aligned parent cancels with its adjoint. The remaining branch factor conjugates the one parent direction and gives the explicit identity-prefix equation
\[
\boxed{
R_{k+1}^{(j,\mu)}
=
I_{B(\mathcal H_k)}
\otimes
\left(
\mathscr K_\mu
V_{k+1}^{(j)}
\mathscr K_\mu^\dagger
\right).
}
\]
Thus the four relatives are records of the same inserted direction; no member of the four-tuple is selected independently. This equation also proves, rather than assumes, that the refinement acts identically on the complete inherited matrix algebra. For every \(\mathcal A\in B(B(\mathcal H_k))\), show directly that
\[
R_{k+1}^{(j,\mu)}(\mathcal A\otimes I_4)
=
(\mathcal A\otimes I_4)R_{k+1}^{(j,\mu)}.
\]
For each fixed outcome \(\mu\), the commutant calculation characterizes the relatives that commute with the complete inherited matrix algebra. Every such unitary relative is \(I_{B(\mathcal H_k)}\otimes U\) for a unique \(U\in U(4)\). The tensor embedding is injective. Therefore extracting the last tensor factor from the completed child gives
\[
\boxed{
U_{{\rm win},k+1}^{(j,\mu)}
:=
\mathscr K_\mu
V_{k+1}^{(j)}
\mathscr K_\mu^\dagger.
}
\]
The identity label \(t\) in the parent's ordered Pauli basis gives \(\mathscr K_t=I_4\), so
\[
U_{{\rm win},k+1}^{(j,t)}=V_{k+1}^{(j)}.
\]
Consequently the complete four-window family determines its one parent direction uniquely. Each \(U_{{\rm win},k+1}^{(j,\mu)}\) is a derived child-frame alignment, not an independently selected gauge. Also show the stationary identity insertion on the complete operator space:
\[
R_{k+1}^{(j,\mu)\dagger}
R_{k+1}^{(j,\mu)}=I,
\qquad
R_{k+1}^{(j,\mu)\dagger}
\left(R_{k+1}^{(j,\mu)}X\right)=X.
\]

The corresponding barred endpoint recurrence, using \(\circ\) for composition and applying the rightmost operation first, is
\[
\boxed{
\overline{\mathcal U}_{k+1}^{(j,\mu)}
=
\overline{\left(I_{B(\mathcal H_k)}\otimes\mathscr K_\mu\right)}
\circ
\overline{\left(I_{B(\mathcal H_k)}\otimes V_{k+1}^{(j)}\right)}
\circ
\overline{\left(\widetilde{\mathcal U}_{k}^{(j)}\otimes I_4\right)}.
}
\]
The barred relative is therefore
\[
\boxed{
\overline R_{k+1}^{(j,\mu)}
=
\overline{\left(I\otimes\mathscr K_\mu\right)}
\circ
\overline{\left(I\otimes V_{k+1}^{(j)}\right)}
\circ
\left(
\overline{\left(I\otimes\mathscr K_\mu\right)}
\right)^\dagger.
}
\]

The unbarred recursive definition is equivalently the identity-prefix factorization
\[
\boxed{
\begin{aligned}
&\mathcal U_{k+1}^{(j,\mu)}
\left[
\left(
I_{B(\mathcal H_k)}\otimes\mathscr K_\mu
\right)
\left(
\widetilde{\mathcal U}_{k}^{(j)}\otimes I_4
\right)
\right]^\dagger\\
&\hspace{4cm}
=
I_{B(\mathcal H_k)}
\otimes
U_{{\rm win},k+1}^{(j,\mu)}.
\end{aligned}
}
\]
The left side is fixed by the parent \(j\), its one compatible-completion direction, the branch \(\mu\), and the preceding alignment. Its last tensor factor therefore determines \(U_{{\rm win},k+1}^{(j,\mu)}\); it is not an additional free unitary. The unbarred equality retains the frame-phase convention, while the barred equality records the corresponding projective adjoint actions with \(\circ\).

Starting from the global unit corner at grade zero, prove by induction on \(k\) that this stationary recursion constructs a unitary endpoint and determines the successive window alignment for every finite path \((j_1,\ldots,j_k)\). At every parent the compatible-completion direction is arbitrary in \(U(4)\), while its four child records are forced by the displayed conjugation formula.

[Compatible completions supply every prescribed (U(4)) direction](../../Solution/Original/part-i-lean-v2/EnsemblePartI.lean#L803) · [Lean stationary recursive realization](../../Solution/Original/part-i-lean-v2/PartIIV2.lean#L1057) · [Lean stationary identity insertion](../../Solution/Original/part-i-lean-v2/PartIIV2.lean#L1129)

#### (iv) The four-dimensional boundary support

Define the boundary support by
\[
\boxed{
\Pi_{U(4)}^{(j)}
:=
\sum_{\mu\in\Lambda}
\operatorname{supp}\mathcal C_{k+1}^{(j,\mu)}
=
\left(
\operatorname{supp}\mathcal C_k^{(j)}
\right)
\otimes I_{B(\mathbb C^2)}.
}
\]
Part I gives
\[
\operatorname{Ran}\Pi_{U(4)}^{(j)}
=
\mathbb C Q_k^{(j)}\otimes B(\mathbb C^2),
\qquad
\operatorname{rank}\Pi_{U(4)}^{(j)}=4.
\]

Show that the relative operator in the boxed equation preserves this range and that, under
\[
Q_k^{(j)}\otimes X\ \leftrightarrow\ X,
\qquad X\in B(\mathbb C^2),
\]
its restriction is exactly \(U_{{\rm win},k+1}^{(j,\mu)}\):
\[
Q_k^{(j)}\otimes X
\ \mapsto\
Q_k^{(j)}\otimes U_{{\rm win},k+1}^{(j,\mu)}[X].
\]
Consequently, the inherited factor \(B(\mathcal H_k)\) carries the identity, while the complete relative action visible from \(\mathcal C_k^{(j)}\) acts on the four-dimensional range of \(\Pi_{U(4)}^{(j)}\). The window therefore remains \(U(4)\) for every \(k\).

### S.II.3. Confinement of the nontrivial action to the \(U(4)\) boundary window

Fix
\[
k\ge0,\qquad
j=(j_1,\ldots,j_k)\in\Lambda^k,\qquad
\mu,\nu\in\Lambda.
\]
Let \(\Pi_{U(4)}^{(j)}\), \(\mathscr K_\mu\), and \(\widetilde{\mathcal U}_{k}^{(j)}\) be as established in S.II.2. For each \(\mu\in\Lambda\), define
\[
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
\mathcal U_{k+1}^{(j,\mu)}                         \\
&\left[
\left(
I_{B(\mathcal H_k)}\otimes\mathscr K_\mu
\right)
\left(
\widetilde{\mathcal U}_{k}^{(j)}\otimes I_4
\right)
\right]^\dagger
\Pi_{U(4)}^{(j)}
\Bigg).
\end{aligned}
\]
By S.II.2,
\[
U_\Pi^{(j,\mu)}
=U_{{\rm win},k+1}^{(j,\mu)}
\in
U\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right)
\cong U(4).
\]

For a fixed \(j\), take the four grade-\((k+1)\) endpoints from one complete stationary refinement of the parent ensemble in Part I. Express all four restrictions \(U_\Pi^{(j,\mu)}\) in the same parent boundary coordinates. Part IV.0 determines their joint dependence on the one outgoing compatible-completion direction \(V_{k+1}^{(j)}\) attached to that parent.

At \(k=0\), use the initial parent alignment \(U_{{\rm win},0}^{(0)}=I_4\) from S.II.2.

#### (i) Stationary unitary adjoint action and composition

For
\[
X\in
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right),
\]
define the two-sided unitary adjoint action by
\[
\boxed{
\overline U_\Pi^{(j,\mu)}[X]
:=
U_\Pi^{(j,\mu)}
X
U_\Pi^{(j,\mu)\dagger}.
}
\]
Equivalently,
\[
\overline U_\Pi^{(j,\mu)}
=
\operatorname{Ad}_{U_\Pi^{(j,\mu)}}.
\]
The subsequent equations use the overbar notation.

The overbar specifies a two-sided operation. Its algebraic property depends on the operator placed on both sides:
\[
\overline U[X]=UXU^\dagger
\quad\text{for unitary }U,
\qquad
\overline P[X]=PXP
\quad\text{for an orthogonal projector }P.
\]
The first is a unitary adjoint action. The second is a two-sided compression.

Part I establishes the stationary identity insertion
\[
\mathcal U'
=
\mathcal V^\dagger
\left(
\mathcal V\mathcal U'
\right).
\]
The complete unitary \(\mathcal U'\) is unchanged. The operator \(U_\Pi^{(j,\mu)}\) is the restriction to the local \(U(4)\) window of the relative change of frame produced inside that stationary identity.

For two unitary adjoint actions, define composition by
\[
\boxed{
\left(
\overline U_\Pi^{(j,\mu)}
\circ
\overline U_\Pi^{(j,\nu)}
\right)[X]
:=
\overline U_\Pi^{(j,\mu)}
\left[
\overline U_\Pi^{(j,\nu)}[X]
\right].
}
\]
The rightmost operation is applied first. Therefore
\[
\begin{aligned}
\left(
\overline U_\Pi^{(j,\mu)}
\circ
\overline U_\Pi^{(j,\nu)}
\right)[X]
&=
U_\Pi^{(j,\mu)}
U_\Pi^{(j,\nu)}
X
U_\Pi^{(j,\nu)\dagger}
U_\Pi^{(j,\mu)\dagger}                                \\
&=
\overline{
U_\Pi^{(j,\mu)}U_\Pi^{(j,\nu)}
}[X].
\end{aligned}
\]

Define the adjoint of the unitary adjoint action by
\[
\left(
\overline U_\Pi^{(j,\mu)}
\right)^\dagger[X]
:=
U_\Pi^{(j,\mu)\dagger}
X
U_\Pi^{(j,\mu)}.
\]
Show
\[
\left(
\overline U_\Pi^{(j,\mu)}
\right)^\dagger
\circ
\overline U_\Pi^{(j,\mu)}
=
\overline I_\Pi,
\qquad
\overline I_\Pi[X]=X.
\]

#### (ii) Oriented plaquette

With \(j\) and \(k\) fixed, abbreviate
\[
\overline U_\Pi^\mu
:=
\overline U_\Pi^{(j,\mu)}.
\]
For \(\mu,\nu\in\Lambda\), define the oriented plaquette by
\[
\boxed{
\overline W_\Pi^{(j)\mu\nu}
:=
\overline U_\Pi^\mu
\circ
\overline U_\Pi^\nu
\circ
\overline U_\Pi^{\mu\dagger}
\circ
\overline U_\Pi^{\nu\dagger}.
}
\]
Its implementing unitary is
\[
W_\Pi^{(j)\mu\nu}
:=
U_\Pi^{(j,\mu)}
U_\Pi^{(j,\nu)}
U_\Pi^{(j,\mu)\dagger}
U_\Pi^{(j,\nu)\dagger}.
\]
Show, for every
\[
X\in
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right),
\]
that
\[
\overline W_\Pi^{(j)\mu\nu}[X]
=
W_\Pi^{(j)\mu\nu}
X
W_\Pi^{(j)\mu\nu\dagger}.
\]
Also show
\[
W_\Pi^{(j)\nu\mu}
=
W_\Pi^{(j)\mu\nu\dagger},
\qquad
\overline W_\Pi^{(j)\nu\mu}
=
\overline W_\Pi^{(j)\mu\nu\dagger}.
\]

The parent alignment is the single path-dependent unitary
\[
U_{{\rm win},k}^{(j)}\in U(4)
\]
obtained by the induction in S.II.2. Under the identification
\(\operatorname{Ran}\Pi_{U(4)}^{(j)}\cong B(\mathbb C^2)\), define its adjoint action by
\[
\overline U_{{\rm win},k}^{(j)}[X]
:=
U_{{\rm win},k}^{(j)}
X
U_{{\rm win},k}^{(j)\dagger}.
\]
Show that the plaquette expressed in the parent’s gauge-aligned boundary coordinates is
\[
\boxed{
\widetilde{\overline W}_\Pi^{(j)\mu\nu}
:=
\left(\overline U_{{\rm win},k}^{(j)}\right)^{-1}
\circ
\overline W_\Pi^{(j)\mu\nu}
\circ
\overline U_{{\rm win},k}^{(j)}.
}
\]
The same recursively derived \(U_{{\rm win},k}^{(j)}\) is used for all six ordered pairs at the fixed path \(j\).

Use the common factorization from S.II.2 to show that the complete aligned plaquette has the form
\[
\boxed{
\overline W^{(j)\mu\nu}
=
\overline I_{B(\mathcal H_k)}
\otimes
\overline W_\Pi^{(j)\mu\nu}.
}
\]
Thus its action on the inherited factor is the identity and its remaining action is supported on the \(U(4)\) window.

### S.II.4. Boundary curvature and the quadratic condition

Continue with the fixed \(k\), \(j\), \(\mu\), and \(\nu\) from S.II.3.

#### (i) Boundary curvature

Define the composition commutator by
\[
\left[
\overline U_\Pi^\mu,
\overline U_\Pi^\nu
\right]_\circ
:=
\overline U_\Pi^\mu
\circ
\overline U_\Pi^\nu
-
\overline U_\Pi^\nu
\circ
\overline U_\Pi^\mu.
\]
The local boundary curvature is
\[
\boxed{
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
:=
\left[
\overline U_\Pi^\mu,
\overline U_\Pi^\nu
\right]_\circ.
}
\]
It is a linear operator on
\[
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right).
\]

Show
\[
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}=0
\]
if and only if
\[
\overline U_\Pi^\mu
\circ
\overline U_\Pi^\nu
=
\overline U_\Pi^\nu
\circ
\overline U_\Pi^\mu.
\]
Show that this is also equivalent to
\[
\overline W_\Pi^{(j)\mu\nu}
=
\overline I_\Pi.
\]

At the unbarred level, the last equality is equivalent to
\[
W_\Pi^{(j)\mu\nu}
=
e^{i\theta_{\mu\nu}}I_4
\]
for some \(\theta_{\mu\nu}\in\mathbb R\). The scalar phase cancels in the two-sided unitary adjoint action:
\[
\overline{e^{i\theta_{\mu\nu}}I_4}
=
\overline I_\Pi.
\]

#### (ii) Curvature components

Choose matrix units
\[
E_{ab}^{\mathrm{win}}
\in
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right),
\qquad
0\le a,b<4.
\]
For
\[
\alpha=(a,b),
\qquad
\beta=(i,\ell),
\]
define
\[
\boxed{
\mathcal R_{\alpha\beta}^{(j)\mu\nu}
:=
\operatorname{Tr}
\left[
\left(E_{ab}^{\mathrm{win}}\right)^\dagger
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\left[E_{i\ell}^{\mathrm{win}}\right]
\right].
}
\]

Show that these components reconstruct the complete curvature operator:
\[
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\left[E_{i\ell}^{\mathrm{win}}\right]
=
\sum_{a,b=0}^{3}
\mathcal R_{(a,b),(i,\ell)}^{(j)\mu\nu}
E_{ab}^{\mathrm{win}}.
\]
Consequently, show
\[
\boxed{
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}=0
\quad\Longleftrightarrow\quad
\mathcal R_{\alpha\beta}^{(j)\mu\nu}=0
\quad
\text{for every }\alpha,\beta.
}
\]
This establishes that the component array and the operator curvature contain the same information.

#### (iii) Trace-zero and quadratic curvature

Let
\[
\operatorname{Tr}_{U(4)}
\]
denote the finite-dimensional trace of linear operators on
\[
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right).
\]
Using cyclicity of this trace, show
\[
\begin{aligned}
\operatorname{Tr}_{U(4)}
\left(
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right)
&=
\operatorname{Tr}_{U(4)}
\left(
\overline U_\Pi^\mu
\circ
\overline U_\Pi^\nu
\right)                                               \\
&\quad-
\operatorname{Tr}_{U(4)}
\left(
\overline U_\Pi^\nu
\circ
\overline U_\Pi^\mu
\right)                                               \\
&=0.
\end{aligned}
\]
In the component representation, this is
\[
\boxed{
\sum_\alpha
\mathcal R_{\alpha\alpha}^{(j)\mu\nu}
=0.
}
\]

The removal of the scalar phase gives the corresponding projective trace condition. For a unitary \(U\) on an \(N\)-dimensional space,
\[
\overline U=U\otimes U^*,
\]
and
\[
\det(\overline U)
=
(\det U)^N
(\det U^*)^N
=
1.
\]
The adjoint action determines an implementing Hamiltonian only modulo addition of a scalar multiple of the identity. At grade \(k\), the compatible choices are refined by the Pauli-channel record \(j\in\Lambda^k\), giving \(4^k\) gauge-distinct projective Hamiltonian classes. Within each class choose the projective logarithm branch
\[
\overline H^{(j)}=-i\log\overline U^{(j)},
\qquad
\operatorname{Tr}(\overline H^{(j)})=0.
\]
Thus the scalar Hamiltonian ambiguity is absent from both the chosen adjoint-action generator and the curvature commutator, while the finite record \(j\) retains the branch distinguished by the local frame.

Fix the order
\[
t<x<y<z
\]
on \(\Lambda\). Define the degree-one trace curvature by
\[
\boxed{
\mathcal L^{(j)}
:=
\sum_{\mu<\nu}
\operatorname{Tr}_{U(4)}
\left(
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right).
}
\]
Show that the projective unitary adjoint action and cyclicity give
\[
\boxed{
\mathcal L^{(j)}=0.
}
\]

The resulting quadratic curvature condition is
\[
\sum_{\mu<\nu}
\operatorname{Tr}_{U(4)}
\left[
\left(
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right)^\dagger
\circ
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}
\right]
\ge0.
\]
Show that this expression is zero if and only if
\[
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}=0
\qquad
\text{for every }\mu<\nu.
\]
Also show that a common change of basis on the \(U(4)\) window leaves the quadratic expression unchanged. The degree-one trace curvature \(\mathcal L^{(j)}\) is identically zero, while the quadratic Hilbert–Schmidt curvature measures the remaining curvature components and vanishes exactly when they all vanish. No claim that it is nonzero for every window is required here. This is the trace-zero and quadratic curvature condition of Review §§3 and 9.

### S.II.5. Plaquette non-closure on the \(U(4)\) boundary window

Continue with the fixed \(k\), \(j\), \(\mu\), and \(\nu\) from S.II.3 and S.II.4. The boundary support from S.II.2 satisfies
\[
\operatorname{Ran}\Pi_{U(4)}^{(j)}
=
\mathbb C Q_k^{(j)}\otimes B(\mathbb C^2)
\cong
B(\mathbb C^2)
\cong
\mathbb C^4.
\]
Consequently,
\[
U\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right)
\cong U(4),
\qquad
B\!\left(\operatorname{Ran}\Pi_{U(4)}^{(j)}\right)
\cong M_4(\mathbb C).
\]
Thus the window carrier has dimension four, its unitary transformations belong to \(U(4)\), and the operators on which those transformations act form \(M_4(\mathbb C)\).

#### (i) The \(U(4)\) plaquette

The four restricted child-window unitaries \(U_\Pi^{(j,\mu)}\in U(4)\) were defined in S.II.3. They are distinct from the single parent alignment \(U_{{\rm win},k}^{(j)}\) used to gauge-align their plaquette.
Define the window plaquette by
\[
\boxed{
W_{\mathrm{win}}^{(j)\mu\nu}
:=
U_\Pi^{(j,\mu)}
U_\Pi^{(j,\nu)}
U_\Pi^{(j,\mu)\dagger}
U_\Pi^{(j,\nu)\dagger}
\in U(4).
}
\]
Show that this is the implementing unitary of the adjoint-action plaquette from S.II.3:
\[
\boxed{
\overline W_\Pi^{(j)\mu\nu}[X]
=
W_{\mathrm{win}}^{(j)\mu\nu}
X
W_{\mathrm{win}}^{(j)\mu\nu\dagger},
\qquad
X\in M_4(\mathbb C).
}
\]
In particular, a unitary \(X\) belongs to \(U(4)\), while the same equation also applies to the corners and projections in \(M_4(\mathbb C)\).

#### (ii) Non-closure on the window

Define the plaquette non-closure defect by
\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}
:=
\overline W_\Pi^{(j)\mu\nu}
-
\overline I_\Pi.
}
\]
The word **defect** denotes this residual operator; it may vanish for a closing plaquette. It is a linear operator on \(M_4(\mathbb C)\). For every \(X\in M_4(\mathbb C)\),
\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]
=
W_{\mathrm{win}}^{(j)\mu\nu}
X
W_{\mathrm{win}}^{(j)\mu\nu\dagger}
-
X.
}
\]

Show that the plaquette closes on a specified \(X\) exactly when
\[
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}[X]=0,
\]
equivalently,
\[
W_{\mathrm{win}}^{(j)\mu\nu}X
=
XW_{\mathrm{win}}^{(j)\mu\nu}.
\]

Show that the plaquette closes on the complete \(U(4)\) window exactly when
\[
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}=0,
\]
equivalently,
\[
\overline W_\Pi^{(j)\mu\nu}
=
\overline I_\Pi,
\]
or, at the implementing-unitary level,
\[
W_{\mathrm{win}}^{(j)\mu\nu}
=
e^{i\theta_{\mu\nu}}I_4
\]
for some \(\theta_{\mu\nu}\in\mathbb R\).

Using S.II.4, show
\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}=0
\quad\Longleftrightarrow\quad
\overline{\mathfrak R}_{\Pi}^{(j)\mu\nu}=0.
}
\]
The curvature is the additive composition commutator, while the non-closure defect is the finite plaquette residual.

#### (iii) Orientation and boundary support

Using
\[
\overline W_\Pi^{(j)\nu\mu}
=
\overline W_\Pi^{(j)\mu\nu\dagger},
\]
show
\[
\boxed{
\overline{\mathfrak D}_{\Pi}^{(j)\nu\mu}
=
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu\dagger}.
}
\]

Finally, use the factorization in S.II.3 to show that the complete aligned defect is
\[
\boxed{
\overline{\mathfrak D}^{(j)\mu\nu}
=
\overline I_{B(\mathcal H_k)}
\otimes
\overline{\mathfrak D}_{\Pi}^{(j)\mu\nu}.
}
\]
Therefore all nontrivial plaquette non-closure is confined to the same \(U(4)\) boundary window established in S.II.2 and S.II.3.

