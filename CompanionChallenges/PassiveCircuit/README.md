# A tree of conditional unitaries seen from a rank-one frame

**Companion challenge to Operator Algebraic Quantum Frames · Quantum foundations**

When a local frame advances by one measurement, what happens to the circuit it has accumulated, and which part of the original evolution describes the remaining possibilities?

The circuit is considered **passive** because it is endogenous to the [OAQF frame update (S.V.0)](../../docs/Solution/PartV.md#sv0-the-joint-operator-of-a-closed-refinement) and exists for Platonic mathematical reasons without hardware being present ([Lean construction, `passive_circuit`](Proofs/PassiveCircuitSolution.lean#L284-L294)). At a local history $j$, the boundary operator $V_j\in U(4)$ acts on the window ([S.II.2(iii)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/fb366933cb9be7413c7e5112cbed41fd502d6d88/docs/Solution/PartII.md?plain=1#L330-L345)). The four Pauli components of its output control the shift of the outcome register. A local frame's history selects a continuation already encoded in the closed evolution, without any additional gate.

Every finite-dimensional unitary operator can be represented by a circuit of quantum gates. A sequence of measurement outcomes gives the address of a leaf in the tree of histories ([S.I.2(vi)](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/fb366933cb9be7413c7e5112cbed41fd502d6d88/docs/Solution/PartI.md?plain=1#L547-L553)). Here that address indexes an entire continuation circuit. The circuit at $jx$, for instance, already occurs as a block after the first gate at $j$ is factored out. The mathematical question is whether the same closed evolution determines both that block and the new layer of the instantaneous frame.

## One tree and two updates

Take $\Lambda=\{t,x,y,z\}$, a word $j\in\Lambda^k$ and a finite horizon $L$. Let $N_{j,L}$ denote the continuation operator read from the closed evolution in the frame at $j$. A tilde extends an operator by the identity on the later positions, keeping the common window last.

Prove that every cut after $d$ additional symbols satisfies

$$
N_{j,d+L}\widetilde N_{j,d}^{\dagger}
=\sum_{\eta\in\Lambda^d}|\eta\rangle\langle\eta|\otimes N_{j\eta,L}.
$$

At a fixed final grade, advancing one step selects the block $N_{j\mu,L}$ from the four child blocks. At the same time, the circuit already accumulated in the instantaneous frame grows from $k$ recorded positions to $k+1$. Prove that the inherited circuit and the successor circuit determine the intervening layer uniquely, even among arbitrary candidate matrices.

The $4^d$ labels count addresses. Equal operators may occur at different addresses. Reading a block is defined even at a zero-weight address. Conditioning the root state requires positive weight.

![The four-way tree of residual circuits. The x child of j is highlighted.](Problem/PauliCircuitTree.png)

Write $D_j$ for the gate that performs one step at $j$. For example, advance from $j$ to $jx$ with two symbols left before a fixed final grade. The new continuation is $N_{jx,1}=D_{jx}$. With three symbols left before the advance, the new continuation is $N_{jx,2}$ and its second layer contains $D_{jxt},D_{jxx},D_{jxy},D_{jxz}$. The diagram leaves a general $L$ steps after two advances.

## Why the circuit matters

The window's four Pauli branches control a cyclic shift of the record. In the ordered binary coordinates $t,x,y,z=00,01,10,11$, a Toffoli computes the carry and two CNOTs complete the shift. The receiving label controls the Pauli orientation. The complex window supplies the amplitudes and phases. These gates describe factors of the existing operators. No hardware or independent observer action enters the construction.

![One hop and the binary factorization of its controlled shift.](Problem/WindowBinaryShift.png)

Let $V_j$ act on the window, let $\mathsf S$ add the branch label to the register modulo four, and let $\mathsf K^\dagger$ apply the receiving orientation. Reading the circuit from left to right gives the operator product in reverse order.

$$
\boxed{D_j=\mathsf K^\dagger\,\mathsf S\,(I_4\otimes V_j).}
$$

After three steps, the first gate has one address, the second has four and the third has sixteen. Each earlier outcome supplies a control for the next gate. The upper panel shows these controls. The lower panel follows the frame comparisons along a single chosen history.

![Three layers of the continuation and the separate leaf-controlled branch comparisons.](Problem/LeafFlowCircuit.png)

In the lower panel, the histories of a fixed length label a basis of the control register. Each basis vector selects its own [unitary branch flow](Proofs/LeafFlowCircuit.lean#L76-L83). These flows form the diagonal blocks of a single unitary operator.

The ordered branch comparisons transport the successive innovation corners. Their sum, including the initial corner, gives the history projector used in the passive reading. The instantaneous frame remains rank one while the retained history has rank $k+1$, including for repeated $t$.

## Relationship to the other OAQF challenges

The [main OAQF challenge](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/fb366933cb9be7413c7e5112cbed41fd502d6d88/Challenge.md) concerns joint realization of geometry and defect sectors. This companion asks how the closed evolution determines the circuit seen at a particular history. The [mixed-state propagation companion](https://github.com/jzalev/OperatorAlgebraicQuantumFrames/blob/fb366933cb9be7413c7e5112cbed41fd502d6d88/CompanionChallenges/MixedStatePropagation/README.md) follows the evolution of sector counts in the resulting descriptions.

The [problem](Problem/PassiveCircuitChallenge.lean) states the two claims. The proof of `PalomarChallenge.CircuitEdition.passive_circuit` in [PassiveCircuitSolution.lean](Proofs/PassiveCircuitSolution.lean) includes the [passive perspective](Proofs/PassivePerspectiveSolution.lean).
