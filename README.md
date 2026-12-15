# Unifying particles and gravity with relational quantum frames from algebraic first principles

**Jason Zalev · December 2026**

**How much can a local frame determine from its sequence of measurement outcomes?** This project gives one operator-algebraic construction in which the same sequence determines a branching history, the action of defects on operators and the geometry assigned to events. The main theorem requires these properties to hold together for the same family of frames.

## Read the mathematics

**[Open the interactive reader](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/)** to explore how the Challenge connects to the five parts of the Solution. Select a topic in the graph to jump to its section in the text.

[![Open the reader with the Challenge and Solution graph, table of contents and manuscript side by side](docs/reader-preview.png)](https://jzalev.github.io/OperatorAlgebraicQuantumFrames/atlas/)

Open **Contents** to choose the Introduction, Challenge, any of the five parts of the Solution, or Notation. **Tools → Lean source files** opens the formal statements and proofs. Selecting a Lean citation in the text takes you to the relevant source.

**To read offline**, choose **Code → Download ZIP** on GitHub. Extract the entire ZIP, then double-click [index.html](index.html). The reader opens locally in a browser without a server or internet connection.

- [Introduction](docs/Introduction.md) and [full manuscript (PDF)](docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf)
- [Challenge](Challenge.md) and [formal statement](Challenge.lean)
- [Solution and guide to S.I–S.V](Solution.md) and [formal proof](Solution.lean)
- [Reader controls and build instructions](tools/topic-atlas/README.md)

## What the theorem says

The theorem `PalomarChallenge.GaugeStatements.palomar_challenge` first exhibits an infinite set of labels. It then proves that for every infinite label set the complex square-summable coordinate space is infinite-dimensional and there exists a family with the following properties.

1. Starting at a one-dimensional support, successive advances generate the finite supports. Each history indexes a local frame. The action on the four boundary directions is realized within the ambient operator algebra.
2. The curvature and defect operators have the same range for each pair of directions. The curvature acts nontrivially somewhere. For each local frame, the event geometry and the source calculated from the defect operators satisfy the Einstein equation in [Challenge §C3.2](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance).
3. The active minimal central projections specify the defect sectors. The theorem provides their positive quadratic operators, spectral projections, conjugation and a compatible action on the two orientations of the marked three-by-two matrices. It also relates the history to event observables through the trace identities in [Challenge §C3.2](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance).

The existence proof constructs one such family for each infinite set. It does not claim that every possible choice of frame advances has these properties. The geometric identity concerns the event representation defined here. The result does not establish a continuum limit, identify an empirical gravitational constant or fit observed particle masses. The accompanying text explores further consequences. Each supporting theorem has its own premises and scope.

## Check the Lean proof

Use [Elan](https://github.com/leanprover/elan) and Git. Run the following from the extracted directory containing `lean-toolchain`. The first build needs internet access for Lean, Mathlib and the pinned dependencies. No external physics repository is required.

```sh
lake exe cache get
lake build Challenge Solution
```

The project pins Lean 4.36.0 and Mathlib in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). The `sorry` warnings in `Challenge.lean` mark obligations. The solution is built independently and supplies their proofs and the two source definitions. Compare the modules separately because they declare the same names.

## Check the Palomar targets

On Linux with [Bubblewrap](https://github.com/containers/bubblewrap) available, run the following from the same directory.

```sh
lake comparator --config comparator.json
```

[comparator.json](comparator.json) selects the joint theorem and `PalomarChallenge.Part8Draft.central_resolution_unique`, the uniqueness of the finite set of minimal central projections used to define the sectors. The two definitions to be supplied are `PalomarChallenge.Part9Draft.sourceCoefficients` and `PalomarChallenge.Part9Draft.sourceNormalization`. The former takes the four-by-four family of defect operators as input. [Challenge §C3.2](Challenge.md#c32-event-space-snapshots-and-geometry-under-frame-advance) requires the resulting source and normalization to satisfy the curvature identity for the same family.

The comparison checks the selected declarations against the challenge and permits only `propext`, `Classical.choice` and `Quot.sound`. It does not certify every statement of the exposition. For the registry procedure and independent kernel checks, see the [Palomar submission guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [verification script](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh).

## Authorship and sources

Jason Zalev developed the mathematical framework and reviewed the exposition. OpenAI coding agents assisted with drafting, formalization, proof searches, verification and the offline reader. [S.II.1(iv)](docs/Solution/PartII.md) adapts the history-state construction of Boette and Rossignoli. [formalization.yaml](formalization.yaml) records the scope and provenance.

## Cite as

Zalev, Jason (December 2026). [*Operator-Algebraic Quantum Frames: Unifying particles and gravity with relational quantum frames from algebraic first principles*](docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf). Manuscript.

[Figshare DOI 10.6084/m9.figshare.35322865](https://doi.org/10.6084/m9.figshare.35322865)
