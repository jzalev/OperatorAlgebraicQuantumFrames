# Solution

The Solution develops an algebra of local frames. From this algebra we obtain the two descriptions used in the Challenge. One distinguishes histories by the sequence of measurement outcomes. The other groups histories according to the event coordinates they give relative to a chosen local frame. The mathematical exposition is organized in five parts.

1. [S.I · Closed refinement and enumeration](docs/Solution/PartI.md). Each successive measurement extends the history by one of four outcomes.
2. [S.II · Boundary results following Part I](docs/Solution/PartII.md). The local action is confined to four boundary directions. Comparing the two orders of a pair of operations relates curvature to a defect.
3. [S.III · Forced event reduction of boundary curvature](docs/Solution/PartIII.md). Histories that give the same event coordinates contribute to the field equation at that event.
4. [S.IV · The defect bimodule and its orthogonal sectors](docs/Solution/PartIV.md). The algebra separates the defects into distinct types. We examine the symmetries of these types, the distinction between particles and antiparticles, and the generators of their interactions.
5. [S.V · Nonlocal frames, carriers, and entanglement](docs/Solution/PartV.md). A particle can carry information from a distant event to the local frame. The joint state retains the correlations with its entangled partner.

The section numbers and mathematical notation in these documents are retained
throughout the solution. [Challenge.md](Challenge.md) states the resulting
existence claim and distinguishes its starting assumptions, definitions and
proof obligations.

## The formal proof

[Solution.lean](Solution.lean) proves
`PalomarChallenge.GaugeStatements.palomar_challenge`. It gives an infinite
label set and proves the existence result for every such set. The support
advances, defect sectors, trace identities, and geometric identity all
use the same family. The projection theorem
`PalomarChallenge.Part8Draft.central_resolution_unique` determines the
finite set from which the active sectors are selected.

Lean checks each proof against its formal statement. The [Palomar comparison](comparator.json) checks these two theorems and two supplied definitions. Each selected declaration in [Challenge.lean](Challenge.lean) cites the relevant section of the Solution. The two definitions specify how to calculate the source coefficients and their normalization [G028(a)].

The Lean build also proves two related results outside this comparison. The active sector projections are mutually orthogonal and their sum preserves every defect image [C041(a)]. Whenever the tangent curvature on a face is nonzero, at least one retained sector detects the defect on that face [G026(d)].

[Solution/Parts.lean](Solution/Parts.lean) imports supporting results from
[the original proofs](Solution/Original/) and
[the extensions](SolutionExtensions/). These include results used in the
exposition beyond the declarations selected for comparison. Each Lean
declaration specifies the assumptions under which it applies.

See [the verification instructions](README.md#check-the-lean-proof) to
build the two modules separately and compare their statements.
