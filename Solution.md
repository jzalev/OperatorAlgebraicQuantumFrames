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

Lean checks each proof against its formal statement. The [comparator](comparator.json) checks that the statements of these two theorems match their declarations in [Challenge.lean](Challenge.lean). It also checks the two definitions supplied by the Solution. The other compared results are the [boundary support](Solution/JointBase.lean#L6256) [C033], [detection of a defect type](Solution/JointBase.lean#L4448) [G026(d)] and [reduction of the metric and Einstein contraction](Solution/JointBase.lean#L4638) [G027(b)]. For a given event map, the [regional projector](Solution/JointBase.lean#L1289), [pushforward](Solution/JointBase.lean#L1361) and [unique value at positive weight](Solution/JointBase.lean#L1368) complete the comparison and give the event reduction of G028(c)(ii) and C043(a). Each selected declaration cites the relevant section of the Solution. The two definitions specify how to calculate the source coefficients and their normalization [G028(a)].

The supplementary theorem [joint_child_recovery](Solution.lean#L99) fixes the windows and ordered tangent axes of the construction. Among representations satisfying the geometric conditions of G025(a), G026(a–b) and G027(a), exactly one reconstructs every labelled child operator [D032]. The proof of [child_reading_iff](Solution/ChildReading.lean#L154) identifies this condition with agreement of the four measurement effects [C028]. For the phase family, [measured_event_recovery](Solution.lean#L159) proves equality of the signed squared intervals when the coherent columns agree and both representations satisfy the same measurement and ordered-axis conditions [S.III.3(ii, vi)]. The Lean build also proves the orthogonality of the active sector projections and preservation of every defect image by their sum [C041(a)].

[Solution/Parts.lean](Solution/Parts.lean) imports supporting results from
[the original proofs](Solution/Original/) and
[the extensions](SolutionExtensions/). These include results used in the
exposition beyond the declarations selected for comparison. Each Lean
declaration specifies the assumptions under which it applies.

See [the verification instructions](README.md#check-the-lean-proof) to
build the two modules separately and compare their statements.
