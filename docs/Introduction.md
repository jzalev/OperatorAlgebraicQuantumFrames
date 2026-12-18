# Introduction

## Abstract

This work presents an operational framework in which algebra is taken as a fundamental physical structure. Using mathematical induction, we construct a family of relational quantum frames. Each local frame is specified by the sequence of its measurement outcomes. We show how this sequence can be used to describe both the particles in a region and the geometry of that region as they appear in subsequent measurements made by that frame.

We begin with a mathematical space having an infinite set of independent directions. These directions, which form its basis, have no preferred order. A forward step of a local frame corresponds to one quantum measurement. We prove that there are four distinct outcomes. Each extends the history to specify a new local frame. All four outcomes arise from a single operation that leaves the net action on the global system unchanged. The frames evolve by reversible unitary operations on the global system. From the internal perspective of each local frame, this constitutes a projective measurement. The history of a frame determines the positions and times it assigns to events, providing a link between quantum information and spacetime.

The mathematics reveals how particles arise as local non-closure defects when outgoing directions are traversed in different orders. The number of possible histories grows by a factor of four with each step. Using induction, we construct operators that distinguish the reachable frame states and describe the transitions between them, forming a closed algebra. Curvature measures the difference between performing two local operations in opposite orders. We show that the nontrivial action of the defect and curvature operators is confined to the same four-dimensional boundary window, on which the unitary group U(4) acts. The algebra separates the defects into a finite set of orthogonal sectors, each corresponding to a distinct type of defect. A class of these defects exhibits the $SU(3)\otimes SU(2) \otimes U(1)$ gauge symmetry of the Standard Model. Event coordinates are obtained from observables relative to each local frame, mapping the frame onto 4-dimensional spacetime. The four one-step displacement vectors expressed in these coordinates determine the local metric tensor, which assigns a signed squared interval to each displacement. We calculate the energy–momentum tensor from the boundary defects and show that, for this family of frames, it is related to the curvature by a local field equation of the Einstein form. The proof of the main theorem has been checked in Lean, a computer program for verifying mathematical proofs. 

## From measurement outcomes to events

In describing a measurement, we usually begin by specifying where and when it took place. Suppose instead that we are given only the results of successive measurements. How do we recover a description of where and when?

Consider the next two measurements of a local frame. Each has four possible outcomes, which we label *t*, *x*, *y* and *z*. There are sixteen ways to continue the history by two steps. How many different positions in spacetime do these sixteen histories describe?

In the construction used in the proof there are fifteen. The histories in which t is followed by z and z is followed by t give the same event coordinates relative to the original local frame. The sequence tells us which outcome came first. The coordinates alone do not.

A local frame experiences one sequence of measurement outcomes. From its present history, however, there are several possible continuations that may place a particle at the same event. To determine how many particles of a given type to expect in a region, we include the contribution of each compatible continuation, with the probability assigned to it by the quantum state.

This gives us a way to ask a more specific question about matter and gravity. From the measurement history of a local frame, can we determine both the distribution of matter and the curvature of spacetime, and show that they satisfy Einstein’s field equation at every event to which the frame assigns a non-zero probability?

The Challenge asks whether such a family of quantum frames exists. The Solution constructs one.

## Methodology

### How consistency guides discovery

Imagine assembling a complicated piece of furniture from a complete set of parts accompanied by instructions containing a few misprints. A panel may fit perfectly in the wrong orientation. Several steps later, the drawer will no longer close, the holes for the hinges will fail to align, and a seemingly unnecessary piece will remain in the box. Together, these difficulties provide considerable information about where the original mistake occurred.

If we used the short screws to assemble the frame, the longer ones left for the runners may obstruct the drawer. By then, retrieving the short screws may mean taking the whole cabinet apart. If we didn't know what the problem was or that there even was a problem, we would think the dresser was designed poorly.

Mathematical consistency provides an effective means of discovery. Just as the same panel must fit the frame and leave room for the drawer to close, each construction must satisfy several established independent relationships.

As the theory develops, the number of independent relationships increases. Consequently, the requirements of consistency become increasingly restrictive. Missing constructions become easier to identify, incorrect interpretations become easier to detect, and mathematical consequences that were never anticipated emerge from the requirement that everything fit together.

This is an important feature of the methodology. The consistency of the mathematics guides the discovery of the mathematics itself.
