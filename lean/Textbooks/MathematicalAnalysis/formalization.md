# Mathematical Analysis: formalization boundary

This document owns this book's mathematical prerequisites under the
[repository Lean policy](../../../docs/formalization.md), which governs standard
interfaces, independent proofs, and citations. These assumptions apply only to
this book.

## Starting structures

Accept classical logic with choice, elementary sets and functions, induction,
well-ordering, and the arithmetic and order of the natural numbers, integers,
and rationals. Assume the existence of an ordered field of real numbers
containing the rationals and satisfying the least-upper-bound property.
Constructing the reals from the rationals is outside the scope of this book.

## Accepted results

- Elementary finite counting, finite sums and products, and integer powers.
- Elementary polynomial algebra through evaluation, degree rules, division,
  and the factor theorem.

Cite Mathlib results only for prerequisites outside the book's development.
Use standard structures and definitions to represent the mathematical objects.
Prove each result covered by the book locally and reuse that proof in later
arguments, even when Mathlib provides the same result.

## Results developed in this book

Develop ordered sets and fields. Derive the greatest-lower-bound property,
the Archimedean property, density of the rationals, and existence and uniqueness
of positive nth roots of positive reals. Develop the extended real order,
the complex field, conjugation and modulus, and Euclidean inner products and
norms. Prove the Cauchy-Schwarz and triangle inequalities.

Prove that countable unions and finite products of at most countable sets are
at most countable. Establish countability of the integers and rationals and
uncountability of the set of binary sequences. Develop metric spaces and
compactness before proving that every nonempty perfect subset of Euclidean
space is uncountable. Deduce the uncountability of the reals. General cardinal
arithmetic is outside the scope of this book.

Use elementary ball, neighborhood, open-complement, closed-cover, finite-subcover,
epsilon, and open-preimage characterizations as representation interfaces.
Prove the limit-point characterizations of closedness and closure and the
separation characterization of connectedness locally. Connectedness includes
the empty set, and empty ambient spaces remain allowed. Establish continuity
of coordinate maps without assuming equivalence of norms.

Develop numerical sequences and series, continuity, differentiation, and
Riemann-Stieltjes integration. Core results include monotone convergence,
Bolzano-Weierstrass, the Cauchy criterion, intermediate and extreme value
theorems, mean value theorems, and the fundamental theorem of calculus.
Develop uniform convergence of function sequences and series, interchange of
limits, differentiation and integration, and special functions.

Study linear transformations and their continuity before multivariable
differentiation. Prove the inverse function theorem, the implicit function
theorem, and the rank theorem. Develop determinants before integration of
differential forms.

Measure construction, measurable functions, Lebesgue integration, and its
convergence theorems are core developments. Prove the correspondence between
different notions of integration before transferring results between them.

## Scoped external exceptions

None. Measure theory and functional analysis are not alternative prerequisites
for this book's integration theory. Manifold theory and general Stokes theorems
are not blanket prerequisites.
