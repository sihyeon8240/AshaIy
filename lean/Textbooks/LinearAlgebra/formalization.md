# Linear Algebra: formalization boundary

This document owns this book's mathematical prerequisites under the
[repository Lean policy](../../../docs/formalization.md), which governs standard
interfaces, independent proofs, and citations. These assumptions apply only to
this book.

## Starting structures

Accept classical logic, elementary sets and functions, induction, finite counting,
and finite sums and products. Accept fields and the basic arithmetic of the real
and complex numbers, including real order, nonnegative square roots, complex
conjugation, and modulus.

## Accepted results

- Elementary integer number theory through divisibility, the division and
  Euclidean algorithms, gcd and Bézout's identity, prime factorization, and
  basic congruences.
- Coefficient arithmetic, scalar evaluation, and elementary degree rules
  for polynomials in `K[t]` over a field `K`.

## Results developed in this book

Develop finite-dimensional vector spaces, bases and exchange, dimension, linear
maps and matrices, rank-nullity, orthogonality and Gram-Schmidt, determinants,
characteristic polynomials, eigenvalues, spectral results, polynomial evaluation
at matrices and endomorphisms, triangulation, Cayley-Hamilton, minimal
polynomials, and the selected convex-set results.

In Chapter XI, develop division with remainder, the Euclidean algorithm, the
factor theorem, root bounds, gcd, Bézout's identity, and unique factorization
in `K[t]`. Use these results to prove primary decomposition.

Standard vector-space and linear-map structures represent the objects; their
availability does not make these results prerequisites. Arbitrary-dimensional
basis existence and analytic compactness or separation theorems are outside the
accepted background.

## Scoped external exceptions

For the eigenvalue count in Chapter VIII only, accept the degree bound on
the number of roots of a nonzero scalar polynomial.

Accept the fundamental theorem of algebra for complex eigenvalue existence and
triangularization, where polynomial splitting is needed. Prove its
linear-algebra consequences locally.

For the continuous-function and Fourier examples in
Scalar Products and Orthogonality (`scalar-products-and-orthogonality`) only, accept
continuity, definite-integral linearity and positivity, elementary change of
variables and integration of trigonometric and complex exponential functions.
These examples do not assume Fourier convergence, completeness, or the existence
of infinite-dimensional bases.
