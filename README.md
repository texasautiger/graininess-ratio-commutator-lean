# Graininess ratio and commutator algebra

Lean 4 and mathlib formalization accompanying John M. Davis's *Graininess Ratio and Commutator Algebra on Discrete Time Scales*. The local calculus uses the convention that the first superscript acts first. Thus the paper's commutator on functions is `nabla (delta f) - delta (nabla f)`, with the jump arguments suppressed.

[Read the revised PDF](paper/graininess_ratio_commutator_algebra_lean.pdf) or [open its LaTeX source](paper/graininess_ratio_commutator_algebra_lean.tex).

| Manuscript topic | Lean module | Content |
| --- | --- | --- |
| Discrete jumps and Key Identity | [Hilger](GraininessRatio/Hilger.lean), [Geometry](GraininessRatio/Geometry.lean), [Identity](GraininessRatio/Identity.lean) | Neighborhood derivative definitions, infimum and supremum jumps on a closed subset of ℝ, the order characterization at scattered points, and mixed derivatives |
| Centered Laplacian and commutator | [Local](GraininessRatio/Local.lean), [Consequences](GraininessRatio/Consequences.lean) | Factorizations, stencil, commutation at a point for all test functions, magnitude and both spectral reordering equivalences |
| Operator algebra | [Operators](GraininessRatio/Operators.lean) | Iterated adjoints for a skew relation, product decomposition, shifted multiplication commutators and a bounded supremum estimate |
| Measures and integrals | [Measures](GraininessRatio/Measures.lean), [Atomic](GraininessRatio/Atomic.lean) | Change of density for positive finite atomic weights by taking counting measure as the base, almost-everywhere Radon–Nikodym identity under σ-finiteness, pointwise density on positive atoms, same-set integration and the half-open endpoint correction |
| Classification and examples | [Lattices](GraininessRatio/Lattices.lean), [Examples](GraininessRatio/Examples.lean), [Accuracy](GraininessRatio/Accuracy.lean) | Integer-indexed classification, lattice stencils, ratio limits and the central-difference error estimate for C⁴ functions |
| Time reversal and mesh geometry | [Duality](GraininessRatio/Duality.lean), [Lattices](GraininessRatio/Lattices.lean), [Consequences](GraininessRatio/Consequences.lean) | Reflected three-point geometry, reciprocal ratio, sign of the logarithm and resolution/skew reconstruction |
| Energy and spectral counterexamples | [Energy](GraininessRatio/Energy.lean) | Weighted squared norms, commutator pairing and an adjacent-basis test for symmetry |

[The structural summary](GraininessRatio/Summary.lean) collects the operator, commutator, atomic density and multiplier identities in a single theorem.

## Results reflected in the revised manuscript

* **Energy bound.** Index a lattice by ℤ with forward steps 1/4 at index 0, 1/64 at index 1 and 1 elsewhere. For the function equal to 2 at 0 and zero elsewhere, the forward-weighted squared norm is 1. The two derivative squared norms are 20 and 2, and the commutator pairing is 15. The counterexample violates the proposed inequality, which would require √40 ≥ 15/2. The revised manuscript explains the role of symmetry in the Cauchy–Schwarz argument.
* **Weighted symmetry.** On that same lattice the centered difference-of-slopes operator has unequal adjacent matrix entries after weighting by the forward masses. The two tested entries are 1 and 1/16. Spectral reordering remains valid at each interior point. An operator-theoretic self-adjointness theorem would need a specified operator, weight and domain.
* **Endpoint masses.** On {0,1}, forward mass is concentrated at 0 and backward mass at 1. The measures are mutually singular. The interior result uses positive weights. Even on ℤ with unit weights, the delta and nabla integrals of f(k)=k from 0 to 1 are 0 and 1 respectively. Change of density compares integrals over the same set. The conventional time-scale interval sums need boundary terms.
* **Adjoint signs.** In an associative algebra with AB=qBA and [A,B]=AB−BA, reversing A and B gives the factor q⁻¹−1. The reverse iterated coefficient is (q⁻¹−1)ᵏ. Ordinary operator composition also reverses the manuscript's left-to-right derivative strings.
* **Classification.** The case c=1 has the arithmetic solution tₖ=t₀+kh₀. The exponential expression A+B cᵏ applies for c≠1. At the accumulation point of the closed quantum lattice the positive-spacing hypothesis fails. Its stencil and ratio apply on the positive orbit.
* **Mesh refinement.** A shrinking geometric mean alone does not force both steps to shrink. With forward step 1 and backward step 1/(n+1) at 0, the forward difference quotient of x² stays 1 while its ordinary derivative is 0. For a differentiable function at a fixed point, both quotients converge to the derivative when both steps tend to zero.
* **Estimates.** The supremum bound uses a common nonempty interior domain where both the ratio minus one and the mixed derivative are bounded. The uniform stencil has pointwise error O(h²) for a C⁴ function.

## Build

```sh
lake update
lake exe cache get
lake build
```
