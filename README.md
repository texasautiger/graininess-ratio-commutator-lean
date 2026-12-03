# Graininess ratio and commutator algebra

Lean 4 formalization of the Key Identity in John M. Davis's *Graininess Ratio and Commutator Algebra on Discrete Time Scales*.

The theorem `GraininessRatio.graininessRatio_identity` states that taking the forward difference and then the backward difference gives μ(t)/ν(t) times the composition in the opposite order. It takes as hypotheses the local jump identities and positive spacings at an interior point. The construction of the jumps on a closed subset of the reals is outside this first result.

With Lean's toolchain manager installed, run:

```sh
lake update
lake exe cache get
lake build
```
