# IsospectralCore

Shared Lean 4 (`v4.37.0-rc1`, module system) core for the
[`kejace/isospectral`](https://github.com/kejace/isospectral) programme on isospectral hyperbolic surfaces. Built on
TauCeti.

## Modules

- `IsospectralCore.HyperbolicSurface`: closed orientable hyperbolic surfaces (`ClosedHyperbolicSurface`), their Laplacian,
  and the relations `Isospectral` (same spectrum with multiplicities) and `Isometric` (orientation may be reversed).
- `IsospectralCore.Lift`: an isometry between two quotients of the hyperbolic plane lifts to an element of `PGL(2, ℝ)`,
  and the lift conjugates one group into the other.
- `IsospectralCore.Trace`: traces of lifts to `SL(2, ℝ)` of elements of order 2, 4 and 6, conjugation, and the trace bound
  for an element which fixes a point.
- `IsospectralCore.MatrixNorm`: the squared Frobenius norm, its submultiplicativity, and balancing a matrix of determinant
  one by conjugation.
- `IsospectralCore.Betti`: the first rational homology and its invariance under homeomorphisms.
- `IsospectralCore.FreeAction`: an action without fixed points is cancellative.

Sunada's theorem, almost conjugate subgroups, triangle groups and the area formula come from TauCeti.

## Build

```sh
lake build IsospectralCore
```
