# `lean-convex-geometry`

[![CI](https://github.com/egor1729/lean-convex-geometry/actions/workflows/ci.yml/badge.svg)](https://github.com/egor1729/lean-convex-geometry/actions/workflows/ci.yml)
[![API Docs](https://github.com/egor1729/lean-convex-geometry/actions/workflows/docs.yml/badge.svg)](https://egor1729.github.io/lean-convex-geometry/docs/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A Lean 4 + Mathlib library for metric, polyhedral, volumetric, spherical, and asymptotic convex geometry in finite-dimensional real inner product spaces and $\mathbb{R}^n$.

## Highlights

- **Metric & Duality** — Support functions, Blaschke selection, metric projection, polarity, and Legendre–Fenchel duality with Fenchel–Moreau biconjugation and functional polarity.
- **Polytopes** — General-position density, simplex volume and Dirichlet barycentric moments, covariance-trace isoperimetry, combinatorial convexity, Weyl–Minkowski $V \leftrightarrow H$ duality, pulling triangulations, Laguerre/power-cell subdivisions, radial facet-cone tiling, Gruber's and Ludwig's local paraboloid approximation limits, and Ludwig's asymptotic polytopal approximation theorem for the Euclidean ball.
- **Spherical & 3D Geometry** — Spherical trigonometry, unique `O(E)`-invariant spherical probability and Hausdorff bridge, spherical caps and Ball's exponential cap bound, facet-cone symmetric differences, higher spherical moments and Miles's random simplex second moment, affine and spherical Blaschke–Petkantschin formulas, sector volumes, and tetrahedron volume.
- **Volume & Symmetrization** — Translative covers, Brunn–Minkowski with homothety equality, Rogers–Shephard, Grünbaum's halfspace inequality, Graf–Luschgy finite quantization lower bounds, Nikodym-to-Hausdorff ball stability, Minkowski surface area (as genuine parallel-volume right derivative and Hausdorff measure), isoperimetric rigidity, and Steiner symmetrization.
- **Affine & Asymptotic Geometry** — Unified ellipsoids, John and Löwner ellipsoids, isotropic position, isotropic constant bounds, Fradelizi and Hensley hyperplane-slice theorems, Blaschke–Santaló and Urysohn inequalities with equality characterizations, Banach–Mazur compactness, and Dvoretzky's theorem.
- **Analysis & Probability** — Borell–Brascamp–Lieb, higher-rank geometric Brascamp–Lieb, measurable reverse Brascamp–Lieb, log-concave measures with weak-limit closure, Borell's lemma, Kahane–Khintchine reverse Hölder, needle localization, Remez and Carbery–Wright polynomial anticoncentration, Euclidean heat flow, Gaussian width, Gaussian and spherical concentration, and Schläfli's sign-vector count with Wendel's random-cone probabilities.

## Build

```bash
lake exe cache get
lake build
```

### Independent Statement Audit

[`Challenge.lean`](Challenge.lean) states 37 theorems using Mathlib imports. The sandboxed Comparator checks them against [`Solution.lean`](Solution.lean). Mathematical sources, provenance, and theorem alignment are in [`formalization.yaml`](formalization.yaml).

### Use as a Dependency

Add to `lakefile.toml` (release tags are named after the Lean version in [`lean-toolchain`](lean-toolchain); pick the [release](https://github.com/egor1729/lean-convex-geometry/releases) matching your toolchain, or pin a commit SHA, for reproducibility):

```toml
[[require]]
name = "lean-convex-geometry"
git = "https://github.com/egor1729/lean-convex-geometry.git"
rev = "main"  # or a release tag / commit SHA
```

```lean
import ConvexGeom
-- or a layer / single module, e.g. ConvexGeom.Volume.BrunnMinkowski
```

## Documentation

- [Conventions and proof routes](docs/CONVENTIONS.md)
- [Roadmap](docs/ROADMAP.md)
- [Contribution guidelines and verification commands](CONTRIBUTING.md)
- [Citation metadata](CITATION.cff)
