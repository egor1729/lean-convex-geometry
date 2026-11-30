# Contributing to `lean-convex-geometry`

## Design Guidelines

- **General building blocks first:** State definitions and theorems at natural Mathlib generality. Reuse existing Mathlib abstractions and add bridge lemmas where helpful.
- **Structural proofs:** Build on existing modules and extract missing general lemmas.
- **Focused commits:** Keep commits small and cohesive (one module, lemma group, or doc change per commit).
- **Module headers and style:** Follow Mathlib's standard linter set (`weak.linter.mathlibStandardSet = true`, 100-character line limit) and include the 3-line Apache-2.0 header at the top of each `.lean` file.
- **Proofs:** Use only `propext`, `Classical.choice`, and `Quot.sound`. Comparator holes are confined to `Challenge.lean`.

## Module Placement

Use the hypotheses and conclusion to choose the module.

| Module | Subject |
| --- | --- |
| `Metric` | Hausdorff distance, support functions, polarity, projections, and metric properties of selectors such as the Steiner point. |
| `Polytope` | Finite convex hulls, face incidence, triangulations, and simplex volume in arbitrary dimension. |
| `Volume` | Volumes of sets, symmetrization, translative covering, and centroids. |
| `IntegralInequalities` | Integral inequalities for functions, including Brascamp–Lieb. |
| `Affine` | John and Löwner positions, Santaló points, and polar volume products. |
| `BanachSpace` | Comparison and sections of norms, including Banach–Mazur distance and Dvoretzky's theorem. |
| `Probability` | Gaussian measure and concentration, and results for laws on the ambient space. |
| `Spherical` | Trigonometry, measure, moments, and concentration on spheres in arbitrary dimension. |
| `ThreeDimensional` | Results that require ambient dimension three, including cross-product formulas for tetrahedra and spherical triangles. |

## Local Verification

Run the standard Lake checks before opening a pull request:

```bash
# Build the library and Comparator solution with warnings as errors
lake build ConvexGeom Solution --wfail

# Run the test suite (ConvexGeomTest)
lake test

# Run Batteries environment linters on ConvexGeom
lake lint

# Verify ConvexGeom.lean imports every module in ConvexGeom/
lake exe mk_all --check --lib ConvexGeom

# Replay a compiled module environment through the bundled leanchecker
lake env leanchecker ConvexGeom.Metric.SupportFunction

# Optional: sandboxed statement comparison with bundled external kernels (Linux + bwrap)
bash scripts/verify-comparator.sh --skip-cache
```

If you add a new module under `ConvexGeom/`, regenerate `ConvexGeom.lean` with:

```bash
lake exe mk_all --lib ConvexGeom
```

You can also regenerate the module import graph with `lake exe graph`.

## Licensing

All contributions are licensed under the [Apache License 2.0](LICENSE).
