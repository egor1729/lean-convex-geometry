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
| `Util` | Mathlib-only linear algebra, orthogonal splitting, additive Haar scaling, orthonormal-basis coordinate transfers, and product/Beta/1D integrals (`ConvexGeom.Util.*`; must not import other `ConvexGeom` layers). |
| `Metric` | Hausdorff distance, support functions, polarity, projections, and metric properties of selectors such as the Steiner point. |
| `Polytope` | Finite convex hulls, H-polyhedra, face incidence, triangulations, Laguerre subdivisions, and simplex volume in arbitrary dimension. |
| `Volume` | Volumes of sets, hyperplane slice profiles, symmetrization, translative covering, and centroids. |
| `IntegralInequalities` | Integral inequalities for functions, including Borell–Brascamp–Lieb and Brascamp–Lieb. |
| `Affine` | John and Löwner positions, Santaló points, polar volume products, and isotropic position. |
| `BanachSpace` | Comparison and sections of norms, including Banach–Mazur distance and Dvoretzky's theorem. |
| `Probability` | Gaussian measure and concentration, 1D and multivariate log-concave densities and measures, heat flow, polynomial anticoncentration, and Schläfli–Wendel random-cone probabilities. |
| `Spherical` | Trigonometry, polar coordinates, measure, caps, moments, Blaschke–Petkantschin formulas, and concentration on spheres in arbitrary dimension. |
| `ThreeDimensional` | Results that require ambient dimension three, including cross-product formulas for tetrahedra and spherical triangles. |

## Reusable Helper Modules

Check Mathlib and these shared modules before writing new local lemmas for recurring constructions:

| Recurring task | Module | Key declarations |
| --- | --- | --- |
| Orthogonal splitting along a unit vector, adjoint determinant, homogeneity reduction | `ConvexGeom.Util.LinearAlgebra` | `orthoHyperplane`, `orthoSplit`, `orthoSplitProd`, `measurePreserving_orthoSplitProd`, `det_adjoint_eq_det`, `eq_of_unit_of_homog`, `le_of_unit_of_posHomog` |
| Additive Haar scalar comparison, orthonormal coordinate transfer, product/Beta/1D integrals | `ConvexGeom.Util.Measure` | `addHaar_eq_smul_addHaar`, `addHaar_eq_smul_volume`, `orthonormalBasisPiMeasEquiv`, `lintegral_pi_prod_fin`, `measure_pi_smul_fin`, `lintegral_Ioo_rpow_mul_one_sub_rpow`, `integrable_continuous_mul_of_eq_zero_outside_Icc`, `integral_Iio_zero_add_Ioi_zero` |
| General polar-coordinate integration on `E`, `toSphere`, and `sphereProb` | `ConvexGeom.Spherical.Polar`, `ConvexGeom.Spherical.Integration` | `lintegral_polar_toSphere`, `integral_polar_toSphere`, `lintegral_polar_sphereProb`, `integral_polar_sphereProb`, radial specializations |
| General Gaussian norm moments and even spherical inner-product moments | `ConvexGeom.Probability.GaussianMeasure`, `ConvexGeom.Spherical.Moments` | `integral_norm_rpow_stdGaussian`, `integral_norm_pow_two_mul_stdGaussian`, `integral_inner_pow_two_mul_sphereProb` |
| Finite halfspace intersections (`H`-polyhedra) | `ConvexGeom.Polytope.HPolyhedron` | `hPolyhedron`, `convex_hPolyhedron`, `isClosed_hPolyhedron` |
| Conforming simplicial triangulation disjointness | `ConvexGeom.Polytope.Triangulation` | `pairwise_aedisjoint_of_conforming` |
| Hyperplane slice volume profiles and Fubini/Brunn-concavity API | `ConvexGeom.Volume.SliceDensity` | `sliceProfile`, `integral_continuous_mul_sliceProfile`, `integral_sliceProfile`, `setIntegral_sliceProfile`, `sliceProfile_logConcave`, `concaveOn_sliceProfile_rpow`, `sliceProfile_neg_of_isOriginSymmetric` |
| 1D log-concave real densities, moments, Fradelizi, and Hensley bounds | `ConvexGeom.Probability.LogConcave1D` | `IsLogConcaveReal`, `IsLogConcaveReal.integrable_pow_mul`, `fradelizi_one_dim`, `hensley_lower_one_dim`, `hensley_upper_half_one_dim` |
| Contact-point John decomposition and affine-image convex bodies | `ConvexGeom.Affine.JohnEllipsoid` | `exists_johnDecomposition_of_no_strict_separator`, `mapAffineEquiv`, `coe_mapAffineEquiv` |
| Measure scaling of Santaló Mahler volume | `ConvexGeom.Affine.MahlerVolume` | `santaloMahlerVolume_smul_measure` |

### Where to Place New Reusable Helpers

- **Mathlib-only helpers** (no dependency on other `ConvexGeom` modules): add to `ConvexGeom/Util/LinearAlgebra.lean` or `ConvexGeom/Util/Measure.lean` (or a new submodule under `ConvexGeom/Util/`). Keeping `ConvexGeom.Util` strictly Mathlib-only prevents import cycles across all layers.
- **Domain-specific helpers** (depending on `ConvexBody`, `sphereProb`, `slice`, `IsLogConcaveReal`, etc.): place them in a dedicated low-level submodule of their domain (for example, `Spherical/Polar.lean`, `Volume/SliceDensity.lean`, `Polytope/HPolyhedron.lean`, `Probability/LogConcave1D.lean`) and re-export if downstream modules expect them.

## Code Hygiene and Preventing Duplication

- **File length cap:** Keep every `.lean` file under `ConvexGeom/` strictly below 1500 lines and each line at most 100 characters. Split cohesive lemma groups into a separate module before a file approaches the limit.
- **Reuse before duplicating:** Search Mathlib and the helper table above before adding a new local proof. When the same multi-step proof block appears more than once within or across files, extract a named helper lemma.
- **Automated hygiene check:** `scripts/check-hygiene.py` runs in CI and checks file lengths (`< 1500` lines), `ConvexGeom/Util/` dependency layering, duplicate public declaration names, unused `private` declarations, low-level patterns that have shared replacements (such as manual `Measure.comap_apply` with `Subtype.val_injective` or direct `homeomorphUnitSphereProd` calls outside the polar modules), and repeated code blocks (`>= 12` normalized lines).

## Local Verification

Run the standard Lake and hygiene checks before opening a pull request:

```bash
# Run static hygiene checks (file lengths, layering, unused private decls, repeated blocks)
python3 scripts/check-hygiene.py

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
