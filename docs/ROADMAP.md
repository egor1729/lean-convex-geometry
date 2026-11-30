# Roadmap

## Strengthening Existing Results & Interoperability

- **Blaschke–Santaló equality** — Characterization of ellipsoids.
- **Löwner ellipsoids** (`Affine.JohnPosition`, `Affine.JohnEllipsoid`)
  - Symmetric Löwner converse `IsLoewnerPosition K → IsJohnPosition (polarBody K)`.
  - Existence and uniqueness of the minimal-volume enclosing ellipsoid for arbitrary convex bodies.
- **Brascamp–Lieb & Borell–Brascamp–Lieb (`IntegralInequalities.BrascampLieb`, `Volume.BrunnMinkowski`):**
  - **Borell–Brascamp–Lieb inequality** (generalizing Prékopa–Leindler to $p$-means for $p \in [-1/d, \infty]$).
  - Extend `reverse_brascamp_lieb_rankOne` from continuous strictly positive integrable functions on open intervals to arbitrary measurable functions, and formalize the general (higher-rank, non-geometric) Brascamp–Lieb inequality.
- **Measure bridges** — Identify `minkowskiSurfaceArea` with `(d - 1)`-dimensional Hausdorff measure on the frontier of full-dimensional bodies, and `sphereProb` with normalized Hausdorff measure on the unit sphere. Prove uniqueness of the orthogonally invariant probability measure.
- **Lower-dimensional & general-Haar-measure statements:**
  - Reduce results assuming nonempty interior to the affine hull (`intrinsicInterior`) to cover degenerate `ConvexBody`s.
  - Generalize Prékopa–Leindler, Brunn–Minkowski, isoperimetry, Rogers–Shephard, and Blaschke–Santaló from `volume` to an arbitrary additive Haar measure `μ`.

---

## Near-Term $n$-Dimensional Targets

- **Mixed Volumes, Quermassintegrals & Steiner's Formula** *(Schneider, Ch. 4–5; Gruber)*
  - Polynomial expansion of $\mathrm{vol}(\sum_i \lambda_i K_i)$, quermassintegrals $W_k(K)$, Kubota's formula, and identification of `minkowskiSurfaceArea` with the mixed-volume derivative.
  - Establish the polynomial expansion for polytopes and extend it by Hausdorff approximation.
- **Polytope Face Lattice & Triangulation** *(Gruber; Ziegler; `Polytope.Faces`)*
  - Ridge adjacency, $H \to V$ duality, and pulling triangulations that agree on shared faces. [De Loera, Rambau & Santos](https://doi.org/10.1007/978-3-642-12971-1)
- **Spherical Volume, Wedges & Solid Angles** *(`Spherical.Integration`)*
  - Cap probabilities, wedge measures, and solid angles of polyhedral cones.
- **Centroid, Isotropic Position & Grünbaum's Inequality** *(Brazitikos et al., Ch. 1–2; `Volume.Centroid`, `Volume.BrunnConcavity`)*
  - Affine transport of the centroid and covariance of normalized volume, isotropic position, isotropic constant $L_K$, and Grünbaum's halfspace inequality $\mathrm{vol}(K \cap H^+) \ge \left(\frac{d}{d+1}\right)^d \mathrm{vol}(K)$ for halfspaces through the centroid.
- **Covering–Width Bridges** *(Vershynin, Ch. 7; Artstein-Avidan–Giannopoulos–Milman, Ch. 4 & 7; `Probability.GaussianMeasure`, `Volume.CoveringNumbers`)*
  - Sudakov and dual Sudakov minoration connecting covering numbers to `gaussianWidth`.
- **Functional Polarity & Legendre–Fenchel Duality** *(Artstein-Avidan–Giannopoulos–Milman, Ch. 1–2; `Metric.Polarity`, `Volume.BrunnMinkowski`)*
  - Legendre transform, infimal convolution, and polarity of log-concave functions.
- **Combinatorial Convexity Extensions** *(Gruber; Schneider, Ch. 1; `Polytope.Combinatorial`)*
  - Kirchberger's theorem, colorful Carathéodory, and Tverberg-type refinements.
- **Dual Section & Coordinate Projection Bounds** *(Ball, Lec. 6; Schneider, §9.3; `Volume.BrunnConcavity`, `IntegralInequalities.BrascampLieb`)*
  - Meyer's dual section inequality and general $k$-dimensional section/projection inequalities beyond `loomis_whitney`.
- **Borell's Lemma & Reverse Hölder Inequalities** *(Brazitikos et al., Ch. 2; Artstein-Avidan–Giannopoulos–Milman, Ch. 2)*
  - Exponential tail decay for log-concave measures, Kahane–Khintchine estimates, and $\psi_1$ bounds.

---

## Deeper $n$-Dimensional Classical Theorems

- **Bourgain–Milman Reverse Santaló Inequality** *(Klartag, Lec. 5; Artstein-Avidan–Giannopoulos–Milman, Ch. 8)* — Reverse Mahler volume bound $\mathcal{P}^*(K) \ge c^d\,\mathrm{vol}(B_2^d)^2$ complementing `Affine.BlaschkeSantalo`.
- **Milman's $M$-Ellipsoid & Quotient-of-Subspace (QS) Theorem** *(Artstein-Avidan–Giannopoulos–Milman, Ch. 7–8; Pisier)* — Covering-number ellipsoids, $M$-position, and Milman's reverse Brunn–Minkowski inequality.
- **Aleksandrov–Fenchel & Surface Area Measures** *(Schneider, Ch. 7–8; Gruber)* — Aleksandrov–Fenchel inequalities, Minkowski's existence theorem via mixed volumes, and section and projection comparison (Busemann–Petty and Shephard).
- **Shadow Systems** — Parallel line motions of convex hulls, projection and slice identities, and convexity of reciprocal Santaló polar volume. [Meyer & Reisner](https://doi.org/10.1112/S0025579300000061)
- **Log-Concave Isoperimetry & Localization** — Relative outer Minkowski content for probability measures, Cheeger and Poincaré constants, one-dimensional log-concave inequalities, and needle decomposition. [Kannan, Lovász & Simonovits](https://doi.org/10.1007/BF02574061), [Bobkov](https://doi.org/10.1214/aop/1022874820), [Klartag & Lehec](https://arxiv.org/abs/2406.01324)

---

## Approximation, Covering & 3D Geometry

- **Polytopal approximation** — Radial formulas for symmetric-difference volume, and power cells and regular subdivisions via paraboloid lifting. [Aurenhammer](https://doi.org/10.1137/0216006)
- **Weighted covering and illumination** — Affine invariance of weighted covers, covering–separation duality, and the relation between interior translates and fractional illumination. [Naszódi](https://doi.org/10.55016/ojs/cdm.v4i2.62022), [Artstein-Avidan & Slomka](https://doi.org/10.1007/s11856-015-1213-5)
- **3D spherical geometry and polyhedral topology** — Port Girard's theorem, then build vertex links, cyclic angle sums, and Euler's formula for convex polyhedra in three dimensions. The scalar triple-product formula gives solid angles from vertex coordinates. [sphere-max-volume](https://github.com/egor1729/sphere-max-volume), [Van Oosterom & Strackee](https://doi.org/10.1109/TBME.1983.325207)

## References

[`references.bib`](references.bib)
