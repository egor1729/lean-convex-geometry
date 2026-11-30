# Roadmap

Planned mathematical directions for `lean-convex-geometry`. For contribution guidelines and local verification commands, see [`CONTRIBUTING.md`](../CONTRIBUTING.md).

## Ecosystem Positioning

`lean-convex-geometry` is developed as an **independent Mathlib-only library** targeting indexing on [Reservoir](https://reservoir.lean-lang.org/) with versioned toolchain release tags (for example `v4.36.0`). Rather than targeting submission to Tau Ceti or `lean-pool`, the project maintains a self-contained, geometry-focused foundation on top of Mathlib while periodically tracking and comparing progress in Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

In particular, Tau Ceti already formalizes general measurable-set Euclidean isoperimetry, iterated Steiner convergence to balls, and Lipschitz area/coarea formulas (which Hausdorff-measure bridges need and Mathlib currently lacks). Accordingly, our convex-body Brunn–Minkowski equality and parallel-volume isoperimetric rigidity proofs (`Volume.BrunnMinkowskiEquality`) adapt Tau Ceti's `v4.36.0` constructions cleanly, and future roadmap effort focuses on distinctive convex-geometric directions (such as mixed volumes, Aleksandrov–Fenchel, Bourgain–Milman, non-symmetric Löwner, and Blaschke–Santaló equality) rather than re-proving general geometric measure theory or Gaussian/sketching libraries already well covered elsewhere.

---

## Strengthening Existing Results & Interoperability

- **Equality cases & completeness of classical theorems:**
  - *Completed:* Brunn–Minkowski homothety equality and positive-volume convex-body Euclidean isoperimetric ball rigidity (`Volume.BrunnMinkowskiEquality`, adapted from Tau Ceti `v4.36.0`).
  - *Open:* Characterization of equality in Blaschke–Santaló (ellipsoids, which also requires an affine characterization of ellipsoids).
- **Löwner ellipsoid completeness (`Asymptotic.JohnPosition`, `Asymptotic.JohnEllipsoid`):**
  - **Symmetric Löwner converse:** `IsLoewnerPosition K → IsJohnPosition (polarBody K)` (enabling Löwner uniqueness directly from `IsLoewnerPosition K` without assuming `IsJohnPosition (polarBody K)`).
  - **Non-symmetric Löwner ellipsoid:** existence and uniqueness of the minimal-volume enclosing ellipsoid for arbitrary (not necessarily origin-symmetric) convex bodies (`IsLoewnerPosition` is already general).
- **Brascamp–Lieb & Borell–Brascamp–Lieb (`Asymptotic.BrascampLieb`, `Volume.BrunnMinkowski`):**
  - **Borell–Brascamp–Lieb inequality** (generalizing Prékopa–Leindler to $p$-means for $p \in [-1/d, \infty]$).
  - Extend `reverse_brascamp_lieb_rankOne` from continuous strictly positive integrable functions on open intervals to arbitrary measurable functions, and formalize the general (higher-rank, non-geometric) Brascamp–Lieb inequality.
- **Measure bridges (conditional on area/coarea infrastructure):**
  - Identification of `minkowskiSurfaceArea` with `(d - 1)`-dimensional Hausdorff measure `hausdorffMeasure` on `frontier K` for full-dimensional convex bodies, and identification of `sphereProb` with normalized `(d - 1)`-dimensional Hausdorff measure on `Metric.sphere 0 1` (plus uniqueness of the `O(E)`-invariant probability measure). Note that Lipschitz area/coarea formulas are currently absent from Mathlib (though available in Tau Ceti).
- **Lower-dimensional & general-Haar-measure statements:**
  - Reduce results assuming nonempty interior to the affine hull (`intrinsicInterior`) to cover degenerate `ConvexBody`s.
  - Generalize Prékopa–Leindler, Brunn–Minkowski, isoperimetry, Rogers–Shephard, and Blaschke–Santaló from `volume` to an arbitrary additive Haar measure `μ`.

---

## Near-Term $n$-Dimensional Targets

- **Mixed Volumes, Quermassintegrals & Steiner's Formula** *(Schneider, Ch. 4–5; Gruber — foundational prerequisite)*
  - Polynomial expansion of $\mathrm{vol}(\sum_i \lambda_i K_i)$, quermassintegrals $W_k(K)$, Kubota's formula, and identification of `minkowskiSurfaceArea` with the mixed-volume derivative.
  - **Dependency:** Mixed volumes are the explicit prerequisite for quermassintegrals, the Aleksandrov–Fenchel inequalities, and (when avoiding heavy geometric measure theory) surface-area measures and Minkowski's existence theorem.
- **Polytope Face Lattice & Triangulation** *(Gruber; Ziegler; `Polytope.Faces`)*
  - Ridge / diamond adjacency (every $(d-2)$-ridge lies in exactly two facets), $H \to V$ duality, and pulling / fan triangulation of non-simplicial facets.
- **Spherical Volume, Wedges & Solid Angles** *(`Metric.SphericalTrig`, `Asymptotic.SphericalIntegration`)*
  - Surface measure of spherical caps and wedges, and solid angles of polyhedral cones.
- **Centroid, Isotropic Position & Grünbaum's Inequality** *(Brazitikos et al., Ch. 1–2; Klartag & Lehec; `Volume.BrunnConcavity`, `Asymptotic.BanachMazur`)*
  - Barycenter, covariance operator, isotropic position, isotropic constant $L_K$, and Grünbaum's halfspace inequality $\mathrm{vol}(K \cap H^+) \ge \left(\frac{d}{d+1}\right)^d \mathrm{vol}(K)$.
- **Covering–Width Bridges** *(Vershynin, Ch. 7; Artstein-Avidan–Giannopoulos–Milman, Ch. 4 & 7; `Asymptotic.GaussianMeasure`, `Volume.CoveringNumbers`)*
  - Sudakov and dual Sudakov minoration connecting covering numbers to `gaussianWidth`.
- **Functional Polarity & Legendre–Fenchel Duality** *(Artstein-Avidan–Giannopoulos–Milman, Ch. 1–2; `Metric.Polarity`, `Volume.BrunnMinkowski`)*
  - Legendre transform, infimal convolution, and polarity of log-concave functions.
- **Combinatorial Convexity Extensions** *(Gruber; Schneider, Ch. 1; `Polytope.Combinatorial`)*
  - Kirchberger's theorem, colorful Carathéodory, and Tverberg-type refinements.
- **Dual Section & Coordinate Projection Bounds** *(Ball, Lec. 6; Schneider, §9.3; `Volume.BrunnConcavity`, `Asymptotic.BrascampLieb`)*
  - Meyer's dual section inequality and general $k$-dimensional section/projection inequalities beyond `loomis_whitney`.
- **Borell's Lemma & Reverse Hölder Inequalities** *(Brazitikos et al., Ch. 2; Artstein-Avidan–Giannopoulos–Milman, Ch. 2)*
  - Exponential tail decay for log-concave measures, Kahane–Khintchine estimates, and $\psi_1$ bounds.

---

## Deeper $n$-Dimensional Classical Theorems

- **Bourgain–Milman Reverse Santaló Inequality** *(Klartag, Lec. 5; Artstein-Avidan–Giannopoulos–Milman, Ch. 8)* — Reverse Mahler volume bound $\mathcal{P}^*(K) \ge c^d\,\mathrm{vol}(B_2^d)^2$ complementing `Asymptotic.BlaschkeSantalo`.
- **Milman's $M$-Ellipsoid & Quotient-of-Subspace (QS) Theorem** *(Artstein-Avidan–Giannopoulos–Milman, Ch. 7–8; Pisier)* — Covering-number ellipsoids, $M$-position, and Milman's reverse Brunn–Minkowski inequality.
- **Aleksandrov–Fenchel & Surface Area Measures** *(Schneider, Ch. 7–8; Gruber; depends on Mixed Volumes)* — Aleksandrov–Fenchel inequalities, Minkowski's existence theorem (via mixed volumes without GMT), and Busemann–Petty / Shephard problems.
- **Log-Concave Isoperimetry, Localization & Thin-Shell** *(Klartag & Lehec; Brazitikos et al.)* — Needle decomposition, Cheeger / KLS bounds, thin-shell concentration, and slicing-problem interfaces.

---

## Downstream Specialized Targets

- **3D Spherical Geometry & Polyhedral Topology** *([`sphere-max-volume`](https://github.com/egor1729/sphere-max-volume))* — 3D Girard's theorem (solid angle = spherical excess), 3D tangent-cone cyclic angle sums, and 3D Euler's formula $V - E + F = 2$.

---

## References

Bibliographic data is also maintained in [`docs/references.bib`](references.bib) for `doc-gen4`.

- Keith Ball, *An Elementary Introduction to Modern Convex Geometry* (MSRI Publications 31)
- Bo'az Klartag & Joseph Lehec, *Isoperimetric Inequalities in High-Dimensional Convex Sets*
- Shiri Artstein-Avidan, Apostolos Giannopoulos & Vitali D. Milman, *Asymptotic Geometric Analysis, Parts I & II*
- Silouanos Brazitikos, Apostolos Giannopoulos, Petros Valettas & Beatrice-Helen Vritsiou, *Geometry of Isotropic Convex Bodies*
- Roman Vershynin, *High-Dimensional Probability*
- Guillaume Aubrun & Stanisław J. Szarek, *Alice and Bob Meet Banach*
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*
- Peter M. Gruber, *Convex and Discrete Geometry*
- Günter M. Ziegler, *Lectures on Polytopes*
- Michel Ledoux, *The Concentration of Measure Phenomenon*
- The Tau Ceti Contributors, *Tau Ceti: A Lean 4 Library of Formalized Mathematics* (`v4.36.0`)
