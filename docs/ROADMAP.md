# Roadmap

## Streamlining & Equality Characterizations

- **Chord-Midpoint Characterization of Ellipsoids** *(`Affine.Ellipsoid`, `Affine.EllipsoidCharacterization`)*
  - Expose the Brunn–Bertrand midpoint-of-parallel-chords characterization of ellipsoids alongside oblique-reflection invariance on top of the unified ellipsoid API.
- **Dvoretzky Streamlining & Critical Dimensions of $\ell_p^n$** *(Figiel, Lindenstrauss & Milman; `BanachSpace.Dvoretzky`, `BanachSpace.DvoretzkyVolume`)*
  - Derive worst-case logarithmic Dvoretzky bounds directly from `dvoretzky_theorem_polynomial`, and position the Gaussian chaining stack (`milman_gaussian_dvoretzky_of_lipschitzWith`) as the critical-dimension engine yielding $k(\ell_1^n) \ge c\,\varepsilon^2 n$, $k(\ell_\infty^n) \ge c\,\varepsilon^2 \log n$, and general $\ell_p^n$ bounds.
- **Equality Cases for Existing Inequalities** *(Schneider; Barthe; Palmon)*
  - Rogers–Shephard (simplices, via $1/d$-affinity of the covariogram), Ball's volume-ratio and reverse isoperimetric inequalities (cubes and regular simplices via Barthe's Brascamp–Lieb equality), Bieberbach's isodiametric inequality (Euclidean balls), Loomis–Whitney (coordinate boxes), Jung's theorem (regular simplex), and John's $d$ and $\sqrt{d}$ bounds (simplex, cube, and cross-polytope).

---

## Near-Term Foundations & Direct Payoffs

- **Mixed Volumes, Quermassintegrals & Steiner's Formula** *(Schneider, Ch. 4–5; Gruber; `Polytope.Faces`, `Volume.Continuity`, `Volume.BrunnMinkowskiEquality`)*
  - Polynomial expansion of $\mathrm{vol}(\sum_i \lambda_i P_i)$ via support numbers and polarization on strongly isomorphic polytopes, extended to `ConvexBody` by Hausdorff approximation.
  - Steiner polynomial, quermassintegrals $W_k(K)$, identification of the parallel-volume right derivative `minkowskiSurfaceArea` with $d\,V(K[d-1], B)$, mean-width bridge, Cauchy's surface-area formula, and Kubota's formula (`Spherical.Integration`).
- **Covering–Width Bridges: Dual Sudakov & Sudakov** *(Pajor & Tomczak-Jaegermann; Artstein-Avidan–Giannopoulos–Milman, §4.2; Vershynin, Ch. 7; `Probability.GaussianMeasure`, `Volume.CoveringNumbers`)*
  - Gaussian shift inequality $\gamma(K + x) \ge e^{-\|x\|^2/2}\gamma(K)$ and volumetric packing for dual Sudakov minoration $\log N(B, \varepsilon K^\circ) \le C(M^*(K)/\varepsilon)^2 d$, followed by Sudakov minoration via covering-number duality.
- **Volume-Ratio Theorem & Kashin's Decomposition** *(Kashin; Szarek & Tomczak-Jaegermann; Artstein-Avidan–Giannopoulos–Milman, Ch. 5; `Volume.ReverseIsoperimetric`, `Probability.GaussianLinearMapConcentration`)*
  - Proportional Euclidean sections of bounded volume-ratio bodies via polar-coordinate volume and rotation-invariant Gaussian linear maps, combining with Ball's volume-ratio theorem and yielding Kashin's decomposition $\ell_1^{2n} = E \oplus E^\perp$.
- **Mahler Lower Bounds: Unconditional & Planar Cases** *(Mahler; Saint-Raymond; Meyer; Campi & Gronchi; Meyer & Reisner; `Affine.MahlerVolume`, `Affine.SantaloPoint`)*
  - Unconditional bodies: $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) \ge 4^d / d!$ via Meyer's positive-orthant induction (Fubini + AM–GM), with cube/cross-polytope equality characterization.
  - Planar bodies via shadow systems: parallel-line motions of convex hulls, convexity of $1/\mathrm{vol}((K_t - s(K_t))^\circ)$, and reduction to triangles ($27/4$) and parallelograms ($8$).
- **Rogers–Zong & Rogers' Covering Density** *(Rogers; Rogers & Zong; Artstein-Avidan & Slomka; Naszódi; `Volume.FractionalCovering`)*
  - Lovász–Stein greedy set-cover bound $\tau \le (1 + \ln \Delta)\,\tau^*$ combined with fractional translative covers to prove $N(K, L) \le \frac{\mathrm{vol}(K - L)}{\mathrm{vol}(L)}(d \ln d + d \ln \ln d + 5d)$ and Rogers' translative covering-density theorem.
- **Ball's Cube-Slicing Upper Bound** *(Ball; Nazarov & Podkorytov; `IntegralInequalities.BrascampLieb`)*
  - Sharp upper bound $\mathrm{vol}_{n-1}([-\tfrac12, \tfrac12]^n \cap a^\perp) \le \sqrt{2}$ via Fourier inversion ($\mathrm{sinc}$ product formula), rank-1 geometric Brascamp–Lieb, and Ball's $L^p$ $\mathrm{sinc}$ integral inequality via the Nazarov–Podkorytov distribution-function lemma.
- **Busemann's Intersection Inequality & Dual Section/Projection Bounds** *(Busemann; Ball, Lec. 6; Schneider, §9.3; `Volume.BrunnConcavity`)*
  - Convexity of intersection bodies and Busemann's intersection inequality via two-dimensional Brunn concavity, together with Meyer's dual section inequality and $k$-dimensional section/projection bounds beyond `loomis_whitney`.
- **Polytope Face Lattice, Triangulations & Combinatorial Convexity** *(Gruber; Ziegler; De Loera, Rambau & Santos; Aurenhammer; `Polytope.Faces`, `Polytope.Combinatorial`)*
  - Ridge adjacency, $H \to V$ duality, pulling triangulations agreeing on shared faces, power cells and regular subdivisions via paraboloid lifting, and combinatorial extensions (Kirchberger, colorful Carathéodory, Tverberg-type refinements).
- **Spherical Volume, Wedges & Solid Angles** *(`Spherical.Integration`)*
  - Cap probabilities, wedge measures, and solid angles of polyhedral cones in arbitrary dimension.

---

## Classical & Modern Research Programs

- **Aleksandrov–Fenchel, Surface-Area Measures & Minkowski's Problem** *(Schneider, Ch. 7–8; Shenfeld & van Handel; Cordero-Erausquin, Klartag, Mérigot & Santambrogio)*
  - **Aleksandrov–Fenchel:** finite-dimensional polytopal proof by induction on dimension (following either Cordero-Erausquin–Klartag–Mérigot–Santambrogio's algebraic-convexity proof on polytopes or Shenfeld–van Handel's Bochner method for simple strongly isomorphic polytopes), extended to general convex bodies by Hausdorff approximation, yielding Minkowski's second inequality and Brunn–Minkowski / isoperimetric inequalities for quermassintegrals.
  - **Surface-area measures & Minkowski's problem:** define $S(K, \cdot)$ via Riesz–Markov–Kakutani; establish uniqueness directly from Minkowski's first inequality and Brunn–Minkowski equality, and existence via Schneider's variational argument on polytopes; then develop projection bodies, Petty's projection inequality, and Reisner's zonoid Mahler theorem.
- **Asymptotic Local Theory: $\ell$-Position, $M$-Ellipsoid & Bourgain–Milman** *(Milman; Pisier; Artstein-Avidan–Giannopoulos–Milman, Ch. 7–8)*
  - Organize the chain modularly behind **Pisier's Rademacher-projection estimate** $\|\mathrm{Rad}_X\| \le C \log d_{\mathrm{BM}}(X, \ell_2^n)$ as the explicit milestone: $\ell$-position existence and the Figiel–Tomczak-Jaegermann identity $\ell(K)\ell^*(K^\circ) \le n\|\mathrm{Rad}\|$, followed by Pisier's $\alpha$-regular $M$-position, Milman's $M$-ellipsoid, the Quotient-of-Subspace (QS) theorem, Milman's reverse Brunn–Minkowski inequality, and the Bourgain–Milman reverse Santaló bound $\mathcal{P}^*(K) \ge c^d\,\mathrm{vol}(B_2^d)^2$.
- **Localization, Spectral Layer & Log-Concave Isoperimetry** *(Kannan, Lovász & Simonovits; Bobkov; Anttila, Ball & Perissinaki; Fradelizi & Guédon; Klartag; Artstein-Avidan, Klartag & Milman; Lehec; Eldan & Klartag; Brazitikos & Milman; `Probability.LogConcave`, `Affine.Isotropic`, `Metric.Legendre`)*
  - **Localization & classical isoperimetry:** Lovász–Simonovits / Fradelizi–Guédon localization via hyperplane bisection and compactness; relative outer Minkowski content and one-dimensional log-concave isoperimetry; Payne–Weinberger ($\lambda_1 \ge \pi^2 / \mathrm{diam}^2$) and the KLS Cheeger bound $h(K) \ge c / \mathbb{E}\|X - \mathbb{E}X\|$.
  - **Hypothesis-parametrized spectral layer:** explicit Poincaré-constant and thin-shell predicates with modular implications — Poincaré $\Rightarrow$ exponential concentration (Gromov–Milman), Poincaré $\Rightarrow$ thin shell, thin shell $\Rightarrow$ nearly-Gaussian one-dimensional marginals (Sudakov; Anttila–Ball–Perissinaki, using `Spherical.Concentration`), and thin shell $\Rightarrow$ slicing $L_K \le C\sigma$ (via deterministic central Gaussian tilts or log-Laplace tilting). Any proved spectral or thin-shell bound plugs cleanly into this layer without coupling the core library to unrefereed preprints or missing stochastic calculus.
  - **Log-Laplace & functional Santaló:** Klartag's deterministic log-Laplace method ($L_K \le C\,n^{1/4}$ and isomorphic slicing) and the functional Blaschke–Santaló inequality via Lehec's direct proof, both built on `Metric.Legendre` and `Probability.LogConcave`.
  - **Stochastic localization & frontier slicing/KLS results (infrastructure-gated):** Eldan's stochastic localization, Guan and Klartag–Lehec's resolution of Bourgain's slicing problem, Chen–Klartag's sharp thin-shell bound ($\operatorname{Var}(\|X\|^2) \le 8n$), deterministic Gaussian-transport slicing proofs, and the recent dimension-free KLS proofs (Song–Zhang; Bizeul–Klartag–Lehec; Balasubramanian–Kasiviswanathan). Stochastic-calculus routes remain gated on Itô integration in Mathlib; deterministic optimal-transport and variational routes build on `Metric.Legendre`, `Affine.Isotropic`, and the spectral layer.

---

## Three-Dimensional Geometry

- **Spherical Triangles & Solid Angles** *(van Oosterom & Strackee; `ThreeDimensional.SphericalTriangle`, `ThreeDimensional.Tetrahedron`)*
  - Girard's spherical-excess area theorem for spherical triangles on $S^2$, signed orientation, and the van Oosterom–Strackee scalar triple-product formula for the solid angle of a tetrahedral cone from vertex coordinates.
- **Convex Polyhedra & Combinatorial Topology** *(Gruber; Ziegler; Steinitz)*
  - Vertex links, cyclic dihedral and face angle sums, Descartes' total angular defect theorem, and Euler's formula $V - E + F = 2$ for three-dimensional convex polyhedra.
- **Classical 3D Extremal & Metric Geometry** *(Fejes Tóth; Schneider; Cauchy)*
  - Volume and surface-area formulas for 3D polyhedra via facet cones and spherical triangles, Minkowski's 3D uniqueness and Cauchy's rigidity theorem for convex polyhedra, and classical 3D extremal polyhedron inequalities (Lindelöf's theorem on minimal-surface circumscribed polyhedra and Fejes Tóth's spherical-cap and inscribed-polytope bounds).

## References

[`references.bib`](references.bib)
