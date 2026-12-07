# Roadmap

## Refinements

- **Chord-midpoint characterization of ellipsoids** *(`Affine.Ellipsoid`, `Affine.EllipsoidCharacterization`)*
  - Expose the Brunn–Bertrand midpoint-of-parallel-chords characterization of ellipsoids alongside oblique-reflection invariance on top of the unified ellipsoid API.
- **Critical dimensions in Dvoretzky's theorem** *(Figiel–Lindenstrauss–Milman; Klartag–Moshe; `BanachSpace.Dvoretzky`, `BanachSpace.DvoretzkyVolume`)*
  - Derive worst-case logarithmic Dvoretzky bounds directly from the volumetric proof, and position the Gaussian chaining stack as the critical-dimension engine yielding $k(\ell_1^n) \ge c\,\varepsilon^2 n$, $k(\ell_\infty^n) \ge c\,\varepsilon^2 \log n$, and general $\ell_p^n$ bounds.
  - Extend the volumetric proof to Klartag–Moshe's simultaneous nearly-Euclidean sections for finite families of convex bodies and radius comparisons against mean widths.
- **Equality cases for existing inequalities** *(Schneider; Barthe; Palmon)*
  - Characterize equality in Rogers–Shephard (simplices, via $1/d$-affinity of the covariogram), Ball's volume-ratio and reverse isoperimetric inequalities (cubes and regular simplices via Barthe's Brascamp–Lieb equality), Bieberbach's isodiametric inequality (Euclidean balls), Loomis–Whitney (coordinate boxes), Jung's theorem (regular simplex), and John's $d$ and $\sqrt{d}$ bounds (simplex, cube, and cross-polytope).

---

## Near-Term Foundations

- **Mixed volumes** *(Schneider, Ch. 4–5; Gruber; `Polytope.Faces`, `Volume.Continuity`, `Volume.BrunnMinkowskiEquality`)*
  - Polynomial expansion of $\mathrm{vol}(\sum_i \lambda_i P_i)$ via support numbers and polarization on strongly isomorphic polytopes, extended to general convex bodies by Hausdorff approximation.
  - Steiner polynomial, quermassintegrals $W_k(K)$, identification of the parallel-volume right derivative `minkowskiSurfaceArea` with $d\,V(K[d-1], B)$, mean-width bridge, Cauchy's surface-area formula, and Kubota's formula (`Spherical.Integration`).
- **Sudakov minoration** *(Pajor–Tomczak-Jaegermann; Artstein-Avidan–Giannopoulos–Milman, §4.2; Vershynin, Ch. 7; `Probability.GaussianMeasure`, `Volume.CoveringNumbers`)*
  - Gaussian shift inequality $\gamma(K + x) \ge e^{-\|x\|^2/2}\gamma(K)$ and volumetric packing for dual Sudakov minoration $\log N(B, \varepsilon K^\circ) \le C(M^*(K)/\varepsilon)^2 d$, followed by Sudakov minoration via covering-number duality.
- **Volume-ratio theorem** *(Kashin; Szarek–Tomczak-Jaegermann; Artstein-Avidan–Giannopoulos–Milman, Ch. 5; `Volume.ReverseIsoperimetric`, `Probability.GaussianLinearMapConcentration`)*
  - Proportional Euclidean sections of bounded volume-ratio bodies via polar-coordinate volume and rotation-invariant Gaussian linear maps, combining with Ball's volume-ratio theorem to yield Kashin's decomposition $\ell_1^{2n} = E \oplus E^\perp$.
- **Mahler lower bounds** *(Mahler; Saint-Raymond; Meyer; Campi–Gronchi; Meyer–Reisner; `Affine.MahlerVolume`, `Affine.SantaloPoint`)*
  - Unconditional bodies: $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) \ge 4^d / d!$ via Meyer's positive-orthant induction (Fubini and AM–GM), with cube and cross-polytope equality characterization.
  - Planar bodies via shadow systems: parallel-line motions of convex hulls, convexity of $1/\mathrm{vol}((K_t - s(K_t))^\circ)$, and reduction to triangles ($27/4$) and parallelograms ($8$).
- **Translative covering density** *(Rogers; Rogers–Zong; Artstein-Avidan–Slomka; Naszódi; `Volume.FractionalCovering`)*
  - Lovász–Stein greedy set-cover bound $\tau \le (1 + \ln \Delta)\,\tau^*$ combined with fractional translative covers to prove $N(K, L) \le \frac{\mathrm{vol}(K - L)}{\mathrm{vol}(L)}(d \ln d + d \ln \ln d + 5d)$ and Rogers' translative covering-density theorem.
- **Ball's cube-slicing bound** *(Ball; Nazarov–Podkorytov; `IntegralInequalities.BrascampLieb`)*
  - Sharp upper bound $\mathrm{vol}_{n-1}([-\tfrac12, \tfrac12]^n \cap a^\perp) \le \sqrt{2}$ via Fourier inversion ($\mathrm{sinc}$ product formula), rank-1 geometric Brascamp–Lieb, and Ball's $L^p$ $\mathrm{sinc}$ integral inequality via the Nazarov–Podkorytov distribution-function lemma.
- **Busemann's intersection inequality** *(Busemann; Ball, Lec. 6; Schneider, §9.3; `Volume.BrunnConcavity`)*
  - Convexity of intersection bodies and Busemann's intersection inequality via two-dimensional Brunn concavity, together with Meyer's dual section inequality and $k$-dimensional section and projection bounds beyond Loomis–Whitney.
- **Polytope face lattices** *(Gruber; Ziegler; `Polytope.Faces`, `Polytope.Polyhedral`, `Polytope.Triangulation`, `Polytope.Laguerre`, `Polytope.Combinatorial`)*
  - Building on $H \to V$ duality, pulling triangulations, and Laguerre/power-cell subdivisions, add ridge adjacency, face-lattice combinatorics, and combinatorial extensions (Kirchberger, colorful Carathéodory, Tverberg-type refinements).
- **Spherical solid angles** *(`Spherical.Integration`, `Spherical.Caps`, `Spherical.FacetCone`)*
  - Building on exact spherical slice coarea, cap/slab probabilities, and hyperplane-slice cones, add spherical wedge measures and solid angles of general polyhedral cones in arbitrary dimension.

---

## Classical Theory

- **Aleksandrov–Fenchel inequality** *(Schneider, Ch. 7; Shenfeld–van Handel; Cordero-Erausquin–Klartag–Mérigot–Santambrogio)*
  - Finite-dimensional polytopal proof by induction on dimension (via algebraic convexity or the Bochner method on strongly isomorphic polytopes, avoiding elliptic PDEs), extended to general convex bodies by Hausdorff approximation to yield Minkowski's second inequality and Brunn–Minkowski and isoperimetric inequalities for quermassintegrals.
- **Surface-area measures** *(Schneider, Ch. 8)*
  - Construct $S(K, \cdot)$ via Riesz–Markov–Kakutani, prove Minkowski's uniqueness theorem from Minkowski's first inequality and Brunn–Minkowski equality, establish existence via Schneider's variational argument on polytopes, and derive Petty's projection inequality and Reisner's zonoid Mahler theorem.
- **Asymptotic local theory** *(Milman; Pisier; Artstein-Avidan–Giannopoulos–Milman, Ch. 7–8)*
  - Organize the classical chain modularly behind Pisier's Rademacher-projection estimate $\|\mathrm{Rad}_X\| \le C \log d_{\mathrm{BM}}(X, \ell_2^n)$: $\ell$-position existence and the Figiel–Tomczak-Jaegermann identity $\ell(K)\ell^*(K^\circ) \le n\|\mathrm{Rad}\|$, Pisier's $\alpha$-regular $M$-position, Milman's $M$-ellipsoid, the Quotient-of-Subspace theorem, Milman's reverse Brunn–Minkowski inequality, and the Bourgain–Milman reverse Santaló bound $\mathcal{P}^*(K) \ge c^d\,\mathrm{vol}(B_2^d)^2$.
- **Isoperimetric applications of needle localization** *(Kannan–Lovász–Simonovits; Bobkov; Fradelizi–Guédon; `Probability.Localization`, `Affine.Isotropic`)*
  - Building on deterministic needle localization (`Probability.Localization`), add relative outer Minkowski content, one-dimensional log-concave isoperimetry, Payne–Weinberger ($\lambda_1 \ge \pi^2 / \mathrm{diam}^2$), and the KLS Cheeger bound $h(K) \ge c / \mathbb{E}\|X - \mathbb{E}X\|$.
- **Functional Blaschke–Santaló** *(Artstein-Avidan–Klartag–Milman; Klartag; Lehec; `Metric.Legendre`, `Probability.LogConcave`)*
  - Lehec's direct proof of the functional Blaschke–Santaló inequality and Klartag's deterministic log-Laplace method ($L_K \le C\,n^{1/4}$ and isomorphic slicing), both built directly on Legendre duality and log-concave measures.

---

## Frontier Results

Heavy stochastic-calculus machinery such as Eldan's stochastic localization is outside the scope of this library. Instead, this section targets recent self-contained rederivations of frontier high-dimensional theorems using universal geometric and analytic tools — Brenier optimal transport, moment coordinates, Gaussian tilting, heat flow, and elementary variational identities.

- **Spectral-gap layer** *(Anttila–Ball–Perissinaki; Eldan–Klartag; Brazitikos–Milman; `Spherical.Concentration`, `Affine.Isotropic`)*
  - Hypothesis-parametrized Poincaré-constant and thin-shell predicates with modular implications: Poincaré implies exponential concentration (Gromov–Milman) and thin shell; thin shell implies nearly-Gaussian one-dimensional marginals (Sudakov; Anttila–Ball–Perissinaki), exponential small-ball bounds via central Gaussian tilts (Brazitikos–Milman), and slicing $L_K \le C\sigma$ via deterministic tilting.
- **Bourgain's slicing theorem** *(Kipp–Milman; Brazitikos; `Probability.GaussianMeasure`, `Affine.Isotropic`)*
  - Kipp and Milman's self-contained Gaussian-transport proof ($L_\mu < 1$ for even log-concave measures, $L_K < \sqrt{2}/e$ for every convex body), derived solely from the second derivative of the Brenier change-of-variables formula and the Gaussian Poincaré inequality — avoiding $M$-ellipsoids, reverse Santaló, thin-shell reductions, moment maps, and stochastic localization.
  - Brazitikos's deterministic quadratic-perturbation proof using a one-parameter Gaussian tilt, covariance survival, and $L_p$-centroid bodies.
- **Optimal-transport thin-shell bounds** *(Chen–Klartag; `Metric.Legendre`, `Probability.LogConcave`)*
  - Chen and Klartag's sharp variance estimate $\mathrm{Var}(\|X\|^2) \le 8n$ via the second derivative of the optimal-transport change-of-variables formula in log-concave moment coordinates.
- **Centered logarithmic Brunn–Minkowski** *(Liu–Sun–Xiong; `Metric.Legendre`, `Volume.Centroid`)*
  - Liu, Sun, and Xiong's proof of the centered logarithmic and $L_p$ Brunn–Minkowski inequalities ($p > 0$), with equality characterization, built on the same moment-coordinate transport identity.
- **Dimension-free KLS isoperimetry** *(Song–Zhang; Bizeul–Klartag–Lehec; Balasubramanian–Kasiviswanathan)*
  - Non-stochastic resolutions of the KLS conjecture via high-order tilt-derivative criteria, Appell-polynomial variational barriers, and weighted divergence decompositions without stochastic localization.
- **Isotropic $MM^*$ estimates** *(Bizeul; `Probability.HeatFlow`, `Affine.Isotropic`)*
  - Bizeul's heat-flow and third-moment proof of $M(K) M^*(K) \le C \log n$ in isotropic position for arbitrary convex bodies, extending Pisier's $MM^*$ estimate without symmetry assumptions, complex interpolation, or Rademacher projections.

---

## Three-Dimensional Geometry

- **Spherical triangles** *(van Oosterom–Strackee; `ThreeDimensional.SphericalTriangle`, `ThreeDimensional.Tetrahedron`)*
  - Girard's spherical-excess area theorem for spherical triangles on $S^2$, signed orientation, and the van Oosterom–Strackee scalar triple-product formula for the solid angle of a tetrahedral cone from vertex coordinates.
- **Polyhedral topology** *(Gruber; Ziegler; Steinitz)*
  - Vertex links, cyclic dihedral and face angle sums, Descartes' total angular defect theorem, and Euler's formula $V - E + F = 2$ for three-dimensional convex polyhedra.
- **3D rigidity and extremal polyhedra** *(Fejes Tóth; Schneider; Cauchy)*
  - Volume and surface-area formulas for 3D polyhedra via facet cones and spherical triangles, Minkowski's 3D uniqueness and Cauchy's rigidity theorem for convex polyhedra, Lindelöf's theorem on minimal-surface circumscribed polyhedra, and Fejes Tóth's spherical-cap and inscribed-polytope bounds.

## References

[`references.bib`](references.bib)
