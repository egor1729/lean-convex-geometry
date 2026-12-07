# Conventions and Proof Routes

This document highlights non-standard or non-trivial mathematical conventions and gives a high-level overview of the proof strategies used across the library. For declaration signatures and implementation details, see the [API documentation](https://egor1729.github.io/lean-convex-geometry/docs/).

## Mathematical Conventions

- **Convex bodies:** Following Mathlib's `ConvexBody`, a convex body is any nonempty compact convex set, including lower-dimensional sets with empty interior such as singletons, segments, and radius-zero balls. Results requiring full dimension take nonempty interior (or $0 \in \mathrm{int}\,K$) explicitly, while intrinsic-dimension variants pull arbitrary bodies back to their affine hulls (`Metric.Intrinsic`).
- **Volume, Hausdorff, and spherical measures:** Ambient volume uses Mathlib's Lebesgue normalization. Because Mathlib's raw $k$-dimensional Hausdorff measure assigns the Euclidean unit ball in $\mathbb{R}^k$ measure $2^k$ rather than $\omega_k$, the library defines a Euclidean-normalized $k$-dimensional Hausdorff measure whose $(d-1)$-dimensional restriction to $S^{d-1}$ matches polar surface measure. The spherical probability measure on $S^{d-1}$ is defined as the normalized cone measure (zero on the empty sphere in dimension $0$), which agrees with normalized $(d-1)$-dimensional Euclidean Hausdorff measure and the unique $O(E)$-invariant Borel probability measure.
- **Width, mean width, and Gaussian width:** Directional width is the full breadth $h_K(u) + h_K(-u)$, whereas mean width is the spherical average $\int_{S^{d-1}} h_K(u)\,d\sigma(u)$ — half the classical mean breadth, so a ball of radius $r$ has mean width $r$. Correspondingly, Gaussian width is $\mathbb{E}[h_K(g)] = \mathbb{E}\|g\| \cdot \mathrm{meanWidth}(K)$ for a standard Gaussian vector $g$.
- **Outer normal cones:** The primary normal cone $\{u : \langle z - y, u\rangle \le 0 \text{ for all } z \in S\}$ does not require $y \in S$ (so $0$ belongs to it even when $y \notin S$); a strict variant returns $\emptyset$ outside $S$.
- **Mahler volume and Banach–Mazur distance:** Both are defined in origin-fixed (linear) and translation-invariant (Santaló / affine) versions. Extended-real Banach–Mazur distances take the value $\infty$ on infeasible pairs, while real-valued infima inherit Mathlib's $\inf \emptyset = 0$.
- **Steiner symmetrization and product norms:** On general sets, Steiner symmetrization replaces each nonempty line fiber by the centered interval of length $\sup - \inf$, agreeing with measure-theoretic symmetrization on compact convex sets while filling gaps on disconnected sets. Because Mathlib equips $\mathbb{R} \times E$ with the product max-norm rather than the Euclidean product norm, Euclidean distance bounds on products are written explicitly.
- **Minkowski surface area:** Defined as the lower outer Minkowski content ($\liminf_{t \to 0^+} (\mathrm{vol}(K + t B_1) - \mathrm{vol}(K)) / t$); for positive-volume convex bodies this is upgraded to a genuine finite right derivative and identified with $(d-1)$-dimensional Euclidean Hausdorff measure of $\partial K$. For a $(d-1)$-dimensional convex body in $\mathbb{R}^d$, outer Minkowski content equals twice its $(d-1)$-dimensional Hausdorff measure.
- **Isotropic position:** Uses the unit-volume normalization ($\mathrm{vol}(K) = 1$, centroid at $0$, and $\mathrm{Cov}(K) = L_K^2 I$) rather than the unit-covariance normalization ($\mathrm{Cov}(K) = I$, $\mathrm{vol}(K) = L_K^{-d}$).
- **Legendre duality and log-concave measures:** Legendre–Fenchel conjugates are `EReal`-valued (avoiding $\infty - \infty$ via properness), while functional polarity and log-concave densities take values in $[0, \infty]$. Log-concavity of a measure is quantified over all measurable sets (via outer measure on Minkowski averages), matching Borell's definition.
- **Shared helper layers:** Mathlib-only linear-algebra and measure helpers live in `Util.LinearAlgebra` (orthogonal splitting `orthoSplitProd`, adjoint determinants, homogeneity reduction) and `Util.Measure` (additive Haar scalar comparison, orthonormal-basis coordinate transfers, product/Beta/1D integrals). Domain-level shared APIs live in `Spherical.Polar` (general polar integration), `Volume.SliceDensity` (`sliceProfile`), `Probability.LogConcave1D` (`IsLogConcaveReal` and 1D Fradelizi/Hensley bounds), and `Polytope.HPolyhedron` (`hPolyhedron`).

## Proof Routes

- **Prékopa–Leindler, Borell–Brascamp–Lieb, and Brunn–Minkowski** *(`Volume.BrunnMinkowski`, `Volume.BrunnMinkowskiEquality`, `IntegralInequalities.BorellBrascampLieb`)*
  - Prékopa–Leindler is proved from 1D Brunn–Minkowski on compact sets via layer-cake integration and Tonelli induction on $\mathbb{R}^d$, then transported along an orthonormal basis to arbitrary finite-dimensional real inner product spaces and arbitrary additive Haar measures.
  - Borell–Brascamp–Lieb extends this to $p$-means for all $p \in [-1/d, \infty]$ via 1D monotone quantile transport and coordinate induction.
  - Equality in Brunn–Minkowski for positive-volume convex bodies (homothety, in both multiplicative and additive forms) is proved via 1D monotone transport (`Volume.MonotoneTransport`) and the Kneser–Süss argument.

- **Rogers–Shephard inequality** *(`Volume.BrunnConcavity`, `Volume.Intrinsic`)*
  - Proved via the covariogram $g(x) = \mathrm{vol}(K \cap (K + x))$: Brunn concavity of parallel slices implies that $g^{1/d}$ is concave on $K - K$, giving $g(x) \ge (1 - \|x\|_{K - K})^d\,\mathrm{vol}(K)$, which integrates in polar coordinates to $\mathrm{vol}(K - K) \le \binom{2d}{d}\mathrm{vol}(K)$ (with Haar-measure and intrinsic-hull extensions).

- **Euclidean isoperimetry and Hausdorff measure bridges** *(`Volume.Isoperimetric`, `Volume.HausdorffMeasure`, `Volume.SurfaceArea`, `Spherical.HausdorffMeasure`)*
  - The isoperimetric inequality follows from the first variation of Brunn–Minkowski. Concavity of $t \mapsto \mathrm{vol}(K + t B_1)^{1/d}$ gives both ball rigidity for positive-volume convex bodies and genuine finite right derivatives of parallel volume at $t = 0^+$.
  - The exact Hausdorff–Lebesgue normalization ($\mathcal{H}^d(B_1) = 2^d$) is proved via the isodiametric inequality and Vitali covering. Metric-projection boundary monotonicity, the 1D case, and an $H$-polytope calculation extend by polytopal approximation to identify outer Minkowski surface area with $(d-1)$-dimensional Euclidean Hausdorff measure on $\partial K$ and to match spherical surface measure with polar coordinates.
  - Uniqueness of the $O(E)$-invariant Borel probability measure on $S^{d-1}$ is proved by Haar averaging over the compact orthogonal group.

- **Legendre–Fenchel duality and functional polarity** *(`Metric.Legendre`)*
  - Fenchel–Moreau biconjugation ($f^{**} = f$ for proper lower-semicontinuous convex functions on any real Hilbert space) is proved by strict Hahn–Banach separation of the closed convex epigraph in $E \times \mathbb{R}$, using an affine minorant from properness to tilt vertical separating hyperplanes when $f(x_0) = +\infty$.
  - Infimal convolution duality $(f \square g)^* = f^* + g^*$, convex-indicator / support-function conjugation, quadratic gauge–polar duality, and the exponential functional-polarity identity $(e^{-f})^\circ = e^{-f^*}$ follow directly.

- **Log-concave measures, Borell's lemma, and reverse Hölder** *(`Probability.LogConcave`)*
  - Preservation of log-concavity under marginals and convolution follows from Prékopa–Leindler, yielding log-concavity of measures with log-concave densities, additive Haar measures, uniform measures on convex bodies, and standard Gaussians.
  - Borell's exponential tail lemma is proved from the symmetric convex set inclusion $\frac{2}{t+1} A + \frac{t-1}{t+1}(tA)^c \subseteq A^c$ ($t > 1$). Layer-cake integration of the resulting exponential tail yields Kahane–Khintchine reverse Hölder inequalities for measurable seminorms and linear functionals.

- **Centroid, Grünbaum's inequality, isotropic position, and Hensley's theorem** *(`Volume.SliceDensity`, `Volume.Centroid`, `Probability.LogConcave1D`, `Affine.Isotropic`)*
  - Affine change-of-variables identities for Bochner integrals give affine equivariance and interior membership of the centroid. Grünbaum's sharp $(d/(d+1))^d$ halfspace bound (and its dimension-free $e^{-1}$ corollary) follows by orthogonal slicing (`Volume.SliceDensity`), Brunn $1/(d-1)$-concavity of section volumes, and a 1D integral comparison against a truncated cone.
  - Spectral analysis of the centered covariance operator establishes existence and $O(E)$-uniqueness of isotropic position, affine invariance of $L_K$, and second-moment minimization. Householder reflection invariance and a ball-swap argument yield the sharp lower bound $L_{B_1} \le L_K$; John-ellipsoid sandwiches give $L_K \le \sqrt{d}/2$ for symmetric bodies and $L_K \le d/2$ in general.
  - One-dimensional log-concave comparisons against exponentials and uniform densities (`Probability.LogConcave1D`), combined with Grünbaum's $e^{-1}$ bound, yield Fradelizi's central-section bound and Hensley's hyperplane-slice comparison for both symmetric and general bodies.

- **Weyl–Minkowski $V \to H$ duality** *(`Polytope.Faces`)*
  - For a full-dimensional polytope with $0$ in its interior, the polar body is compact with finitely many extreme points; applying the Bipolar Theorem produces an irredundant halfspace representation.

- **John and Löwner ellipsoids and Banach–Mazur compactness** *(`Affine.JohnPosition`, `Affine.JohnEllipsoid`, `Affine.LoewnerEllipsoid`, `BanachSpace.BanachMazurCompactum`)*
  - Existence of the maximal-volume inscribed (John) and minimal-volume enclosing (Löwner) ellipsoids is proved by compactness and first-order determinant perturbation $\det(I + \varepsilon S)$.
  - John's decomposition of the identity is proved via Hahn–Banach separation in the space of symmetric operators on arbitrary $E$ (shared between John and Löwner positions via `exists_johnDecomposition_of_no_strict_separator`), yielding the $d$ and $\sqrt{d}$ sandwich bounds, Dvoretzky–Rogers, and compactness of the Banach–Mazur compactum via Blaschke selection.
  - Both directions of the contact-point characterizations and uniqueness of the John and Löwner ellipsoids follow from spectral AM–GM ($\log \lambda \le \lambda - 1$), together with full polarity duality between John and Löwner positions in the origin-symmetric case.

- **Loomis–Whitney, Brascamp–Lieb, and Ball's reverse isoperimetry** *(`Probability.HeatFlow`, `IntegralInequalities.GeometricBrascampLieb`, `IntegralInequalities.BrascampLieb`, `Volume.ReverseIsoperimetric`)*
  - Loomis–Whitney is proved by inductive generalized Hölder.
  - Higher-rank geometric Brascamp–Lieb is proved for arbitrary measurable nonnegative functions via Euclidean heat-flow monotonicity (Carlen–Lieb–Loss and Bennett–Carbery–Christ–Tao), using the reusable heat semigroup and integration-by-parts toolkit in `Probability.HeatFlow`; rank-1 forward Brascamp–Lieb follows as a special case.
  - Barthe's measurable rank-1 reverse Brascamp–Lieb inequality is proved via 1D monotone Gaussian quantile transport and Jacobian change of variables, yielding Ball's volume-ratio and reverse isoperimetric theorems and Barthe's outer volume-ratio bound.

- **Gaussian and spherical concentration and Dvoretzky's theorem** *(`Probability.GaussianMeasure`, `Probability.GaussianConcentration`, `Spherical.Concentration`, `BanachSpace.Dvoretzky`, `BanachSpace.DvoretzkyVolume`)*
  - The library uses Mathlib's standard Gaussian measure directly, bridged to its explicit Lebesgue density. Prékopa–Leindler yields Gaussian enlargement and the centered Lipschitz MGF bound $e^{s^2 L^2 / 2}$, while Brunn–Minkowski on ball sectors gives spherical enlargement; median bounds follow from two-tail separation.
  - Logarithmic Dvoretzky is proved via Gaussian increment concentration and chaining over finite nets, giving the threshold $\frac{45}{4} k (2 + \varepsilon)^2 \le \varepsilon^2 \log d$.
  - Polynomial $\varepsilon$-dependence in Dvoretzky is proved via Brunn–Minkowski on spaces of linear maps and two spherical nets (Klartag–Moshe, §2), giving the threshold $(32 / \varepsilon)^{(k + 1) / 2} \log(32 / \varepsilon) \le d$.

- **Blaschke–Santaló and Urysohn inequalities** *(`Volume.DirectionalSteiner`, `Affine.SantaloPoint`, `Affine.MeyerPajor`, `Affine.BlaschkeSantalo`, `Affine.EllipsoidCharacterization`, `Affine.BlaschkeSantaloEquality`)*
  - Proved by the Meyer–Pajor method: arbitrary-direction Steiner symmetrization never decreases the Santaló Mahler volume while strictly decreasing the second moment $\int_K \|x\|^2\,dx$ unless the body is already symmetric; compactness in John position forces any extremal body to be a Euclidean ball.
  - Equality in Meyer–Pajor forces opposite polar slices to be translates, implying invariance under an affine oblique reflection in every direction and characterizing affine ellipsoids.
  - Urysohn's inequality and its closed-ball equality characterization follow directly from Blaschke–Santaló (with degenerate empty-interior bodies handled directly).

- **Finite quantization and simplex analysis** *(`Volume.Quantization`, `Polytope.SimplexAnalysis`)*
  - The exact second moment of a Euclidean ball and a bathtub swap argument yield ball second-moment minimization over measurable sets of given volume; partitioning a domain into tie-broken Voronoi cells and applying Jensen's inequality gives the Graf–Luschgy finite quantization lower bound.
  - Uniform probability on the standard simplex is established via coordinate-permutation invariance and affine pushforward; iterated Beta/Gamma integration gives exact Dirichlet monomial integrals, quadratic-interpolation gap moments, and the sharp simplex covariance-trace isoperimetric bound via spectral AM–GM on the centered vertex Gram matrix.

- **Minkowski–Weyl $H \to V$ duality, pulling triangulations, and Laguerre subdivisions** *(`Polytope.HPolyhedron`, `Polytope.Polyhedral`, `Polytope.Triangulation`, `Polytope.Laguerre`)*
  - Extreme points of a finite halfspace intersection are uniquely determined by their tight-constraint subsets, proving finiteness of extreme points and $H \to V$ duality via Krein–Milman.
  - Recursive pulling triangulations (De Loera–Rambau–Santos) triangulate arbitrary polytopes without adding vertices, restrict hereditarily to exposed faces, conform face-to-face across any polyhedral subdivision, and decompose piecewise-affine convex maxima (equivalently Laguerre/power diagrams) into conforming simplicial meshes with Lebesgue volume additivity.

- **Spherical caps, facet cones, higher moments, and Blaschke–Petkantschin** *(`Spherical.Polar`, `Spherical.Caps`, `Spherical.FacetCone`, `Spherical.Moments`, `Spherical.Gnomonic`, `Spherical.BlaschkePetkantschin`, `Spherical.ThinShell`, `Spherical.SphericalBlaschkePetkantschin`)*
  - General polar-coordinate integration (`Spherical.Polar`) yields exact cylindrical coarea on $S^{d-1}$, cap and slab probability formulas and derivatives, Gautschi bounds for the ball-volume ratio $A_d$, two-sided cap estimates, and Ball's dimension-free exponential cap bound $e^{-dh^2/2}$.
  - Polar symmetric-difference integration yields radial measure domination (including the standard Gaussian comparison), hyperplane-slice cone Jacobians ($p t^{d-1}$), and polytope facet-cone symmetric-difference decompositions.
  - Gaussian polar factorization yields arbitrary even Gaussian norm moments (`integral_norm_pow_two_mul_stdGaussian`), arbitrary even spherical inner-product moments (`integral_inner_pow_two_mul_sphereProb`), 4th- and 6th-order spherical moments, and Miles's exact second moment $\frac{d+1}{d!\,d^d}$ of a random spherical simplex directly via determinant expansion.
  - Householder hyperplane parametrization and gnomonic coordinates establish the affine Blaschke–Petkantschin formula; thin-shell polar disintegration lifts it to the spherical Blaschke–Petkantschin formula for `toSphere` and `sphereProb`.

- **Needle localization and Carbery–Wright anticoncentration** *(`Probability.LogConcaveWeak`, `Probability.Localization`, `Probability.Remez`, `Probability.CarberyWright1D`, `Probability.CarberyWright`)*
  - Weak-limit closure of `IsLogConcaveMeasure` and hyperplane nullity combine with hyperplane bisection and Prokhorov compactness to prove Lovász–Simonovits / Fradelizi–Guédon deterministic needle localization on arbitrary compact convex sets.
  - Quantile-spaced Lagrange interpolation gives the 1D Remez and exterior polynomial growth inequalities; exponential tail decay of log-concave densities, a core-width grid Remez partition, and uniform-kernel smoothing establish 1D Carbery–Wright for arbitrary compactly supported log-concave probability measures.
  - Lifting through needle localization and truncating to increasing balls yields multivariate Carbery–Wright polynomial anticoncentration (in $L^1$, normalized, and $L^2$ forms) for all log-concave probability measures.
