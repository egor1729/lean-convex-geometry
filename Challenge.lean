/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.Semicontinuity.Basic

public section

/-!
# Landmark Convex Geometry Statements (`Challenge`)

This module is the compact, trusted statement surface audited by `lake comparator` against
`Solution.lean` (see `comparator.json`). It imports **only Lean core and Mathlib** (no modules from
`ConvexGeom`) and states 82 theorems across six areas:

1. **Metric & Duality:** Blaschke Selection Theorem, Bipolar Theorem, Supporting Hyperplane
   Theorem, Hörmander's Distance Characterization, Minkowski's Support-Function Representation,
   Steiner Point Selection and $\sqrt{d}$-Lipschitz Stability, and Fenchel–Moreau Biconjugation.
2. **Polytopes, Combinatorial Convexity & Approximation:** $d$-Simplex Volume, Radon's Theorem,
   Helly's Theorem, Minkowski–Carathéodory (finite-dimensional Krein–Milman), Straszewicz's
   Theorem, Jung's Circumradius Theorem, Weyl–Minkowski $V \leftrightarrow H$ Duality, Conforming
   Pulling Triangulations, Simplex Covariance-Trace Isoperimetry, Gruber's Local Delone Paraboloid
   Limit, Ludwig's Local Laguerre–Delone Paraboloid Limit, and Ludwig's Asymptotic Polytopal
   Approximation of the Euclidean Ball.
3. **Volume, Symmetrization & Isoperimetry:** Prékopa–Leindler Inequality, Borell–Brascamp–Lieb
   Inequality, Brunn–Minkowski Inequality and Kneser–Süss Homothety Equality, Brunn's Concavity
   Principle, Bieberbach's Isodiametric Inequality, Rogers–Shephard Inequality, Grünbaum's
   Halfspace Inequality, Graf–Luschgy Finite Quantization Lower Bound, Euclidean Isoperimetric
   Inequality and Ball Rigidity, Hausdorff–Lebesgue Normalization, Volumetric Covering Bound, and
   Minkowski Surface Area = Frontier Hausdorff Measure Bridge.
4. **Affine & Asymptotic Geometry:** Fritz John's Theorem (general and symmetric) and Uniqueness,
   Löwner's Minimal-Volume Enclosing Ellipsoid Theorem (general and symmetric) and Uniqueness,
   Dvoretzky–Rogers Lemma, Banach–Mazur Diameter Bound and Compactum, Ball's Volume Ratio and
   Reverse Isoperimetric Inequalities (symmetric and general), Barthe's Outer Volume-Ratio
   Theorem, Polynomial Dvoretzky Theorem, Blaschke–Santaló Inequalities and
   Ellipsoid Equality (general and symmetric), Dual Urysohn and Urysohn Inequalities with Ball
   Equality, Isotropic Position Existence and Sharp Ball Lower Bound, Fradelizi's Central-Section
   Bound, and Hensley's Hyperplane-Slice Theorem (symmetric and general).
5. **Analysis, Integral Inequalities & Probability:** Loomis–Whitney Inequality, Higher-Rank
   Geometric Brascamp–Lieb and Measurable Rank-1 Reverse Brascamp–Lieb Inequalities, Gaussian
   Concentration for Lipschitz Functions, Borell's Exponential Tail Lemma, Kahane–Khintchine
   Reverse Hölder Inequality, Lovász–Simonovits / Fradelizi–Guédon Needle Localization Theorem,
   1D Remez Inequality, Carbery–Wright Multivariate Polynomial Anticoncentration, Schläfli's
   Sign-Vector Theorem, and Wendel's Theorem.
6. **Spherical & Integral Geometry:** Spherical Hausdorff Measure Bridge, Uniqueness of
   `O(E)`-Invariant Spherical Probability, Spherical Law of Cosines and Law of Sines, Ball's
   Exponential Spherical Cap Bound, Spherical Concentration for Lipschitz Functions, Miles's
   Second Moment of a Random Spherical Simplex, and the Affine and Spherical Blaschke–Petkantschin
   Formulas for Hyperplanes.

The `sorry` placeholders below are deliberate Comparator holes proved in `Solution.lean`.
-/

namespace ConvexGeomChallenge

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Minimal Auxiliary Definitions (Not Yet in Mathlib) -/

/-- Lower outer Minkowski content (outer Minkowski surface area) of `K ⊆ E`:
$$\liminf_{t \to 0^+} \frac{\mathrm{vol}(K + t\,\overline{B}(0, 1)) - \mathrm{vol}(K)}{t}.$$ -/
@[expose]
noncomputable def minkowskiSurfaceArea {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Set E) : ℝ≥0∞ :=
  Filter.liminf
    (fun t : ℝ => (volume (K + t • Metric.closedBall (0 : E) 1) - volume K) / ENNReal.ofReal t)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))

/-- Normalized rotation-invariant probability measure on the unit sphere `S^{d-1} ⊆ E`,
obtained by normalizing Mathlib's spherical cone measure `volume.toSphere`. -/
@[expose]
noncomputable def sphereProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

/-- Half mean width of a convex body `K : ConvexBody E`:
$$w(K) = \int_{S^{d-1}} \sup_{x \in K} \langle x, u \rangle\,d\sigma(u),$$
normalized so that `meanWidth (closedBall c r) = r` (half the classical mean breadth). -/
@[expose]
noncomputable def meanWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) : ℝ :=
  ∫ u : Metric.sphere (0 : E) 1,
    sSup ((fun x : E => ⟪x, u.1⟫) '' (K : Set E)) ∂(sphereProb (E := E))

/-- Weighted $p$-mean $M_p^t(a, b)$ on `ℝ≥0∞` for `p : EReal` and `t ∈ (0, 1)`, vanishing
whenever `a = 0` or `b = 0`. -/
@[expose]
noncomputable def powerMean (p : EReal) (t : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else if p = ⊥ then min a b
  else if p = ⊤ then max a b
  else if p.toReal = 0 then a ^ (1 - t) * b ^ t
  else (ENNReal.ofReal (1 - t) * a ^ p.toReal + ENNReal.ofReal t * b ^ p.toReal) ^ p.toReal⁻¹

/-- Best `L¹` quadratic-interpolation error `e_N^{del}([0, 1]^m)` over conforming triangulations
of `[0, 1]^m` with at most `N` vertices. -/
@[expose]
noncomputable def delErr (m N : ℕ) : ℝ≥0∞ := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  exact ⨅ (T : Finset (Finset (EuclideanSpace ℝ (Fin m))))
    (_ : (∀ σ ∈ T, σ.card = m + 1) ∧
         (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin m))) ∧
         (⋃ σ ∈ T, convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))) = Q ∧
         (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
           convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin m))) =
           convexHull ℝ ((σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             (σ₂ : Set (EuclideanSpace ℝ (Fin m))))))
    (_ : (T.biUnion id).card ≤ N),
    ENNReal.ofReal (∫ x in Q,
      if h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m))) then
        if hnd : AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
            affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤ then
          ∑ v : h.choose,
            ((⟨(↑), hnd.1, hnd.2⟩ :
              AffineBasis h.choose ℝ (EuclideanSpace ℝ (Fin m))).coord v x) *
              ‖(v : EuclideanSpace ℝ (Fin m))‖ ^ 2 - ‖x‖ ^ 2
        else 0
      else 0)

/-- Best `L¹` paraboloid approximation error `e_N^{ldel}([0, 1]^m)` by convex piecewise-affine
maxima `x ↦ max_i (⟪p i, x⟫ + b i)` whose Laguerre cells clipped to `[0, 1]^m` have at most `N`
extreme points in total. -/
@[expose]
noncomputable def ldelErr (m N : ℕ) : ℝ≥0∞ :=
  let Q : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : (⋃ i : Fin (n + 1),
      (Q ∩ {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ).ncard ≤ N),
    ENNReal.ofReal (∫ x in Q,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪p i, x⟫ + b i) - ‖x‖ ^ 2|)

/-- The asymptotic Laguerre–Delone constant `ldel_m = lim_{N → ∞} N^{2/m} e_N^{ldel}([0, 1]^m)`. -/
@[expose]
noncomputable def ldelConst (m : ℕ) : ℝ :=
  (Filter.limUnder Filter.atTop fun N : ℕ =>
    (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N).toReal

/-- Borell's log-concavity predicate for a measure `μ` on a real vector space `E`. -/
@[expose]
def IsLogConcaveMeasure {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → ∀ {t : ℝ}, 0 < t → t < 1 →
    μ A ^ (1 - t) * μ B ^ t ≤ μ ((1 - t) • A + t • B)

/-! ### 1. Metric & Duality -/

/-- **Blaschke Selection Theorem:** every sequence of convex bodies contained in a compact set `C`
has a Hausdorff-convergent subsequence with limit in `C`. -/
theorem blaschke_selection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) (K : ℕ → ConvexBody E)
    (hK : ∀ n, (K n : Set E) ⊆ C) :
    ∃ K₀ : ConvexBody E, (K₀ : Set E) ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (K ∘ φ) Filter.atTop (nhds K₀) := by
  sorry

/-- **Bipolar Theorem:** for every closed convex set `K ⊆ E` containing `0`, the bipolar
`(K°)° = {z | ∀ y, (∀ x ∈ K, ⟪x, y⟫ ≤ 1) → ⟪y, z⟫ ≤ 1}` equals `K`. -/
theorem bipolar_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hconv : Convex ℝ K) (hclosed : IsClosed K) (h0 : (0 : E) ∈ K) :
    {z : E | ∀ y ∈ {w : E | ∀ x ∈ K, ⟪x, w⟫ ≤ 1}, ⟪y, z⟫ ≤ 1} = K := by
  sorry

/-- **Supporting Hyperplane Theorem:** at every frontier point `y` of a convex body `K`, there is a
unit outward normal `u` (`‖u‖ = 1`) such that `⟪x, u⟫ ≤ ⟪y, u⟫` for all `x ∈ K`. -/
theorem supporting_hyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) {y : E} (hy : y ∈ frontier (K : Set E)) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ (K : Set E), ⟪x, u⟫ ≤ ⟪y, u⟫ := by
  sorry

/-- **Hörmander's Distance Characterization:** `dist K L ≤ r` iff `|h_K(u) - h_L(u)| ≤ r` for all
unit vectors `‖u‖ = 1`. -/
theorem hormander_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    dist K L ≤ r ↔
      ∀ u : E, ‖u‖ = 1 →
        |sSup ((fun x : E => ⟪x, u⟫) '' (K : Set E)) -
          sSup ((fun x : E => ⟪x, u⟫) '' (L : Set E))| ≤ r := by
  sorry

/-- **Minkowski's Support-Function Representation Theorem:** every positively homogeneous
subadditive function `h : E → ℝ` on a finite-dimensional real inner product space is the support
function of a unique convex body `K : ConvexBody E`. -/
theorem minkowski_support_representation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : E → ℝ)
    (h_hom : ∀ c : ℝ, 0 ≤ c → ∀ u, h (c • u) = c * h u)
    (h_add : ∀ u v, h (u + v) ≤ h u + h v) :
    ∃! K : ConvexBody E, ∀ u : E, sSup ((fun x : E => ⟪x, u⟫) '' (K : Set E)) = h u := by
  sorry

/-- **Steiner Point Selection:** for every convex body `K` in dimension `≥ 1`, its Steiner point
lies in `K`. -/
theorem steiner_point_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (Module.finrank ℝ E : ℝ) •
        ∫ u : Metric.sphere (0 : E) 1,
          sSup ((fun x : E => ⟪x, u.1⟫) '' (K : Set E)) • (u.1 : E) ∂(sphereProb (E := E)) ∈
      (K : Set E) := by
  sorry

/-- **Steiner Point Stability:** the Steiner point is `√d`-Lipschitz in the Hausdorff metric. -/
theorem steiner_point_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K L : ConvexBody E) :
    let s (M : ConvexBody E) : E :=
      (Module.finrank ℝ E : ℝ) •
        ∫ u : Metric.sphere (0 : E) 1,
          sSup ((fun x : E => ⟪x, u.1⟫) '' (M : Set E)) • (u.1 : E) ∂(sphereProb (E := E))
    dist (s K) (s L) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) * dist K L := by
  sorry

/-- **Fenchel–Moreau Biconjugation Theorem:** for every proper, lower-semicontinuous, convex
function `f : E → EReal` on a real Hilbert space `E`, `f** = f`. -/
theorem fenchel_moreau {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x, f x ≠ ⊤)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (x₀ : E) :
    let conj (g : E → EReal) (y : E) : EReal := ⨆ x : E, ((⟪x, y⟫ : ℝ) : EReal) - g x
    conj (conj f) x₀ = f x₀ := by
  sorry

/-! ### 2. Polytopes, Combinatorial Convexity & Approximation -/

/-- **$d$-Simplex Volume Formula:** the Lebesgue volume of the convex hull of `d + 1` points
`v : Fin (d + 1) → (Fin d → ℝ)` equals `|det (v j.succ - v 0)| / d!`. -/
theorem simplex_volume {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal (|(Matrix.of fun i j : Fin d =>
        v j.succ i - v 0 i).det| / (d.factorial : ℝ)) := by
  sorry

/-- **Radon's Theorem:** any `d + 2` points in a `d`-dimensional space partition into two nonempty
disjoint subsets whose convex hulls intersect. -/
theorem radon_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : Fin (Module.finrank ℝ E + 2) → E) :
    ∃ I J : Finset (Fin (Module.finrank ℝ E + 2)),
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Finset.univ ∧
      (convexHull ℝ (v '' (I : Set _)) ∩ convexHull ℝ (v '' (J : Set _))).Nonempty := by
  sorry

/-- **Helly's Theorem:** if a finite family of at least `d + 1` convex bodies in a `d`-dimensional
space has the property that every `d + 1` of them intersect, then all of them intersect. -/
theorem helly_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Finset (ConvexBody E))
    (hcard : Module.finrank ℝ E + 1 ≤ F.card)
    (hinter : ∀ G ⊆ F, G.card = Module.finrank ℝ E + 1 → (⋂ K ∈ G, (K : Set E)).Nonempty) :
    (⋂ K ∈ F, (K : Set E)).Nonempty := by
  sorry

/-- **Minkowski–Carathéodory Theorem (Finite-Dimensional Krein–Milman):** every compact convex set
in a finite-dimensional real inner product space is the convex hull of its extreme points. -/
theorem krein_milman_finDim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  sorry

/-- **Straszewicz's Theorem:** every extreme point of a compact convex set in a finite-dimensional
real inner product space lies in the closure of its exposed points. -/
theorem straszewicz_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    K.extremePoints ℝ ⊆ closure (K.exposedPoints ℝ) := by
  sorry

/-- **Jung's Circumradius Theorem:** every convex body `K` in dimension `d` is contained in a
closed Euclidean ball of radius $\sqrt{d / (2(d + 1))}\,\mathrm{diam}(K)$. -/
theorem jung_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) :
    ∃ c : E, (K : Set E) ⊆ Metric.closedBall c
      (Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E + 1))) *
        Metric.diam (K : Set E)) := by
  sorry

/-- **Weyl–Minkowski $V \to H$ Duality:** every finite polytope with `0` in its interior is a
finite intersection of closed halfspaces `{x | ⟪x, u⟫ ≤ 1}`. -/
theorem weyl_minkowski_halfspaces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Finset E} (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ U : Finset E, convexHull ℝ (S : Set E) = {x : E | ∀ u ∈ U, ⟪x, u⟫ ≤ 1} := by
  sorry

/-- **Minkowski–Weyl $H \to V$ Duality:** every bounded finite intersection of closed halfspaces
is the convex hull of a finite set equal to its extreme points. -/
theorem minkowski_weyl_h_to_v {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}) :
    ∃ V : Finset E,
      {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2} = convexHull ℝ (V : Set E) ∧
      (V : Set E) = {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}.extremePoints ℝ := by
  sorry

/-- **Conforming Pulling Triangulation of Polytopes (De Loera–Rambau–Santos):** every
full-dimensional polytope `convexHull ℝ V` admits a conforming simplicial triangulation using only
vertices of `V` whose simplex volumes sum to `volume (convexHull ℝ V)`. -/
theorem polytope_conforming_triangulation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Finset E} (hV : V.Nonempty)
    (hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = Module.finrank ℝ E) :
    ∃ T : Finset (Finset E),
      (∀ σ ∈ T, σ ⊆ V) ∧
      (∀ σ ∈ T, σ.card = Module.finrank ℝ E + 1) ∧
      (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E)) ∧
      (⋃ σ ∈ T, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E) ∧
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
          convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) ∧
      volume (convexHull ℝ (V : Set E)) =
        ∑ σ ∈ T, volume (convexHull ℝ (σ : Set E)) := by
  sorry

/-- **Simplex Covariance-Trace Isoperimetric Bound:** for any `d + 1` vertices in `ℝ^d` (`d ≥ 1`)
with centroid `c`, $d \frac{(d!)^{2/d}}{(d+1)^{1/d}} \mathrm{vol}(\mathrm{conv}(v))^{2/d}
\le \sum_{i=0}^d \|v_i - c\|^2$. -/
theorem simplex_covariance_trace_isoperimetry {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * (((d.factorial : ℝ) ^ (2 / (d : ℝ))) / ((d : ℝ) + 1) ^ (1 / (d : ℝ))) *
        (volume.real (convexHull ℝ (Set.range v))) ^ (2 / (d : ℝ)) ≤
      ∑ i : Fin (d + 1),
        ‖v i - (1 / ((d : ℝ) + 1)) • ∑ j : Fin (d + 1), v j‖ ^ 2 := by
  sorry

/-- **Gruber's Local Delone Paraboloid Limit (Gruber 1993):** for every dimension `m ≥ 1`, there
exists `L ≥ 0` such that `N^{2/m} * delErr m N → ENNReal.ofReal L` as `N → ∞`. -/
theorem gruber_paraboloid_asymptotics {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N)
        Filter.atTop (nhds (ENNReal.ofReal L)) := by
  sorry

/-- **Ludwig's Local Laguerre–Delone Paraboloid Limit (Ludwig 1999, Lemmas 3–4):** for every
dimension `m ≥ 1`, the asymptotic Laguerre–Delone constant `ldelConst m` is strictly positive and
`N^{2/m} * ldelErr m N → ENNReal.ofReal (ldelConst m)` as `N → ∞`. -/
theorem ludwig_paraboloid_asymptotics {m : ℕ} (hm : 1 ≤ m) :
    0 < ldelConst m ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N)
        Filter.atTop (nhds (ENNReal.ofReal (ldelConst m))) := by
  sorry

/-- **Ludwig's Asymptotic Polytopal Approximation of the Euclidean Ball (Ludwig 1999, Theorem 1):**
for every dimension `d ≥ 2`, the best relative symmetric-difference error of approximating the
Euclidean unit ball `B_d ⊆ ℝ^d` by polytopes with at most `N` vertices satisfies
$$N^{2/(d-1)} \operatorname{bestVertexErr}(B_d, N) \longrightarrow
  \frac{\operatorname{ldel}_{d-1}}{2}
    \frac{(d\,|B_d|)^{(d+1)/(d-1)}}{|B_d|}$$
as `N → ∞`. -/
theorem ludwig_ball_approximation {d : ℕ} (hd : 2 ≤ d) :
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    let err (N : ℕ) : ℝ :=
      sInf ((fun P : Set (EuclideanSpace ℝ (Fin d)) =>
        volume.real (symmDiff B P) / volume.real B) ''
        {P | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
          V.Nonempty ∧ V.card ≤ N ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))})
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * err N)
      Filter.atTop
      (nhds (ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real B) ^ (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real B)) := by
  sorry

/-! ### 3. Volume, Symmetrization & Isoperimetry -/

/-- **Prékopa–Leindler Inequality:** for `t ∈ (0, 1)` and measurable `f, g, h : E → ℝ≥0∞`
satisfying `f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)`,
`(∫⁻ f) ^ (1 - t) * (∫⁻ g) ^ t ≤ ∫⁻ h`. -/
theorem prekopa_leindler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z := by
  sorry

/-- **Borell–Brascamp–Lieb Inequality (Borell 1975; Brascamp–Lieb 1976):** for any
finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E`, exponent
`p : EReal` with `-1/d ≤ p`, weight `t ∈ (0, 1)`, and measurable `f, g, h : E → ℝ≥0∞` satisfying
`powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)`,
`powerMean (bblExponent p d) t (∫⁻ f) (∫⁻ g) ≤ ∫⁻ h`. -/
theorem borell_brascamp_lieb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : EReal} (hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    let d := Module.finrank ℝ E
    let q : EReal :=
      if d = 0 then p
      else if p = ⊥ then ⊥
      else if p = ⊤ then (((d : ℝ)⁻¹ : ℝ) : EReal)
      else if 0 < 1 + (d : ℝ) * p.toReal then ((p.toReal / (1 + (d : ℝ) * p.toReal) : ℝ) : EReal)
      else ⊥
    powerMean q t (∫⁻ x : E, f x) (∫⁻ y : E, g y) ≤ ∫⁻ z : E, h z := by
  sorry

/-- **Brunn–Minkowski Inequality:** for nonempty compact sets `A, B ⊆ E` in dimension `d ≥ 1`,
`volume A ^ (1 / d) + volume B ^ (1 / d) ≤ volume (A + B) ^ (1 / d)`. -/
theorem brunn_minkowski {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hAc : IsCompact A) (hAne : A.Nonempty)
    (hBc : IsCompact B) (hBne : B.Nonempty) :
    volume A ^ (1 / (Module.finrank ℝ E : ℝ)) + volume B ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      volume (A + B) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  sorry

/-- **Brunn–Minkowski Equality (Kneser–Süss Homothety Theorem):** positive-volume compact convex
sets `A, B ⊆ E` attain equality in additive Brunn–Minkowski iff `B = v +ᵥ r • A` for some `v` and
`r > 0`. -/
theorem brunn_minkowski_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hA : Convex ℝ A) (hAc : IsCompact A) (hA0 : volume A ≠ 0)
    (hB : Convex ℝ B) (hBc : IsCompact B) (hB0 : volume B ≠ 0)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    volume.real (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        c * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          d * volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ↔
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A := by
  sorry

/-- **Brunn's Concavity Principle:** for a compact convex set `K ⊆ ℝ × E` (`d ≥ 1`), the
`1 / d`-th root of parallel hyperplane-section volumes is concave on the projection of `K`. -/
theorem brunn_concavity_principle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set (ℝ × E)} (hKconv : Convex ℝ K) (hKc : IsCompact K) :
    ConcaveOn ℝ {t : ℝ | {y : E | (t, y) ∈ K}.Nonempty}
      (fun t => (volume {y : E | (t, y) ∈ K}).toReal ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  sorry

/-- **Bieberbach's Isodiametric Inequality:** every compact set `K ⊆ E` has volume at most that
of the Euclidean ball of diameter `diam K`. -/
theorem isodiametric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) :
    volume K ≤ volume (Metric.closedBall (0 : E) (Metric.diam K / 2)) := by
  sorry

/-- **Rogers–Shephard Inequality:** for every compact convex `K ⊆ E` in dimension `d`,
`volume (K - K) ≤ (2d choose d) * volume K`. -/
theorem rogers_shephard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKconv : Convex ℝ K) (hKc : IsCompact K) :
    volume (K - K) ≤ ((Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℕ) : ℝ≥0∞) *
      volume K := by
  sorry

/-- **Grünbaum's Halfspace Inequality (Grünbaum 1960):** every closed halfspace through the
centroid of a convex body `K` in dimension `d ≥ 1` contains at least `(d / (d + 1))^d` of its
volume. -/
theorem grunbaum_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (u : E) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        volume.real (K : Set E) ≤
      volume.real {x ∈ (K : Set E) | 0 ≤ ⟪x - ⨍ y in (K : Set E), y ∂volume, u⟫} := by
  sorry

/-- **Graf–Luschgy Finite Quantization Lower Bound:** for any measurable finite-volume set `A`
and nonempty codepoint set `V : Finset E`, the squared-distance quantization error is bounded below
by the `|V|`-ball quantization bound. -/
theorem graf_luschgy_quantization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (V : Finset E) (hV : V.Nonempty)
    (hi : IntegrableOn (fun x : E => V.inf' hV fun v => ‖x - v‖ ^ 2) A volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (volume.real (Metric.closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (V.card : ℝ) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume.real A) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) := by
  sorry

/-- **Euclidean Isoperimetric Inequality:** for every nonempty compact `K ⊆ E` in dimension `d ≥ 1`,
`d * volume K ^ ((d - 1) / d) * volume B₁ ^ (1 / d) ≤ minkowskiSurfaceArea K`. -/
theorem isoperimetric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty) :
    (Module.finrank ℝ E : ℝ≥0∞) *
        volume K ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
        volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      minkowskiSurfaceArea K := by
  sorry

/-- **Euclidean Isoperimetric Equality (Ball Rigidity):** a positive-volume convex body attains
equality in the Euclidean isoperimetric inequality iff it is a closed Euclidean ball. -/
theorem isoperimetric_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    minkowskiSurfaceArea (K : Set E) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          volume (K : Set E) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
          volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c : E, ∃ r : ℝ, 0 < r ∧ (K : Set E) = Metric.closedBall c r := by
  sorry

/-- **Hausdorff–Lebesgue Normalization:** in any finite-dimensional real inner product space `E`,
the `d`-dimensional Hausdorff measure of the closed unit ball equals `2 ^ d`. -/
theorem hausdorff_closedBall_normalization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (Metric.closedBall (0 : E) 1) =
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  sorry

/-- **Volumetric Covering Bound:** for any `ε > 0` and any finite-dimensional real normed space
`E`, `coveringNumber ε (closedBall 0 1) ≤ (2 / ε + 1) ^ d`. -/
theorem volumetric_covering_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber ε (Metric.closedBall (0 : E) 1) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / (ε : ℝ) + 1) ^ Module.finrank ℝ E) := by
  sorry

/-- **Minkowski Surface Area = Frontier Hausdorff Measure Bridge:** for every convex body `K`
with nonempty interior in dimension `d ≥ 1`, `minkowskiSurfaceArea K` equals the
`(d - 1)`-dimensional Euclidean Hausdorff measure of `frontier K`. -/
theorem minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) : Measure E)
        (frontier (K : Set E)) := by
  sorry

/-! ### 4. Affine & Asymptotic Geometry -/

/-- **Fritz John's Theorem (General Convex Bodies):** every convex body `K` with nonempty interior
in dimension `d ≥ 1` has an affine image satisfying `B₁ ⊆ A '' K ⊆ d • B₁`. -/
theorem john_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  sorry

/-- **Fritz John's Theorem (Origin-Symmetric Convex Bodies):** every origin-symmetric convex body
`K` with `0 ∈ interior K` in dimension `d ≥ 1` has a linear image satisfying
`B₁ ⊆ T '' K ⊆ √d • B₁`. -/
theorem john_theorem_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Real.sqrt (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  sorry

/-- **Uniqueness of the John Ellipsoid:** any two maximal-volume inscribed affine ellipsoids of a
convex body `K` with nonempty interior coincide and share the same center. -/
theorem john_ellipsoid_uniqueness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    {T₁ T₂ : E →ₗ[ℝ] E} {c₁ c₂ : E}
    (hsub₁ : (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hsub₂ : (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hmax₁ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₁|)
    (hmax₂ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₂|) :
    (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1 =
      (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1 ∧ c₁ = c₂ := by
  sorry

/-- **Löwner's Theorem (General Convex Bodies):** every convex body `K` with nonempty interior in
dimension `d ≥ 1` has an affine image in Löwner's position satisfying
`d⁻¹ • B₁ ⊆ A '' K ⊆ B₁`. -/
theorem loewner_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      (Module.finrank ℝ E : ℝ)⁻¹ • Metric.closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      (∀ (T : E →ₗ[ℝ] E) (c : E),
        A '' (K : Set E) ⊆ (fun x => T x + c) '' Metric.closedBall (0 : E) 1 →
          1 ≤ |LinearMap.det T|) := by
  sorry

/-- **Löwner's Theorem (Origin-Symmetric Convex Bodies):** every origin-symmetric convex body `K`
with `0 ∈ interior K` in dimension `d ≥ 1` has a linear image in Löwner's position satisfying
`(√d)⁻¹ • B₁ ⊆ T '' K ⊆ B₁`. -/
theorem loewner_theorem_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      (Real.sqrt (Module.finrank ℝ E : ℝ))⁻¹ • Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      (∀ (S : E →ₗ[ℝ] E) (c : E),
        T '' (K : Set E) ⊆ (fun x => S x + c) '' Metric.closedBall (0 : E) 1 →
          1 ≤ |LinearMap.det S|) := by
  sorry

/-- **Uniqueness of the Löwner Ellipsoid:** any two minimal-volume enclosing affine ellipsoids of
a convex body `K` with nonempty interior coincide and share the same center. -/
theorem loewner_ellipsoid_uniqueness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    (T₁ T₂ : E ≃ₗ[ℝ] E) (c₁ c₂ : E)
    (h1 : (K : Set E) ⊆ (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1)
    (hmin1 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' Metric.closedBall (0 : E) 1 →
        |LinearMap.det (T₁ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|)
    (h2 : (K : Set E) ⊆ (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1)
    (hmin2 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' Metric.closedBall (0 : E) 1 →
        |LinearMap.det (T₂ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|) :
    c₁ = c₂ ∧ (T₁ : E →ₗ[ℝ] E) '' Metric.closedBall (0 : E) 1 =
      (T₂ : E →ₗ[ℝ] E) '' Metric.closedBall (0 : E) 1 := by
  sorry

/-- **Dvoretzky–Rogers Lemma (Ball, Lecture 4):** for a convex body `K` in John's position in
dimension `d ≥ 1` and `m ≤ d`, there exists an orthonormal `m`-tuple `e` with
`√((d - j) / d) ≤ gauge K (e j)` for every `j : Fin m`. -/
theorem dvoretzky_rogers_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hB : Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hmax : ∀ (T : E →ₗ[ℝ] E) (c : E),
      (fun x => T x + c) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) → |LinearMap.det T| ≤ 1)
    (m : ℕ) (hm : m ≤ Module.finrank ℝ E) :
    ∃ e : Fin m → E, Orthonormal ℝ e ∧
      ∀ j : Fin m, Real.sqrt (((Module.finrank ℝ E - j.1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
        gauge (K : Set E) (e j) := by
  sorry

/-- **John's Banach–Mazur Diameter Bound (Origin-Symmetric Bodies):** the multiplicative
Banach–Mazur distance between any two origin-symmetric convex bodies with `0 ∈ interior` is at
most `d = finrank ℝ E`. -/
theorem banach_mazur_bound_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : ConvexBody E)
    (hKsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) (hK0 : (0 : E) ∈ interior (K : Set E))
    (hLsym : ∀ x ∈ (L : Set E), -x ∈ (L : Set E)) (hL0 : (0 : E) ∈ interior (L : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      (K : Set E) ⊆ T '' (L : Set E) ∧
      T '' (L : Set E) ⊆ (Module.finrank ℝ E : ℝ) • (K : Set E) := by
  sorry

/-- **Compactness of the Banach–Mazur Compactum:** every sequence of origin-symmetric convex
bodies with `0 ∈ interior` has a subsequence converging to a limit body in Banach–Mazur
distance. -/
theorem banach_mazur_compactum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ℕ → ConvexBody E)
    (hsym : ∀ n, ∀ x ∈ (K n : Set E), -x ∈ (K n : Set E))
    (h0 : ∀ n, (0 : E) ∈ interior (K n : Set E)) :
    ∃ (K₀ : ConvexBody E) (φ : ℕ → ℕ),
      (∀ x ∈ (K₀ : Set E), -x ∈ (K₀ : Set E)) ∧ (0 : E) ∈ interior (K₀ : Set E) ∧
      StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        ∃ T : E ≃ₗ[ℝ] E,
          (K (φ n) : Set E) ⊆ T '' (K₀ : Set E) ∧
          T '' (K₀ : Set E) ⊆ (1 + ε) • (K (φ n) : Set E) := by
  sorry

/-- **Ball's Volume Ratio Theorem (Origin-Symmetric / Cube Bound, Ball 1989):** every
origin-symmetric convex body `K` with `0 ∈ interior K` has a linear image containing `B₁` of
volume at most `2 ^ d`. -/
theorem ball_volume_ratio_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      volume (T '' (K : Set E)) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  sorry

/-- **Ball's Volume Ratio Theorem (General / Simplex Bound, Ball 1991):** every convex body `K`
with nonempty interior has an affine image containing `B₁` whose volume is at most that of the
regular `d`-simplex circumscribing `B₁`: $d^{d/2} (d + 1)^{(d + 1)/2} / d!$. -/
theorem ball_volume_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ e '' (K : Set E) ∧
      volume (e '' (K : Set E)) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          (Nat.factorial (Module.finrank ℝ E) : ℝ)) := by
  sorry

/-- **Barthe's Outer Volume-Ratio Theorem (Origin-Symmetric, Barthe 1998):** every
origin-symmetric convex body `K` with `0 ∈ interior K` has a linear image contained in `B₁` of
volume at least that of the cross-polytope `2 ^ d / d!`. -/
theorem barthe_outer_volume_ratio_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      T '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E / (Nat.factorial (Module.finrank ℝ E) : ℝ)) ≤
        volume (T '' (K : Set E)) := by
  sorry

/-- **Ball's Reverse Isoperimetric Inequality (Origin-Symmetric, Ball 1991):** every
origin-symmetric convex body `K` with `0 ∈ interior K` has a linear image whose isoperimetric ratio
is at most that of the cube `[-1, 1]^d`. -/
theorem ball_reverse_isoperimetric_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      minkowskiSurfaceArea (T '' (K : Set E)) ≤
        (2 * (Module.finrank ℝ E : ℝ≥0∞)) *
          volume (T '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  sorry

/-- **Ball's Reverse Isoperimetric Inequality (General / Simplex Form, Ball 1991):** every convex
body `K` with nonempty interior has an affine image whose isoperimetric ratio is at most that of
the regular `d`-simplex. -/
theorem ball_reverse_isoperimetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      minkowskiSurfaceArea (e '' (K : Set E)) ≤
        (Module.finrank ℝ E : ℝ≥0∞) *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
            (Nat.factorial (Module.finrank ℝ E) : ℝ)) ^ (1 / (Module.finrank ℝ E : ℝ)) *
          volume (e '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  sorry

/-- **Polynomial Dvoretzky Theorem (Klartag–Moshe):** every convex body `K` with `0 ∈ interior K`
in dimension `d` has a `k`-dimensional section `K ∩ F` within multiplicative distortion `1 + ε` of
a Euclidean ellipsoid whenever `k ≥ 1`, `0 < ε ≤ 1 / 2`, and
`(32 / ε) ^ ((k + 1) / 2) * log (32 / ε) ≤ d`. -/
theorem dvoretzky_theorem_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hd : (32 / ε) ^ (((k : ℝ) + 1) / 2) * Real.log (32 / ε) ≤ (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ / (1 + ε) ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ ‖w‖) ∧
      let S := (F.subtype.comp T.toLinearMap) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      S ⊆ (K : Set E) ∩ (F : Set E) ∧ (K : Set E) ∩ (F : Set E) ⊆ (1 + ε) • S := by
  sorry

/-- **Blaschke–Santaló Inequality (General Convex Bodies):** for every convex body `K` with
nonempty interior in dimension `d ≥ 1`, there exists a Santaló point `z ∈ interior K` such that
`volume K * volume (K - z)° ≤ volume B₁ ^ 2`. -/
theorem blaschke_santalo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    ∃ z ∈ interior (K : Set E),
      volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x - z, y⟫ ≤ 1} ≤
        volume (Metric.closedBall (0 : E) 1) ^ 2 := by
  sorry

/-- **Blaschke–Santaló Inequality (Origin-Symmetric Convex Bodies):** for every origin-symmetric
convex body `K` with `0 ∈ interior K` in dimension `d ≥ 1`,
`volume K * volume K° ≤ volume B₁ ^ 2`. -/
theorem blaschke_santalo_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1} ≤
      volume (Metric.closedBall (0 : E) 1) ^ 2 := by
  sorry

/-- **Blaschke–Santaló Equality Characterization (General Convex Bodies):** a convex body `K`
with nonempty interior attains equality in Blaschke–Santaló iff it is an affine ellipsoid. -/
theorem blaschke_santalo_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    (⨅ z : interior (K : Set E),
      volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x - z.1, y⟫ ≤ 1}) =
        volume (Metric.closedBall (0 : E) 1) ^ 2 ↔
      ∃ A : E ≃ᵃ[ℝ] E, (K : Set E) = A '' Metric.closedBall (0 : E) 1 := by
  sorry

/-- **Blaschke–Santaló Equality Characterization (Origin-Symmetric Bodies):** an origin-symmetric
convex body `K` with `0 ∈ interior K` attains `volume K * volume K° = volume B₁ ^ 2` iff it is a
centered ellipsoid. -/
theorem blaschke_santalo_equality_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1} =
        volume (Metric.closedBall (0 : E) 1) ^ 2 ↔
      ∃ L : E ≃ₗ[ℝ] E, (K : Set E) = L '' Metric.closedBall (0 : E) 1 := by
  sorry

/-- **Dual Urysohn Inequality:** for every convex body `K` with `0 ∈ interior K` in dimension
`d ≥ 1`, `(volume.real B₁ / volume.real K°) ^ (1 / d) ≤ meanWidth K`. -/
theorem dual_urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    (volume.real (Metric.closedBall (0 : E) 1) /
        volume.real {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1}) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  sorry

/-- **Urysohn's Inequality:** for every convex body `K` in dimension `d ≥ 1`,
`(volume.real K / volume.real B₁) ^ (1 / d) ≤ meanWidth K`. -/
theorem urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  sorry

/-- **Urysohn's Inequality Equality Characterization:** a convex body `K` in dimension `d ≥ 1`
attains equality in Urysohn's inequality iff it is a closed Euclidean ball. -/
theorem urysohn_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) =
      meanWidth K ↔
    ∃ (c : E) (r : ℝ), 0 ≤ r ∧ (K : Set E) = Metric.closedBall c r := by
  sorry

/-- **Existence of Isotropic Position:** every convex body `K` of positive volume in dimension
`d ≥ 1` has an affine image `A '' K` of unit volume, centroid `0`, and scalar covariance
`⨍ ⟪x, v⟫² = L² ‖v‖²` for some `L > 0`. -/
theorem isotropic_position_existence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    ∃ (A : E ≃ᵃ[ℝ] E) (L : ℝ), 0 < L ∧
      volume.real (A '' (K : Set E)) = 1 ∧
      (⨍ x in A '' (K : Set E), x ∂volume) = 0 ∧
      ∀ v : E, (⨍ x in A '' (K : Set E), ⟪x, v⟫ ^ 2 ∂volume) = L ^ 2 * ‖v‖ ^ 2 := by
  sorry

/-- **Sharp Ball Lower Bound on the Isotropic Constant (`L_{B₁} ≤ L_K`):** for any unit-volume
convex body `K` in isotropic position with isotropic constant `L`,
`(d + 2)⁻¹ * vol(B₁)^{-2/d} ≤ L²`. -/
theorem isotropic_constant_ball_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) {L : ℝ} (hvol : volume.real (K : Set E) = 1)
    (hiso : ∀ v : E, (⨍ x in (K : Set E), ⟪x, v⟫ ^ 2 ∂volume) = L ^ 2 * ‖v‖ ^ 2) :
    ((Module.finrank ℝ E : ℝ) + 2)⁻¹ *
      volume.real (Metric.closedBall (0 : E) 1) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      L ^ 2 := by
  sorry

/-- **Fradelizi's Central-Section Theorem (Fradelizi 1997):** every hyperplane section of a
positive-volume convex body `K` (`d ≥ 2`) has `(d - 1)`-volume at most `e` times the parallel
section through the centroid. -/
theorem fradelizi_central_section {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    let c := ⨍ x in (K : Set E), x ∂volume
    volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + t • u + (w : E) ∈ (K : Set E)} ≤
      Real.exp 1 *
        volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + (w : E) ∈ (K : Set E)} := by
  sorry

/-- **Hensley's Hyperplane-Slice Theorem (Origin-Symmetric Bodies, Sharp Constants, 1980):**
for an origin-symmetric convex body `K` (`d ≥ 2`) and unit vector `u`,
`1 / 12 ≤ S_u² * σ_u² ≤ 1 / 2`. -/
theorem hensley_slice_bounds_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u :=
      volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | (w : E) ∈ (K : Set E)} /
        volume.real (K : Set E)
    let σ_sq := ⨍ x in (K : Set E), ⟪x, u⟫ ^ 2 ∂volume
    1 / 12 ≤ S_u ^ 2 * σ_sq ∧ S_u ^ 2 * σ_sq ≤ 1 / 2 := by
  sorry

/-- **Hensley's Hyperplane-Slice Theorem (General Convex Bodies):** for any positive-volume convex
body `K` (`d ≥ 2`) and unit vector `u`, `1 / (12 e²) ≤ S_u² * σ_u² ≤ 2 / 3`. -/
theorem hensley_slice_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) :
    let c := ⨍ x in (K : Set E), x ∂volume
    let S_u :=
      volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + (w : E) ∈ (K : Set E)} /
        volume.real (K : Set E)
    let σ_sq := ⨍ x in (K : Set E), ⟪x - c, u⟫ ^ 2 ∂volume
    1 / (12 * Real.exp 2) ≤ S_u ^ 2 * σ_sq ∧ S_u ^ 2 * σ_sq ≤ 2 / 3 := by
  sorry

/-! ### 5. Analysis, Integral Inequalities & Probability -/

/-- **Loomis–Whitney Inequality:** for every orthonormal basis `b` of an `(n + 2)`-dimensional
inner product space `E` and every compact `K ⊆ E`, `volume K ^ (n + 1)` is bounded by the product
of the `(n + 1)`-dimensional volumes of its coordinate hyperplane projections. -/
theorem loomis_whitney {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E) {K : Set E} (hKc : IsCompact K) :
    volume K ^ (n + 1) ≤
      ∏ i : Fin (n + 2),
        volume ((fun x : E => Fin.removeNth i (WithLp.ofLp (b.repr x))) '' K) := by
  sorry

/-- **Higher-Rank Geometric Brascamp–Lieb Inequality (Carlen–Lieb–Loss 2004; BCCT 2008):**
for linear maps `B i : E →ₗ[ℝ] F i` and positive weights `c i > 0` satisfying
`B i ∘ (B i)* = id_{F i}` and `∑ i, c i • ((B i)* ∘ B i) = id_E`, every family of measurable
functions `f i : F i → ℝ≥0∞` satisfies
`∫⁻ x, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y, f i y) ^ c i`. -/
theorem brascamp_lieb_geometric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hB_iso : ∀ i, B i ∘ₗ LinearMap.adjoint (B i) = LinearMap.id)
    (h_decomp : ∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ B i) = LinearMap.id)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  sorry

/-- **Barthe's Reverse Brascamp–Lieb Inequality (Measurable Rank-1 Geometric Form, Barthe 1998):**
for a John decomposition `(u, c)`, arbitrary measurable `f : ι → ℝ → ℝ≥0∞`, and `H : E → ℝ≥0∞`
dominating `∏ i, f i (y i) ^ c i` at `∑ i, (c i * y i) • u i`,
`∏ i, (∫⁻ t, f i t) ^ c i ≤ ∫⁻ z, H z`. -/
theorem reverse_brascamp_lieb_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z := by
  sorry

/-- **Gaussian Concentration for Lipschitz Functions (around the mean):** for every `L`-Lipschitz
function `f : E → ℝ` (`L > 0`) and `t ≥ 0`,
`γ_E {x | |f x - 𝔼[f]| ≥ t} ≤ 2 exp(-t² / (2 L²))`. -/
theorem gaussian_lipschitz_concentration {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ} (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.stdGaussian E
        {x : E | t ≤ |f x - ∫ y : E, f y ∂ProbabilityTheory.stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) := by
  sorry

/-- **Borell's Exponential Tail Lemma (Borell 1975):** for any log-concave probability measure `μ`,
measurable symmetric convex set `A` with `μ(A) > 0`, and `t > 1`,
`μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A)^((t + 1) / 2)`. -/
theorem borell_lemma {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) {A : Set E} (hAm : MeasurableSet A)
    (hAc : Convex ℝ A) (hAs : ∀ x ∈ A, -x ∈ A)
    (hA_pos : 0 < μ.real A) {t : ℝ} (ht : 1 < t)
    (htA : MeasurableSet (t • A)) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) := by
  sorry

/-- **Kahane–Khintchine Reverse Hölder Inequality:** for any measurable seminorm `N` under a
log-concave probability measure `μ` and any `p ≥ 1`,
`(∫ N^p ∂μ)^(1/p) ≤ (24 / log 2) * p * ∫ N ∂μ`. -/
theorem kahane_khintchine_logConcave {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (N : Seminorm ℝ E) (hNm : Measurable N)
    (hNint : Integrable N μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x => N x ^ p) μ ∧
      (∫ x, N x ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, N x ∂μ := by
  sorry

/-- **Lovász–Simonovits / Fradelizi–Guédon Needle Localization Theorem:** for continuous `f, g` on
a compact convex set `K` and a log-concave probability measure `μ₀` supported on `K` with
`0 ≤ ∫ g ∂μ₀`, there exists a 1D log-concave probability measure `ν` supported on a line segment in
`K` with `0 ≤ ∫ g ∂ν` and `∫ f ∂μ₀ ≤ ∫ f ∂ν`. -/
theorem localization_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hμ₀_lc : IsLogConcaveMeasure μ₀) (hμ₀_supp : μ₀ Kᶜ = 0)
    (hμ₀_g : 0 ≤ ∫ x, g x ∂μ₀) :
    ∃ (x₀ v : E) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (a b : ℝ),
      a ≤ b ∧
      IsLogConcaveMeasure ν ∧
      ν (Set.Icc a b)ᶜ = 0 ∧
      (∀ t ∈ Set.Icc a b, x₀ + t • v ∈ K) ∧
      0 ≤ ∫ t, g (x₀ + t • v) ∂ν ∧
      ∫ x, f x ∂μ₀ ≤ ∫ t, f (x₀ + t • v) ∂ν := by
  sorry

/-- **1D Remez Inequality:** for a real polynomial `P` of degree at most `k` (`k ≥ 1`) bounded by
`M` on a positive-measure subset `S ⊆ [a, b]`,
`|P(x)| ≤ (6 e (b - a) / |S|)^k * M` for every `x ∈ [a, b]`. -/
theorem remez_inequality_1d {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc a b)
    (hSpos : 0 < volume.real S) {M : ℝ} (hM : ∀ x ∈ S, |P.eval x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |P.eval x| ≤ (6 * Real.exp 1 * (b - a) / volume.real S) ^ k * M := by
  sorry

/-- **Carbery–Wright Anticoncentration Inequality (Carbery–Wright 2001):** for any log-concave
probability measure `μ` on a finite-dimensional real inner product space `E` and continuous
polynomial `p : E → ℝ` of line degree at most `k` (`k ≥ 1`),
`μ.real {|p| ≤ t} * (∫ |p| ∂μ)^(1/k) ≤ (432 * 60 * e^5) * k * t^(1/k)`. -/
theorem carbery_wright {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p μ)
    {k : ℕ} (hk : 1 ≤ k)
    (hp_deg : ∀ x v : E, ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ s : ℝ, p (x + s • v) = P.eval s)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      (432 * 60 * Real.exp 5) * k * t ^ (1 / (k : ℝ)) := by
  sorry

/-- **Schläfli's Sign-Vector Theorem (Schläfli 1850):** for `N ≥ 1` vectors in general position in
a `d`-dimensional real vector space (`d ≥ 1`), the number of strictly separable sign vectors equals
`2 ∑_{i=0}^{d-1} C(N - 1, i)`. -/
theorem schlafli_sign_vectors {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (hd : 1 ≤ Module.finrank ℝ E) (hN : 1 ≤ N) {v : Fin N → E}
    (hgp : ∀ s : Finset (Fin N), s.card ≤ Module.finrank ℝ E →
      LinearIndependent ℝ (fun i : s => v i)) :
    Nat.card {ε : Fin N → Bool //
      ∃ f : E →ₗ[ℝ] ℝ, ∀ i : Fin N, 0 < f ((if ε i then (1 : ℝ) else -1) • v i)} =
      2 * ∑ i ∈ Finset.range (Module.finrank ℝ E), (N - 1).choose i := by
  sorry

/-- **Wendel's Theorem (Wendel 1962):** for `N > d ≥ 1` independent random vectors in a
`d`-dimensional real normed space with a common negation-invariant hyperplane-diffuse law `φ`,
`P(0 ∉ conv(X₁, …, X_N)) = 2^{-(N - 1)} ∑_{i=0}^{d-1} C(N - 1, i)`. -/
theorem wendel_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Measure E} [IsProbabilityMeasure φ] [φ.IsNegInvariant]
    (hdiff : ∀ f : E →ₗ[ℝ] ℝ, f ≠ 0 → φ (LinearMap.ker f) = 0)
    {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 1 ≤ Module.finrank ℝ E) (hN : Module.finrank ℝ E < Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    P.real {ω | (0 : E) ∉ convexHull ℝ (Set.range (X · ω))} =
      (∑ i ∈ Finset.range (Module.finrank ℝ E), ((Fintype.card ι - 1).choose i : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  sorry

/-! ### 6. Spherical & Integral Geometry -/

/-- **Spherical Hausdorff Measure Bridge:** normalized `(d - 1)`-dimensional Euclidean Hausdorff
measure on the unit sphere `S^{d-1} ⊆ E` coincides with `sphereProb`. -/
theorem sphereProb_eq_normalized_euclideanHausdorffMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ((Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) Set.univ)⁻¹ •
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) =
    sphereProb (E := E) := by
  sorry

/-- **Uniqueness of `sphereProb`:** every `O(E)`-invariant Borel probability measure on the unit
sphere `S^{d-1} ⊆ E` coincides with `sphereProb`. -/
theorem eq_sphereProb_of_isOrthogonalInvariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E,
      Measure.map U (Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) =
        Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) :
    ν = sphereProb (E := E) := by
  sorry

/-- **Spherical Law of Cosines:** for unit vectors `u, v, w ∈ E`,
`cos(∠uv) = cos(∠wu) cos(∠wv) + sin(∠wu) sin(∠wv) cos(∠_w(u, v))`. -/
theorem spherical_law_of_cosines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (InnerProductGeometry.angle u v) =
      Real.cos (InnerProductGeometry.angle w u) * Real.cos (InnerProductGeometry.angle w v) +
        Real.sin (InnerProductGeometry.angle w u) * Real.sin (InnerProductGeometry.angle w v) *
          Real.cos (InnerProductGeometry.angle (u - ⟪u, w⟫ • w) (v - ⟪v, w⟫ • w)) := by
  sorry

/-- **Spherical Law of Sines:** for non-collinear unit vectors `u, v, w ∈ E`,
`sin(∠_w(u, v)) / sin(∠uv) = sin(∠_u(v, w)) / sin(∠vw)`. -/
theorem spherical_law_of_sines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : Real.sin (InnerProductGeometry.angle u v) ≠ 0)
    (hvw : Real.sin (InnerProductGeometry.angle v w) ≠ 0)
    (hwu : Real.sin (InnerProductGeometry.angle w u) ≠ 0) :
    Real.sin (InnerProductGeometry.angle (u - ⟪u, w⟫ • w) (v - ⟪v, w⟫ • w)) /
        Real.sin (InnerProductGeometry.angle u v) =
      Real.sin (InnerProductGeometry.angle (v - ⟪v, u⟫ • u) (w - ⟪w, u⟫ • u)) /
        Real.sin (InnerProductGeometry.angle v w) := by
  sorry

/-- **Ball's Exponential Spherical Cap Bound:** for every dimension `d ≥ 1`, unit vector `e`, and
`h ∈ [0, 1]`, `sphereProb.real {u | h ≤ ⟪u, e⟫} ≤ exp(-d h² / 2)`. -/
theorem ball_spherical_cap_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (E := E)).real {u : Metric.sphere (0 : E) 1 | h ≤ ⟪u.1, e⟫} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) * h ^ 2 / 2) := by
  sorry

/-- **Spherical Concentration for Lipschitz Functions (around a median):** for every `L`-Lipschitz
function `f : S^{d-1} → ℝ` (`L > 0`) with median `m` under `sphereProb` and `t ≥ 0`,
`σ {u | |f u - m| > t} ≤ (17/8) exp(-d t² / (4 L²))`. -/
theorem spherical_lipschitz_concentration {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : Metric.sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (E := E) {u | t < |f u - m|} ≤
      ENNReal.ofReal
        ((17 / 8) * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (4 * (L : ℝ) ^ 2))) := by
  sorry

/-- **Miles's Second Moment of a Random Spherical Simplex (Miles 1971):** for `d ≥ 1` and `d + 1`
i.i.d. uniform points `U₀, …, U_d` on `S^{d-1}`,
`𝔼[vol_d(conv{U₀, …, U_d})²] = (d + 1) / (d! * d^d)`. -/
theorem miles_random_simplex_second_moment {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := Measure.pi (fun _ : Fin (d + 1) => sphereProb (E := F))
    ∫ U : Fin (d + 1) → Metric.sphere (0 : F) 1,
      (volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 ∂μ =
      ((d : ℝ) + 1) / ((d.factorial : ℝ) * (d : ℝ) ^ d) := by
  sorry

/-- **Affine Blaschke–Petkantschin Formula for Hyperplanes:** exact integral disintegration of
`E^d` over oriented hyperplanes `p • u + uᗮ` with Jacobian `(d - 1)! * vol_{d-1}(conv(y))`. -/
theorem affine_blaschke_petkantschin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {f : (Fin (Module.finrank ℝ E) → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin (Module.finrank ℝ E) → E, f x =
      (2 : ℝ≥0∞)⁻¹ * ((Module.finrank ℝ E - 1).factorial : ℝ≥0∞) *
        ∫⁻ u : Metric.sphere (0 : E) 1,
          (∫⁻ p : ℝ,
            ∫⁻ y : Fin (Module.finrank ℝ E) → (Submodule.span ℝ ({u.1} : Set E))ᗮ,
              volume (convexHull ℝ (Set.range y)) *
                f (fun i => p • u.1 + (y i : E)))
        ∂(volume : Measure E).toSphere := by
  sorry

/-- **Spherical Blaschke–Petkantschin Formula for Hyperplanes:** exact integral disintegration of
`(S^{d-1})^d` (`d ≥ 2`) over subspheres `S^{d-1} ∩ (p • u + uᗮ)` with Jacobian
`(1 - p²)^{((d-1)² - 2)/2} * vol_{d-1}(conv(v))`. -/
theorem spherical_blaschke_petkantschin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E)
    {f : (Fin (Module.finrank ℝ E) → E) → ℝ≥0∞} (hf : Measurable f) :
    let d := Module.finrank ℝ E
    ∫⁻ w : Fin d → Metric.sphere (0 : E) 1, f (fun i => (w i : E))
      ∂Measure.pi (fun _ : Fin d => sphereProb (E := E)) =
      ((d - 1).factorial : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ *
        ∫⁻ u : Metric.sphere (0 : E) 1,
          ((volume : Measure (Submodule.span ℝ ({u.1} : Set E))ᗮ).toSphere Set.univ ^ d /
              (volume : Measure E).toSphere Set.univ ^ (d - 1)) *
            ∫⁻ p in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal ((1 - p ^ 2) ^ ((((d - 1 : ℕ) : ℝ) ^ 2 - 2) / 2)) *
                ∫⁻ v : Fin d → Metric.sphere (0 : (Submodule.span ℝ ({u.1} : Set E))ᗮ) 1,
                  volume (convexHull ℝ
                    (Set.range fun i => (v i : (Submodule.span ℝ ({u.1} : Set E))ᗮ))) *
                    f (fun i =>
                      p • u.1 + Real.sqrt (1 - p ^ 2) •
                        ((v i : (Submodule.span ℝ ({u.1} : Set E))ᗮ) : E))
                ∂Measure.pi
                  (fun _ : Fin d => sphereProb (E := (Submodule.span ℝ ({u.1} : Set E))ᗮ))
              ∂volume ∂(sphereProb (E := E)) := by
  sorry

end ConvexGeomChallenge

end
