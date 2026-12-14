/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public section

/-!
# Landmark Convex Geometry Statements (`Challenge`)

This module is the compact, trusted statement surface audited by `lake comparator` against
`Solution.lean` (see `comparator.json`). It imports **only Lean core and Mathlib** (no modules from
`ConvexGeom`) and states 37 theorems.

1. **Metric & Duality:** Blaschke Selection Theorem, Bipolar Theorem, Supporting Hyperplane Theorem.
2. **Polytopes, Combinatorial Convexity & Approximation:** $d$-Simplex Volume, Helly's Theorem,
   Minkowski–Carathéodory (finite-dimensional Krein–Milman), Jung's Circumradius Theorem,
   Weyl–Minkowski $V \to H$ Duality, Gruber's Local Delone Paraboloid Limit, Ludwig's Local
   Laguerre–Delone Paraboloid Limit, and Ludwig's Asymptotic Polytopal Approximation of the
   Euclidean Ball.
3. **Volume, Isoperimetry & Measure Bridges:** Prékopa–Leindler Inequality, Borell–Brascamp–Lieb
   Inequality, Brunn–Minkowski Inequality, Bieberbach's Isodiametric Inequality, Rogers–Shephard
   Inequality, Euclidean Isoperimetric Inequality, Minkowski Surface Area = Frontier Hausdorff
   Measure Bridge, Spherical Hausdorff Measure Bridge, and Uniqueness of `O(E)`-Invariant
   Spherical Probability.
4. **Asymptotic Convex Geometry:** Fritz John's Theorem (general and symmetric),
   Loomis–Whitney Inequality, Higher-Rank Geometric Brascamp–Lieb and Measurable Rank-1 Reverse
   Brascamp–Lieb Inequalities, Ball's Volume Ratio Theorems (symmetric and general), Ball's
   Reverse Isoperimetric Inequalities (symmetric and general), Gaussian and Spherical Concentration
   for Lipschitz Functions, the Gaussian and polynomial forms of Dvoretzky's Theorem,
   Blaschke–Santaló Inequalities (general and symmetric), Dual Urysohn Inequality, and Urysohn's
   Inequality.

The `sorry` placeholders below are deliberate Comparator holes proved in `Solution.lean`.
-/

namespace ConvexGeomChallenge

open MeasureTheory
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

/-- The Borell–Brascamp–Lieb output exponent $q = p / (1 + d p) \in [-\infty, \infty]$. -/
@[expose]
noncomputable def bblExponent (p : EReal) (d : ℕ) : EReal :=
  if d = 0 then p
  else if p = ⊥ then ⊥
  else if p = ⊤ then (((d : ℝ)⁻¹ : ℝ) : EReal)
  else if 0 < 1 + (d : ℝ) * p.toReal then ((p.toReal / (1 + (d : ℝ) * p.toReal) : ℝ) : EReal)
  else ⊥

/-- The unit cube `[0, 1]^m ⊆ ℝ^m`. -/
@[expose]
def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Piecewise quadratic interpolation gap `I_𝒯(‖·‖²)(x) - ‖x‖²` of a triangulation `T`. -/
@[expose]
noncomputable def triangInterpGap {m : ℕ} (T : Finset (Finset (EuclideanSpace ℝ (Fin m))))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical
  exact if h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m))) then
    if hnd : AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
        affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤ then
      ∑ v : h.choose,
        ((⟨(↑), hnd.1, hnd.2⟩ : AffineBasis h.choose ℝ (EuclideanSpace ℝ (Fin m))).coord v x) *
          ‖(v : EuclideanSpace ℝ (Fin m))‖ ^ 2 - ‖x‖ ^ 2
    else 0
  else 0

/-- Best `L¹` quadratic-interpolation error `e_N^{del}([0, 1]^m)` over conforming triangulations
of `[0, 1]^m` with at most `N` vertices. -/
@[expose]
noncomputable def delErr (m N : ℕ) : ℝ≥0∞ := by
  classical
  exact ⨅ (T : Finset (Finset (EuclideanSpace ℝ (Fin m))))
    (_ : (∀ σ ∈ T, σ.card = m + 1) ∧
         (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin m))) ∧
         (⋃ σ ∈ T, convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))) = unitCube m ∧
         (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
           convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin m))) =
           convexHull ℝ ((σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             (σ₂ : Set (EuclideanSpace ℝ (Fin m))))))
    (_ : (T.biUnion id).card ≤ N),
    ENNReal.ofReal (∫ x in unitCube m, triangInterpGap T x)

/-- Best `L¹` paraboloid approximation error `e_N^{ldel}([0, 1]^m)` by convex piecewise-affine
maxima `x ↦ max_i (⟪p i, x⟫ + b i)` whose Laguerre cells clipped to `[0, 1]^m` have at most `N`
extreme points in total. -/
@[expose]
noncomputable def ldelErr (m N : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : (⋃ i : Fin (n + 1),
      (unitCube m ∩ {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ).ncard ≤ N),
    ENNReal.ofReal (∫ x in unitCube m,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪p i, x⟫ + b i) - ‖x‖ ^ 2|)

/-- The asymptotic Laguerre–Delone constant `ldel_m = lim_{N → ∞} N^{2/m} e_N^{ldel}([0, 1]^m)`. -/
@[expose]
noncomputable def ldelConst (m : ℕ) : ℝ :=
  (Filter.limUnder Filter.atTop fun N : ℕ =>
    (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N).toReal

/-- Best relative symmetric-difference volume error of approximating `K ⊆ ℝ^d` by a polytope with
at most `N` vertices. -/
@[expose]
noncomputable def bestVertexErr {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) : ℝ :=
  sInf ((fun P : Set (EuclideanSpace ℝ (Fin d)) =>
    volume.real (symmDiff K P) / volume.real K) ''
    {P | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
      V.Nonempty ∧ V.card ≤ N ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))})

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

/-! ### 2. Polytopes & Combinatorial Convexity -/

/-- **$d$-Simplex Volume Formula:** the Lebesgue volume of the convex hull of `d + 1` points
`v : Fin (d + 1) → (Fin d → ℝ)` equals `|det (v j.succ - v 0)| / d!`. -/
theorem simplex_volume {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal (|(Matrix.of fun i j : Fin d =>
        v j.succ i - v 0 i).det| / (d.factorial : ℝ)) := by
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
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        bestVertexErr (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N)
      Filter.atTop
      (nhds (ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  sorry

/-! ### 3. Volume, Isoperimetry & Measure Bridges -/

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
    powerMean (bblExponent p (Module.finrank ℝ E)) t (∫⁻ x : E, f x) (∫⁻ y : E, g y) ≤
      ∫⁻ z : E, h z := by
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

/-! ### 4. Asymptotic Convex Geometry (Ball's Lectures) -/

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

/-- **Dvoretzky's Theorem:** every origin-symmetric convex body `K` with `0 ∈ interior K` in
dimension `d` has a `k`-dimensional section `K ∩ F` within multiplicative distortion `1 + ε`
of a Euclidean ellipsoid whenever `ε > 0` and `(45 / 4) k (2 + ε)² ≤ ε² log d`. -/
theorem dvoretzky_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E))
    {ε : ℝ} (hε0 : 0 < ε) {k : ℕ}
    (hk_bd : (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤
      ε ^ 2 * Real.log (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖) ∧
      ((1 + ε)⁻¹ •
          ((F.subtype.comp T.toLinearMap) ''
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) ⊆
          (K : Set E) ∩ (F : Set E) ∧
        (K : Set E) ∩ (F : Set E) ⊆
          (F.subtype.comp T.toLinearMap) ''
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  sorry

/-- Polynomial Dvoretzky for convex bodies containing the origin in their interior. -/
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

end ConvexGeomChallenge

end
