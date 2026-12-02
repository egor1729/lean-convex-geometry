/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom

public section

/-!
# Comparator Proofs (`Solution`)

Connects the 38 Mathlib-only statements in `Challenge.lean` to their completed proofs in
`ConvexGeom`. Run `./scripts/verify-comparator.sh` (or `lake comparator --paranoid`) to verify that
every declaration matches `Challenge.lean` identically, uses only `{propext, Quot.sound,
Classical.choice}`, and is accepted by Lean's kernel and the bundled independent checkers.
-/

namespace ConvexGeomChallenge

open MeasureTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Auxiliary Definitions (Identical to `Challenge.lean`) -/

@[expose]
noncomputable def minkowskiSurfaceArea {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Set E) : ℝ≥0∞ :=
  Filter.liminf
    (fun t : ℝ => (volume (K + t • Metric.closedBall (0 : E) 1) - volume K) / ENNReal.ofReal t)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))

@[expose]
noncomputable def sphereProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

@[expose]
noncomputable def meanWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) : ℝ :=
  ∫ u : Metric.sphere (0 : E) 1,
    sSup ((fun x : E => ⟪x, u.1⟫) '' (K : Set E)) ∂(sphereProb (E := E))

@[expose]
noncomputable def powerMean (p : EReal) (t : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else if p = ⊥ then min a b
  else if p = ⊤ then max a b
  else if p.toReal = 0 then a ^ (1 - t) * b ^ t
  else (ENNReal.ofReal (1 - t) * a ^ p.toReal + ENNReal.ofReal t * b ^ p.toReal) ^ p.toReal⁻¹

@[expose]
noncomputable def bblExponent (p : EReal) (d : ℕ) : EReal :=
  if d = 0 then p
  else if p = ⊥ then ⊥
  else if p = ⊤ then (((d : ℝ)⁻¹ : ℝ) : EReal)
  else if 0 < 1 + (d : ℝ) * p.toReal then ((p.toReal / (1 + (d : ℝ) * p.toReal) : ℝ) : EReal)
  else ⊥

@[expose]
noncomputable def brascampLiebGaussianConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (A : ∀ i, F i →ₗ[ℝ] F i)
      (_ : ∀ i, (A i).IsSymmetric ∧ ∀ x : F i, x ≠ 0 → 0 < ⟪A i x, x⟫),
    ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) /
      ENNReal.ofReal (LinearMap.det (∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ A i ∘ₗ B i)))) ^
      (1 / 2 : ℝ)

/-! ### 1. Metric & Duality -/

theorem blaschke_selection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) (K : ℕ → ConvexBody E)
    (hK : ∀ n, (K n : Set E) ⊆ C) :
    ∃ K₀ : ConvexBody E, (K₀ : Set E) ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (K ∘ φ) Filter.atTop (nhds K₀) :=
  ConvexGeom.blaschke_selection hC K hK

theorem bipolar_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hconv : Convex ℝ K) (hclosed : IsClosed K) (h0 : (0 : E) ∈ K) :
    {z : E | ∀ y ∈ {w : E | ∀ x ∈ K, ⟪x, w⟫ ≤ 1}, ⟪y, z⟫ ≤ 1} = K :=
  ConvexGeom.polarBody_polarBody hconv hclosed h0

theorem supporting_hyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) {y : E} (hy : y ∈ frontier (K : Set E)) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ (K : Set E), ⟪x, u⟫ ≤ ⟪y, u⟫ := by
  obtain ⟨u, hu, hnorm⟩ := ConvexGeom.exists_supporting_normal_of_mem_frontier K hy
  refine ⟨u, hu, fun x hx => ?_⟩
  have hle : ⟪x - y, u⟫ ≤ 0 := hnorm x hx
  rw [inner_sub_left] at hle
  linarith

/-! ### 2. Polytopes & Combinatorial Convexity -/

theorem simplex_volume {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal (|(Matrix.of fun i j : Fin d =>
        v j.succ i - v 0 i).det| / (d.factorial : ℝ)) :=
  ConvexGeom.volume_convexHull_simplex_matrix v

theorem helly_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Finset (ConvexBody E))
    (hcard : Module.finrank ℝ E + 1 ≤ F.card)
    (hinter : ∀ G ⊆ F, G.card = Module.finrank ℝ E + 1 → (⋂ K ∈ G, (K : Set E)).Nonempty) :
    (⋂ K ∈ F, (K : Set E)).Nonempty :=
  ConvexGeom.helly_convexBody_finset F hcard hinter

theorem krein_milman_finDim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K :=
  ConvexGeom.convexHull_extremePoints_eq hKc hKconv

theorem jung_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) :
    ∃ c : E, (K : Set E) ⊆ Metric.closedBall c
      (Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E + 1))) *
        Metric.diam (K : Set E)) :=
  ConvexGeom.jung_circumradius_convexBody K

theorem weyl_minkowski_halfspaces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Finset E} (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ U : Finset E, convexHull ℝ (S : Set E) = {x : E | ∀ u ∈ U, ⟪x, u⟫ ≤ 1} :=
  ⟨ConvexGeom.facetNormals S, ConvexGeom.weyl_minkowski_halfspaces h0⟩

/-! ### 3. Volume, Isoperimetry & Measure Bridges -/

theorem prekopa_leindler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z :=
  ConvexGeom.prekopa_leindler ht0 ht1 hf hg hh hcond

theorem borell_brascamp_lieb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : EReal} (hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    powerMean (bblExponent p (Module.finrank ℝ E)) t (∫⁻ x : E, f x) (∫⁻ y : E, g y) ≤
      ∫⁻ z : E, h z :=
  ConvexGeom.borell_brascamp_lieb hp ht0 ht1 hf hg hh hcond

theorem brunn_minkowski {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hAc : IsCompact A) (hAne : A.Nonempty)
    (hBc : IsCompact B) (hBne : B.Nonempty) :
    volume A ^ (1 / (Module.finrank ℝ E : ℝ)) + volume B ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      volume (A + B) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.brunn_minkowski_compact hAc hAne hBc hBne

theorem isodiametric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) :
    volume K ≤ volume (Metric.closedBall (0 : E) (Metric.diam K / 2)) :=
  ConvexGeom.isodiametric_inequality hKc

theorem rogers_shephard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKconv : Convex ℝ K) (hKc : IsCompact K) :
    volume (K - K) ≤ ((Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℕ) : ℝ≥0∞) *
      volume K :=
  ConvexGeom.rogers_shephard hKconv hKc

theorem isoperimetric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty) :
    (Module.finrank ℝ E : ℝ≥0∞) *
        volume K ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
        volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      minkowskiSurfaceArea K :=
  ConvexGeom.isoperimetric_inequality hKc hKne

theorem minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) : Measure E)
        (frontier (K : Set E)) :=
  ConvexGeom.minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier K hKint

theorem sphereProb_eq_normalized_euclideanHausdorffMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ((Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) Set.univ)⁻¹ •
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) =
    sphereProb (E := E) :=
  ConvexGeom.normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb

theorem eq_sphereProb_of_isOrthogonalInvariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E,
      Measure.map U (Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) =
        Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) :
    ν = sphereProb (E := E) := by
  refine ConvexGeom.eq_sphereProb_of_isOrthogonalInvariant ν fun U => ?_
  have hι : MeasurableEmbedding (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hU_meas : Measurable (U : E → E) := U.continuous.measurable
  have hS_meas : Measurable (ConvexGeom.sphereMap U) :=
    (ConvexGeom.sphereMap U).continuous.measurable
  have hmap_eq :
      Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E)
        (Measure.map (ConvexGeom.sphereMap U) ν) =
      Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν := by
    rw [Measure.map_map hι.measurable hS_meas]
    have hcomp : ((Subtype.val : Metric.sphere (0 : E) 1 → E) ∘ ConvexGeom.sphereMap U) =
        (U : E → E) ∘ (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
      funext fun u => ConvexGeom.sphereMap_coe U u
    rw [hcomp, ← Measure.map_map hU_meas hι.measurable, hinv U]
  ext s hs
  have h1 := congrArg (fun m : Measure E => m (Subtype.val '' s)) hmap_eq
  rw [Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hs),
    Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hs),
    Set.preimage_image_eq s Subtype.val_injective] at h1
  exact h1

/-! ### 4. Asymptotic Convex Geometry (Ball's Lectures) -/

theorem john_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  obtain ⟨A, _, h1, h2⟩ := ConvexGeom.john_theorem K hint
  exact ⟨A, h1, h2⟩

theorem john_theorem_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Real.sqrt (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  obtain ⟨T, _, h1, h2⟩ := ConvexGeom.john_theorem_symmetric K hsym h0
  exact ⟨T, h1, h2⟩

theorem loomis_whitney {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E) {K : Set E} (hKc : IsCompact K) :
    volume K ^ (n + 1) ≤
      ∏ i : Fin (n + 2),
        volume ((fun x : E => Fin.removeNth i (WithLp.ofLp (b.repr x))) '' K) :=
  ConvexGeom.loomis_whitney b hKc

private lemma mk_john_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x) :
    ConvexGeom.IsJohnDecomposition u c := by
  refine ⟨hu, hc, ?_⟩
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ConvexGeom.rankOne_apply, smul_smul,
    LinearMap.id_coe, id_eq]
  simpa [real_inner_comm] using hid x

theorem brascamp_lieb_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i ⟪x, u i⟫ ^ c i ≤ ∏ i, (∫⁻ t : ℝ, f i t) ^ c i :=
  ConvexGeom.brascamp_lieb_rankOne (mk_john_decomp hu hc hid) hf

theorem reverse_brascamp_lieb_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z :=
  ConvexGeom.reverse_brascamp_lieb_rankOne_measurable (mk_john_decomp hu hc hid) hf hdom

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
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  ConvexGeom.brascamp_lieb_geometric ⟨hc, hB_iso, h_decomp⟩ hf

theorem brascamp_lieb
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hfin : brascampLiebGaussianConst B c < ⊤)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  ConvexGeom.brascamp_lieb hc hfin hf

theorem brascamp_lieb_gaussian_optimal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) {C : ℝ≥0∞}
    (hC : ∀ (f : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ C * ∏ i, (∫⁻ y : F i, f i y) ^ c i) :
    brascampLiebGaussianConst B c ≤ C :=
  ConvexGeom.brascampLiebGaussianConst_le hc hC

theorem brascamp_lieb_bcct_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    brascampLiebGaussianConst B c < ⊤ ↔
      (∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ)) ∧
      (∀ V : Submodule ℝ E,
        (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :=
  ConvexGeom.brascampLiebGaussianConst_lt_top_iff hc

theorem ball_volume_ratio_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      volume (T '' (K : Set E)) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E :=
  ConvexGeom.ball_volume_ratio_symmetric K hsym h0

theorem ball_volume_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ e '' (K : Set E) ∧
      volume (e '' (K : Set E)) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          (Nat.factorial (Module.finrank ℝ E) : ℝ)) :=
  ConvexGeom.ball_volume_ratio K hint

theorem ball_reverse_isoperimetric_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      minkowskiSurfaceArea (T '' (K : Set E)) ≤
        (2 * (Module.finrank ℝ E : ℝ≥0∞)) *
          volume (T '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.ball_reverse_isoperimetric_symmetric K hsym h0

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
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.ball_reverse_isoperimetric K hint

theorem gaussian_lipschitz_concentration {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ} (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.stdGaussian E
        {x : E | t ≤ |f x - ∫ y : E, f y ∂ProbabilityTheory.stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) :=
  ConvexGeom.gaussian_lipschitz_concentration_mean hL hf ht

theorem spherical_lipschitz_concentration {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : Metric.sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (E := E) {u | t < |f u - m|} ≤
      ENNReal.ofReal
        ((17 / 8) * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (4 * (L : ℝ) ^ 2))) :=
  ConvexGeom.spherical_lipschitz_concentration_median hL hf hm_le hm_ge ht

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
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  ConvexGeom.dvoretzky_theorem K hsym h0 hε0 hk_bd

theorem dvoretzky_theorem_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hd : (32 / ε) ^ (((k : ℝ) + 1) / 2) * Real.log (32 / ε) ≤ (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ / (1 + ε) ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ ‖w‖) ∧
      let S := (F.subtype.comp T.toLinearMap) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      S ⊆ (K : Set E) ∩ (F : Set E) ∧ (K : Set E) ∩ (F : Set E) ⊆ (1 + ε) • S :=
  ConvexGeom.dvoretzky_theorem_polynomial K h0 hk hε hε₂ hd

theorem blaschke_santalo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    ∃ z ∈ interior (K : Set E),
      volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x - z, y⟫ ≤ 1} ≤
        volume (Metric.closedBall (0 : E) 1) ^ 2 := by
  obtain ⟨z, hz, hmin⟩ := ConvexGeom.exists_santaloPoint K hne
  refine ⟨z, hz, ?_⟩
  have hle : ConvexGeom.mahlerVolumeAt (volume : Measure E) (K : Set E) z ≤
      volume (Metric.closedBall (0 : E) 1) ^ 2 :=
    hmin.trans_le (ConvexGeom.blaschke_santalo K hne)
  have hvol_eq : volume ((fun x : E => x - z) '' (K : Set E)) = volume (K : Set E) := by
    have hpre : (fun x : E => x - z) '' (K : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hpol_eq : ConvexGeom.polarBody ((fun x : E => x - z) '' (K : Set E)) =
      {y : E | ∀ x ∈ (K : Set E), ⟪x - z, y⟫ ≤ 1} := by
    ext y
    simp [ConvexGeom.polarBody]
  unfold ConvexGeom.mahlerVolumeAt ConvexGeom.mahlerVolume at hle
  rwa [hvol_eq, hpol_eq] at hle

theorem blaschke_santalo_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1} ≤
      volume (Metric.closedBall (0 : E) 1) ^ 2 :=
  ConvexGeom.blaschke_santalo_symmetric K hsym h0

theorem dual_urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    (volume.real (Metric.closedBall (0 : E) 1) /
        volume.real {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1}) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K :=
  ConvexGeom.dual_urysohn_inequality K h0

theorem urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K :=
  ConvexGeom.urysohn_inequality K

end ConvexGeomChallenge

end
