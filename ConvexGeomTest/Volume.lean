/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Volume

/-! Checks for `ConvexGeom.Volume`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-- Contract regression test for `steinerSymm` on a disconnected set:
`{-1, 1} × {0}` maps to the filled interval `[-1, 1] × {0}` (interval-hull symmetrization). -/
example :
    steinerSymm ({(-1 : ℝ), 1} ×ˢ {(0 : ℝ)}) = Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
  let K : Set (ℝ × ℝ) := {(-1 : ℝ), 1} ×ˢ {(0 : ℝ)}
  have hfib0 : steinerFiber K 0 = {(-1 : ℝ), 1} := by
    ext t; simp [steinerFiber, K]
  have hup0 : steinerUpper K 0 = 1 := by
    rw [steinerUpper, hfib0]
    exact le_antisymm (csSup_le (by simp) fun t ht => by rcases ht with rfl | rfl <;> norm_num)
      (le_csSup ⟨1, fun t ht => by rcases ht with rfl | rfl <;> norm_num⟩ (by simp))
  have hlo0 : steinerLower K 0 = -1 := by
    rw [steinerLower, hfib0]
    exact le_antisymm (csInf_le ⟨-1,
      fun t ht => by rcases ht with rfl | rfl <;> norm_num⟩ (by simp))
      (le_csInf (by simp) fun t ht => by rcases ht with rfl | rfl <;> norm_num)
  ext ⟨t, y⟩
  simp only [steinerSymm, mem_ofPred_eq, mem_prod, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, ht⟩
    have hy : y = 0 := hs.2
    subst hy
    rw [hup0, hlo0] at ht
    exact ⟨abs_le.mp (by linarith), rfl⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨⟨1, by simp [steinerFiber]⟩, ?_⟩
    rw [hup0, hlo0]
    have habs : |t| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    linarith

/-- Contract regression test: Mathlib equips `ℝ × ℝ` with the product max-norm (`‖(1, 1)‖ = 1`),
whereas `steinerSymm_dist_le_diam` uses explicit Euclidean squared distance
`(t₁ - t₂)² + ‖y₁ - y₂‖²` . -/
example : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by
  simp [Prod.norm_def]

/-- 1D Brunn–Minkowski equality on `[0, 2]` and `[0, 3]`. -/
example :
    volume (Icc (0 : ℝ) 2) + volume (Icc (0 : ℝ) 3) = volume (Icc (0 : ℝ) 2 + Icc (0 : ℝ) 3) := by
  have hsum : Icc (0 : ℝ) 2 + Icc (0 : ℝ) 3 = Icc (0 : ℝ) 5 := by
    ext z
    simp only [Set.mem_add, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx2⟩, y, ⟨hy0, hy3⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz0, hz5⟩
      refine ⟨min z 2, ⟨le_min hz0 (by norm_num), min_le_right _ _⟩,
        z - min z 2, ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩, add_sub_cancel _ _⟩
      rcases le_total z 2 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  rw [hsum, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- General-dimension half-ball origin criterion in `ℝ`:
`[0, 1] ⊆ [-1, 1]` does not contain `0` in its interior, so `volume [0, 1] ≤ volume [-1, 1] / 2`. -/
example :
    volume (Icc (0 : ℝ) 1) ≤ volume (closedBall (0 : ℝ) 1) / 2 :=
  addHaar_le_half_closedBall_of_zero_not_mem_interior volume (convex_Icc 0 1)
    (fun x hx => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2])
    (by rw [interior_Icc]; simp)

/-- In dimension 1, the outer Minkowski surface area of `closedBall c r` (`r > 0`) is `2`
(corresponding to the two boundary endpoints of the interval `[c - r, c + r]`). -/
example (c : ℝ) {r : ℝ} (hr : 0 < r) :
    minkowskiSurfaceArea (closedBall c r) = 2 := by
  rw [minkowskiSurfaceArea_closedBall c hr, Module.finrank_self]
  simp [Real.volume_closedBall]

/-- Covariogram at `0` equals volume and is even. -/
example (K : Set ℝ) (x : ℝ) :
    covariogram volume K 0 = volume K ∧ covariogram volume K (-x) = covariogram volume K x :=
  ⟨covariogram_zero volume K, covariogram_neg volume K x⟩

/-- Downstream `module` exposure test for `minkowskiSymm`, `centralSymm`, and
`reflectHyperplane_eq_reflection`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    minkowskiSymm hu K = (1 / 2 : ℝ) • (K + reflectBody hu K) ∧
      centralSymm K = (1 / 2 : ℝ) • (K + (-1 : ℝ) • K) ∧
      reflectHyperplane hu = (ℝ ∙ u)ᗮ.reflection :=
  ⟨rfl, rfl, reflectHyperplane_eq_reflection hu⟩

example (K : ConvexBody ℝ) (z : ℝ) :
    z ∈ (centralSymm K : Set ℝ) ↔ ∃ x ∈ (K : Set ℝ), ∃ y ∈ (K : Set ℝ), z = (1 / 2 : ℝ) • (x - y) :=
  mem_centralSymm K

/-- Brunn–Minkowski equality and convex-body isoperimetric ball rigidity API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    minkowskiSurfaceArea (K : Set E) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          volume (K : Set E) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
          volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c : E, ∃ r : ℝ, 0 < r ∧ (K : Set E) = Metric.closedBall c r :=
  minkowskiSurfaceArea_eq_isoperimetric_iff_exists_eq_closedBall K hK

/-- Ball's symmetric volume-ratio bound is tight in 1D (`volume [-1, 1] = 2 = 2^1`). -/
example :
    ∃ T : ℝ ≃ₗ[ℝ] ℝ,
      closedBall (0 : ℝ) 1 ⊆ T '' (bodyClosedBall (0 : ℝ) zero_le_one : Set ℝ) ∧
      volume (T '' (bodyClosedBall (0 : ℝ) zero_le_one : Set ℝ)) ≤
        (2 : ℝ≥0∞) ^ Module.finrank ℝ ℝ :=
  ball_volume_ratio_symmetric (bodyClosedBall (0 : ℝ) zero_le_one)
    (fun x hx => by simpa [coe_bodyClosedBall, mem_closedBall_zero_iff] using hx)
    (by
      rw [coe_bodyClosedBall]
      exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one))

/-- General additive Haar measure variants of Rogers–Shephard, isoperimetry, and ball rigidity. -/
example (μ : Measure ℝ) [μ.IsAddHaarMeasure] (K : ConvexBody ℝ) :
    μ ((K : Set ℝ) - (K : Set ℝ)) ≤
      (Nat.choose (2 * Module.finrank ℝ ℝ) (Module.finrank ℝ ℝ) : ℝ≥0∞) * μ (K : Set ℝ) :=
  rogers_shephard_addHaar μ K.convex K.isCompact

example (μ : Measure ℝ) [μ.IsAddHaarMeasure] (K : ConvexBody ℝ) (hK : μ (K : Set ℝ) ≠ 0) :
    minkowskiSurfaceAreaWith μ (K : Set ℝ) =
        (Module.finrank ℝ ℝ : ℝ≥0∞) *
          μ (K : Set ℝ) ^ (((Module.finrank ℝ ℝ - 1 : ℕ) : ℝ) / (Module.finrank ℝ ℝ : ℝ)) *
          μ (Metric.closedBall (0 : ℝ) 1) ^ (1 / (Module.finrank ℝ ℝ : ℝ)) ↔
      ∃ (c : ℝ) (r : ℝ), 0 < r ∧ (K : Set ℝ) = Metric.closedBall c r :=
  minkowskiSurfaceAreaWith_eq_isoperimetric_iff_exists_eq_closedBall μ K hK

/-- Intrinsic-hull Rogers–Shephard and Euclidean isoperimetric inequalities. -/
example (K : ConvexBody ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ (K : Set ℝ)) :
    let K_V : Set (intrinsicDirection K) := (intrinsicBody K hx₀ : Set (intrinsicDirection K))
    let k := Module.finrank ℝ (intrinsicDirection K)
    (2 : ℝ≥0∞) ^ k * volume K_V ≤ volume (K_V - K_V) ∧
      volume (K_V - K_V) ≤ (Nat.choose (2 * k) k : ℝ≥0∞) * volume K_V :=
  rogers_shephard_intrinsic K hx₀

/-- Hausdorff measure of the Euclidean unit ball equals `2 ^ d`, and `μHE[1] = μH[1]`. -/
example :
    (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)] :
        Measure (EuclideanSpace ℝ (Fin 2))) (closedBall 0 1) = 4 := by
  rw [hausdorffMeasure_closedBall_eq_two_pow]
  norm_num [finrank_euclideanSpace_fin]

example : (μHE[1] : Measure ℝ) = (μH[(1 : ℝ)] : Measure ℝ) :=
  euclideanHausdorffMeasure_one

/-- Outer Minkowski surface area equals `(d - 1)`-dimensional Euclidean Hausdorff measure on the
frontier of any full-dimensional convex body. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (μHE[Module.finrank ℝ E - 1] : Measure E) (frontier (K : Set E)) :=
  minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier K hKint

/-- Unnormalized `(d - 1)`-dimensional Euclidean Hausdorff measure on `S^{d-1}` equals
Mathlib's polar-coordinate measure `volume.toSphere`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (μHE[Module.finrank ℝ E - 1] : Measure (Metric.sphere (0 : E) 1)) =
      (volume : Measure E).toSphere :=
  euclideanHausdorffMeasure_sphere_eq_toSphere

/-- Parallel-volume right derivative (`HasDerivWithinAt`) upgrades `minkowskiSurfaceArea` from
`liminf` to a genuine finite right limit. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((K : Set E) + t • closedBall (0 : E) 1))
      (minkowskiSurfaceArea (K : Set E)).toReal (Ioi 0) 0 ∧
    minkowskiSurfaceArea (K : Set E) ≠ ⊤ ∧
    Filter.Tendsto (fun t : ℝ =>
        (volume ((K : Set E) + t • closedBall (0 : E) 1) - volume (K : Set E)) /
          ENNReal.ofReal t)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (minkowskiSurfaceArea (K : Set E))) :=
  hasDerivWithinAt_volume_real_add_smul_closedBall K hK

/-- Centroid interior membership, affine equivariance, and Grünbaum's halfspace inequality
(both sharp `(d / (d + 1))^d` and universal `e⁻¹` forms). -/
example (K : ConvexBody ℝ) (hK : volume (K : Set ℝ) ≠ 0) (A : ℝ ≃ᵃ[ℝ] ℝ)
    (K' : ConvexBody ℝ) (himg : (K' : Set ℝ) = A '' (K : Set ℝ)) :
    centroid volume K ∈ interior (K : Set ℝ) ∧ centroid volume K' = A (centroid volume K) :=
  ⟨centroid_mem_interior volume K hK, centroid_affineEquiv_eq volume A hK himg⟩

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (K : ConvexBody E) (u : E) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        μ.real (K : Set E) ≤
      μ.real {x ∈ (K : Set E) | 0 ≤ inner ℝ (x - centroid μ K) u} ∧
    ENNReal.ofReal (Real.exp (-1)) * μ (K : Set E) ≤
      μ {x ∈ (K : Set E) | 0 ≤ inner ℝ (x - centroid μ K) u} :=
  ⟨grunbaum_inequality_addHaar μ K u, grunbaum_inequality_exp μ K u⟩

/-- Exact second moment of the 1D unit ball `[-1, 1]` equals `2 / 3`. -/
example : ∫ x in closedBall (0 : ℝ) 1, ‖x‖ ^ 2 = 2 / 3 := by
  rw [setIntegral_norm_sq_closedBall zero_le_one, Module.finrank_self]
  simp [Measure.real, Real.volume_closedBall]
  norm_num

/-- Bathtub ball second-moment lower bound and Graf–Luschgy finite quantization lower bound. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {A : Set E} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (V : Finset E) (hV : V.Nonempty)
    (hi : IntegrableOn (fun x : E => V.inf' hV fun v => ‖x - v‖ ^ 2) A volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (volume.real (closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (V.card : ℝ) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume.real A) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) :=
  setIntegral_inf_dist_sq_ge hAm hAfin V hV hi

/-- Hyperplane slice-volume profile Fubini and log-concavity API (`SliceDensity`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S) (hSconv : Convex ℝ S)
    (x y : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∫ t : ℝ, sliceProfile hu S t = volume.real S) ∧
      sliceProfile hu S x ^ (1 - θ) * sliceProfile hu S y ^ θ ≤
        sliceProfile hu S ((1 - θ) * x + θ * y) :=
  ⟨integral_sliceProfile hu hSc, sliceProfile_logConcave hu hSc hSconv x y hθ0 hθ1⟩

example {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {A B C : Set ℝ}
    (hAm : MeasurableSet A) (hAne : A.Nonempty) (hBm : MeasurableSet B) (hBne : B.Nonempty)
    (hsub : (1 - t) • A + t • B ⊆ C) :
    ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B ≤ volume C :=
  brunn_minkowski_one_dim_convexComb ht0 ht1 hAm hAne hBm hBne hsub

/-- Nikodym-to-Hausdorff ball sandwiching and supporting-cap diameter bounds (`Continuity`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hlt : symmDiffVol volume K (closedBall (0 : E) 1) <
      ENNReal.ofReal ((ε / 8) ^ Module.finrank ℝ E) * volume (closedBall (0 : E) 1)) :
    closedBall (0 : E) (1 - ε) ⊆ K ∧ K ⊆ closedBall (0 : E) (1 + ε) :=
  closedBall_sandwiched_of_symmDiffVol_lt volume hKconv hKclosed hε0 hε1 hlt

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hin : closedBall (0 : E) (1 - ε) ⊆ K) (hout : K ⊆ closedBall (0 : E) (1 + ε))
    {u : E} (hsup : ∀ x ∈ K, inner ℝ x u ≤ 1) (htouch : ∃ x₀ ∈ K, inner ℝ x₀ u = 1) :
    u ≠ 0 ∧ 1 - ε ≤ ‖u‖⁻¹ ∧ ‖u‖⁻¹ ≤ 1 + ε ∧
      ∀ x ∈ K, inner ℝ x u = 1 → ‖x - (‖u‖ ^ 2)⁻¹ • u‖ ≤ 2 * Real.sqrt ε :=
  norm_sub_le_of_supporting_sandwiched hε0 hε1 hin hout hsup htouch

end ConvexGeomChecks
