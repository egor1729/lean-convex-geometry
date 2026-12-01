/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom

/-! Import check for the public `ConvexGeom` API without direct Mathlib imports. -/

namespace ConvexGeomChecks

open ConvexGeom
open scoped Pointwise

example (r : ℝ) (hr : 0 ≤ r) :
    supportFn (bodyClosedBall (0 : ℝ) hr) 1 = r := by
  simp [supportFn_bodyClosedBall]

example (K : ConvexBody ℝ) :
    meanWidth (centralSymm K) = meanWidth K :=
  meanWidth_centralSymm K

example (K : ConvexBody ℝ) (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) :
    (MeasureTheory.volume.real (Metric.closedBall (0 : ℝ) 1) /
        MeasureTheory.volume.real (polarBody (K : Set ℝ))) ^
      (1 / (Module.finrank ℝ ℝ : ℝ)) ≤ meanWidth K :=
  dual_urysohn_inequality K h0

example : banachMazurEDist (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) 1) = 1 :=
  banachMazurEDist_self _

example : affineBanachMazurDist (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) 1) = 1 :=
  affineBanachMazurDist_self _

example (K : ConvexBody ℝ) (hKint : (interior (K : Set ℝ)).Nonempty) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      InGeneralPosition w ∧ (S : Set ℝ) = Set.range w ∧
      (bodyConvexHull S hS : Set ℝ) ⊆ K ∧
      (interior (bodyConvexHull S hS : Set ℝ)).Nonempty ∧
      dist (bodyConvexHull S hS) K < 1 :=
  exists_inscribed_generalPosition_polytope_dist_lt K hKint zero_lt_one

example (K : ConvexBody ℝ) : steinerPoint K ∈ (K : Set ℝ) :=
  steinerPoint_mem K

example (u : ℝ) (hu : ‖u‖ = 1) :
    sphericalCap u 1 = Metric.closedBall u 0 ∩ Metric.sphere (0 : ℝ) 1 := by
  simpa using sphericalCap_eq_closedBall_inter_sphere hu le_rfl

example (A : Set ℝ) : translativeCoveringNumber A A ≤ 1 :=
  translativeCoveringNumber_self_le_one A

example (K : ConvexBody ℝ) :
    symmDiffVol MeasureTheory.volume (K : Set ℝ) (K : Set ℝ) = 0 :=
  symmDiffVol_self _ _

example (K : ConvexBody ℝ) :
    convexHull ℝ ((K : Set ℝ).extremePoints ℝ) = (K : Set ℝ) :=
  convexHull_extremePoints_eq K.isCompact K.convex

example (K : ConvexBody ℝ) (hsym : IsOriginSymmetric (K : Set ℝ))
    (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) :
    banachMazurDist (K : Set ℝ) (Metric.closedBall (0 : ℝ) 1) ≤
      Real.sqrt (Module.finrank ℝ ℝ : ℝ) :=
  banachMazurDist_closedBall_le_sqrt_finrank K hsym h0

example (K : ConvexBody ℝ) (hsym : IsOriginSymmetric (K : Set ℝ))
    (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) :
    ∃ T : ℝ ≃ₗ[ℝ] ℝ,
      Metric.closedBall (0 : ℝ) 1 ⊆ T '' (K : Set ℝ) ∧
      MeasureTheory.volume (T '' (K : Set ℝ)) ≤ (2 : ENNReal) ^ Module.finrank ℝ ℝ :=
  ball_volume_ratio_symmetric K hsym h0

example (K : ConvexBody ℝ) :
    gaussianWidth K = (∫ x : ℝ, ‖x‖ ∂ProbabilityTheory.stdGaussian ℝ) * meanWidth K :=
  gaussianWidth_eq_integral_norm_mul_meanWidth K

example (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    santaloMahlerVolume MeasureTheory.volume (K : Set ℝ) ≤
      MeasureTheory.volume (Metric.closedBall (0 : ℝ) 1) ^ 2 :=
  blaschke_santalo K hne

example (K : ConvexBody ℝ) :
    (MeasureTheory.volume.real (K : Set ℝ) /
        MeasureTheory.volume.real (Metric.closedBall (0 : ℝ) 1)) ^
      (1 / (Module.finrank ℝ ℝ : ℝ)) ≤ meanWidth K :=
  urysohn_inequality K

example (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    ∃ A : ℝ ≃ᵃ[ℝ] ℝ,
      IsLoewnerPosition (A '' (K : Set ℝ)) ∧
      ((Module.finrank ℝ ℝ : ℝ)⁻¹ : ℝ) • Metric.closedBall (0 : ℝ) 1 ⊆ A '' (K : Set ℝ) ∧
      A '' (K : Set ℝ) ⊆ Metric.closedBall (0 : ℝ) 1 :=
  loewner_theorem K hne

example (μ : MeasureTheory.Measure ℝ) [μ.IsAddHaarMeasure]
    (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    santaloMahlerVolume μ (K : Set ℝ) ≤ μ (Metric.closedBall (0 : ℝ) 1) ^ 2 :=
  blaschke_santalo_addHaar μ K hne

example (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    santaloMahlerVolume MeasureTheory.volume (K : Set ℝ) =
      MeasureTheory.volume (Metric.closedBall (0 : ℝ) 1) ^ 2 ↔
    IsAffineEllipsoid (K : Set ℝ) :=
  santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid K hne

example (K : ConvexBody ℝ) :
    (MeasureTheory.volume.real (K : Set ℝ) /
        MeasureTheory.volume.real (Metric.closedBall (0 : ℝ) 1)) ^
      (1 / (Module.finrank ℝ ℝ : ℝ)) = meanWidth K ↔
    ∃ (c : ℝ) (r : ℝ), 0 ≤ r ∧ (K : Set ℝ) = Metric.closedBall c r :=
  urysohn_inequality_eq_iff_exists_eq_closedBall K

example {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ,
      f x ^ (1 - (1 / 2 : ℝ)) * g y ^ (1 / 2 : ℝ) ≤
        h ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) :
    (∫⁻ x : ℝ, f x) ^ (1 - (1 / 2 : ℝ)) * (∫⁻ y : ℝ, g y) ^ (1 / 2 : ℝ) ≤ ∫⁻ z : ℝ, h z :=
  borell_brascamp_lieb_zero MeasureTheory.volume (by norm_num) (by norm_num) hf hg hh hcond

example :
    (MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ ℝ : ℝ) :
        MeasureTheory.Measure ℝ) (Metric.closedBall 0 1) = (2 : ENNReal) ^ Module.finrank ℝ ℝ :=
  hausdorffMeasure_closedBall_eq_two_pow

example (ν : MeasureTheory.Measure (Metric.sphere (0 : ℝ) 1))
    [MeasureTheory.IsProbabilityMeasure ν]
    (hinv : ∀ U : ℝ ≃ₗᵢ[ℝ] ℝ, MeasureTheory.Measure.map (sphereMap U) ν = ν) :
    ν = sphereProb (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  eq_sphereProb_of_isOrthogonalInvariant ν hinv

example (K : ConvexBody ℝ) (hKint : (interior (K : Set ℝ)).Nonempty) :
    minkowskiSurfaceArea (K : Set ℝ) =
      (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ ℝ - 1) :
        MeasureTheory.Measure ℝ) (frontier (K : Set ℝ)) :=
  minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier K hKint

example :
    (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ ℝ - 1) :
      MeasureTheory.Measure (Metric.sphere (0 : ℝ) 1)) =
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).toSphere :=
  euclideanHausdorffMeasure_sphere_eq_toSphere

example {ι : Type*} [Fintype ι] {u : ι → ℝ} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ENNReal} (hf : ∀ i, Measurable (f i)) {H : ℝ → ENNReal}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : ℝ, H z :=
  reverse_brascamp_lieb_rankOne_measurable h hf hdom

example {ι : Type*} [Fintype ι] {B : ι → ℝ →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c)
    {f : ι → ℝ → ENNReal} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ℝ, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : ℝ, f i y) ^ c i :=
  brascamp_lieb_geometric h hf

example {ι : Type*} [Fintype ι] {B : ι → ℝ →ₗ[ℝ] ℝ} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hfin : brascampLiebGaussianConst B c < ⊤)
    {f : ι → ℝ → ENNReal} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ℝ, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : ℝ, f i y) ^ c i :=
  brascamp_lieb hc hfin hf

example {ι : Type*} [Fintype ι] {B : ι → ℝ →ₗ[ℝ] ℝ} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    brascampLiebGaussianConst B c < ⊤ ↔
      (∑ i, c i * (Module.finrank ℝ ℝ : ℝ) = (Module.finrank ℝ ℝ : ℝ)) ∧
      (∀ V : Submodule ℝ ℝ,
        (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :=
  brascampLiebGaussianConst_lt_top_iff hc

end ConvexGeomChecks
