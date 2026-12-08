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
      powerMean ((1 : ℝ) : EReal) (1 / 2 : ℝ) (f x) (g y) ≤
        h ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) :
    powerMean (bblExponent ((1 : ℝ) : EReal) (Module.finrank ℝ ℝ)) (1 / 2 : ℝ)
        (∫⁻ x : ℝ, f x) (∫⁻ y : ℝ, g y) ≤
      ∫⁻ z : ℝ, h z :=
  borell_brascamp_lieb (EReal.coe_le_coe_iff.mpr (by simp))
    (by norm_num) (by norm_num) hf hg hh hcond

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

example {t : ℝ} (ht : 0 < t) : ∫ y : ℝ, heatKernel t y = 1 :=
  integral_heatKernel ht

example {ι : Type*} [Fintype ι] {u : ι → ℝ} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ENNReal} (hf : ∀ i, Measurable (f i)) {H : ℝ → ENNReal}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : ℝ, H z :=
  reverse_brascamp_lieb_rankOne h hf hdom

example {ι : Type*} [Fintype ι] {B : ι → ℝ →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c)
    {f : ι → ℝ → ENNReal} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ℝ, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : ℝ, f i y) ^ c i :=
  brascamp_lieb_geometric h hf

example {f : ℝ → EReal} (hf_prop : IsProper f) (hf_conv : Convex ℝ (epigraph f))
    (hf_lsc : LowerSemicontinuous f) (x : ℝ) :
    legendreTransform (legendreTransform f) x = f x :=
  legendreTransform_legendreTransform hf_prop hf_conv hf_lsc x

example : IsLogConcaveMeasure (ProbabilityTheory.stdGaussian ℝ) :=
  isLogConcaveMeasure_stdGaussian

example {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (u : ℝ)
    (hint : MeasureTheory.Integrable (fun x : ℝ => |inner ℝ x u|) μ) {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.Integrable (fun x : ℝ => |inner ℝ x u| ^ p) μ ∧
      (∫ x, |inner ℝ x u| ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, |inner ℝ x u| ∂μ :=
  logConcave_lp_le_l1_inner hμ u hint hp

example (K : ConvexBody ℝ) (u : ℝ) :
    ENNReal.ofReal (Real.exp (-1)) * MeasureTheory.volume (K : Set ℝ) ≤
      MeasureTheory.volume
        {x ∈ (K : Set ℝ) | 0 ≤ inner ℝ (x - centroid MeasureTheory.volume K) u} :=
  grunbaum_inequality_exp MeasureTheory.volume K u

example (K : ConvexBody ℝ) (hK : MeasureTheory.volume (K : Set ℝ) ≠ 0) :
    HasDerivWithinAt
      (fun t : ℝ => MeasureTheory.volume.real ((K : Set ℝ) + t • Metric.closedBall (0 : ℝ) 1))
      (minkowskiSurfaceArea (K : Set ℝ)).toReal (Set.Ioi 0) 0 :=
  (hasDerivWithinAt_volume_real_add_smul_closedBall K hK).1

example (K : ConvexBody ℝ) (hK : MeasureTheory.volume (K : Set ℝ) ≠ 0) :
    isotropicConstant (bodyClosedBall (0 : ℝ) zero_le_one) ≤ isotropicConstant K :=
  isotropicConstant_ball_le K hK

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hiso : IsIsotropicPosition K)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    1 / (12 * Real.exp 2) ≤
        (MeasureTheory.volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) *
          isotropicConstant K) ^ 2 ∧
      (MeasureTheory.volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) *
          isotropicConstant K) ^ 2 ≤ 2 / 3 :=
  hensley_isotropic_slice_bounds K hiso hu hd2

example {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Metric.closedBall (0 : ℝ) r, ‖x‖ ^ 2 =
      ((Module.finrank ℝ ℝ : ℝ) / ((Module.finrank ℝ ℝ : ℝ) + 2)) * r ^ 2 *
        MeasureTheory.volume.real (Metric.closedBall (0 : ℝ) r) :=
  setIntegral_norm_sq_closedBall hr

example (m : ℕ) (i : Fin (m + 1)) :
    ∫ x, baryCoords m x i ∂stdSimplexProb m = 1 / ((m : ℝ) + 1) :=
  integral_baryCoords_stdSimplexProb m i

example {H : Finset (ℝ × ℝ)} (hb : Bornology.IsBounded (hPolyhedron H)) :
    ∃ V : Finset ℝ, hPolyhedron H = convexHull ℝ (V : Set ℝ) ∧
      (V : Set ℝ) = (hPolyhedron H).extremePoints ℝ :=
  exists_finset_convexHull_eq_hPolyhedron hb

example {rank : ℝ → ℕ} {V : Finset ℝ} (hinj : Set.InjOn rank (polytopeVertices V : Set ℝ)) :
    (⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set ℝ)) = convexHull ℝ (V : Set ℝ) :=
  pullTriang_iUnion_eq hinj

example {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (b : ι → ℝ) (x : ℝ) :
    piecewiseAffineMax p b x =
      ‖x‖ ^ 2 - minPowerDistance (fun j => (2⁻¹ : ℝ) • p j)
        (fun j => b j + ‖(2⁻¹ : ℝ) • p j‖ ^ 2) x :=
  piecewiseAffineMax_eq_norm_sq_sub_minPowerDistance p b x

example {e : ℝ} (he : ‖e‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (MeasureTheory.volume : MeasureTheory.Measure ℝ)).real (sphereCap e h) ≤
      Real.exp (-(Module.finrank ℝ ℝ : ℝ) * h ^ 2 / 2) :=
  sphereProb_sphereCap_le_exp he hh0 hh1

example (K : ConvexBody ℝ) (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) {R : ℝ} (hR : 0 < R) :
    (ProbabilityTheory.stdGaussian ℝ).real
        (symmDiff (K : Set ℝ) (Metric.closedBall (0 : ℝ) R)) ≤
      ((ProbabilityTheory.stdGaussian ℝ).real (Metric.closedBall (0 : ℝ) R) /
          MeasureTheory.volume.real (Metric.closedBall (0 : ℝ) R)) *
        MeasureTheory.volume.real (symmDiff (K : Set ℝ) (Metric.closedBall (0 : ℝ) R)) :=
  stdGaussian_symmDiff_closedBall_le K h0 hR

example {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := MeasureTheory.Measure.pi (fun _ : Fin (d + 1) =>
      sphereProb (MeasureTheory.volume : MeasureTheory.Measure F))
    ∫ U : Fin (d + 1) → Metric.sphere (0 : F) 1,
      (MeasureTheory.volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 ∂μ =
      ((d : ℝ) + 1) / ((d.factorial : ℝ) * (d : ℝ) ^ d) :=
  integral_volume_sq_random_spherical_simplex

example :
    IsClosed {μ : MeasureTheory.ProbabilityMeasure ℝ |
      IsLogConcaveMeasure (μ : MeasureTheory.Measure ℝ)} :=
  isClosed_setOf_isLogConcaveMeasure

example {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : MeasureTheory.Integrable p μ) {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : ℝ | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) :=
  carbery_wright hμ hp_cont hp_int hk hp_deg ht

example (f : ℝ →ₗ[ℝ] ℝ) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f :=
  det_adjoint_eq_det f

example (μ : MeasureTheory.Measure ℝ) [μ.IsAddHaarMeasure] :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  addHaar_eq_smul_volume μ

example {u : ℝ} (hu : ‖u‖ = 1) (S : Set ℝ) (t : ℝ) : 0 ≤ sliceProfile hu S t :=
  sliceProfile_nonneg hu S t

end ConvexGeomChecks
