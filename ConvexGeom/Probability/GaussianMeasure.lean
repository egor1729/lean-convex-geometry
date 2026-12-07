/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianLinearCombination
public import ConvexGeom.Spherical.Integration
public import ConvexGeom.Metric.Polarity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Standard Gaussian Density, Polar Factorization, Norm Moments, and Gaussian Width

This module collects the foundational Gaussian measure infrastructure needed by Brascamp–Lieb,
Gaussian/spherical concentration, and Dvoretzky's theorem: explicit Lebesgue density bridge for
Mathlib's `ProbabilityTheory.stdGaussian`, orthogonal and linear-combination invariance, polar
factorization into `sphereProb volume` and the radial distribution, Euclidean norm moments, and
Gaussian width.

## Main definitions

* `ConvexGeom.stdGaussianDensity`: standard Gaussian density `(2 * π)^(-d / 2) * exp (-‖x‖² / 2)`.
* `ConvexGeom.stdGaussianRadial`: radial distribution of `stdGaussian E` on `Set.Ioi (0 : ℝ)`.
* `ConvexGeom.gaussianWidth`: Gaussian width `∫ x, supportFn K x ∂stdGaussian E`.

## Main statements

* `ConvexGeom.lintegral_stdGaussianDensity_eq_one`, `ConvexGeom.measure_preimage_inner_null`:
  Gaussian normalization and hyperplane null-set pullbacks.
* `ConvexGeom.stdGaussian_eq_withDensity`, `ConvexGeom.measurePreserving_inner_stdGaussian`,
  `ConvexGeom.measurePreserving_inner_pair_stdGaussian`,
  `ConvexGeom.measurePreserving_linearComb_stdGaussian`: density bridge and rotational/linear
  invariance of `stdGaussian E`.
* `ConvexGeom.measurePreserving_homeomorphUnitSphereProd_stdGaussian`,
  `ConvexGeom.stdGaussian_polar_cone`, `ConvexGeom.integral_homog_stdGaussian`: polar factorization
  of `stdGaussian E` and homogeneous integral factorization.
* `ConvexGeom.integral_pow_add_two_gaussianReal`, `ConvexGeom.integral_pow_six_gaussianReal`,
  `ConvexGeom.integrable_norm_pow_stdGaussian`, `ConvexGeom.integral_norm_sq_stdGaussian`,
  `ConvexGeom.integral_norm_pow_four_stdGaussian`, `ConvexGeom.integral_norm_pow_six_stdGaussian`,
  `ConvexGeom.integral_norm_stdGaussian_le_sqrt`,
  `ConvexGeom.div_sqrt_le_integral_norm_stdGaussian`,
  `ConvexGeom.stdGaussian_norm_ge_sqrt_half_dim`: Euclidean norm moments and lower tail bound.
* `ConvexGeom.gaussianWidth_eq_integral_norm_mul_meanWidth`: proportionality of Gaussian width and
  mean width.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 6–9.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Standard Gaussian Density and Product Integral Helpers -/

section GaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard `d`-dimensional Gaussian probability density on a finite-dimensional real inner
product space `E`: `(2 * π) ^ (-d / 2) * exp (-‖x‖² / 2)`. -/
@[expose]
noncomputable def stdGaussianDensity (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2)

lemma stdGaussianDensity_pos (x : E) : 0 < stdGaussianDensity x := by
  unfold stdGaussianDensity
  positivity

lemma stdGaussianDensity_nonneg (x : E) : 0 ≤ stdGaussianDensity x :=
  (stdGaussianDensity_pos x).le

lemma continuous_stdGaussianDensity : Continuous (stdGaussianDensity : E → ℝ) := by
  unfold stdGaussianDensity
  fun_prop

lemma measurable_stdGaussianDensity [MeasurableSpace E] [BorelSpace E] :
    Measurable (stdGaussianDensity : E → ℝ) :=
  continuous_stdGaussianDensity.measurable

/-- Product of `Fin d` nonnegative measurable functions integrates to the product of their 1D
integrals on `(Fin d → ℝ)` under product Lebesgue measure. -/
theorem lintegral_pi_prod_eq_prod : ∀ {d : ℕ} (f : Fin d → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin d → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ t : ℝ, f i t
  | 0, f, _ => by
      simp [volume_pi]
  | d + 1, f, hf => by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
      have hmeas : Measurable (fun p : ℝ × (Fin d → ℝ) =>
          f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_fun_prod Finset.univ fun (j : Fin d) _ =>
            (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      have hcomp := hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
        (fun p : ℝ × (Fin d → ℝ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
      have hfun : (fun x : Fin (d + 1) → ℝ =>
          f 0 (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).1 *
            ∏ j : Fin d, f j.succ ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).2 j)) =
          (fun x : Fin (d + 1) → ℝ => ∏ i : Fin (d + 1), f i (x i)) := by
        ext x
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      rw [hfun] at hcomp
      rw [hcomp, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
      have hprod_meas : Measurable (fun y : Fin d → ℝ => ∏ j : Fin d, f j.succ (y j)) :=
        Finset.measurable_fun_prod Finset.univ fun (j : Fin d) _ =>
          (hf j.succ).comp (measurable_pi_apply j)
      simp_rw [lintegral_const_mul _ hprod_meas]
      rw [lintegral_mul_const _ (hf 0), lintegral_pi_prod_eq_prod (fun j => f j.succ)
        (fun j => hf j.succ), Fin.prod_univ_succ]

/-- The 1D Gaussian density product formula on `Fin d → ℝ`. -/
private lemma prod_gaussianPDFReal_eq (d : ℕ) (x : Fin d → ℝ) :
    ∏ i : Fin d, gaussianPDFReal 0 1 (x i) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (x i) ^ 2) / 2) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) := fun t => by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le]
    ring_nf
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]
  congr 1
  · congr 1; ring
  · congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- On any finite-dimensional real inner product space `E`, `stdGaussianDensity` integrates to `1`
with respect to Lebesgue measure `volume`. -/
theorem lintegral_stdGaussianDensity_eq_one [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x : E, ENNReal.ofReal (stdGaussianDensity x) = 1 := by
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let psi : (Fin d → ℝ) → E := fun x => b.repr.symm (WithLp.toLp 2 x)
  have hmp : MeasurePreserving psi volume volume :=
    (b.repr.symm.measurePreserving).comp (PiLp.volume_preserving_toLp (Fin d))
  have hemb : MeasurableEmbedding psi :=
    b.repr.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb (fun x : E => ENNReal.ofReal (stdGaussianDensity x))]
  have hfn : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (stdGaussianDensity (psi x)) =
        ∏ i : Fin d, ENNReal.ofReal (gaussianPDFReal 0 1 (x i)) := fun x => by
    have hnorm : ‖psi x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      change ‖b.repr.symm (WithLp.toLp 2 x)‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
      prod_gaussianPDFReal_eq]
    simp only [stdGaussianDensity, d, hnorm]
  simp_rw [hfn]
  rw [lintegral_pi_prod_eq_prod _ (fun _ => (measurable_gaussianPDFReal 0 1).ennreal_ofReal)]
  simp [lintegral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- Explicit Gaussian integral `∫⁻ x : E, ofReal (exp (-‖x‖² / 2)) = ofReal ((2 * π) ^ (d / 2))`. -/
theorem lintegral_exp_neg_half_norm_sq [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  set d := Module.finrank ℝ E
  set c : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have h1 := lintegral_stdGaussianDensity_eq_one (E := E)
  have hmul : ∀ x : E, ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2)) =
      ENNReal.ofReal c * ENNReal.ofReal (stdGaussianDensity x) := fun x => by
    rw [← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    simp only [stdGaussianDensity, c, d, ← mul_assoc,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hzero : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  simp_rw [hmul]
  rw [lintegral_const_mul _ measurable_stdGaussianDensity.ennreal_ofReal, h1, mul_one]

/-- Pulling back a 1D Lebesgue-null set along a nonzero linear functional `x ↦ ⟪x, u⟫` yields a
Lebesgue-null set in `E`. -/
theorem measure_preimage_inner_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : u ≠ 0) {s : Set ℝ} (hs : volume s = 0) :
    volume {x : E | ⟪x, u⟫ ∈ s} = 0 := by
  let v : E := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, hu]
  let L : Submodule ℝ E := ℝ ∙ v
  let e1 : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton v hv_norm
  let e2 : WithLp 2 (L × Lᗮ) ≃ₗᵢ[ℝ] E := L.orthogonalDecomposition.symm
  let ψ : ℝ × Lᗮ → E := fun p => e2 (WithLp.toLp 2 (e1 p.1, p.2))
  have hmp_e1 : MeasurePreserving (Prod.map e1 (id : Lᗮ → Lᗮ))
      ((volume : Measure ℝ).prod (volume : Measure Lᗮ))
      ((volume : Measure L).prod (volume : Measure Lᗮ)) :=
    e1.measurePreserving.prod (MeasurePreserving.id (volume : Measure Lᗮ))
  have hmp : MeasurePreserving ψ volume volume :=
    (e2.measurePreserving.comp (WithLp.volume_preserving_toLp (U := L) (V := Lᗮ))).comp hmp_e1
  have hψ_inner : ∀ p : ℝ × Lᗮ, ⟪ψ p, u⟫ = p.1 * ‖u‖ := fun ⟨r, y⟩ => by
    have hψ_val : ψ (r, y) = r • v + (y : E) := by
      change (e1 r : E) + (y : E) = r • v + (y : E)
      rfl
    have hyu : ⟪(y : E), u⟫ = 0 := by
      have hv_mem : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
      have hyv : ⟪v, (y : E)⟫ = 0 := y.2 v hv_mem
      have hu_eq : u = ‖u‖ • v := by simp [v, smul_smul, hu]
      rw [hu_eq, inner_smul_right, real_inner_comm v (y : E), hyv, mul_zero]
    have hvu : ⟪v, u⟫ = ‖u‖ := by
      have hu_eq : u = ‖u‖ • v := by simp [v, smul_smul, hu]
      conv_lhs => rw [hu_eq]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rw [hψ_val, inner_add_left, inner_smul_left, RCLike.conj_to_real, hvu, hyu, add_zero]
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  have hpre_t : ψ ⁻¹' {x : E | ⟪x, u⟫ ∈ t} =
      ((fun r : ℝ => r * ‖u‖) ⁻¹' t) ×ˢ (Set.univ : Set Lᗮ) := by
    ext ⟨r, y⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true, hψ_inner]
  have ht' : volume ((fun r : ℝ => r * ‖u‖) ⁻¹' t) = 0 := by
    have hmul : (fun r : ℝ => r * ‖u‖) ⁻¹' t = (fun r : ℝ => ‖u‖ • r) ⁻¹' t := by
      ext r; simp [smul_eq_mul, mul_comm]
    rw [hmul, Measure.addHaar_preimage_smul volume (norm_ne_zero_iff.mpr hu), ht0, mul_zero]
  have hmeas_E : MeasurableSet {x : E | ⟪x, u⟫ ∈ t} :=
    htm.preimage (continuous_id.inner continuous_const).measurable
  have hE_t : volume {x : E | ⟪x, u⟫ ∈ t} = 0 := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_E,
      hpre_t, Measure.volume_eq_prod, Measure.prod_prod, ht', zero_mul]
  exact measure_mono_null (fun x hx => hst hx) hE_t

end GaussianDensity

/-! ### 2. Standard Gaussian Probability Measure and Orthogonal Invariance -/

section StdGaussian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Any linear isometry equivalence `U : E ≃ₗᵢ[ℝ] F` preserves the standard Gaussian measure. -/
theorem measurePreserving_linearIsometryEquiv_stdGaussian (U : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving U (stdGaussian E) (stdGaussian F) :=
  ⟨U.continuous.measurable, stdGaussian_map U⟩

/-- Product Gaussian measure on `Fin d → ℝ` matches `stdGaussian (EuclideanSpace ℝ (Fin d))` via
`WithLp.ofLp`. -/
theorem measurePreserving_ofLp_stdGaussian (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable, ?_⟩
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (f := WithLp.toLp 2) (g := WithLp.ofLp)
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable]
  exact Measure.map_id

/-- Pushing `stdGaussian E` forward along an orthonormal basis `b : OrthonormalBasis (Fin d) ℝ E`
yields `d` i.i.d. standard 1D Gaussians `Measure.pi (fun _ : Fin d => gaussianReal 0 1)`. -/
theorem measurePreserving_orthonormalBasis_stdGaussian {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (fun x : E => WithLp.ofLp (b.repr x))
      (stdGaussian E) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
  (measurePreserving_ofLp_stdGaussian d).comp
    (measurePreserving_linearIsometryEquiv_stdGaussian b.repr)

/-- On `Fin d → ℝ`, the product of `d` standard 1D Gaussians equals `volume.withDensity` of the
product Gaussian density. -/
private lemma pi_gaussianReal_eq_withDensity (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin d → ℝ =>
        ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (x i))) := by
  have hmeas_prod : Measurable (fun x : Fin d → ℝ =>
      ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (x i))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_fun_prod Finset.univ fun i _ =>
        (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin d → ℝ,
      (Set.univ.pi s).indicator (fun y =>
        ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (y i))) x =
        ∏ i : Fin d, (s i).indicator (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) (x i) :=
          fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [indicator_of_notMem hi₀])).symm
  simp_rw [hind]
  have hm_g : Measurable (fun t : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 1)
  rw [lintegral_pi_prod_eq_prod _ fun i => hm_g.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), gaussianReal_apply 0 one_ne_zero (s i)]
  rfl

private lemma stdGaussian_euclideanSpace_eq_withDensity (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x => ENNReal.ofReal (stdGaussianDensity x)) := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity d]
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hs.preimage hmeas),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hs.preimage hmeas),
    ← (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  refine lintegral_congr fun x => ?_
  by_cases hx : WithLp.toLp 2 x ∈ s
  · have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simp [indicator_of_mem hx, indicator_of_mem (show x ∈ WithLp.toLp 2 ⁻¹' s from hx),
      prod_gaussianPDFReal_eq d x, stdGaussianDensity, hnorm]
  · simp [indicator_of_notMem hx, indicator_of_notMem (show x ∉ WithLp.toLp 2 ⁻¹' s from hx)]

/-- Mathlib's `ProbabilityTheory.stdGaussian E` equals `volume.withDensity` of the standard
Gaussian density `(2 * π) ^ (-d / 2) * exp (-‖x‖² / 2)`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity (fun x => ENNReal.ofReal (stdGaussianDensity x)) := by
  let U : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ E).repr.symm
  rw [← stdGaussian_map U, stdGaussian_euclideanSpace_eq_withDensity]
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs,
    withDensity_apply _ (hs.preimage U.continuous.measurable), withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator (hs.preimage U.continuous.measurable),
    ← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      Module.finrank ℝ E := U.toLinearEquiv.finrank_eq
  have hdens : ∀ x, stdGaussianDensity (U x) = stdGaussianDensity x := fun x => by
    unfold stdGaussianDensity
    rw [hdim, U.norm_map]
  refine lintegral_congr fun x => ?_
  by_cases hx : U x ∈ s
  · simp [indicator_of_mem hx, indicator_of_mem (show x ∈ U ⁻¹' s from hx), hdens x]
  · simp [indicator_of_notMem hx, indicator_of_notMem (show x ∉ U ⁻¹' s from hx)]

/-- Computing Lebesgue integrals against `stdGaussian E`. -/
lemma lintegral_stdGaussian {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂stdGaussian E = ∫⁻ x, ENNReal.ofReal (stdGaussianDensity x) * f x := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (stdGaussianDensity x)) :=
    ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  rfl

/-- Computing Bochner integrals against `stdGaussian E`. -/
lemma integral_stdGaussian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) :
    ∫ x, f x ∂stdGaussian E = ∫ x, stdGaussianDensity x • f x := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (stdGaussianDensity x)) :=
    ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg x)]

/-- Integrability criterion with respect to `stdGaussian E`. -/
lemma integrable_stdGaussian_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} :
    Integrable f (stdGaussian E) ↔ Integrable (fun x => stdGaussianDensity x • f x) volume := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (stdGaussianDensity x)) :=
    ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
  have h1 := integrable_withDensity_iff_integrable_smul₀'
    (μ := (volume : Measure E))
    (f := fun x => ENNReal.ofReal (stdGaussianDensity x))
    hm.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (g := f)
  simpa [stdGaussian_eq_withDensity, ENNReal.toReal_ofReal (stdGaussianDensity_nonneg _)] using h1

/-- **1D Projection of Standard Gaussian:** for any unit vector `u ∈ E` (`‖u‖ = 1`), the linear
functional `x ↦ ⟪x, u⟫` pushes `stdGaussian E` forward to `gaussianReal 0 1`. -/
theorem measurePreserving_inner_stdGaussian {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun x : E => ⟪x, u⟫) (stdGaussian E) (gaussianReal 0 1) := by
  have : Nontrivial E := ⟨⟨u, 0, by intro h; simp [h] at hu⟩⟩
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let i0 : Fin d := ⟨0, hd⟩
  let b := stdOrthonormalBasis ℝ E
  have hb0 : ‖b i0‖ = 1 := b.orthonormal.1 i0
  let Q : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (b i0 - u))ᗮ.reflection
  have hQu : Q (b i0) = u := Submodule.reflection_sub (hb0.trans hu.symm)
  have hQsymm : Q.symm = Q := Submodule.reflection_symm
  have hmp1 : MeasurePreserving Q (stdGaussian E) (stdGaussian E) :=
    measurePreserving_linearIsometryEquiv_stdGaussian Q
  have hmp2 : MeasurePreserving (fun x : E => WithLp.ofLp (b.repr x))
      (stdGaussian E) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    measurePreserving_orthonormalBasis_stdGaussian b
  have hmp3 : MeasurePreserving (Function.eval i0)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i0
  have hcomp := (hmp3.comp hmp2).comp hmp1
  have hfun : ((Function.eval i0 ∘ (fun x : E => WithLp.ofLp (b.repr x))) ∘ Q) =
      (fun x : E => ⟪x, u⟫) := by
    ext x
    simp only [Function.comp_apply, Function.eval]
    change (b.repr (Q x)) i0 = ⟪x, u⟫
    rw [b.repr_apply_apply, ← hQu]
    have hQinv : Q (Q x) = x := by
      have := Q.symm_apply_apply x
      rwa [hQsymm] at this
    have h1 := Q.inner_map_map (Q x) (b i0)
    rw [hQinv] at h1
    rw [h1, real_inner_comm]
  rwa [hfun] at hcomp

/-- **2D Orthonormal Projection of Standard Gaussian:** for any orthonormal pair `e₁, e₂ ∈ E`,
the linear map `x ↦ (⟪x, e₁⟫, ⟪x, e₂⟫)` pushes `stdGaussian E` forward to the independent product
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem measurePreserving_inner_pair_stdGaussian {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    MeasurePreserving (fun x : E => (⟪x, e₁⟫, ⟪x, e₂⟫)) (stdGaussian E)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  classical
  have hne12 : e₁ ≠ e₂ := by
    intro h; subst h; rw [real_inner_self_eq_norm_sq, h₁, one_pow] at h12; norm_num at h12
  let v : Set E := {e₁, e₂}
  have hv : Orthonormal ℝ ((↑) : v → E) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [v, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [h₁]
    · simp [h12, hne12]
    · simp only [Subtype.mk.injEq, hne12.symm, ↓reduceIte]; rw [real_inner_comm, h12]
    · simp [h₂]
  obtain ⟨u, b₀, hv_sub, hb₀⟩ := hv.exists_orthonormalBasis_extension
  let eFin : ↥u ≃ Fin u.card := Fintype.equivFinOfCardEq (Fintype.card_coe u)
  let b : OrthonormalBasis (Fin u.card) ℝ E := b₀.reindex eFin
  have he₁u : e₁ ∈ u := hv_sub (mem_insert e₁ {e₂})
  have he₂u : e₂ ∈ u := hv_sub (mem_insert_of_mem e₁ (mem_singleton e₂))
  let i₁ : Fin u.card := eFin ⟨e₁, he₁u⟩
  let i₂ : Fin u.card := eFin ⟨e₂, he₂u⟩
  have hi_ne : i₁ ≠ i₂ := fun h => hne12 (congrArg Subtype.val (eFin.injective h))
  have hbi₁ : b i₁ = e₁ := by
    simp only [b, i₁, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
    exact congrFun hb₀ ⟨e₁, he₁u⟩
  have hbi₂ : b i₂ = e₂ := by
    simp only [b, i₂, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
    exact congrFun hb₀ ⟨e₂, he₂u⟩
  have hmp_b := measurePreserving_orthonormalBasis_stdGaussian b
  have hmp_pair : MeasurePreserving (fun f : Fin u.card → ℝ => (f i₁, f i₂))
      (Measure.pi (fun _ : Fin u.card => gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨(measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂), ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)) (hs.prod ht)]
    have hpre : (fun f : Fin u.card → ℝ => (f i₁, f i₂)) ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun k => if k = i₁ then s else if k = i₂ then t else Set.univ) := by
      ext f; simp only [mem_preimage, mem_prod, mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩ k; split_ifs with hk1 hk2
        · rwa [hk1]
        · rwa [hk2]
        · trivial
      · intro hf
        refine ⟨by simpa using hf i₁, by simpa [hi_ne.symm] using hf i₂⟩
    rw [hpre, Measure.pi_pi]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₁),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, by simp [hi_ne.symm]⟩)]
    have hrest : ∏ k ∈ (Finset.univ \ {i₁}) \ {i₂},
        gaussianReal 0 1 (if k = i₁ then s else if k = i₂ then t else Set.univ) = 1 :=
      Finset.prod_eq_one fun k hk => by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
        simp [hk.1.2, hk.2]
    simp [hrest, hi_ne.symm]
  have hcomp := hmp_pair.comp hmp_b
  have hfun : (fun f : Fin u.card → ℝ => (f i₁, f i₂)) ∘ (fun x : E => WithLp.ofLp (b.repr x)) =
      fun x : E => (⟪x, e₁⟫, ⟪x, e₂⟫) := by
    ext x
    · simp only [Function.comp_apply]
      change (b.repr x) i₁ = ⟪x, e₁⟫
      rw [b.repr_apply_apply, hbi₁, real_inner_comm]
    · simp only [Function.comp_apply]
      change (b.repr x) i₂ = ⟪x, e₂⟫
      rw [b.repr_apply_apply, hbi₂, real_inner_comm]
  rwa [hfun] at hcomp

end StdGaussian

/-! ### 3. Polar Factorization, Gaussian Norm Moments, and Gaussian Width -/

section PolarAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Radial probability distribution of `‖x‖` for `x ~ stdGaussian E` on `Ioi (0 : ℝ)`
(in dimension `d = finrank ℝ E ≥ 1`). -/
@[expose]
noncomputable def stdGaussianRadial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Ioi (0 : ℝ)) :=
  ((volume : Measure E).toSphere Set.univ) •
    (Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity
      (fun r : Ioi (0 : ℝ) =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-((r : ℝ) ^ 2) / 2)))

/-- **Polar Radial–Angular Factorization of `stdGaussian E`:**
under `homeomorphUnitSphereProd E`, the restriction of `stdGaussian E` to `{0}ᶜ` factors as the
independent product of uniform spherical measure `sphereProb volume` and `stdGaussianRadial E`. -/
theorem measurePreserving_homeomorphUnitSphereProd_stdGaussian [Nontrivial E] :
    MeasurePreserving (homeomorphUnitSphereProd E)
      ((stdGaussian E).comap (Subtype.val : ({0}ᶜ : Set E) → E))
      ((sphereProb (volume : Measure E)).prod (stdGaussianRadial E)) := by
  set d := Module.finrank ℝ E
  let ρ : Ioi (0 : ℝ) → ℝ≥0∞ := fun r =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((r : ℝ) ^ 2) / 2))
  have hρ_meas : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hcont : Continuous (fun r : Ioi (0 : ℝ) =>
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((r : ℝ) ^ 2) / 2)) := by
      fun_prop
    exact hcont.measurable
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  have hdens_val : ∀ x : ({0}ᶜ : Set E),
      ENNReal.ofReal (stdGaussianDensity x.1) = ρ (homeomorphUnitSphereProd E x).2 := fun x => by
    simp [d, ρ, stdGaussianDensity, homeomorphUnitSphereProd_apply_snd_coe]
  -- Check equality on all measurable sets `s ⊆ sphere 0 1 × Ioi 0`.
  refine ⟨(homeomorphUnitSphereProd E).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (homeomorphUnitSphereProd E).continuous.measurable hs]
  have hpre_m : MeasurableSet ((homeomorphUnitSphereProd E) ⁻¹' s) :=
    hs.preimage (homeomorphUnitSphereProd E).continuous.measurable
  -- Compute LHS via `comap` + `withDensity` + `measurePreserving_homeomorphUnitSphereProd`.
  have hcomap : ((stdGaussian E).comap (Subtype.val : ({0}ᶜ : Set E) → E))
      ((homeomorphUnitSphereProd E) ⁻¹' s) =
      ∫⁻ x in (homeomorphUnitSphereProd E) ⁻¹' s,
        ENNReal.ofReal (stdGaussianDensity x.1)
          ∂(volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht =>
      hemb.measurableSet_image.mpr ht) _ hpre_m,
      stdGaussian_eq_withDensity, withDensity_apply _ (hemb.measurableSet_image.mpr hpre_m),
      ← lintegral_indicator (hemb.measurableSet_image.mpr hpre_m),
      ← lintegral_indicator hpre_m]
    have hmp_val : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
        (volume.comap (Subtype.val : ({0}ᶜ : Set E) → E))
        (volume.restrict ({0}ᶜ : Set E)) := by
      refine ⟨continuous_subtype_val.measurable, ?_⟩
      ext t ht
      rw [Measure.map_apply continuous_subtype_val.measurable ht,
        Measure.restrict_apply ht,
        Measure.comap_apply _ Subtype.val_injective (fun u hu => hemb.measurableSet_image.mpr hu) _
          (ht.preimage continuous_subtype_val.measurable)]
      congr 1
      ext y; simp [and_comm]
    have hcomp := hmp_val.lintegral_comp_emb hemb
      ((Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s)).indicator
        (fun y => ENNReal.ofReal (stdGaussianDensity y)))
    have hres : ∫⁻ y, (Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s)).indicator
        (fun y => ENNReal.ofReal (stdGaussianDensity y)) y ∂(volume.restrict ({0}ᶜ : Set E)) =
        ∫⁻ y, (Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s)).indicator
          (fun y => ENNReal.ofReal (stdGaussianDensity y)) y := by
      rw [lintegral_indicator (hemb.measurableSet_image.mpr hpre_m),
        lintegral_indicator (hemb.measurableSet_image.mpr hpre_m),
        Measure.restrict_restrict_of_subset (Subtype.coe_image_subset _ _)]
    rw [← hres, ← hcomp]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ (homeomorphUnitSphereProd E) ⁻¹' s
    · rw [indicator_of_mem hx,
        indicator_of_mem (show x.1 ∈ Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s) from ⟨x,
          hx, rfl⟩)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (by rintro ⟨y, hy, hxy⟩; exact hx (Subtype.ext hxy ▸ hy))]
  rw [hcomap]
  have hmp_pol := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h_lhs : ∫⁻ x in (homeomorphUnitSphereProd E) ⁻¹' s,
      ENNReal.ofReal (stdGaussianDensity x.1) ∂(volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) =
      ∫⁻ p in s, ρ p.2 ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← lintegral_indicator hpre_m, ← lintegral_indicator hs,
      ← hmp_pol.lintegral_comp_emb
        (homeomorphUnitSphereProd E).toMeasurableEquiv.measurableEmbedding]
    refine lintegral_congr fun x => ?_
    by_cases hx : homeomorphUnitSphereProd E x ∈ s
    · simp [indicator_of_mem hx,
        indicator_of_mem (show x ∈ (homeomorphUnitSphereProd E) ⁻¹' s from hx),
        hdens_val x]
    · simp [indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ (homeomorphUnitSphereProd E) ⁻¹' s from hx)]
  have hρ_snd : Measurable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => ρ p.2) :=
    hρ_meas.comp measurable_snd
  rw [h_lhs, ← lintegral_indicator hs,
    lintegral_prod _ (hρ_snd.indicator hs).aemeasurable]
  -- Now expand the RHS using `Measure.prod_apply`.
  have h_sphere_eq : (volume : Measure E).toSphere =
      ((volume : Measure E).toSphere Set.univ) • sphereProb (volume : Measure E) := by
    rw [sphereProb, smul_smul]
    have hpos : (volume : Measure E).toSphere Set.univ ≠ 0 := by
      rw [Measure.toSphere_apply_univ]
      have hball : 0 < volume (ball (0 : E) 1) :=
        isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hball.ne'
    have hfin : (volume : Measure E).toSphere Set.univ ≠ ⊤ := by
      rw [Measure.toSphere_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ((measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
    rw [ENNReal.mul_inv_cancel hpos hfin, one_smul]
  -- Show `SFinite (stdGaussianRadial E)` so `Measure.prod_apply` applies cleanly.
  have h_rad_finite : stdGaussianRadial E Set.univ ≠ ⊤ := by
    have htop :=
      (hmp_pol.lintegral_comp_emb (homeomorphUnitSphereProd E).toMeasurableEquiv.measurableEmbedding
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => ρ p.2)).symm
    have htot_eq : ∫⁻ p,
      ρ p.2 ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) = 1 := by
      rw [htop]
      have h1 : (fun x : ({0}ᶜ : Set E) => ρ (homeomorphUnitSphereProd E x).2) =
          (fun x : ({0}ᶜ : Set E) => ENNReal.ofReal (stdGaussianDensity x.1)) := by
        ext x; exact (hdens_val x).symm
      rw [h1]
      have h2 := lintegral_stdGaussianDensity_eq_one (E := E)
      have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
      have hres_vol : (volume : Measure E).restrict ({0}ᶜ : Set E) = volume :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [hzero])
      rw [← hres_vol] at h2
      have hmp_val : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
          (volume.comap (Subtype.val : ({0}ᶜ : Set E) → E))
          (volume.restrict ({0}ᶜ : Set E)) := by
        refine ⟨continuous_subtype_val.measurable, ?_⟩
        ext t ht
        rw [Measure.map_apply continuous_subtype_val.measurable ht, Measure.restrict_apply ht,
          Measure.comap_apply _ Subtype.val_injective (fun u hu =>
            hemb.measurableSet_image.mpr hu) _
            (ht.preimage continuous_subtype_val.measurable)]
        congr 1; ext y; simp [and_comm]
      rw [← hmp_val.lintegral_comp_emb hemb (fun y => ENNReal.ofReal (stdGaussianDensity y))] at h2
      exact h2
    rw [lintegral_prod _ hρ_snd.aemeasurable] at htot_eq
    dsimp only at htot_eq
    rw [lintegral_const] at htot_eq
    have hrad_eq : stdGaussianRadial E Set.univ =
        (∫⁻ r : Ioi (0 : ℝ), ρ r ∂Measure.volumeIoiPow (d - 1)) *
          (volume : Measure E).toSphere Set.univ := by
      rw [stdGaussianRadial, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, mul_comm]
    rw [hrad_eq, htot_eq]
    exact ENNReal.one_ne_top
  have : IsFiniteMeasure (stdGaussianRadial E) := ⟨lt_top_iff_ne_top.mpr h_rad_finite⟩
  rw [Measure.prod_apply hs, h_sphere_eq, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ ((hρ_snd.indicator hs).lintegral_prod_right')]
  refine lintegral_congr fun u => ?_
  have hm_pre : MeasurableSet (Prod.mk u ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  rw [stdGaussianRadial, smul_apply, smul_eq_mul, withDensity_apply _ hm_pre,
    ← lintegral_indicator hm_pre]
  congr 1

instance instIsProbabilityMeasureStdGaussianRadial [Nontrivial E] :
    IsProbabilityMeasure (stdGaussianRadial E) where
  measure_univ := by
    have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := E)
    have h1 := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    -- First show `SFinite (stdGaussianRadial E)` from `stdGaussianRadial E = c • withDensity`.
    have hsf : SFinite (stdGaussianRadial E) := by
      unfold stdGaussianRadial
      infer_instance
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h1
    have hzero : stdGaussian E ({0} : Set E) = 0 := by
      rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
    have hcomap_univ : ((stdGaussian E).comap (Subtype.val : ({0}ᶜ : Set E) → E)) Set.univ = 1 := by
      have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
        MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
      rw [Measure.comap_apply _ Subtype.val_injective (fun t ht =>
        hemb.measurableSet_image.mpr ht) _
        MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
      have hcompl : stdGaussian E ({0}ᶜ : Set E) = stdGaussian E Set.univ := by
        rw [Set.compl_eq_univ_sdiff, measure_sdiff_null hzero]
      rw [show {x : E | x ∈ ({0} : Set E)ᶜ} = ({0} : Set E)ᶜ from rfl, hcompl, measure_univ]
    rw [Set.univ_prod_univ, preimage_univ, hcomap_univ] at h1
    exact h1.symm

/-- **Radial–Angular Independence for Standard Gaussian:**
for any measurable `S ⊆ sphere (0 : E) 1` and `R ⊆ Ioi (0 : ℝ)`, the event
`{x ≠ 0 | (‖x‖⁻¹ • x) ∈ S ∧ ‖x‖ ∈ R}` has `stdGaussian E` measure equal to the product of
`sphereProb volume S` and `stdGaussianRadial E R`. -/
theorem stdGaussian_polar_cone [Nontrivial E] {S : Set (sphere (0 : E) 1)} (hS : MeasurableSet S)
    {R : Set (Ioi (0 : ℝ))} (hR : MeasurableSet R) :
    stdGaussian E (Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (S ×ˢ R))) =
      sphereProb (volume : Measure E) S * stdGaussianRadial E R := by
  have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := E)
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  have hpre_m : MeasurableSet ((homeomorphUnitSphereProd E) ⁻¹' (S ×ˢ R)) :=
    (hS.prod hR).preimage (homeomorphUnitSphereProd E).continuous.measurable
  rw [← Measure.prod_prod, ← hmp.measure_preimage (hS.prod hR).nullMeasurableSet,
    Measure.comap_apply _ Subtype.val_injective (fun t ht =>
      hemb.measurableSet_image.mpr ht) _ hpre_m]

/-- The radial law `stdGaussianRadial E` agrees with the distribution of `‖x‖` on `(0, ∞)`. -/
lemma stdGaussianRadial_Ici [Nontrivial E] {r₀ : ℝ} (hr₀ : 0 < r₀) :
    stdGaussianRadial E (Ici ⟨r₀, hr₀⟩) = stdGaussian E {x : E | r₀ ≤ ‖x‖} := by
  have h := stdGaussian_polar_cone (E :=
    E) MeasurableSet.univ (measurableSet_Ici (a := (⟨r₀, hr₀⟩ : Ioi (0 : ℝ))))
  rw [measure_univ, one_mul] at h
  rw [← h]
  congr 1
  ext x
  simp only [mem_image, mem_preimage, mem_prod, mem_univ, true_and, mem_Ici, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y, hy⟩, hle, rfl⟩
    change r₀ ≤ ((homeomorphUnitSphereProd E ⟨y, hy⟩).2 : ℝ) at hle
    simpa [homeomorphUnitSphereProd_apply_snd_coe] using hle
  · intro hle
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hle; linarith
    refine ⟨⟨x, hx0⟩, ?_, rfl⟩
    change r₀ ≤ ((homeomorphUnitSphereProd E ⟨x, hx0⟩).2 : ℝ)
    simpa [homeomorphUnitSphereProd_apply_snd_coe] using hle

/-! #### 1D Gaussian Moments (2nd and 4th) -/

/-- Helper: `t ^ m * gaussianPDFReal 0 1 t` is integrable on `ℝ` for every `m : ℕ`. -/
private lemma integrable_pow_mul_gaussianPDFReal (m : ℕ) :
    Integrable (fun t : ℝ => t ^ m * gaussianPDFReal 0 1 t) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ m * gaussianPDFReal 0 1 t) volume :=
    ((continuous_pow m).measurable.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  -- Bound `|t|^m * exp(-t²/2) ≤ C * exp(-t²/4)` using `|t|^m ≤ m! * exp(|t|)` and `|t| ≤ t²/4 + 1`.
  have hbase : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) volume := by
    have hinv_ne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have h1 := (integrable_gaussianPDFReal 0 1).comp_mul_left' hinv_ne
    have h2 := h1.const_mul (Real.sqrt (2 * Real.pi))
    refine h2.congr (ae_of_all _ fun t => ?_)
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := by positivity
    rw [← mul_assoc (Real.sqrt (2 * Real.pi)), mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    congr 1
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine (hbase.const_mul (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (m.factorial : ℝ) * Real.exp 1)).mono'
    hmeas (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  have hfact : |t| ^ m / (m.factorial : ℝ) ≤ Real.exp |t| :=
    Real.pow_div_factorial_le_exp |t| (abs_nonneg t) m
  have hpow : |t| ^ m ≤ (m.factorial : ℝ) * Real.exp |t| := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [mul_comm]
    exact (div_le_iff₀ hfac_pos).mp hfact
  have hquad : |t| ≤ t ^ 2 / 4 + 1 := by
    have : 0 ≤ (|t| - 2) ^ 2 := sq_nonneg _
    nlinarith [sq_abs t]
  have hpdf : gaussianPDFReal 0 1 t = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring_nf
  rw [hpdf]
  calc
    |t| ^ m * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2))
      ≤ ((m.factorial : ℝ) * Real.exp |t|) *
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2)) := by
        gcongr
    _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (m.factorial : ℝ) *
          Real.exp (|t| + -(t ^ 2) / 2) := by
        rw [Real.exp_add]; ring
    _ ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (m.factorial : ℝ) *
          Real.exp ((t ^ 2 / 4 + 1) + -(t ^ 2) / 2) := by
        gcongr
    _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (m.factorial : ℝ) * Real.exp 1 *
          Real.exp (-(t ^ 2) / 4) := by
        rw [mul_assoc _ (Real.exp 1), ← Real.exp_add]
        congr 2; ring

private lemma integrable_pow_gaussianReal (m : ℕ) :
    Integrable (fun t : ℝ => t ^ m) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have h1 := integrable_withDensity_iff_integrable_smul₀' (μ := (volume : Measure ℝ))
    (f := gaussianPDF 0 1) (measurable_gaussianPDF 0 1).aemeasurable
    (ae_of_all _ fun _ => gaussianPDF_lt_top) (g := fun t : ℝ => t ^ m)
  rw [h1]
  refine (integrable_pow_mul_gaussianPDFReal m).congr (ae_of_all _ fun t => ?_)
  simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]

/-- Second moment of a standard 1D Gaussian: `∫ t, t² ∂(gaussianReal 0 1) = 1`. -/
theorem integral_sq_gaussianReal :
    ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  have hmean := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
  simpa [hmean] using hvar

/-- **1D Gaussian Stein Moment Recurrence:** for every `m : ℕ`,
`∫ t, t^(m + 2) ∂(gaussianReal 0 1) = (m + 1) * ∫ t, t^m ∂(gaussianReal 0 1)`. -/
theorem integral_pow_add_two_gaussianReal (m : ℕ) :
    ∫ t : ℝ, t ^ (m + 2) ∂(gaussianReal 0 1) =
      ((m : ℝ) + 1) * ∫ t : ℝ, t ^ m ∂(gaussianReal 0 1) := by
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) := fun t => by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring_nf
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => x ^ (m + 1) * gaussianPDFReal 0 1 x)
        ((((m : ℝ) + 1) * t ^ m - t ^ (m + 2)) * gaussianPDFReal 0 1 t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m : ℝ) + 1) * t ^ m) t := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) t
    have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      simpa [neg_div] using (hp.neg.div_const 2)
    have h3 : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
      have hfun : gaussianPDFReal 0 1 =
          fun x : ℝ => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 2) := funext hpdf
      rw [hfun]
      convert (h2.exp.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) using 1
      dsimp only; ring
    convert h1.fun_mul h3 using 1
    ring
  have hf_int : Integrable (fun t : ℝ => t ^ (m + 1) * gaussianPDFReal 0 1 t) volume :=
    integrable_pow_mul_gaussianPDFReal (m + 1)
  have hf'_int : Integrable (fun t : ℝ =>
      (((m : ℝ) + 1) * t ^ m - t ^ (m + 2)) * gaussianPDFReal 0 1 t) volume := by
    have hsub : (fun t : ℝ => (((m : ℝ) + 1) * t ^ m - t ^ (m + 2)) * gaussianPDFReal 0 1 t) =
        fun t : ℝ => ((m : ℝ) + 1) * (t ^ m * gaussianPDFReal 0 1 t) -
          t ^ (m + 2) * gaussianPDFReal 0 1 t := by
      ext t; ring
    rw [hsub]
    exact ((integrable_pow_mul_gaussianPDFReal m).const_mul ((m : ℝ) + 1)).sub
      (integrable_pow_mul_gaussianPDFReal (m + 2))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hf_int
  have hsplit : ∫ t : ℝ, (((m : ℝ) + 1) * t ^ m - t ^ (m + 2)) * gaussianPDFReal 0 1 t =
      ((m : ℝ) + 1) * (∫ t : ℝ, t ^ m * gaussianPDFReal 0 1 t) -
        ∫ t : ℝ, t ^ (m + 2) * gaussianPDFReal 0 1 t := by
    have hfun : (fun t : ℝ => (((m : ℝ) + 1) * t ^ m - t ^ (m + 2)) * gaussianPDFReal 0 1 t) =
        fun t : ℝ => ((m : ℝ) + 1) * (t ^ m * gaussianPDFReal 0 1 t) -
          t ^ (m + 2) * gaussianPDFReal 0 1 t := by
      ext t; ring
    rw [hfun, integral_sub ((integrable_pow_mul_gaussianPDFReal m).const_mul ((m : ℝ) + 1))
      (integrable_pow_mul_gaussianPDFReal (m + 2)), integral_const_mul]
  have hconv : ∀ k : ℕ, ∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) =
      ∫ t : ℝ, t ^ k * gaussianPDFReal 0 1 t := fun k => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hconv (m + 2), hconv m]
  linarith

/-- Fourth moment of a standard 1D Gaussian: `∫ t, t⁴ ∂(gaussianReal 0 1) = 3`. -/
theorem integral_pow_four_gaussianReal :
    ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_pow_add_two_gaussianReal, integral_sq_gaussianReal]
  norm_num

/-- Sixth moment of a standard 1D Gaussian: `∫ t, t⁶ ∂(gaussianReal 0 1) = 15`. -/
theorem integral_pow_six_gaussianReal :
    ∫ t : ℝ, t ^ 6 ∂(gaussianReal 0 1) = 15 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, integral_pow_add_two_gaussianReal,
    integral_pow_four_gaussianReal]
  norm_num

/-! #### `d`-Dimensional Gaussian Norm Moments and Paley–Zygmund Lower Bound -/

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun x => g (f x)) μ :=
  (integrable_map_measure (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
    hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hg)

private lemma integrable_norm_pow_even_stdGaussian (m : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ (2 * m)) (stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hconst : (fun x : E => ‖x‖ ^ (2 * m)) = fun _ => (0 : ℝ) ^ (2 * m) := by
      ext x; rw [Subsingleton.elim x 0, norm_zero]
    rw [hconst]; exact integrable_const _
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hmp := measurePreserving_orthonormalBasis_stdGaussian b
    have hpi : Integrable (fun v : Fin d → ℝ => (∑ i : Fin d, v i ^ 2) ^ m)
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
      have hdom_int : Integrable (fun v : Fin d → ℝ => (d : ℝ) ^ m * ∑ i : Fin d, v i ^ (2 * m))
          (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
        (integrable_finsetSum Finset.univ fun i _ =>
          integrable_comp_mp (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
            (integrable_pow_gaussianReal (2 * m))).const_mul ((d : ℝ) ^ m)
      have hmeas : Measurable (fun v : Fin d → ℝ => (∑ i : Fin d, v i ^ 2) ^ m) :=
        (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2).pow_const
          m
      refine hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) m)]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => v i ^ 2)
        Finset.univ_nonempty
      have hsum_le : ∑ i : Fin d, v i ^ 2 ≤ (d : ℝ) * v i₀ ^ 2 := by
        calc
          ∑ i : Fin d, v i ^ 2 ≤ ∑ _i : Fin d, v i₀ ^ 2 :=
            Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
          _ = (d : ℝ) * v i₀ ^ 2 := by simp
      calc
        (∑ i : Fin d, v i ^ 2) ^ m ≤ ((d : ℝ) * v i₀ ^ 2) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum_le m
        _ = (d : ℝ) ^ m * v i₀ ^ (2 * m) := by rw [mul_pow, ← pow_mul]
        _ ≤ (d : ℝ) ^ m * ∑ i : Fin d, v i ^ (2 * m) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i : Fin d => v i ^ (2 * m))
              (fun i _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
              (Finset.mem_univ i₀))
            (by positivity)
    refine (integrable_comp_mp hmp hpi).congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hnorm : ‖x‖ ^ (2 * m) = (‖b.repr x‖ ^ 2) ^ m := by rw [b.repr.norm_map, pow_mul]
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]

/-- `x ↦ ‖x‖ ^ k` is integrable under `stdGaussian E` for every `k : ℕ`. -/
lemma integrable_norm_pow_stdGaussian (k : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ k) (stdGaussian E) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_norm_pow_even_stdGaussian k)).mono'
    (continuous_norm.pow k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) k)]
  rcases le_total ‖x‖ 1 with hle | hle
  · linarith [pow_le_one₀ (norm_nonneg x) hle (n := k), pow_nonneg (norm_nonneg x) (2 * k)]
  · linarith [pow_le_pow_right₀ hle (show k ≤ 2 * k by omega)]

/-- `x ↦ ‖x‖ ^ 2` is integrable under `stdGaussian E`. -/
lemma integrable_norm_sq_stdGaussian :
    Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  integrable_norm_pow_stdGaussian 2

/-- `x ↦ ‖x‖ ^ 4` is integrable under `stdGaussian E`. -/
lemma integrable_norm_pow_four_stdGaussian :
    Integrable (fun x : E => ‖x‖ ^ 4) (stdGaussian E) :=
  integrable_norm_pow_stdGaussian 4

/-- `x ↦ ‖x‖ ^ 6` is integrable under `stdGaussian E`. -/
lemma integrable_norm_pow_six_stdGaussian :
    Integrable (fun x : E => ‖x‖ ^ 6) (stdGaussian E) :=
  integrable_norm_pow_stdGaussian 6

/-- `x ↦ ‖x‖` is integrable under `stdGaussian E`. -/
lemma integrable_norm_stdGaussian :
    Integrable (fun x : E => ‖x‖) (stdGaussian E) := by
  simpa using integrable_norm_pow_stdGaussian (E := E) 1

/-- **Second Moment of Gaussian Norm:** `∫ ‖x‖² ∂stdGaussian E = finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  have hmp := measurePreserving_orthonormalBasis_stdGaussian b
  have hfun : (fun x : E => ‖x‖ ^ 2) = fun x : E =>
    ∑ i : Fin d, (WithLp.ofLp (b.repr x) i) ^ 2 := by
    ext x
    have hnorm : ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [b.repr.norm_map]
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hmeas_sum : Measurable (fun v : Fin d → ℝ => ∑ i : Fin d, v i ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2
  have heq : ∫ x : E, ∑ i : Fin d, WithLp.ofLp (b.repr x) i ^ 2 ∂stdGaussian E =
      ∫ v : Fin d → ℝ, ∑ i : Fin d, v i ^ 2 ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_sum.aestronglyMeasurable]
  rw [heq, integral_finsetSum Finset.univ fun i _ =>
    integrable_comp_mp (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
      (integrable_pow_gaussianReal 2)]
  have hterm : ∀ i : Fin d,
      ∫ v : Fin d → ℝ, v i ^ 2 ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) = 1 := fun i => by
    have hmp_i : MeasurePreserving (fun v : Fin d → ℝ => v i)
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
    have h2 : ∫ v : Fin d → ℝ, v i ^ 2 ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
        ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
      have h := integral_map (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1))
        (φ := fun v : Fin d → ℝ => v i) (f := fun t : ℝ => t ^ 2)
        (measurable_pi_apply i).aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [hmp_i.map_eq] at h
      exact h.symm
    rw [h2, integral_sq_gaussianReal]
  simp [hterm]

/-- **Fourth Moment of Gaussian Norm:** `∫ ‖x‖⁴ ∂stdGaussian E = d * (d + 2)`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ x : E, ‖x‖ ^ 4 ∂stdGaussian E =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
  let b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  have hmp := measurePreserving_orthonormalBasis_stdGaussian b
  have hfun : (fun x : E => ‖x‖ ^ 4) =
      fun x : E => (∑ i : Fin d, (WithLp.ofLp (b.repr x) i) ^ 2) ^ 2 := by
    ext x
    have hnorm : ‖x‖ ^ 4 = (‖b.repr x‖ ^ 2) ^ 2 := by rw [b.repr.norm_map]; ring
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hmeas_sq : Measurable (fun v : Fin d → ℝ => (∑ i : Fin d, v i ^ 2) ^ 2) :=
    (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2).pow_const 2
  have heq : ∫ x : E, (∑ i : Fin d, WithLp.ofLp (b.repr x) i ^ 2) ^ 2 ∂stdGaussian E =
      ∫ v : Fin d → ℝ, (∑ i : Fin d, v i ^ 2) ^ 2
        ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_sq.aestronglyMeasurable]
  rw [heq]
  have hexpand : ∀ v : Fin d → ℝ,
      (∑ i : Fin d, v i ^ 2) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, v i ^ 2 * v j ^ 2 := fun v => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  have hint_pair : ∀ i j : Fin d, Integrable (fun v : Fin d → ℝ => v i ^ 2 * v j ^ 2)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := fun i j => by
    have hi4 : Integrable (fun v : Fin d → ℝ => v i ^ 4)
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
      integrable_comp_mp (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
        (integrable_pow_gaussianReal 4)
    have hj4 : Integrable (fun v : Fin d → ℝ => v j ^ 4)
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
      integrable_comp_mp (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j)
        (integrable_pow_gaussianReal 4)
    have hsum_int : Integrable (fun v : Fin d → ℝ => v i ^ 4 + v j ^ 4)
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := hi4.add hj4
    refine hsum_int.mono'
      (((measurable_pi_apply i).pow_const 2).mul
        ((measurable_pi_apply j).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (v i ^ 2 - v j ^ 2)]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint_pair i j]
  have hinner_sum : ∀ i : Fin d,
      ∫ v : Fin d → ℝ, ∑ j : Fin d, v i ^ 2 * v j ^ 2
        ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) = (d : ℝ) + 2 := fun i => by
    rw [integral_finsetSum Finset.univ fun j _ => hint_pair i j]
    have hterm : ∀ j : Fin d,
        ∫ v : Fin d → ℝ, v i ^ 2 * v j ^ 2
          ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) = if j = i then 3 else 1 := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [ite_true]
        have hpow4 : (fun v : Fin d → ℝ => v j ^ 2 * v j ^ 2) = fun v => v j ^ 4 := by
          ext v; ring
        have hmp_j : MeasurePreserving (fun v : Fin d → ℝ => v j)
            (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (gaussianReal 0 1) :=
          measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
        have h2 : ∫ v : Fin d → ℝ, v j ^ 4 ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
            ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 := by
          have h := integral_map (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1))
            (φ := fun v : Fin d → ℝ => v j) (f := fun t : ℝ => t ^ 4)
            (measurable_pi_apply j).aemeasurable (continuous_pow 4).aestronglyMeasurable
          rw [hmp_j.map_eq] at h
          exact h.symm
        rw [hpow4, h2, integral_pow_four_gaussianReal]
      · simp only [hji, ite_false]
        let f : Fin d → ℝ → ℝ := fun k t => if k = i ∨ k = j then t ^ 2 else 1
        have hprod : (fun v : Fin d → ℝ => v i ^ 2 * v j ^ 2) =
            fun v => ∏ k : Fin d, f k (v k) := by
          ext v
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hji]⟩)]
          have hrest : ∏ k ∈ (Finset.univ \ {i}) \ {j}, f k (v k) = 1 :=
            Finset.prod_eq_one fun k hk => by
              simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
              simp [f, hk.1.2, hk.2]
          simp [f, hrest]
        rw [hprod, integral_fintype_prod_eq_prod]
        refine Finset.prod_eq_one fun k _ => ?_
        dsimp only [f]
        split_ifs
        · exact integral_sq_gaussianReal
        · simp
    simp_rw [hterm]
    have hsplit : ∑ x : Fin d, (if x = i then (3 : ℝ) else 1) =
        (∑ _x : Fin d, (1 : ℝ)) + (∑ x : Fin d, if x = i then (2 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> norm_num
    rw [hsplit]
    simp
  simp_rw [hinner_sum]
  simp
  ring

/-- **Sixth Moment of Gaussian Norm:** `∫ ‖x‖⁶ ∂stdGaussian E = d * (d + 2) * (d + 4)`. -/
theorem integral_norm_pow_six_stdGaussian :
    ∫ x : E, ‖x‖ ^ 6 ∂stdGaussian E =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        ((Module.finrank ℝ E : ℝ) + 4) := by
  set d := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hfun : (fun x : E => ‖x‖ ^ 6) = fun _ => (0 : ℝ) := by
      ext x; rw [Subsingleton.elim x 0, norm_zero]; norm_num
    rw [hfun, integral_zero, hd0]; norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
    have hmp := measurePreserving_orthonormalBasis_stdGaussian b
    have hfun : (fun x : E => ‖x‖ ^ 6) =
        fun x : E => (∑ i : Fin (n + 1), (WithLp.ofLp (b.repr x) i) ^ 2) ^ 3 := by
      ext x
      have hnorm : ‖x‖ ^ 6 = (‖b.repr x‖ ^ 2) ^ 3 := by rw [b.repr.norm_map]; ring
      rw [hnorm, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hfun]
    have hmeas6 : Measurable (fun v : Fin (n + 1) → ℝ => (∑ i : Fin (n + 1), v i ^ 2) ^ 3) :=
      (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2).pow_const 3
    have heq : ∫ x : E, (∑ i : Fin (n + 1), WithLp.ofLp (b.repr x) i ^ 2) ^ 3 ∂stdGaussian E =
        ∫ v : Fin (n + 1) → ℝ, (∑ i : Fin (n + 1), v i ^ 2) ^ 3
          ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas6.aestronglyMeasurable]
    rw [heq]
    have hint_tot : Integrable (fun v : Fin (n + 1) → ℝ => (∑ i : Fin (n + 1), v i ^ 2) ^ 3)
        (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) := by
      have h6 : Integrable (fun x : E => (∑ i : Fin (n + 1), WithLp.ofLp (b.repr x) i ^ 2) ^ 3)
          (stdGaussian E) := by
        rw [← hfun]; exact integrable_norm_pow_six_stdGaussian
      rw [← hmp.map_eq]
      exact (integrable_map_measure hmeas6.aestronglyMeasurable hmp.measurable.aemeasurable).mpr h6
    have hint_term : ∀ i : Fin (n + 1),
        Integrable (fun v : Fin (n + 1) → ℝ => v i ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2)
          (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) := fun i => by
      have hm : Measurable (fun v : Fin (n + 1) → ℝ =>
          v i ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2) :=
        ((measurable_pi_apply i).pow_const 2).mul
          ((Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).pow_const 2).pow_const 2)
      refine hint_tot.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      conv_rhs => rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)) (sq_nonneg _)
    have hexpand : ∀ v : Fin (n + 1) → ℝ,
        (∑ i : Fin (n + 1), v i ^ 2) ^ 3 =
          ∑ i : Fin (n + 1), v i ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2 := fun v => by
      rw [pow_succ', Finset.sum_mul]
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun i _ => hint_term i]
    have hsymm : ∀ i : Fin (n + 1),
        ∫ v : Fin (n + 1) → ℝ, v i ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2
          ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
        ∫ v : Fin (n + 1) → ℝ, v 0 ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2
          ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := fun i => by
      let σ := Equiv.swap (0 : Fin (n + 1)) i
      have hmp_s := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => gaussianReal 0 1) σ
      rw [← hmp_s.integral_comp (MeasurableEquiv.piCongrLeft _ σ).measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have hsum_eq : ∑ j : Fin (n + 1), v (σ j) ^ 2 = ∑ j : Fin (n + 1), v j ^ 2 :=
        Equiv.sum_comp σ (fun j => v j ^ 2)
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ v i) ^ 2 *
          (∑ j : Fin (n + 1),
            (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ v j) ^ 2) ^ 2 = _
      have happ : ∀ j : Fin (n + 1),
          MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ v j = v (σ j) := fun j => by
        simpa [MeasurableEquiv.coe_piCongrLeft, σ] using
          Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + 1) => ℝ) σ v (σ j)
      simp_rw [happ, hsum_eq]
      simp [σ]
    have h0_val :
        ∫ v : Fin (n + 1) → ℝ, v 0 ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2
          ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
        ((n : ℝ) + 3) * ((n : ℝ) + 5) := by
      let μn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp_e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
      set S : (Fin n → ℝ) → ℝ := fun w => ∑ k : Fin n, w k ^ 2
      have hpull : ∫ v : Fin (n + 1) → ℝ, v 0 ^ 2 * (∑ j : Fin (n + 1), v j ^ 2) ^ 2
            ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
          ∫ p : ℝ × (Fin n → ℝ), p.1 ^ 2 * (p.1 ^ 2 + S p.2) ^ 2
            ∂((gaussianReal 0 1).prod μn) := by
        rw [← hmp_e.integral_comp e.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only [S]
        rw [Fin.sum_univ_succ]; rfl
      rw [hpull]
      have hmp_n := measurePreserving_ofLp_stdGaussian n
      have hS_norm : ∀ x : EuclideanSpace ℝ (Fin n), S x.ofLp = ‖x‖ ^ 2 := fun x => by
        rw [EuclideanSpace.norm_sq_eq]; simp [S, Real.norm_eq_abs, sq_abs]
      have hS1_int : Integrable S μn := by
        dsimp only [μn]; rw [← hmp_n.map_eq]
        refine (integrable_map_measure
          (Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).pow_const 2).aestronglyMeasurable
          hmp_n.measurable.aemeasurable).mpr ?_
        exact integrable_norm_sq_stdGaussian.congr (ae_of_all _ fun x => (hS_norm x).symm)
      have hS2_int : Integrable (fun w => S w ^ 2) μn := by
        dsimp only [μn]; rw [← hmp_n.map_eq]
        refine (integrable_map_measure
          ((Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).pow_const 2).pow_const 2).aestronglyMeasurable
          hmp_n.measurable.aemeasurable).mpr ?_
        exact integrable_norm_pow_four_stdGaussian.congr (ae_of_all _ fun x => by
          change ‖x‖ ^ 4 = S x.ofLp ^ 2; rw [hS_norm]; ring)
      have hS1_val : ∫ w, S w ∂μn = (n : ℝ) := by
        dsimp only [μn]; rw [← hmp_n.map_eq, integral_map hmp_n.measurable.aemeasurable
          (Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).pow_const 2).aestronglyMeasurable]
        rw [show (fun x : EuclideanSpace ℝ (Fin n) => S x.ofLp) = fun x => ‖x‖ ^ 2 from
          funext hS_norm]
        simpa using integral_norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin n))
      have hS2_val : ∫ w, S w ^ 2 ∂μn = (n : ℝ) * ((n : ℝ) + 2) := by
        dsimp only [μn]; rw [← hmp_n.map_eq, integral_map hmp_n.measurable.aemeasurable
          ((Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).pow_const 2).pow_const 2).aestronglyMeasurable]
        have h4 : (fun x : EuclideanSpace ℝ (Fin n) => S x.ofLp ^ 2) = fun x => ‖x‖ ^ 4 := by
          ext x; rw [hS_norm]; ring
        rw [h4]
        simpa using integral_norm_pow_four_stdGaussian (E := EuclideanSpace ℝ (Fin n))
      have hexp : (fun p : ℝ × (Fin n → ℝ) => p.1 ^ 2 * (p.1 ^ 2 + S p.2) ^ 2) =
          fun p => (p.1 ^ 6 * (1 : ℝ)) + 2 * (p.1 ^ 4 * S p.2) + (p.1 ^ 2 * S p.2 ^ 2) := by
        ext p; ring
      have ht6 : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 ^ 6 * (1 : ℝ))
          ((gaussianReal 0 1).prod μn) :=
        (integrable_pow_gaussianReal 6).mul_prod (integrable_const (1 : ℝ))
      have ht4 : Integrable (fun p : ℝ × (Fin n → ℝ) => 2 * (p.1 ^ 4 * S p.2))
          ((gaussianReal 0 1).prod μn) :=
        ((integrable_pow_gaussianReal 4).mul_prod hS1_int).const_mul 2
      have ht2 : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 ^ 2 * S p.2 ^ 2)
          ((gaussianReal 0 1).prod μn) :=
        (integrable_pow_gaussianReal 2).mul_prod hS2_int
      rw [hexp,
        integral_add (f := fun p : ℝ × (Fin n → ℝ) => p.1 ^ 6 * (1 : ℝ) + 2 * (p.1 ^ 4 * S p.2))
          (g := fun p => p.1 ^ 2 * S p.2 ^ 2) (ht6.add ht4) ht2,
        integral_add (f := fun p : ℝ × (Fin n → ℝ) => p.1 ^ 6 * (1 : ℝ))
          (g := fun p => 2 * (p.1 ^ 4 * S p.2)) ht6 ht4,
        integral_const_mul,
        integral_prod_mul (f := fun t : ℝ => t ^ 6) (g := fun _ : Fin n → ℝ => (1 : ℝ)),
        integral_prod_mul (f := fun t : ℝ => t ^ 4) (g := S),
        integral_prod_mul (f := fun t : ℝ => t ^ 2) (g := fun w => S w ^ 2),
        integral_pow_six_gaussianReal, integral_pow_four_gaussianReal, integral_sq_gaussianReal,
        integral_const, probReal_univ, one_smul, hS1_val, hS2_val]
      ring
    simp_rw [hsymm, h0_val]
    have hd_cast : (d : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd_cast]
    push_cast; ring

/-- Upper bound on the expected Euclidean norm of a standard Gaussian:
`∫ ‖x‖ ∂stdGaussian E ≤ √(finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le_sqrt :
    ∫ x : E, ‖x‖ ∂stdGaussian E ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := by
  have hjensen : (∫ x : E, ‖x‖ ∂stdGaussian E) ^ 2 ≤ ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E := by
    have h := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun x => norm_nonneg x) integrable_norm_stdGaussian
      (show Integrable ((fun t : ℝ => t ^ 2) ∘ fun x : E => ‖x‖) (stdGaussian E) from
        integrable_norm_sq_stdGaussian)
    simpa [Function.comp_def] using h
  rw [integral_norm_sq_stdGaussian] at hjensen
  exact Real.le_sqrt_of_sq_le hjensen

/-- Tight lower bound on the expected Euclidean norm of a standard Gaussian:
`d / √(d + 2) ≤ ∫ ‖x‖ ∂stdGaussian E`. -/
theorem div_sqrt_le_integral_norm_stdGaussian :
    (Module.finrank ℝ E : ℝ) / Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) ≤
      ∫ x : E, ‖x‖ ∂stdGaussian E := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  set c : ℝ := Real.sqrt (d + 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = d + 2 := Real.sq_sqrt (by linarith)
  -- Pointwise algebraic inequality: `3 c² t² ≤ 2 c³ t + t⁴` for `t ≥ 0, c > 0`.
  have hpt : ∀ x : E, 3 * c ^ 2 * ‖x‖ ^ 2 ≤ 2 * c ^ 3 * ‖x‖ + ‖x‖ ^ 4 := fun x => by
    have hfac : 2 * c ^ 3 * ‖x‖ + ‖x‖ ^ 4 - 3 * c ^ 2 * ‖x‖ ^ 2 =
        ‖x‖ * (‖x‖ - c) ^ 2 * (‖x‖ + 2 * c) := by ring
    have hnn : 0 ≤ ‖x‖ * (‖x‖ - c) ^ 2 * (‖x‖ + 2 * c) := by
      have h1 : 0 ≤ ‖x‖ := norm_nonneg x
      have h2 : 0 ≤ (‖x‖ - c) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ ‖x‖ + 2 * c := by linarith
      positivity
    linarith
  have hint_lhs : Integrable (fun x : E => 3 * c ^ 2 * ‖x‖ ^ 2) (stdGaussian E) :=
    integrable_norm_sq_stdGaussian.const_mul (3 * c ^ 2)
  have hint_rhs : Integrable (fun x : E => 2 * c ^ 3 * ‖x‖ + ‖x‖ ^ 4) (stdGaussian E) :=
    (integrable_norm_stdGaussian.const_mul (2 * c ^ 3)).add integrable_norm_pow_four_stdGaussian
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add (integrable_norm_stdGaussian.const_mul (2 * c ^ 3))
    integrable_norm_pow_four_stdGaussian, integral_const_mul,
    integral_norm_sq_stdGaussian, integral_norm_pow_four_stdGaussian] at hint_le
  have hmul : d ≤ c * ∫ x : E, ‖x‖ ∂stdGaussian E := by
    have h1 : 2 * c ^ 2 * d ≤ 2 * c ^ 2 * (c * ∫ x : E, ‖x‖ ∂stdGaussian E) := by
      have hc3 : c ^ 3 = c ^ 2 * c := by ring
      rw [hc3] at hint_le
      nlinarith [hc_sq]
    have hpos2 : 0 < 2 * c ^ 2 := by positivity
    nlinarith
  exact (div_le_iff₀ hc_pos).mpr (by linarith)

/-- The lower radial tail bound from the first two moments of `‖x‖²` and Cantelli's inequality.
In dimension `d`, the probability of `‖x‖² ≥ d - a` is at least `a² / (a² + 2d)`. -/
theorem le_stdGaussian_norm_sq_ge_finrank_sub {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ 2 / (a ^ 2 + 2 * Module.finrank ℝ E)) ≤
      stdGaussian E {x : E | (Module.finrank ℝ E : ℝ) - a ≤ ‖x‖ ^ 2} := by
  let d : ℝ := Module.finrank ℝ E
  let γ := stdGaussian E
  let A := {x : E | d - a ≤ ‖x‖ ^ 2}
  let b := 2 * d / a
  let C := (a + b) ^ 2
  have hb : 0 ≤ b := by dsimp only [b, d]; positivity
  have hC : 0 < C := sq_pos_of_pos (ha.trans_le (le_add_of_nonneg_right hb))
  have hAm : MeasurableSet A := measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  have hfun : (fun x : E => (‖x‖ ^ 2 - (d + b)) ^ 2) =
      fun x => ‖x‖ ^ 4 + (-2 * (d + b)) * ‖x‖ ^ 2 + (d + b) ^ 2 := by ext x; ring
  have h4 : Integrable (fun x : E => ‖x‖ ^ 4) γ := integrable_norm_pow_four_stdGaussian
  have h2 := integrable_norm_sq_stdGaussian (E := E) |>.const_mul (-2 * (d + b))
  have hconst : Integrable (fun _ : E => (d + b) ^ 2) γ := integrable_const _
  have hint : Integrable (fun x : E => (‖x‖ ^ 2 - (d + b)) ^ 2) γ := by
    rw [hfun]
    exact (h4.add h2).add hconst
  have hI : ∫ x : E, (‖x‖ ^ 2 - (d + b)) ^ 2 ∂γ = 2 * d + b ^ 2 := by
    rw [hfun, integral_add (f := fun x : E => ‖x‖ ^ 4 + -2 * (d + b) * ‖x‖ ^ 2)
      (g := fun _ => (d + b) ^ 2) (h4.add h2) hconst,
      integral_add (f := fun x : E => ‖x‖ ^ 4) (g := fun x => -2 * (d + b) * ‖x‖ ^ 2)
        h4 h2, integral_const_mul,
      integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian, integral_const]
    simp only [probReal_univ, one_smul]
    change d * (d + 2) + (-2 * (d + b)) * d + (d + b) ^ 2 = 2 * d + b ^ 2
    ring
  have hpt (x : E) (hx : x ∈ Aᶜ) : C ≤ (‖x‖ ^ 2 - (d + b)) ^ 2 := by
    have hx' : ‖x‖ ^ 2 < d - a := not_le.mp hx
    dsimp only [C]
    rw [← neg_sub, neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hbound : γ.real Aᶜ * C ≤ 2 * d + b ^ 2 := by
    calc
      _ = ∫ _ : E in Aᶜ, C ∂γ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x : E in Aᶜ, (‖x‖ ^ 2 - (d + b)) ^ 2 ∂γ :=
        setIntegral_mono_on (integrable_const C).integrableOn hint.integrableOn hAm.compl hpt
      _ ≤ ∫ x : E, (‖x‖ ^ 2 - (d + b)) ^ 2 ∂γ :=
        setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)
      _ = _ := hI
  have hden : 0 < a ^ 2 + 2 * d := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hratio : 2 * d + b ^ 2 = (2 * d / (a ^ 2 + 2 * d)) * C := by
    dsimp only [b, C]
    field_simp [ha.ne', hden.ne']
  have hcomp : γ.real Aᶜ ≤ 2 * d / (a ^ 2 + 2 * d) :=
    (mul_le_mul_iff_left₀ hC).mp (hbound.trans_eq hratio)
  have hsum : γ.real A + γ.real Aᶜ = 1 := by rw [measureReal_add_measureReal_compl hAm,
    probReal_univ]
  have hresult : a ^ 2 / (a ^ 2 + 2 * d) ≤ γ.real A := by
    have h : a ^ 2 / (a ^ 2 + 2 * d) + 2 * d / (a ^ 2 + 2 * d) = 1 := by
      rw [← add_div, div_self hden.ne']
    linarith
  exact (ENNReal.ofReal_le_ofReal hresult).trans (ENNReal.ofReal_toReal (measure_ne_top γ _)).le

/-- At least `d / (d + 8)` of the Gaussian mass lies at radius `√(d / 2)` or greater. -/
theorem stdGaussian_norm_ge_sqrt_half_dim_le [Nontrivial E] :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E + 8)) ≤
      stdGaussian E {x : E | Real.sqrt ((Module.finrank ℝ E : ℝ) / 2) ≤ ‖x‖} := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have h := le_stdGaussian_norm_sq_ge_finrank_sub (E := E) (half_pos hd)
  change ENNReal.ofReal ((d / 2) ^ 2 / ((d / 2) ^ 2 + 2 * d)) ≤
    stdGaussian E {x : E | d - d / 2 ≤ ‖x‖ ^ 2} at h
  have hcoef : (d / 2) ^ 2 / ((d / 2) ^ 2 + 2 * d) = d / (d + 8) := by
    field_simp [hd.ne', show d + 8 ≠ 0 by positivity,
      show (d / 2) ^ 2 + 2 * d ≠ 0 by positivity]
    ring
  rw [hcoef, show d - d / 2 = d / 2 by ring] at h
  simpa only [Real.sqrt_le_left (norm_nonneg _)] using h

/-- In every positive dimension, the Gaussian mass at radius `√(d / 2)` or greater is at least
`1 / 9`. -/
theorem stdGaussian_norm_ge_sqrt_half_dim [Nontrivial E] :
    ENNReal.ofReal (1 / 9 : ℝ) ≤
      stdGaussian E {x : E | Real.sqrt ((Module.finrank ℝ E : ℝ) / 2) ≤ ‖x‖} := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (stdGaussian_norm_ge_sqrt_half_dim_le (E := E))
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.mpr Module.finrank_pos
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-! #### Gaussian Width and Exact Proportionality to Mean Width -/

/-- **Gaussian width** of a convex body `K : ConvexBody E`:
$$w_G(K) := \int_E h_K(x)\,d\gamma_d(x).$$ -/
@[expose]
noncomputable def gaussianWidth (K : ConvexBody E) : ℝ :=
  ∫ x : E, supportFn K x ∂stdGaussian E

/-- `supportFn K` is integrable with respect to `stdGaussian E`. -/
lemma integrable_supportFn_stdGaussian (K : ConvexBody E) :
    Integrable (fun x : E => supportFn K x) (stdGaussian E) := by
  obtain ⟨R, hKR⟩ := K.isBounded.subset_closedBall (0 : E)
  set M := max R 0
  have hM_nn : 0 ≤ M := le_max_right R 0
  refine (integrable_norm_stdGaussian.const_mul M).mono'
    (continuous_supportFn K).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hupper : ∀ (v : E), ∀ y ∈ (K : Set E), ⟪y, v⟫ ≤ M * ‖v‖ := fun v y hy => by
    have hyM : ‖y‖ ≤ M := (mem_closedBall_zero_iff.mp (hKR hy)).trans (le_max_left R 0)
    exact (real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hyM (norm_nonneg v))
  have h1 : supportFn K x ≤ M * ‖x‖ := supportFn_le_iff.mpr (hupper x)
  obtain ⟨y₀, hy₀⟩ := K.nonempty
  have h2 : -(M * ‖x‖) ≤ supportFn K x := by
    have hneg : ⟪y₀, -x⟫ ≤ M * ‖-x‖ := hupper (-x) y₀ hy₀
    rw [inner_neg_right, norm_neg] at hneg
    linarith [inner_le_supportFn hy₀ x]
  exact ⟨h2, h1⟩

/-- **Polar Factorization of Homogeneous Gaussian Integrals:**
for every function `f : E → ℝ` positively homogeneous of degree `k : ℕ`
(`f (t • x) = t ^ k * f x` for `t ≥ 0`), in dimension `d ≥ 1`:
$$\int_E f(x)\,d\gamma_d(x)
  = \left(\int_E \|x\|^k\,d\gamma_d(x)\right) \int_{S^{d-1}} f(u)\,d\sigma_d(u).$$ -/
theorem integral_homog_stdGaussian [Nontrivial E] {k : ℕ} {f : E → ℝ}
    (hf_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x : E, f (t • x) = t ^ k * f x) :
    ∫ x : E, f x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ^ k ∂stdGaussian E) *
        ∫ u : sphere (0 : E) 1, f u.1 ∂(sphereProb (volume : Measure E)) := by
  have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := E)
  have hzero : stdGaussian E ({0} : Set E) = 0 := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  have hmp_val : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
      ((stdGaussian E).comap (Subtype.val : ({0}ᶜ : Set E) → E))
      ((stdGaussian E).restrict ({0}ᶜ : Set E)) := by
    refine ⟨continuous_subtype_val.measurable, ?_⟩
    ext t ht
    rw [Measure.map_apply continuous_subtype_val.measurable ht, Measure.restrict_apply ht,
      Measure.comap_apply _ Subtype.val_injective (fun u hu => hemb.measurableSet_image.mpr hu) _
        (ht.preimage continuous_subtype_val.measurable)]
    congr 1; ext y; simp [and_comm]
  have hpull : ∀ g : E → ℝ,
      ∫ x : E, g x ∂stdGaussian E =
        ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), g ((p.2 : ℝ) • p.1.1)
          ∂((sphereProb (volume : Measure E)).prod (stdGaussianRadial E)) := fun g => by
    have hres_eq : (stdGaussian E).restrict ({0}ᶜ : Set E) = stdGaussian E :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hzero)
    have h1 : ∫ x : E, g x ∂stdGaussian E =
        ∫ x : E, g x ∂((stdGaussian E).restrict ({0}ᶜ : Set E)) := by
      rw [hres_eq]
    rw [h1, ← hmp_val.integral_comp hemb g]
    have h2 := hmp.integral_comp (homeomorphUnitSphereProd E).toMeasurableEquiv.measurableEmbedding
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g ((p.2 : ℝ) • p.1.1))
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun ⟨x, hx⟩ => ?_)
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : x ≠ 0 := hx
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  have hf_eq : ∫ x : E, f x ∂stdGaussian E =
      ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f p.1.1 * (p.2 : ℝ) ^ k
        ∂((sphereProb (volume : Measure E)).prod (stdGaussianRadial E)) := by
    rw [hpull f]
    refine integral_congr_ae (ae_of_all _ fun ⟨u, r⟩ => ?_)
    dsimp only
    rw [hf_hom (r : ℝ) r.2.out.le u.1, mul_comm]
  have hN_eq : ∫ x : E, ‖x‖ ^ k ∂stdGaussian E =
      ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ k ∂stdGaussianRadial E := by
    rw [hpull (fun x => ‖x‖ ^ k)]
    have hfun : (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => ‖(p.2 : ℝ) • p.1.1‖ ^ k) =
        fun p => (1 : ℝ) * (p.2 : ℝ) ^ k := by
      ext ⟨u, r⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2.out, mem_sphere_zero_iff_norm.mp u.2,
        mul_one, one_mul]
    rw [hfun, integral_prod_mul (f := fun _ : sphere (0 : E) 1 => (1 : ℝ))
      (g := fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k)]
    simp
  rw [hf_eq, hN_eq, mul_comm]
  exact integral_prod_mul (μ := sphereProb (volume : Measure E))
    (ν := stdGaussianRadial E) (f := fun u : sphere (0 : E) 1 => f u.1)
    (g := fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k)

/-- **Exact Proportionality of Gaussian Width and Mean Width:**
for every `K : ConvexBody E` in dimension `d ≥ 1`,
$$w_G(K) = \left(\int_E \|x\|\,d\gamma_d(x)\right) \cdot w(K).$$ -/
theorem gaussianWidth_eq_integral_norm_mul_meanWidth [Nontrivial E] (K : ConvexBody E) :
    gaussianWidth K = (∫ x : E, ‖x‖ ∂stdGaussian E) * meanWidth K := by
  simpa [gaussianWidth, meanWidth, pow_one] using
    integral_homog_stdGaussian (k := 1) (f := supportFn K)
      (fun t ht x => by simpa [pow_one] using supportFn_smul K ht x)

end PolarAndMoments

end

end ConvexGeom
