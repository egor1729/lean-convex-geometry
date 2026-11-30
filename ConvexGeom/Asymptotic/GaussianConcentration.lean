/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Asymptotic.GaussianMeasure
public import ConvexGeom.Volume.BrunnMinkowski

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Gaussian and Spherical Concentration of Measure

This module derives Gaussian enlargement and Lipschitz concentration (around both mean and median)
via Prékopa–Leindler, and transfers them via polar factorization to spherical concentration of
measure on the Euclidean unit sphere.

## Main statements

* `ConvexGeom.gaussian_enlargement_two_sets`, `ConvexGeom.gaussian_enlargement_thickening`:
  Maurey–Prékopa–Leindler Gaussian enlargement inequalities.
* `ConvexGeom.gaussian_lipschitz_mgf_le`, `ConvexGeom.gaussian_lipschitz_upper_tail`,
  `ConvexGeom.gaussian_lipschitz_concentration_mean`,
  `ConvexGeom.gaussian_lipschitz_concentration_median`: sub-Gaussian MGF and Lipschitz
  concentration bounds under `ProbabilityTheory.stdGaussian E`.
* `ConvexGeom.spherical_enlargement_two_sets`, `ConvexGeom.spherical_enlargement_thickening`,
  `ConvexGeom.spherical_lipschitz_concentration_median`: spherical enlargement and Lipschitz
  concentration on `Metric.sphere 0 1`.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 7–8.
* [M. Ledoux, *The Concentration of Measure Phenomenon*][ledoux2001].
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Gaussian Enlargement and Lipschitz Concentration via Prékopa–Leindler -/

section GaussianConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Enlargement Inequality (Two-Set Form, Maurey / Ball Lecture 7):**
if measurable sets `A, B ⊆ E` satisfy `t ≤ ‖x - y‖` for all `x ∈ A` and `y ∈ B` (with `t ≥ 0`),
then
$$\gamma_d(A)\,\gamma_d(B) \le e^{-t^2 / 4}.$$ -/
theorem gaussian_enlargement_two_sets {A B : Set E} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {t : ℝ} (ht : 0 ≤ t) (hdist : ∀ x ∈ A, ∀ y ∈ B, t ≤ ‖x - y‖) :
    stdGaussian E A * stdGaussian E B ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 4)) := by
  let f : E → ℝ≥0∞ := A.indicator (fun x => ENNReal.ofReal (stdGaussianDensity x))
  let g : E → ℝ≥0∞ := B.indicator (fun y => ENNReal.ofReal (stdGaussianDensity y))
  let h : E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-(t ^ 2) / 8) * stdGaussianDensity z)
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity).indicator hAm
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity).indicator hBm
  have hh : Measurable h :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul continuous_stdGaussianDensity).measurable
  have hcond : ∀ x y : E,
      f x ^ (1 - (1 / 2 : ℝ)) * g y ^ (1 / 2 : ℝ) ≤
        h ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := by
    intro x y
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · simp only [f, g, h, indicator_of_mem hx, indicator_of_mem hy]
        rw [ENNReal.ofReal_rpow_of_nonneg (stdGaussianDensity_nonneg x) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (stdGaussianDensity_nonneg y) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (stdGaussianDensity_nonneg x) _)]
        apply ENNReal.ofReal_le_ofReal
        have hpara : ‖x‖ ^ 2 + ‖y‖ ^ 2 =
            2 * ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
          have h1 := parallelogram_law_with_norm ℝ x y
          have hmid : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
            rw [smul_add, smul_smul, smul_smul]; norm_num
          rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
          nlinarith
        have htsq : t ^ 2 ≤ ‖x - y‖ ^ 2 :=
          pow_le_pow_left₀ ht (hdist x hx y hy) 2
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        unfold stdGaussianDensity
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          ← Real.rpow_mul h2pi_pos.le,
          ← Real.exp_mul, ← Real.exp_mul]
        have hcoef : (2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
            (2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) =
            (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
          rw [← Real.rpow_add h2pi_pos]; congr 1; ring
        have hexp_le : Real.exp (-(‖x‖ ^ 2) / 2 * (1 / 2)) * Real.exp (-(‖y‖ ^ 2) / 2 * (1 / 2)) ≤
            Real.exp (-(t ^ 2) / 8) *
              Real.exp (-(‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        calc
          ((2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
              Real.exp (-(‖x‖ ^ 2) / 2 * (1 / 2))) *
            ((2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
              Real.exp (-(‖y‖ ^ 2) / 2 * (1 / 2)))
            = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                (Real.exp (-(‖x‖ ^ 2) / 2 * (1 / 2)) * Real.exp (-(‖y‖ ^ 2) / 2 * (1 / 2))) := by
              rw [← hcoef]; ring
          _ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                (Real.exp (-(t ^ 2) / 8) *
                  Real.exp (-(‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2) / 2)) := by
              gcongr
          _ = Real.exp (-(t ^ 2) / 8) *
                ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                  Real.exp (-(‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2) / 2)) := by ring
      · simp [g, indicator_of_notMem hy]
    · simp [f, indicator_of_notMem hx]
  have hpl := prekopa_leindler (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hf hg hh hcond
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hpl
  have hIf : ∫⁻ x, f x = stdGaussian E A := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ hAm, ← lintegral_indicator hAm]
  have hIg : ∫⁻ y, g y = stdGaussian E B := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ hBm, ← lintegral_indicator hBm]
  have hIh : ∫⁻ z, h z = ENNReal.ofReal (Real.exp (-(t ^ 2) / 8)) := by
    have hfun : h = fun z => ENNReal.ofReal (Real.exp (-(t ^ 2) / 8)) *
        ENNReal.ofReal (stdGaussianDensity z) := by
      ext z; dsimp only [h]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hm : Measurable (fun z : E => ENNReal.ofReal (stdGaussianDensity z)) :=
      ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
    rw [hfun]
    dsimp only
    rw [lintegral_const_mul _ hm, lintegral_stdGaussianDensity_eq_one, mul_one]
  rw [hIf, hIg, hIh] at hpl
  -- Square both sides: `(a^(1/2) * b^(1/2))^2 = a * b`.
  have hsq := ENNReal.rpow_le_rpow hpl (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.exp_mul] at hsq
  simpa [show -(t ^ 2) / 8 * 2 = -(t ^ 2) / 4 by ring] using hsq

/-- **Gaussian Enlargement Inequality (Metric Thickening Form):**
for any measurable `A ⊆ E` and `t > 0`,
$$\gamma_d(A)\,\gamma_d\bigl((\mathrm{thickening}\;t\;A)^c\bigr) \le e^{-t^2 / 4}.$$ -/
theorem gaussian_enlargement_thickening {A : Set E} (hAm : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    stdGaussian E A * stdGaussian E (Metric.thickening t A)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 4)) := by
  refine gaussian_enlargement_two_sets hAm Metric.isOpen_thickening.measurableSet.compl ht.le
    fun x hx y hy => ?_
  by_contra hlt
  push Not at hlt
  have hmem : y ∈ Metric.thickening t A := by
    rw [Metric.mem_thickening_iff]
    exact ⟨x, hx, by simpa [dist_eq_norm, norm_sub_rev] using hlt⟩
  exact hy hmem

/-- Exponential integrability of any Lipschitz function under `stdGaussian E`. -/
lemma integrable_exp_lipschitz_stdGaussian {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (a : ℝ) :
    Integrable (fun x : E => Real.exp (a * f x)) (stdGaussian E) := by
  rw [integrable_stdGaussian_iff]
  have hmeas : AEStronglyMeasurable (fun x : E =>
    stdGaussianDensity x • Real.exp (a * f x)) volume :=
    (continuous_stdGaussianDensity.mul
      (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).aestronglyMeasurable
  set c : ℝ := |a| * (L : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  -- Dominate `stdGaussianDensity x * exp (a * f x)` by `C * stdGaussianDensity ((1/√2) • x)`.
  have hbase : Integrable (fun x : E => stdGaussianDensity ((1 / Real.sqrt 2 : ℝ) • x)) volume := by
    have h1 : Integrable (stdGaussianDensity : E → ℝ) volume := by
      have h := integrable_stdGaussian_iff.mp (integrable_const (1 : ℝ) (μ := stdGaussian E))
      simpa using h
    have hpos : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    simpa [smul_eq_mul] using h1.comp_smul hpos
  refine (hbase.const_mul (Real.exp (|a| * |f 0| + c ^ 2))).mono' hmeas (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (stdGaussianDensity_nonneg x) (Real.exp_pos _).le)]
  have hf_bd : a * f x ≤ |a| * |f 0| + c * ‖x‖ := by
    have hlip : |f x - f 0| ≤ (L : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul x 0
    have hfx : |f x| ≤ |f 0| + (L : ℝ) * ‖x‖ := by
      have := abs_sub_abs_le_abs_sub (f x) (f 0)
      linarith
    calc
      a * f x ≤ |a * f x| := le_abs_self _
      _ = |a| * |f x| := abs_mul a (f x)
      _ ≤ |a| * (|f 0| + (L : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hfx (abs_nonneg a)
      _ = |a| * |f 0| + c * ‖x‖ := by dsimp only [c]; ring
  have hquad : c * ‖x‖ - ‖x‖ ^ 2 / 2 ≤ c ^ 2 - ‖x‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖x‖ / 2 - c)]
  have hnorm_scale : ‖(1 / Real.sqrt 2 : ℝ) • x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
      mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  unfold stdGaussianDensity
  rw [hnorm_scale]
  have h2pi_nn : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  calc
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2) * Real.exp (a * f x)
      = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (a * f x - ‖x‖ ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (|a| * |f 0| + c ^ 2 - ‖x‖ ^ 2 / 4) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h2pi_nn
    _ = Real.exp (|a| * |f 0| + c ^ 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / 2)) := by
        rw [show Real.exp (|a| * |f 0| + c ^ 2 - ‖x‖ ^ 2 / 4) =
          Real.exp (|a| * |f 0| + c ^ 2) * Real.exp (-(‖x‖ ^ 2 / 2) / 2) by
            rw [← Real.exp_add]; congr 1; ring]
        ring

/-- Any Lipschitz function on `E` is integrable with respect to `stdGaussian E`. -/
lemma integrable_lipschitz_stdGaussian {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    Integrable f (stdGaussian E) := by
  refine ((integrable_const |f 0|).add (integrable_norm_stdGaussian.const_mul (L : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hlip : |f x - f 0| ≤ (L : ℝ) * ‖x‖ := by
    simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul x 0
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

/-- **Gaussian Sub-Gaussian MGF Bound (Maurey / Bobkov–Ledoux via Prékopa–Leindler):**
for any `L`-Lipschitz `f : E → ℝ` and any `s : ℝ`,
$$\int_E e^{s (f(x) - \mathbb{E}[f])}\,d\gamma_d(x) \le e^{s^2 L^2}.$$ -/
theorem gaussian_lipschitz_mgf_le {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (s : ℝ) :
    ∫ x : E, Real.exp (s * (f x - ∫ y : E, f y ∂stdGaussian E)) ∂stdGaussian E ≤
      Real.exp (s ^ 2 * (L : ℝ) ^ 2) := by
  let F : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * f x) * stdGaussianDensity x)
  let G : E → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-s * f y) * stdGaussianDensity y)
  let H : E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2 / 2) * stdGaussianDensity z)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp
      (continuous_const.mul hf.continuous)).mul continuous_stdGaussianDensity).measurable
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp
      (continuous_const.mul hf.continuous)).mul continuous_stdGaussianDensity).measurable
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    (continuous_const.mul continuous_stdGaussianDensity).measurable
  have hcond : ∀ x y : E,
      F x ^ (1 - (1 / 2 : ℝ)) * G y ^ (1 / 2 : ℝ) ≤
        H ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := by
    intro x y
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    dsimp only [F, G, H]
    rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (stdGaussianDensity_nonneg x)) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (stdGaussianDensity_nonneg y)) (by norm_num),
      ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (stdGaussianDensity_nonneg x)) _)]
    apply ENNReal.ofReal_le_ofReal
    have hpara : ‖x‖ ^ 2 + ‖y‖ ^ 2 =
        2 * ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
      have h1 := parallelogram_law_with_norm ℝ x y
      have hmid : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
        rw [smul_add, smul_smul, smul_smul]; norm_num
      rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith
    have hlip : s * (f x - f y) ≤ |s| * (L : ℝ) * ‖x - y‖ := by
      have h1 : |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := by
        simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul x y
      calc
        s * (f x - f y) ≤ |s * (f x - f y)| := le_abs_self _
        _ = |s| * |f x - f y| := abs_mul _ _
        _ ≤ |s| * ((L : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
        _ = |s| * (L : ℝ) * ‖x - y‖ := by ring
    have hcomp_sq : |s| * (L : ℝ) * ‖x - y‖ / 2 - ‖x - y‖ ^ 2 / 8 ≤ s ^ 2 * (L : ℝ) ^ 2 / 2 := by
      have hsq : 0 ≤ (‖x - y‖ - 2 * |s| * (L : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [sq_abs s]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    unfold stdGaussianDensity
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
      Real.mul_rpow (Real.exp_pos _).le (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul h2pi_pos.le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
    have hcoef : (2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
        (2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      rw [← Real.rpow_add h2pi_pos]; congr 1; ring
    have hrearr :
        (Real.exp (s * f x * (1 / 2)) *
            ((2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
              Real.exp (-(‖x‖ ^ 2) / 2 * (1 / 2)))) *
          (Real.exp (-s * f y * (1 / 2)) *
            ((2 * Real.pi) ^ ((-(Module.finrank ℝ E : ℝ) / 2) * (1 / 2)) *
              Real.exp (-(‖y‖ ^ 2) / 2 * (1 / 2)))) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (s * (f x - f y) / 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) := by
      rw [← hcoef]
      have hexp : Real.exp (s * f x * (1 / 2)) * Real.exp (-(‖x‖ ^ 2) / 2 * (1 / 2)) *
          (Real.exp (-s * f y * (1 / 2)) * Real.exp (-(‖y‖ ^ 2) / 2 * (1 / 2))) =
          Real.exp (s * (f x - f y) / 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [← hexp]; ring
    rw [hrearr]
    have hrhs : Real.exp (s ^ 2 * (L : ℝ) ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2) / 2)) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (s ^ 2 * (L : ℝ) ^ 2 / 2 - ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 / 2) := by
      rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hpl := prekopa_leindler (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hF hG hH hcond
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hpl
  have hsq := ENNReal.rpow_le_rpow hpl (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have hIF : ∫⁻ x, F x = ENNReal.ofReal (∫ x, Real.exp (s * f x) ∂stdGaussian E) := by
    rw [integral_stdGaussian]
    have hint := integrable_stdGaussian_iff.mp (integrable_exp_lipschitz_stdGaussian hf s)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => mul_nonneg (stdGaussianDensity_nonneg x) (Real.exp_pos _).le)]
    refine lintegral_congr fun x => by simp [F, smul_eq_mul, mul_comm]
  have hIG : ∫⁻ y, G y = ENNReal.ofReal (∫ y, Real.exp (-s * f y) ∂stdGaussian E) := by
    rw [integral_stdGaussian]
    have hint := integrable_stdGaussian_iff.mp (integrable_exp_lipschitz_stdGaussian hf (-s))
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => mul_nonneg (stdGaussianDensity_nonneg y) (Real.exp_pos _).le)]
    refine lintegral_congr fun y => by simp [G, smul_eq_mul, mul_comm]
  have hIH : (∫⁻ z, H z) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2)) := by
    have hfun : H = fun z => ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2 / 2)) *
        ENNReal.ofReal (stdGaussianDensity z) := by
      ext z; dsimp only [H]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hm : Measurable (fun z : E => ENNReal.ofReal (stdGaussianDensity z)) :=
      ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
    rw [hfun]
    dsimp only
    rw [lintegral_const_mul _ hm, lintegral_stdGaussianDensity_eq_one, mul_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.exp_mul]
    congr 2; ring
  rw [hIF, hIG, hIH, ← ENNReal.ofReal_mul (integral_nonneg fun _ => (Real.exp_pos _).le)] at hsq
  have hprod : (∫ x, Real.exp (s * f x) ∂stdGaussian E) *
      (∫ y, Real.exp (-s * f y) ∂stdGaussian E) ≤ Real.exp (s ^ 2 * (L : ℝ) ^ 2) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hsq
  -- Apply Jensen's inequality to `-s * f`: `exp (-s * E[f]) ≤ ∫ exp (-s * f)`.
  have hjensen : Real.exp (-s * ∫ y : E, f y ∂stdGaussian E) ≤
      ∫ y : E, Real.exp (-s * f y) ∂stdGaussian E := by
    have h1 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _)
      ((integrable_lipschitz_stdGaussian hf).const_mul (-s))
      (show Integrable (Real.exp ∘ fun x : E => (-s) * f x) (stdGaussian E) from
        integrable_exp_lipschitz_stdGaussian hf (-s))
    rw [integral_const_mul] at h1
    simpa [Function.comp_def] using h1
  have hshift : ∫ x : E, Real.exp (s * (f x - ∫ y : E, f y ∂stdGaussian E)) ∂stdGaussian E =
      (∫ x : E, Real.exp (s * f x) ∂stdGaussian E) *
        Real.exp (-s * ∫ y : E, f y ∂stdGaussian E) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  rw [hshift]
  exact (mul_le_mul_of_nonneg_left hjensen
    (integral_nonneg fun _ => (Real.exp_pos _).le)).trans hprod

/-- **Gaussian Lipschitz Concentration around the Mean (One-Sided):**
for `L`-Lipschitz `f : E → ℝ` (`L > 0`) and `t ≥ 0`,
$$\gamma_d\bigl\{x : f(x) - \mathbb{E}[f] \ge t\bigr\} \le e^{-t^2 / (4 L^2)}.$$ -/
theorem gaussian_lipschitz_upper_tail {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t ≤ f x - ∫ y : E, f y ∂stdGaussian E} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
  set μf := ∫ y : E, f y ∂stdGaussian E
  set s : ℝ := t / (2 * (L : ℝ) ^ 2)
  have hL_pos : (0 : ℝ) < L := hL
  have hs_nn : 0 ≤ s := by positivity
  have hsub : {x : E | t ≤ f x - μf} ⊆
      {x : E | ENNReal.ofReal (Real.exp (s * t)) ≤ ENNReal.ofReal (Real.exp (s * (f x - μf)))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs_nn))
  have hmarkov : ENNReal.ofReal (Real.exp (s * t)) *
      stdGaussian E {x : E | t ≤ f x - μf} ≤
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (s * (f x - μf))) ∂stdGaussian E := by
    calc
      ENNReal.ofReal (Real.exp (s * t)) * stdGaussian E {x : E | t ≤ f x - μf}
        ≤ ENNReal.ofReal (Real.exp (s * t)) *
            stdGaussian E {x : E | ENNReal.ofReal (Real.exp (s * t)) ≤
              ENNReal.ofReal (Real.exp (s * (f x - μf)))} := by gcongr
      _ ≤ ∫⁻ x : E, ENNReal.ofReal (Real.exp (s * (f x - μf))) ∂stdGaussian E :=
          mul_meas_ge_le_lintegral₀
            (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.comp
                (continuous_const.mul
                  (hf.continuous.sub continuous_const))).measurable).aemeasurable
            _
  have hint : Integrable (fun x : E => Real.exp (s * (f x - μf))) (stdGaussian E) := by
    have hfun : (fun x : E => Real.exp (s * (f x - μf))) =
        fun x => Real.exp (-s * μf) * Real.exp (s * f x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    exact (integrable_exp_lipschitz_stdGaussian hf s).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ =>
    (Real.exp_pos _).le)] at hmarkov
  have hmgf := gaussian_lipschitz_mgf_le hf s
  have hle1 : ENNReal.ofReal (Real.exp (s * t)) * stdGaussian E {x : E | t ≤ f x - μf} ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2)) :=
    hmarkov.trans (ENNReal.ofReal_le_ofReal hmgf)
  have hpos : ENNReal.ofReal (Real.exp (s * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hfin : ENNReal.ofReal (Real.exp (s * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    stdGaussian E {x : E | t ≤ f x - μf}
      = (ENNReal.ofReal (Real.exp (s * t)))⁻¹ *
          (ENNReal.ofReal (Real.exp (s * t)) * stdGaussian E {x : E | t ≤ f x - μf}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (s * t)))⁻¹ *
          ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(s * t))) *
          ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    _ = ENNReal.ofReal (Real.exp (s ^ 2 * (L : ℝ) ^ 2 - s * t)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
        congr 2; dsimp only [s]; field_simp [hL_pos.ne']; ring

/-- **Gaussian Lipschitz Concentration around the Mean (Two-Sided):**
for `L`-Lipschitz `f : E → ℝ` (`L > 0`) and `t ≥ 0`,
$$\gamma_d\bigl\{x : |f(x) - \mathbb{E}[f]| \ge t\bigr\} \le 2 e^{-t^2 / (4 L^2)}.$$ -/
theorem gaussian_lipschitz_concentration_mean {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t ≤ |f x - ∫ y : E, f y ∂stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
  set μf := ∫ y : E, f y ∂stdGaussian E
  have hneg_lip : LipschitzWith L (fun x => -f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq, abs_neg] using hf.dist_le_mul x y
  have hsub : {x : E | t ≤ |f x - μf|} ⊆
      {x : E | t ≤ f x - μf} ∪ {x : E | t ≤ (-f x) - ∫ y : E, (-f y) ∂stdGaussian E} := by
    intro x hx
    rw [mem_ofPred_eq, le_abs] at hx
    rcases hx with h1 | h2
    · exact Or.inl h1
    · right
      simp only [mem_ofPred_eq, integral_neg, sub_neg_eq_add]
      linarith
  have h1 := gaussian_lipschitz_upper_tail hL hf ht
  have h2 := gaussian_lipschitz_upper_tail hL hneg_lip ht
  calc
    stdGaussian E {x : E | t ≤ |f x - μf|}
      ≤ stdGaussian E ({x : E | t ≤ f x - μf} ∪
          {x : E | t ≤ (-f x) - ∫ y : E, (-f y) ∂stdGaussian E}) := measure_mono hsub
    _ ≤ stdGaussian E {x : E | t ≤ f x - μf} +
          stdGaussian E {x : E | t ≤ (-f x) - ∫ y : E, (-f y) ∂stdGaussian E} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- **Gaussian Lipschitz Concentration around a Median:**
if `f : E → ℝ` is `L`-Lipschitz (`L > 0`) and `m : ℝ` is a median of `f` under `stdGaussian E`
(`γ_d {f ≤ m} ≥ 1/2` and `γ_d {m ≤ f} ≥ 1/2`), then for every `t ≥ 0`:
$$\gamma_d\bigl\{x : |f(x) - m| > t\bigr\} \le 4 e^{-t^2 / (4 L^2)}.$$ -/
theorem gaussian_lipschitz_concentration_median {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ stdGaussian E {x : E | f x ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ stdGaussian E {x : E | m ≤ f x})
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t < |f x - m|} ≤
      ENNReal.ofReal (4 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
  have hL_pos : (0 : ℝ) < L := hL
  -- Upper tail `{m + t < f x}` separated by `t / L` from `{f x ≤ m}`.
  have hupper : stdGaussian E {x : E | m + t < f x} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {x : E | f x ≤ m} :=
      (isClosed_le hf.continuous continuous_const).measurableSet
    have hB_m : MeasurableSet {x : E | m + t < f x} :=
      (isOpen_lt continuous_const hf.continuous).measurableSet
    have hsep : ∀ x ∈ {x : E | f x ≤ m}, ∀ y ∈ {x : E | m + t < f x},
        t / (L : ℝ) ≤ ‖x - y‖ := fun x hx y hy => by
      have hlip : |f y - f x| ≤ (L : ℝ) * ‖x - y‖ := by
        have h := hf.dist_le_mul y x
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h
        exact h
      have hgt : t < f y - f x := by linarith [mem_ofPred_eq.mp hx, mem_ofPred_eq.mp hy]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f y - f x)).trans hlip])
    have henl := gaussian_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | m + t < f x} ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | m + t < f x}
          ≤ stdGaussian E {x : E | f x ≤ m} * stdGaussian E {x : E | m + t < f x} := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp (-((t / (L : ℝ)) ^ 2) / 4)) := henl
        _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
            congr 2; rw [div_pow]; ring
    calc
      stdGaussian E {x : E | m + t < f x}
        = ENNReal.ofReal 2 *
          (ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | m + t < f x}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
  -- Lower tail `{f x < m - t}` separated by `t / L` from `{m ≤ f x}`.
  have hlower : stdGaussian E {x : E | f x < m - t} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {x : E | m ≤ f x} :=
      (isClosed_le continuous_const hf.continuous).measurableSet
    have hB_m : MeasurableSet {x : E | f x < m - t} :=
      (isOpen_lt hf.continuous continuous_const).measurableSet
    have hsep : ∀ x ∈ {x : E | m ≤ f x}, ∀ y ∈ {x : E | f x < m - t},
        t / (L : ℝ) ≤ ‖x - y‖ := fun x hx y hy => by
      have hlip : |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := by
        simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul x y
      have hgt : t < f x - f y := by linarith [mem_ofPred_eq.mp hx, mem_ofPred_eq.mp hy]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f x - f y)).trans hlip])
    have henl := gaussian_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | f x < m - t} ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | f x < m - t}
          ≤ stdGaussian E {x : E | m ≤ f x} * stdGaussian E {x : E | f x < m - t} := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp (-((t / (L : ℝ)) ^ 2) / 4)) := henl
        _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
            congr 2; rw [div_pow]; ring
    calc
      stdGaussian E {x : E | f x < m - t}
        = ENNReal.ofReal 2 *
          (ENNReal.ofReal (1 / 2 : ℝ) * stdGaussian E {x : E | f x < m - t}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
  have hsub : {x : E | t < |f x - m|} ⊆ {x : E | m + t < f x} ∪ {x : E | f x < m - t} := by
    intro x hx
    rw [mem_ofPred_eq, lt_abs] at hx
    rcases hx with h1 | h2
    · exact Or.inl (show m + t < f x by linarith)
    · exact Or.inr (show f x < m - t by linarith)
  calc
    stdGaussian E {x : E | t < |f x - m|}
      ≤ stdGaussian E ({x : E | m + t < f x} ∪ {x : E | f x < m - t}) := measure_mono hsub
    _ ≤ stdGaussian E {x : E | m + t < f x} + stdGaussian E {x : E | f x < m - t} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) +
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := add_le_add hupper hlower
    _ = ENNReal.ofReal (4 * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end GaussianConcentration

/-! ### 2. Spherical Concentration of Measure (Ball, Lecture 8) -/

section SphericalConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Spherical Enlargement Inequality (Two-Set Form, Ball Lecture 8):**
in dimension `d = finrank ℝ E ≥ 1`, if measurable subsets `A, B ⊆ sphere (0 : E) 1` satisfy
`ε ≤ ‖u.1 - v.1‖` for all `u ∈ A, v ∈ B` (`ε ≥ 0`), then
$$\sigma(A)\,\sigma(B) \le 144\,e^{-d \varepsilon^2 / 8}.$$ -/
theorem spherical_enlargement_two_sets [Nontrivial E]
    {A B : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ u ∈ A, ∀ v ∈ B, ε ≤ ‖u.1 - v.1‖) :
    sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B ≤
      ENNReal.ofReal (144 * Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 8)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set r₀ : ℝ := Real.sqrt (d / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  let R : Set (Ioi (0 : ℝ)) := Ici ⟨r₀, hr₀_pos⟩
  have hRm : MeasurableSet R := measurableSet_Ici
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  let CA : Set E := Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (A ×ˢ R))
  let CB : Set E := Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (B ×ˢ R))
  have hCAm : MeasurableSet CA :=
    hemb.measurableSet_image.mpr
      ((hAm.prod hRm).preimage (homeomorphUnitSphereProd E).continuous.measurable)
  have hCBm : MeasurableSet CB :=
    hemb.measurableSet_image.mpr
      ((hBm.prod hRm).preimage (homeomorphUnitSphereProd E).continuous.measurable)
  -- Distance between points in the truncated radial cones `CA` and `CB` is at least `r₀ * ε`.
  have hsep : ∀ x ∈ CA, ∀ y ∈ CB, r₀ * ε ≤ ‖x - y‖ := by
    rintro x ⟨⟨x', hx'0⟩, ⟨hxA, hxR⟩, rfl⟩ y ⟨⟨y', hy'0⟩, ⟨hyB, hyR⟩, rfl⟩
    set u := (homeomorphUnitSphereProd E ⟨x', hx'0⟩).1
    set v := (homeomorphUnitSphereProd E ⟨y', hy'0⟩).1
    set r : ℝ := ((homeomorphUnitSphereProd E ⟨x', hx'0⟩).2 : ℝ)
    set s : ℝ := ((homeomorphUnitSphereProd E ⟨y', hy'0⟩).2 : ℝ)
    have hx_eq : x' = r • u.1 := by
      simp only [u, r, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx'0), one_smul]
    have hy_eq : y' = s • v.1 := by
      simp only [v, s, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy'0), one_smul]
    have hr_ge : r₀ ≤ r := hxR
    have hs_ge : r₀ ≤ s := hyR
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    -- Euclidean identity: `‖r • u - s • v‖² = (r - s)² + r * s * ‖u - v‖²`.
    have hnorm_sq : ‖x' - y'‖ ^ 2 = (r - s) ^ 2 + r * s * ‖u.1 - v.1‖ ^ 2 := by
      rw [hx_eq, hy_eq, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r),
        abs_of_pos (by linarith : 0 < s), hu1, hv1, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    have huv_sq : ε ^ 2 ≤ ‖u.1 - v.1‖ ^ 2 := pow_le_pow_left₀ hε (hdist u hxA v hyB) 2
    have hsq_ge : (r₀ * ε) ^ 2 ≤ ‖x' - y'‖ ^ 2 := by
      rw [hnorm_sq, mul_pow]
      have hrs : r₀ ^ 2 ≤ r * s := by nlinarith
      have h1 : r₀ ^ 2 * ε ^ 2 ≤ r * s * ‖u.1 - v.1‖ ^ 2 :=
        mul_le_mul hrs huv_sq (sq_nonneg ε) (by nlinarith)
      nlinarith [sq_nonneg (r - s)]
    exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  have henl := gaussian_enlargement_two_sets hCAm hCBm (mul_nonneg hr₀_pos.le hε) hsep
  rw [stdGaussian_polar_cone hAm hRm, stdGaussian_polar_cone hBm hRm] at henl
  have hp_ge : ENNReal.ofReal (1 / 12 : ℝ) ≤ stdGaussianRadial E R := by
    rw [stdGaussianRadial_Ici hr₀_pos]
    exact stdGaussian_norm_ge_sqrt_half_dim
  have hp2_ge : ENNReal.ofReal (1 / 144 : ℝ) ≤ stdGaussianRadial E R * stdGaussianRadial E R := by
    calc
      ENNReal.ofReal (1 / 144 : ℝ) = ENNReal.ofReal (1 / 12 : ℝ) * ENNReal.ofReal (1 / 12 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ stdGaussianRadial E R * stdGaussianRadial E R := mul_le_mul' hp_ge hp_ge
  have hmul : ENNReal.ofReal (1 / 144 : ℝ) *
      (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) ≤
      ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := by
    have hrearr : (sphereProb (volume : Measure E) A * stdGaussianRadial E R) *
        (sphereProb (volume : Measure E) B * stdGaussianRadial E R) =
        (stdGaussianRadial E R * stdGaussianRadial E R) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) := by ring
    have hexp_eq : -((r₀ * ε) ^ 2) / 4 = -d * ε ^ 2 / 8 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hrearr, hexp_eq] at henl
    calc
      ENNReal.ofReal (1 / 144 : ℝ) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B)
        ≤ (stdGaussianRadial E R * stdGaussianRadial E R) *
            (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := henl
  calc
    sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B
      = ENNReal.ofReal 144 * (ENNReal.ofReal (1 / 144 : ℝ) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (144 : ℝ) * (1 / 144) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal 144 * ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := by gcongr
    _ = ENNReal.ofReal (144 * Real.exp (-d * ε ^ 2 / 8)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm

/-- **Spherical Enlargement Inequality (Metric Thickening Form):**
for any measurable `A ⊆ sphere (0 : E) 1` and `ε > 0`,
$$\sigma(A)\,\sigma\bigl((\mathrm{thickening}\;\varepsilon\;A)^c\bigr)
  \le 144\,e^{-d \varepsilon^2 / 8}.$$ -/
theorem spherical_enlargement_thickening [Nontrivial E]
    {A : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    sphereProb (volume : Measure E) A *
      sphereProb (volume : Measure E) (Metric.thickening ε A)ᶜ ≤
      ENNReal.ofReal (144 * Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 8)) := by
  refine spherical_enlargement_two_sets hAm Metric.isOpen_thickening.measurableSet.compl hε.le
    fun u hu v hv => ?_
  by_contra hlt
  push Not at hlt
  have hmem : v ∈ Metric.thickening ε A := by
    rw [Metric.mem_thickening_iff]
    exact ⟨u, hu, by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hlt⟩
  exact hv hmem

/-- **Spherical Lipschitz Concentration around a Median (Ball, Lecture 8):**
if `f : sphere (0 : E) 1 → ℝ` is `L`-Lipschitz (`L > 0`) and `m : ℝ` is a median of `f` under
`sphereProb volume`, then for every `t ≥ 0`:
$$\sigma\bigl\{u : |f(u) - m| > t\bigr\} \le 576\,e^{-d t^2 / (8 L^2)}.$$ -/
theorem spherical_lipschitz_concentration_median [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (volume : Measure E) {u | t < |f u - m|} ≤
      ENNReal.ofReal (576 * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
  have hL_pos : (0 : ℝ) < L := hL
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hupper : sphereProb (volume : Measure E) {u | m + t < f u} ≤
      ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {u : sphere (0 : E) 1 | f u ≤ m} :=
      (isClosed_le hf.continuous continuous_const).measurableSet
    have hB_m : MeasurableSet {u : sphere (0 : E) 1 | m + t < f u} :=
      (isOpen_lt continuous_const hf.continuous).measurableSet
    have hsep : ∀ u ∈ {u : sphere (0 : E) 1 | f u ≤ m}, ∀ v ∈ {u : sphere (0 : E) 1 | m + t < f u},
        t / (L : ℝ) ≤ ‖u.1 - v.1‖ := fun u hu v hv => by
      have hlip : |f v - f u| ≤ (L : ℝ) * ‖u.1 - v.1‖ := by
        have h := hf.dist_le_mul v u
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
        exact h
      have hgt : t < f v - f u := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f v - f u)).trans hlip])
    have henl := spherical_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | m + t < f u} ≤
        ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | m + t < f u}
          ≤ sphereProb (volume : Measure E) {u | f u ≤ m} *
              sphereProb (volume : Measure E) {u | m + t < f u} := by gcongr
        _ ≤ ENNReal.ofReal (144 * Real.exp (-d * (t / (L : ℝ)) ^ 2 / 8)) := henl
        _ = ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
            congr 3; rw [div_pow]; ring
    calc
      sphereProb (volume : Measure E) {u | m + t < f u}
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) *
            sphereProb (volume : Measure E) {u | m + t < f u}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 *
            ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hlower : sphereProb (volume : Measure E) {u | f u < m - t} ≤
      ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {u : sphere (0 : E) 1 | m ≤ f u} :=
      (isClosed_le continuous_const hf.continuous).measurableSet
    have hB_m : MeasurableSet {u : sphere (0 : E) 1 | f u < m - t} :=
      (isOpen_lt hf.continuous continuous_const).measurableSet
    have hsep : ∀ u ∈ {u : sphere (0 : E) 1 | m ≤ f u}, ∀ v ∈ {u : sphere (0 : E) 1 | f u < m - t},
        t / (L : ℝ) ≤ ‖u.1 - v.1‖ := fun u hu v hv => by
      have hlip : |f u - f v| ≤ (L : ℝ) * ‖u.1 - v.1‖ := by
        simpa [Subtype.dist_eq, dist_eq_norm, Real.dist_eq] using hf.dist_le_mul u v
      have hgt : t < f u - f v := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f u - f v)).trans hlip])
    have henl := spherical_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | f u < m - t} ≤
        ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | f u < m - t}
          ≤ sphereProb (volume : Measure E) {u | m ≤ f u} *
              sphereProb (volume : Measure E) {u | f u < m - t} := by gcongr
        _ ≤ ENNReal.ofReal (144 * Real.exp (-d * (t / (L : ℝ)) ^ 2 / 8)) := henl
        _ = ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
            congr 3; rw [div_pow]; ring
    calc
      sphereProb (volume : Measure E) {u | f u < m - t}
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) *
            sphereProb (volume : Measure E) {u | f u < m - t}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 *
            ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hsub : {u : sphere (0 : E) 1 | t < |f u - m|} ⊆
      {u | m + t < f u} ∪ {u | f u < m - t} := by
    intro u hu
    rw [mem_ofPred_eq, lt_abs] at hu
    rcases hu with h1 | h2
    · exact Or.inl (show m + t < f u by linarith)
    · exact Or.inr (show f u < m - t by linarith)
  calc
    sphereProb (volume : Measure E) {u | t < |f u - m|}
      ≤ sphereProb (volume : Measure E) ({u | m + t < f u} ∪ {u | f u < m - t}) :=
        measure_mono hsub
    _ ≤ sphereProb (volume : Measure E) {u | m + t < f u} +
          sphereProb (volume : Measure E) {u | f u < m - t} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) +
          ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) :=
        add_le_add hupper hlower
    _ = ENNReal.ofReal (576 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end SphericalConcentration

end

end ConvexGeom
