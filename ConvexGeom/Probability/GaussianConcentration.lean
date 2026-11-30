/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Volume.BrunnMinkowski
public import Mathlib.Probability.Moments.SubGaussian

import ConvexGeom.Probability.Concentration
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Gaussian Concentration of Measure

This module derives Gaussian enlargement and Lipschitz concentration (around both mean and median)
via Prékopa–Leindler.

## Main statements

* `ConvexGeom.gaussian_enlargement_two_sets`, `ConvexGeom.gaussian_enlargement_thickening`:
  Maurey–Prékopa–Leindler Gaussian enlargement inequalities.
* `ConvexGeom.gaussian_lipschitz_mgf_le`, `ConvexGeom.gaussian_lipschitz_upper_tail`,
  `ConvexGeom.gaussian_lipschitz_concentration_mean`,
  `ConvexGeom.gaussian_lipschitz_concentration_median`: sub-Gaussian MGF and Lipschitz
  concentration bounds under `ProbabilityTheory.stdGaussian E`.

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

section GaussianConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma stdGaussianDensity_rpow_mul (x y : E) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    stdGaussianDensity x ^ a * stdGaussianDensity y ^ (1 - a) =
      stdGaussianDensity (a • x + (1 - a) • y) * Real.exp (-(a * (1 - a) * ‖x - y‖ ^ 2 / 2)) := by
  let c := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha' : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have hnorm : ‖a • x + (1 - a) • y‖ ^ 2 + a * (1 - a) * ‖x - y‖ ^ 2 =
      a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg ha']
    ring
  change (c * Real.exp (-(‖x‖ ^ 2) / 2)) ^ a * (c * Real.exp (-(‖y‖ ^ 2) / 2)) ^ (1 - a) =
    (c * Real.exp (-(‖a • x + (1 - a) • y‖ ^ 2) / 2)) *
      Real.exp (-(a * (1 - a) * ‖x - y‖ ^ 2 / 2))
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have hcoef : c ^ a * c ^ (1 - a) = c := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  calc
    _ = (c ^ a * c ^ (1 - a)) *
        (Real.exp (-(‖x‖ ^ 2) / 2 * a) * Real.exp (-(‖y‖ ^ 2) / 2 * (1 - a))) := by ring
    _ = _ := by
      rw [hcoef, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      linarith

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
        have htsq : t ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ ht (hdist x hx y hy) 2
        have h := stdGaussianDensity_rpow_mul x y (a := 1 / 2) (by norm_num) (by norm_num)
        rw [hhalf, show -((1 / 2 : ℝ) * (1 / 2) * ‖x - y‖ ^ 2 / 2) = -(‖x - y‖ ^ 2) / 8
          by ring] at h
        rw [h, mul_comm (Real.exp (-(t ^ 2) / 8))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (stdGaussianDensity_nonneg _)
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

private lemma gaussian_lipschitz_cgf_le_scaled {L : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith L f) (s : ℝ) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    a * cgf f (stdGaussian E) s ≤
      cgf f (stdGaussian E) (a * s) + a * (1 - a) * s ^ 2 * (L : ℝ) ^ 2 / 2 := by
  let c := a * (1 - a) * s ^ 2 * (L : ℝ) ^ 2 / 2
  let W (b t : ℝ) (x : E) := ENNReal.ofReal (stdGaussianDensity x * Real.exp (t * f x + b))
  have hWm (b t : ℝ) : Measurable (W b t) := by
    have h : Continuous (fun x => Real.exp (t * f x + b)) :=
      Real.continuous_exp.comp ((continuous_const.mul hf.continuous).add continuous_const)
    exact ENNReal.measurable_ofReal.comp (continuous_stdGaussianDensity.mul h).measurable
  have hW (b t : ℝ) :
      ∫⁻ x, W b t x = ENNReal.ofReal (Real.exp b * mgf f (stdGaussian E) t) := by
    rw [mgf, integral_stdGaussian, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_stdGaussian_iff.mp (integrable_exp_lipschitz_stdGaussian hf t)).const_mul _)
        (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
          (smul_nonneg (stdGaussianDensity_nonneg x) (Real.exp_pos _).le))]
    refine lintegral_congr fun x => ?_
    dsimp only [W]
    rw [Real.exp_add, smul_eq_mul]
    congr 1
    ring
  have hcond (x y : E) :
      W 0 s x ^ a * W 0 0 y ^ (1 - a) ≤ W c (a * s) (a • x + (1 - a) • y) := by
    let z := a • x + (1 - a) • y
    have hz : x - z = (1 - a) • (x - y) := by dsimp only [z]; module
    have hlip : |f x - f z| ≤ (L : ℝ) * ((1 - a) * ‖x - y‖) := by
      have h := hf.dist_le_mul x z
      rwa [Real.dist_eq, dist_eq_norm, hz, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ha₁.le)] at h
    have hbound : s * (f x - f z) ≤ |s| * (L : ℝ) * ((1 - a) * ‖x - y‖) := by
      calc
        _ ≤ |s * (f x - f z)| := le_abs_self _
        _ = |s| * |f x - f z| := abs_mul _ _
        _ ≤ _ := by rw [mul_assoc]; gcongr
    have hquad : |s| * (L : ℝ) * ‖x - y‖ - ‖x - y‖ ^ 2 / 2 ≤ s ^ 2 * (L : ℝ) ^ 2 / 2 := by
      nlinarith [sq_nonneg (‖x - y‖ - |s| * (L : ℝ)),
        show (|s| * (L : ℝ)) ^ 2 = s ^ 2 * (L : ℝ) ^ 2 by rw [mul_pow, sq_abs]]
    have hcomp : a * (s * f x) - a * (1 - a) * ‖x - y‖ ^ 2 / 2 ≤ a * s * f z + c := by
      have h₁ := mul_le_mul_of_nonneg_left hbound ha.le
      have h₂ := mul_le_mul_of_nonneg_left hquad (mul_nonneg ha.le (sub_nonneg.mpr ha₁.le))
      dsimp only [c]
      linarith only [h₁, h₂]
    simp only [W, add_zero, zero_mul, Real.exp_zero, mul_one]
    have hx : 0 ≤ stdGaussianDensity x * Real.exp (s * f x) :=
      mul_nonneg (stdGaussianDensity_nonneg x) (Real.exp_pos _).le
    rw [ENNReal.ofReal_rpow_of_nonneg hx ha.le,
      ENNReal.ofReal_rpow_of_nonneg (stdGaussianDensity_nonneg y) (sub_nonneg.mpr ha₁.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (stdGaussianDensity_nonneg x) (Real.exp_pos _).le, ← Real.exp_mul,
      mul_right_comm, stdGaussianDensity_rpow_mul x y ha.le ha₁.le, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (stdGaussianDensity_nonneg z)
  have hcancel : (1 : ℝ) - (1 - a) = a := by ring
  have hPL := prekopa_leindler (t := 1 - a) (sub_pos.mpr ha₁) (by linarith)
    (hWm 0 s) (hWm 0 0) (hWm c (a * s)) (by simpa only [hcancel] using hcond)
  have hspos := mgf_pos (integrable_exp_lipschitz_stdGaussian hf s)
  have haspos := mgf_pos (integrable_exp_lipschitz_stdGaussian hf (a * s))
  rw [hcancel, hW, hW, hW, mgf_zero, Real.exp_zero, one_mul, one_mul, ENNReal.ofReal_one,
    ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg hspos.le ha.le] at hPL
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_pos (Real.exp_pos c) haspos).le).mp hPL
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hspos _) hle
  rw [Real.log_rpow hspos, Real.log_mul (Real.exp_pos _).ne' haspos.ne', Real.log_exp] at hlog
  simpa only [cgf, c, add_comm] using hlog

/-- **Gaussian Sub-Gaussian MGF Bound:**
for any `L`-Lipschitz `f : E → ℝ` and any `s : ℝ`,
$$\int_E e^{s (f(x) - \mathbb{E}[f])}\,d\gamma_d(x) \le e^{s^2 L^2 / 2}.$$ -/
theorem gaussian_lipschitz_mgf_le {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (s : ℝ) :
    ∫ x : E, Real.exp (s * (f x - ∫ y : E, f y ∂stdGaussian E)) ∂stdGaussian E ≤
      Real.exp (s ^ 2 * (L : ℝ) ^ 2 / 2) := by
  let K := cgf f (stdGaussian E)
  let m := ∫ x : E, f x ∂stdGaussian E
  let c := s ^ 2 * (L : ℝ) ^ 2 / 2
  have hK0 : K 0 = 0 := cgf_zero
  have hexpSet : integrableExpSet f (stdGaussian E) = univ :=
    Set.eq_univ_of_forall (integrable_exp_lipschitz_stdGaussian hf)
  have h0 : 0 ∈ interior (integrableExpSet f (stdGaussian E)) := by simp [hexpSet]
  have hD : HasDerivAt K m 0 := by
    have h := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    simpa [K, m, deriv_cgf_zero h0] using h
  have hDs : HasDerivAt (fun a : ℝ => K (a * s)) (m * s) 0 := by
    have h : HasDerivAt (fun a : ℝ => a * s) s 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) 0).mul_const s
    exact HasDerivAt.comp_of_eq (h₂ := K) 0 hD h (by simp)
  have htend : Tendsto (fun a => K (a * s) / a) (𝓝[>] (0 : ℝ)) (𝓝 (m * s)) := by
    simpa only [zero_add, zero_mul, hK0, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      hDs.tendsto_slope_zero_right
  have hc : Tendsto (fun a : ℝ => (1 - a) * c) (𝓝[>] 0) (𝓝 c) := by
    have h : Continuous (fun a : ℝ => (1 - a) * c) := by fun_prop
    have hh := h.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto _ _ (𝓝 ((1 - (0 : ℝ)) * c)) at hh
    simpa only [sub_zero, one_mul] using hh
  have hlim : K s ≤ m * s + c := by
    apply ge_of_tendsto (htend.add hc)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    have h := gaussian_lipschitz_cgf_le_scaled hf s ha.1 ha.2
    change a * K s ≤ K (a * s) + a * (1 - a) * s ^ 2 * (L : ℝ) ^ 2 / 2 at h
    calc
      K s ≤ (K (a * s) + a * (1 - a) * c) / a := (le_div_iff₀' ha.1).mpr (by
        convert h using 1
        dsimp only [c]
        ring)
      _ = _ := by field_simp [ha.1.ne']
  calc
    _ = Real.exp (K s - s * m) := by
      dsimp only [K]
      rw [Real.exp_sub, cgf, Real.exp_log (mgf_pos (integrable_exp_lipschitz_stdGaussian hf s)),
        mgf, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (show K s - s * m ≤ c by linarith)

/-- Centering an `L`-Lipschitz function under a standard Gaussian makes it sub-Gaussian
with variance proxy `L²`. -/
theorem hasSubgaussianMGF_lipschitz_stdGaussian {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (L ^ 2) (stdGaussian E) := by
  let m := ∫ y, f y ∂stdGaussian E
  refine ⟨?_, fun s => ?_⟩
  · have hL : LipschitzWith L (fun x => f x - m) := by
      simpa only [add_zero] using hf.sub (LipschitzWith.const m)
    exact integrable_exp_lipschitz_stdGaussian hL
  · rw [mgf, NNReal.coe_pow, mul_comm ((L : ℝ) ^ 2)]
    exact gaussian_lipschitz_mgf_le hf s

/-- **Gaussian Lipschitz Concentration around the Mean (One-Sided):**
for `L`-Lipschitz `f : E → ℝ` (`L > 0`) and `t ≥ 0`,
$$\gamma_d\bigl\{x : f(x) - \mathbb{E}[f] \ge t\bigr\} \le e^{-t^2 / (2 L^2)}.$$ -/
theorem gaussian_lipschitz_upper_tail {L : ℝ≥0} (_hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t ≤ f x - ∫ y : E, f y ∂stdGaussian E} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) := by
  have h := (hasSubgaussianMGF_lipschitz_stdGaussian hf).measure_ge_le ht
  rw [Measure.real, NNReal.coe_pow] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top (stdGaussian E) _)).ge.trans
    (ENNReal.ofReal_le_ofReal h)

/-- **Gaussian Lipschitz Concentration around the Mean (Two-Sided):**
for `L`-Lipschitz `f : E → ℝ` (`L > 0`) and `t ≥ 0`,
$$\gamma_d\bigl\{x : |f(x) - \mathbb{E}[f]| \ge t\bigr\} \le 2 e^{-t^2 / (2 L^2)}.$$ -/
theorem gaussian_lipschitz_concentration_mean {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t ≤ |f x - ∫ y : E, f y ∂stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) := by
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
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

/-- **Gaussian Lipschitz Concentration around a Median:**
if `f : E → ℝ` is `L`-Lipschitz (`L > 0`) and `m : ℝ` is a median of `f` under `stdGaussian E`
(`γ_d {f ≤ m} ≥ 1/2` and `γ_d {m ≤ f} ≥ 1/2`), then for every `t ≥ 0`:
$$\gamma_d\bigl\{x : |f(x) - m| > t\bigr\} \le (17/8) e^{-t^2 / (4 L^2)}.$$ -/
theorem gaussian_lipschitz_concentration_median {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ stdGaussian E {x : E | f x ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ stdGaussian E {x : E | m ≤ f x})
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x : E | t < |f x - m|} ≤
      ENNReal.ofReal ((17 / 8) * Real.exp (-(t ^ 2) / (4 * (L : ℝ) ^ 2))) := by
  have h := measure_abs_sub_median_lt_le_of_measure_mul_le_exp_sq (stdGaussian E) (a := 1 / 4)
    (fun {_ _} hA hB {r} hr hsep => by
      rw [show -(1 / 4 : ℝ) * r ^ 2 = -(r ^ 2) / 4 by ring]
      exact gaussian_enlargement_two_sets hA hB hr
        (fun x hx y hy => by simpa only [dist_eq_norm] using hsep x hx y hy))
    hL hf hm_le hm_ge ht
  have heq : -(1 / 4 : ℝ) * (t / (L : ℝ)) ^ 2 = -(t ^ 2) / (4 * (L : ℝ) ^ 2) := by
    rw [div_pow]
    ring
  rwa [heq] at h

end GaussianConcentration

end

end ConvexGeom
