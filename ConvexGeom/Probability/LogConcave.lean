/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Legendre
public import ConvexGeom.Metric.OriginSymmetric
public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Volume.BrunnConcavity
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Log-Concave Functions, Log-Concave Measures, Borell's Lemma, and Reverse Hölder

This module builds the foundational log-concave measure and density API:

## Main definitions

* `ConvexGeom.IsLogConcaveFun`: `f : E → ℝ≥0∞` satisfies
  `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y` and `t ∈ (0, 1)`.
* `ConvexGeom.IsLogConcaveMeasure`: `μ : Measure E` satisfies Borell's multiplicative
  Brunn–Minkowski property `μ A ^ (1 - t) * μ B ^ t ≤ μ ((1 - t) • A + t • B)` on measurable sets.

## Main statements

* `ConvexGeom.isLogConcaveFun_exp_neg_of_convexOn`,
  `ConvexGeom.isLogConcaveFun_exp_neg_of_convex_epigraph`,
  `ConvexGeom.isLogConcaveFun_indicator_of_convex`,
  `ConvexGeom.isLogConcaveFun_stdGaussianDensity`, `ConvexGeom.IsLogConcaveFun.mul`,
  `ConvexGeom.IsLogConcaveFun.comp_affineMap`, `ConvexGeom.IsLogConcaveFun.prod`,
  `ConvexGeom.IsLogConcaveFun.marginal_prod`, `ConvexGeom.IsLogConcaveFun.convolution`,
  `ConvexGeom.IsLogConcaveFun.convex_superlevel`: algebra and closure of log-concave densities.
* `ConvexGeom.isLogConcaveMeasure_withDensity`, `ConvexGeom.isLogConcaveMeasure_addHaar`,
  `ConvexGeom.IsLogConcaveMeasure.restrict_convex`,
  `ConvexGeom.isLogConcaveMeasure_uniform_convexBody`,
  `ConvexGeom.isLogConcaveMeasure_stdGaussian`,
  `ConvexGeom.IsLogConcaveMeasure.map_affineMap`,
  `ConvexGeom.IsLogConcaveMeasure.map_linearMap`: closure of log-concave measures under densities,
  restrictions to convex sets, Gaussian laws, and affine pushforwards (including all marginals).
* `ConvexGeom.borell_set_inclusion`, `ConvexGeom.borell_lemma`: **Borell's Lemma** —
  for any log-concave probability measure `μ`, symmetric convex measurable `A` with `μ A > 0`, and
  `t > 1`, `μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2)`.
* `ConvexGeom.borell_tail_seminorm`, `ConvexGeom.borell_exp_tail_seminorm`,
  `ConvexGeom.logConcave_lp_le_l1_seminorm`, `ConvexGeom.logConcave_lp_le_l1_inner`:
  exponential (`ψ₁`) tail decay and Kahane–Khintchine reverse Hölder inequalities for measurable
  seminorms and linear functionals under any log-concave probability measure.

## References

* [C. Borell, *Convex set functions in $d$-space*][borell1975].
* [S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*][brazitikos2014], Chapter 2.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 2.
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Log-Concave Functions (`ℝ≥0∞`-Valued Densities) -/

section LogConcaveFun

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A function `f : E → ℝ≥0∞` is **log-concave** if
`f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y ∈ E` and `t ∈ (0, 1)`. -/
@[expose]
def IsLogConcaveFun (f : E → ℝ≥0∞) : Prop :=
  ∀ (x y : E) {t : ℝ}, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

lemma isLogConcaveFun_const (c : ℝ≥0∞) : IsLogConcaveFun (fun _ : E => c) := by
  intro x y t ht0 ht1
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel,
    ENNReal.rpow_one]

lemma isLogConcaveFun_indicator_of_convex {K : Set E} (hK : Convex ℝ K) :
    IsLogConcaveFun (K.indicator (fun _ => (1 : ℝ≥0∞))) := by
  intro x y t ht0 ht1
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have hmem : (1 - t) • x + t • y ∈ K := hK hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp [hx, hy, hmem]
    · simp [hy, ENNReal.zero_rpow_of_pos ht0]
  · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1)]

lemma IsLogConcaveFun.mul {f g : E → ℝ≥0∞} (hf : IsLogConcaveFun f) (hg : IsLogConcaveFun g) :
    IsLogConcaveFun (fun x => f x * g x) := by
  intro x y t ht0 ht1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht1.le),
    ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  calc
    f x ^ (1 - t) * g x ^ (1 - t) * (f y ^ t * g y ^ t)
      = (f x ^ (1 - t) * f y ^ t) * (g x ^ (1 - t) * g y ^ t) := by ring
    _ ≤ f ((1 - t) • x + t • y) * g ((1 - t) • x + t • y) :=
      mul_le_mul' (hf x y ht0 ht1) (hg x y ht0 ht1)

lemma IsLogConcaveFun.const_mul {f : E → ℝ≥0∞} (hf : IsLogConcaveFun f) (c : ℝ≥0∞) :
    IsLogConcaveFun (fun x => c * f x) :=
  (isLogConcaveFun_const c).mul hf

lemma IsLogConcaveFun.rpow {f : E → ℝ≥0∞} (hf : IsLogConcaveFun f) {α : ℝ} (hα : 0 ≤ α) :
    IsLogConcaveFun (fun x => f x ^ α) := by
  intro x y t ht0 ht1
  calc
    (f x ^ α) ^ (1 - t) * (f y ^ α) ^ t
      = (f x ^ (1 - t)) ^ α * (f y ^ t) ^ α := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm α (1 - t), mul_comm α t]
    _ = (f x ^ (1 - t) * f y ^ t) ^ α := (ENNReal.mul_rpow_of_nonneg _ _ hα).symm
    _ ≤ f ((1 - t) • x + t • y) ^ α := ENNReal.rpow_le_rpow (hf x y ht0 ht1) hα

lemma IsLogConcaveFun.inf {f g : E → ℝ≥0∞} (hf : IsLogConcaveFun f) (hg : IsLogConcaveFun g) :
    IsLogConcaveFun (fun x => min (f x) (g x)) := by
  intro x y t ht0 ht1
  refine le_min ?_ ?_
  · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) (sub_nonneg.mpr ht1.le))
      (ENNReal.rpow_le_rpow (min_le_left _ _) ht0.le)).trans (hf x y ht0 ht1)
  · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right _ _) (sub_nonneg.mpr ht1.le))
      (ENNReal.rpow_le_rpow (min_le_right _ _) ht0.le)).trans (hg x y ht0 ht1)

lemma IsLogConcaveFun.comp_linearMap {f : F → ℝ≥0∞} (hf : IsLogConcaveFun f) (L : E →ₗ[ℝ] F) :
    IsLogConcaveFun (fun x => f (L x)) := by
  intro x y t ht0 ht1
  simpa only [map_add, map_smul] using hf (L x) (L y) ht0 ht1

lemma IsLogConcaveFun.prod {f : E → ℝ≥0∞} {g : F → ℝ≥0∞}
    (hf : IsLogConcaveFun f) (hg : IsLogConcaveFun g) :
    IsLogConcaveFun (fun p : E × F => f p.1 * g p.2) :=
  (hf.comp_linearMap (LinearMap.fst ℝ E F)).mul (hg.comp_linearMap (LinearMap.snd ℝ E F))

/-- All superlevel sets `{x | c ≤ f x}` of a log-concave function are convex (unimodality in 1D). -/
lemma IsLogConcaveFun.convex_superlevel {f : E → ℝ≥0∞} (hf : IsLogConcaveFun f) (c : ℝ≥0∞) :
    Convex ℝ {x : E | c ≤ f x} := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hx
  have hb1 : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  calc
    c = c ^ (1 - b) * c ^ b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hb1.le) hb_pos.le, sub_add_cancel,
          ENNReal.rpow_one]
    _ ≤ f x ^ (1 - b) * f y ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hb1.le))
          (ENNReal.rpow_le_rpow hy hb_pos.le)
    _ ≤ f ((1 - b) • x + b • y) := hf x y hb_pos hb1

/-- `e^{-V}` restricted to a convex domain `s` is log-concave whenever `V` is convex on `s`. -/
lemma isLogConcaveFun_exp_neg_of_convexOn {s : Set E} {V : E → ℝ} (hV : ConvexOn ℝ s V) :
    IsLogConcaveFun (fun x => s.indicator (fun z => ENNReal.ofReal (Real.exp (-V z))) x) := by
  intro x y t ht0 ht1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hmem : (1 - t) • x + t • y ∈ s := hV.1 hx hy h1t.le ht0.le (by ring)
      simp only [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h1t.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hconv := hV.2 hx hy h1t.le ht0.le (by ring)
      simp only [smul_eq_mul] at hconv
      linarith
    · simp [hy, ENNReal.zero_rpow_of_pos ht0]
  · simp [hx, ENNReal.zero_rpow_of_pos h1t]

/-- For an extended-real convex potential `V : E → EReal` (with `Convex ℝ (epigraph V)` and
`∀ x, V x ≠ ⊥`), the density `e^{-V}` (`0` where `V = ⊤`) is log-concave. -/
lemma isLogConcaveFun_exp_neg_of_convex_epigraph {V : E → EReal}
    (hbot : ∀ x, V x ≠ ⊥) (hconv : Convex ℝ (epigraph V)) :
    IsLogConcaveFun (fun x => erealExpNeg (V x)) := by
  intro x y t ht0 ht1
  dsimp only
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  cases hVx : V x with
  | bot => exact absurd hVx (hbot x)
  | top => simp [ENNReal.zero_rpow_of_pos h1t]
  | coe rx =>
    cases hVy : V y with
    | bot => exact absurd hVy (hbot y)
    | top => simp [ENNReal.zero_rpow_of_pos ht0]
    | coe ry =>
      have hmem : ((1 - t) • x + t • y, (1 - t) * rx + t * ry) ∈ epigraph V :=
        hconv (show (x, rx) ∈ epigraph V by simp [hVx])
          (show (y, ry) ∈ epigraph V by simp [hVy]) h1t.le ht0.le (by ring)
      simp only [mem_epigraph] at hmem
      cases hVz : V ((1 - t) • x + t • y) with
      | bot => exact absurd hVz (hbot _)
      | top =>
        rw [hVz] at hmem
        exact absurd hmem (not_le_of_gt (EReal.coe_lt_top _))
      | coe rz =>
        rw [hVz, EReal.coe_le_coe_iff] at hmem
        simp only [erealExpNeg_coe]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h1t.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
          ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end LogConcaveFun

section LogConcaveFunAffine

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma IsLogConcaveFun.comp_affineMap {f : F → ℝ≥0∞} (hf : IsLogConcaveFun f) (A : E →ᵃ[ℝ] F) :
    IsLogConcaveFun (fun x => f (A x)) := by
  intro x y t ht0 ht1
  dsimp only
  have hmap : A ((1 - t) • x + t • y) = (1 - t) • A x + t • A y := by
    have h := A.apply_lineMap x y t
    simpa only [AffineMap.lineMap_apply_module, add_comm] using h
  rw [hmap]
  exact hf (A x) (A y) ht0 ht1

end LogConcaveFunAffine

section LogConcaveFunInner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The standard Gaussian density `stdGaussianDensity` is log-concave. -/
theorem isLogConcaveFun_stdGaussianDensity :
    IsLogConcaveFun (fun x : E => ENNReal.ofReal (stdGaussianDensity x)) := by
  have hV : ConvexOn ℝ (univ : Set E) (fun x : E => ‖x‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc
        ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have hb1 : b = 1 - a := by linarith
        rw [hb1]; ring
      have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
      linarith
    have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simp only [smul_eq_mul]
    linarith
  have hexp := isLogConcaveFun_exp_neg_of_convexOn hV
  have hc : IsLogConcaveFun (fun x : E =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        univ.indicator (fun z : E => ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2 / 2)))) x) :=
    hexp.const_mul _
  convert hc using 1
  ext x
  simp only [stdGaussianDensity, indicator_univ]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 3
  ring

/-- **Prékopa's Marginal Theorem** for log-concave densities. -/
theorem IsLogConcaveFun.marginal_prod [FiniteDimensional ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    {f : E × F → ℝ≥0∞} (hf_meas : Measurable f) (hf_log : IsLogConcaveFun f) :
    IsLogConcaveFun (fun x : E => ∫⁻ y : F, f (x, y)) := by
  intro x₁ x₂ t ht0 ht1
  exact logConcave_marginal_prod hf_meas ht0 ht1
    (fun u₁ u₂ v₁ v₂ => hf_log (u₁, v₁) (u₂, v₂) ht0 ht1) x₁ x₂

/-- **Log-Concavity of Convolutions** of log-concave densities. -/
theorem IsLogConcaveFun.convolution [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ≥0∞} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_log : IsLogConcaveFun f) (hg_log : IsLogConcaveFun g) :
    IsLogConcaveFun (fun z : E => ∫⁻ x : E, f x * g (z - x)) := by
  intro z₁ z₂ t ht0 ht1
  exact logConcave_convolution hf_meas hg_meas ht0 ht1
    (fun x y => hf_log x y ht0 ht1) (fun x y => hg_log x y ht0 ht1) z₁ z₂

end LogConcaveFunInner

/-! ### 2. Log-Concave Measures -/

section LogConcaveMeasure

variable {E F : Type*}

/-- A measure `μ` on a real vector space `E` is **log-concave** (Borell 1975) if for all measurable
sets `A, B ⊆ E` and all `t ∈ (0, 1)`,
$$\mu(A)^{1 - t}\,\mu(B)^t \le \mu((1 - t)\cdot A + t\cdot B).$$ -/
@[expose]
def IsLogConcaveMeasure [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → ∀ {t : ℝ}, 0 < t → t < 1 →
    μ A ^ (1 - t) * μ B ^ t ≤ μ ((1 - t) • A + t • B)

lemma IsLogConcaveMeasure.smul [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} (hμ : IsLogConcaveMeasure μ) (c : ℝ≥0∞) :
    IsLogConcaveMeasure (c • μ) := by
  intro A B hA hB t ht0 ht1
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht1.le),
    ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  calc
    c ^ (1 - t) * μ A ^ (1 - t) * (c ^ t * μ B ^ t)
      = (c ^ (1 - t) * c ^ t) * (μ A ^ (1 - t) * μ B ^ t) := by ring
    _ = c * (μ A ^ (1 - t) * μ B ^ t) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel,
          ENNReal.rpow_one]
    _ ≤ c * μ ((1 - t) • A + t • B) := by gcongr; exact hμ hA hB ht0 ht1

/-- Restricting a log-concave measure to a measurable convex set preserves log-concavity. -/
lemma IsLogConcaveMeasure.restrict_convex [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} (hμ : IsLogConcaveMeasure μ) {K : Set E}
    (hKm : MeasurableSet K) (hKc : Convex ℝ K) :
    IsLogConcaveMeasure (μ.restrict K) := by
  intro A B hA hB t ht0 ht1
  rw [Measure.restrict_apply hA, Measure.restrict_apply hB]
  have hsub : (1 - t) • (A ∩ K) + t • (B ∩ K) ⊆ ((1 - t) • A + t • B) ∩ K := by
    rintro _ ⟨_, ⟨a, ⟨haA, haK⟩, rfl⟩, _, ⟨b, ⟨hbB, hbK⟩, rfl⟩, rfl⟩
    exact ⟨Set.add_mem_add (Set.smul_mem_smul_set haA) (Set.smul_mem_smul_set hbB),
      hKc haK hbK (sub_nonneg.mpr ht1.le) ht0.le (by ring)⟩
  calc
    μ (A ∩ K) ^ (1 - t) * μ (B ∩ K) ^ t
      ≤ μ ((1 - t) • (A ∩ K) + t • (B ∩ K)) := hμ (hA.inter hKm) (hB.inter hKm) ht0 ht1
    _ ≤ μ (((1 - t) • A + t • B) ∩ K) := measure_mono hsub
    _ ≤ μ.restrict K ((1 - t) • A + t • B) := Measure.le_restrict_apply _ _

/-- **Affine Pushforward Theorem:** pushforward of a log-concave measure along any measurable
affine map (including linear projections and 1D marginals) is log-concave. -/
theorem IsLogConcaveMeasure.map_affineMap
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
    {μ : Measure E} (hμ : IsLogConcaveMeasure μ) {L : E →ᵃ[ℝ] F} (hLm : Measurable L) :
    IsLogConcaveMeasure (μ.map L) := by
  intro A B hA hB t ht0 ht1
  let ν := μ.map L
  let C := toMeasurable ν ((1 - t) • A + t • B)
  have hCm : MeasurableSet C := measurableSet_toMeasurable ν _
  have hsubC : (1 - t) • A + t • B ⊆ C := subset_toMeasurable ν _
  have hpre : (1 - t) • (L ⁻¹' A) + t • (L ⁻¹' B) ⊆ L ⁻¹' C := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hmap : L ((1 - t) • a + t • b) = (1 - t) • L a + t • L b := by
      have h := L.apply_lineMap a b t
      simpa only [AffineMap.lineMap_apply_module, add_comm] using h
    change L ((1 - t) • a + t • b) ∈ C
    rw [hmap]
    exact hsubC (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb))
  calc
    ν A ^ (1 - t) * ν B ^ t
      = μ (L ⁻¹' A) ^ (1 - t) * μ (L ⁻¹' B) ^ t := by
        rw [Measure.map_apply hLm hA, Measure.map_apply hLm hB]
    _ ≤ μ ((1 - t) • (L ⁻¹' A) + t • (L ⁻¹' B)) := hμ (hLm hA) (hLm hB) ht0 ht1
    _ ≤ μ (L ⁻¹' C) := measure_mono hpre
    _ = ν C := (Measure.map_apply hLm hCm).symm
    _ = ν ((1 - t) • A + t • B) := measure_toMeasurable _

/-- Linear pushforward (including marginals and 1D coordinate projections) preserves
log-concavity. -/
theorem IsLogConcaveMeasure.map_linearMap
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
    {μ : Measure E} (hμ : IsLogConcaveMeasure μ) {L : E →ₗ[ℝ] F} (hLm : Measurable L) :
    IsLogConcaveMeasure (μ.map L) :=
  hμ.map_affineMap (L := L.toAffineMap) hLm

/-- **Borell–Prékopa Density Theorem:** any additive Haar measure weighted by a measurable
log-concave density `f : E → ℝ≥0∞` is a log-concave measure. -/
theorem isLogConcaveMeasure_withDensity
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf_meas : Measurable f) (hf_log : IsLogConcaveFun f) :
    IsLogConcaveMeasure (μ.withDensity f) := by
  intro A B hA hB t ht0 ht1
  let ν := μ.withDensity f
  let C := toMeasurable ν ((1 - t) • A + t • B)
  have hCm : MeasurableSet C := measurableSet_toMeasurable ν _
  have hsubC : (1 - t) • A + t • B ⊆ C := subset_toMeasurable ν _
  have hpl := prekopa_leindler_addHaar μ ht0 ht1
    (hf_meas.indicator hA) (hf_meas.indicator hB) (hf_meas.indicator hCm)
    (fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have hmem : (1 - t) • x + t • y ∈ C :=
            hsubC (Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
          simpa [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem] using
            hf_log x y ht0 ht1
        · simp [hy, ENNReal.zero_rpow_of_pos ht0]
      · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1)])
  have hν : ∀ {S : Set E}, MeasurableSet S → ∫⁻ x, S.indicator f x ∂μ = ν S := fun hS => by
    rw [lintegral_indicator hS, withDensity_apply f hS]
  rw [hν hA, hν hB, hν hCm, measure_toMeasurable] at hpl
  exact hpl

/-- Every additive Haar measure on a finite-dimensional real inner product space is log-concave. -/
theorem isLogConcaveMeasure_addHaar
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsLogConcaveMeasure μ := by
  have h : IsLogConcaveMeasure (μ.withDensity (fun _ => (1 : ℝ≥0∞))) :=
    isLogConcaveMeasure_withDensity μ measurable_const (isLogConcaveFun_const 1)
  rwa [show μ.withDensity (fun _ => (1 : ℝ≥0∞)) = μ from withDensity_one] at h

/-- The restricted (and normalized uniform) volume measure on a convex body is log-concave. -/
theorem isLogConcaveMeasure_uniform_convexBody
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (K : ConvexBody E) :
    IsLogConcaveMeasure ((μ (K : Set E))⁻¹ • μ.restrict (K : Set E)) :=
  IsLogConcaveMeasure.smul
    (IsLogConcaveMeasure.restrict_convex (isLogConcaveMeasure_addHaar μ)
      K.isClosed.measurableSet K.convex) _

/-- The standard Gaussian measure `ProbabilityTheory.stdGaussian E` is log-concave. -/
theorem isLogConcaveMeasure_stdGaussian
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    IsLogConcaveMeasure (stdGaussian E) := by
  rw [stdGaussian_eq_withDensity]
  exact isLogConcaveMeasure_withDensity volume
    (ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity)
    isLogConcaveFun_stdGaussianDensity

end LogConcaveMeasure

/-! ### 3. Borell's Lemma and Exponential (`ψ₁`) Tail Decay -/

section BorellLemma

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Borell's geometric set inclusion:** for any convex symmetric set `A ⊆ E` (`∀ x ∈ A, -x ∈ A`)
and `t > 1`, `((t - 1) / (t + 1)) • A + (2 / (t + 1)) • (t • A)ᶜ ⊆ Aᶜ`. -/
lemma borell_set_inclusion {A : Set E} (hAc : Convex ℝ A) (hAs : ∀ x ∈ A, -x ∈ A)
    {t : ℝ} (ht : 1 < t) :
    ((t - 1) / (t + 1)) • A + (2 / (t + 1)) • (t • A)ᶜ ⊆ Aᶜ := by
  rintro z ⟨_, ⟨a, ha, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ hmem
  have ht0 : 0 < t := zero_lt_one.trans ht
  have ht1 : 0 < t + 1 := by linarith
  have hneg : -a ∈ A := hAs a ha
  have hconv : ((t + 1) / (2 * t)) • (((t - 1) / (t + 1)) • a + (2 / (t + 1)) • y) +
      ((t - 1) / (2 * t)) • (-a) ∈ A :=
    hAc hmem hneg (by positivity) (div_nonneg (sub_nonneg.mpr ht.le) (by positivity))
      (by field_simp [ht0.ne']; ring)
  have hcomb : ((t + 1) / (2 * t)) • (((t - 1) / (t + 1)) • a + (2 / (t + 1)) • y) +
      ((t - 1) / (2 * t)) • (-a) = t⁻¹ • y := by
    rw [smul_add, smul_smul, smul_smul, smul_neg]
    have h1 : (t + 1) / (2 * t) * ((t - 1) / (t + 1)) = (t - 1) / (2 * t) := by
      field_simp [ht0.ne', ht1.ne']
    have h2 : (t + 1) / (2 * t) * (2 / (t + 1)) = t⁻¹ := by
      field_simp [ht0.ne', ht1.ne']
    rw [h1, h2]
    abel
  rw [hcomb] at hconv
  exact hy ⟨t⁻¹ • y, hconv, smul_inv_smul₀ ht0.ne' y⟩

/-- **Borell's Lemma (1975):**
for any log-concave probability measure `μ`, symmetric convex measurable `A ⊆ E` with
`0 < μ.real A`, and `t > 1`,
$$\mu((tA)^c) \le \mu(A)\,\left(\frac{1 - \mu(A)}{\mu(A)}\right)^{(t + 1) / 2}.$$ -/
theorem borell_lemma [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) {A : Set E} (hAm : MeasurableSet A)
    (hAc : Convex ℝ A) (hAs : ∀ x ∈ A, -x ∈ A)
    (hA_pos : 0 < μ.real A) {t : ℝ} (ht : 1 < t)
    (htA : MeasurableSet (t • A)) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) := by
  have ht1 : 0 < t + 1 := by linarith
  let α : ℝ := 2 / (t + 1)
  have hα0 : 0 < α := div_pos two_pos ht1
  have hα1 : α < 1 := (div_lt_one ht1).mpr (by linarith)
  have h1α : 1 - α = (t - 1) / (t + 1) := by dsimp only [α]; field_simp [ht1.ne']; ring
  have hlc := hμ hAm htA.compl hα0 hα1
  rw [h1α] at hlc
  have hmono : μ (((t - 1) / (t + 1)) • A + α • (t • A)ᶜ) ≤ μ Aᶜ :=
    measure_mono (borell_set_inclusion hAc hAs ht)
  have hcomb : μ A ^ (1 - α) * μ (t • A)ᶜ ^ α ≤ μ Aᶜ := by
    rw [h1α]
    exact hlc.trans hmono
  have hA_ne : μ A ≠ ⊤ := measure_ne_top μ A
  have hAc_ne : μ Aᶜ ≠ ⊤ := measure_ne_top μ Aᶜ
  have hreal : μ.real A ^ (1 - α) * μ.real (t • A)ᶜ ^ α ≤ μ.real Aᶜ := by
    have hto := ENNReal.toReal_mono hAc_ne hcomb
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_rpow] using hto
  have hcompl : μ.real Aᶜ = 1 - μ.real A := by
    rw [Measure.real, measure_compl hAm hA_ne, measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rw [hcompl] at hreal
  set θ := μ.real A
  set p := μ.real (t • A)ᶜ
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have h1θ_nn : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := by
      simpa [θ, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := μ) (s := A))
    linarith
  have hexp_pos : 0 < (t + 1) / 2 := by positivity
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hA_pos.le _)
    (Real.rpow_nonneg hp_nn _)) hreal hexp_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hp_nn _),
    ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hp_nn] at hpow
  have hα_inv : α * ((t + 1) / 2) = 1 := by dsimp only [α]; field_simp [ht1.ne']
  have h1α_mul : (1 - α) * ((t + 1) / 2) = (t - 1) / 2 := by
    rw [h1α]; field_simp [ht1.ne']
  rw [hα_inv, Real.rpow_one, h1α_mul] at hpow
  have hθ_pow_pos : 0 < θ ^ ((t - 1) / 2) := Real.rpow_pos_of_pos hA_pos _
  have hp_le : p ≤ (1 - θ) ^ ((t + 1) / 2) / θ ^ ((t - 1) / 2) :=
    (le_div_iff₀' hθ_pow_pos).mpr hpow
  refine hp_le.trans_eq ?_
  rw [Real.div_rpow h1θ_nn hA_pos.le]
  have hθ_split : θ ^ ((t + 1) / 2) = θ * θ ^ ((t - 1) / 2) := by
    rw [show (t + 1) / 2 = 1 + (t - 1) / 2 by ring, Real.rpow_add hA_pos, Real.rpow_one]
  rw [hθ_split]
  field_simp [hA_pos.ne', hθ_pow_pos.ne']

/-- **Borell's Lemma** specialized to `IsOriginSymmetric` sets in a normed space. -/
theorem borell_lemma_isOriginSymmetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] {μ : Measure F} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) {A : Set F} (hAm : MeasurableSet A)
    (hAc : Convex ℝ A) (hAs : IsOriginSymmetric A)
    (hA_pos : 0 < μ.real A) {t : ℝ} (ht : 1 < t)
    (htA : MeasurableSet (t • A)) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) :=
  borell_lemma hμ hAm hAc hAs hA_pos ht htA

end BorellLemma

/-! ### 4. Exponential (`ψ₁`) Tails and Reverse Hölder for Seminorms -/

section ReverseHolder

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- **Borell quantile tail bound for a measurable seminorm `N`:**
if `μ.real {x | N x ≤ M} ≥ θ` (with `0 < θ`), then for every `t > 1`,
`μ.real {x | t * M < N x} ≤ θ * ((1 - θ) / θ) ^ ((t + 1) / 2)`. -/
theorem borell_tail_seminorm {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (N : Seminorm ℝ E) (hNm : Measurable N)
    {M θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ μ.real {x | N x ≤ M})
    {t : ℝ} (ht : 1 < t) :
    μ.real {x | t * M < N x} ≤ θ * ((1 - θ) / θ) ^ ((t + 1) / 2) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  let A : Set E := {x | N x ≤ M}
  have hAm : MeasurableSet A := measurableSet_le hNm measurable_const
  have hAc : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change N x ≤ M at hx
    change N y ≤ M at hy
    change N (a • x + b • y) ≤ M
    calc
      N (a • x + b • y) ≤ N (a • x) + N (b • y) := map_add_le_add N _ _
      _ = a * N x + b * N y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * M + b * M := by nlinarith
      _ = M := by rw [← add_mul, hab, one_mul]
  have hAs : ∀ x ∈ A, -x ∈ A := fun x hx => by
    change N (-x) ≤ M
    rwa [map_neg_eq_map]
  have htA_eq : t • A = {x | N x ≤ t * M} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change N (t • a) ≤ t * M
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left ha ht0.le
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht0.ne' x⟩
      change N (t⁻¹ • x) ≤ M
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      exact (inv_mul_le_iff₀ ht0).mpr hx
  have htAm : MeasurableSet (t • A) := htA_eq ▸ measurableSet_le hNm measurable_const
  have hcompl_eq : (t • A)ᶜ = {x | t * M < N x} := by
    rw [htA_eq]; ext x; simp [not_le]
  have hB := borell_lemma hμ hAm hAc hAs (hθ0.trans_le hθ) ht htAm
  rw [hcompl_eq] at hB
  refine hB.trans ?_
  set s := μ.real A
  have hs_pos : 0 < s := hθ0.trans_le hθ
  have hs_le_one : s ≤ 1 := by
    simpa [s, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := μ) (s := A))
  have hrewrite : ∀ r : ℝ, 0 < r → r ≤ 1 →
      r * ((1 - r) / r) ^ ((t + 1) / 2) = (1 - r) ^ ((t + 1) / 2) / r ^ ((t - 1) / 2) :=
    fun r hr0 hr1 => by
      rw [Real.div_rpow (sub_nonneg.mpr hr1) hr0.le]
      have hr_split : r ^ ((t + 1) / 2) = r * r ^ ((t - 1) / 2) := by
        rw [show (t + 1) / 2 = 1 + (t - 1) / 2 by ring, Real.rpow_add hr0, Real.rpow_one]
      rw [hr_split]
      have hden : 0 < r ^ ((t - 1) / 2) := Real.rpow_pos_of_pos hr0 _
      field_simp [hr0.ne', hden.ne']
  rw [hrewrite s hs_pos hs_le_one, hrewrite θ hθ0 (hθ.trans hs_le_one)]
  exact div_le_div₀ (Real.rpow_nonneg (sub_nonneg.mpr (hθ.trans hs_le_one)) _)
    (Real.rpow_le_rpow (sub_nonneg.mpr hs_le_one) (by linarith) (by positivity))
    (Real.rpow_pos_of_pos hθ0 _)
    (Real.rpow_le_rpow hθ0.le hθ (by linarith))

/-- **Mean-based exponential (`ψ₁`) tail bound for a measurable seminorm:**
under any log-concave probability measure `μ`, setting `I := ∫ x, N x ∂μ > 0`, for ALL `t : ℝ`:
$$\mu(\{x \mid 3\,t\,I < N(x)\}) \le 2\,\exp\!\left(-\frac{\log 2}{2}\,t\right).$$ -/
theorem borell_exp_tail_seminorm {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (N : Seminorm ℝ E) (hNm : Measurable N)
    (hNint : Integrable N μ) (hI : 0 < ∫ x, N x ∂μ) (t : ℝ) :
    μ.real {x | t * (3 * ∫ x, N x ∂μ) < N x} ≤ 2 * Real.exp (-(Real.log 2 / 2) * t) := by
  set I := ∫ x, N x ∂μ
  have hM : 0 < 3 * I := by positivity
  by_cases ht1 : 1 < t
  · have hmarkov : μ.real {x | 3 * I < N x} ≤ 1 / 3 := by
      have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => apply_nonneg N x)
        hNint (3 * I)
      have hsub : {x | 3 * I < N x} ⊆ {x | 3 * I ≤ N x} :=
        fun x hx => le_of_lt (show 3 * I < N x from hx)
      have h2 : 3 * I * μ.real {x | 3 * I < N x} ≤ I :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hM.le).trans h1
      linarith [((le_div_iff₀' hM).mpr h2), show I / (3 * I) = 1 / 3 by field_simp [hI.ne']]
    have hθ : (2 / 3 : ℝ) ≤ μ.real {x | N x ≤ 3 * I} := by
      have hcompl : ({x | 3 * I < N x})ᶜ = {x | N x ≤ 3 * I} := by ext x; simp [not_lt]
      have hmeas : MeasurableSet {x | 3 * I < N x} := measurableSet_lt measurable_const hNm
      have heq : μ.real {x | N x ≤ 3 * I} = 1 - μ.real {x | 3 * I < N x} := by
        rw [← hcompl, Measure.real, measure_compl hmeas (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        rfl
      linarith
    have hB := borell_tail_seminorm hμ N hNm (by norm_num : (0 : ℝ) < 2 / 3) hθ ht1
    refine hB.trans ?_
    have hratio : (1 - (2 / 3 : ℝ)) / (2 / 3) = (2 : ℝ)⁻¹ := by norm_num
    rw [hratio, Real.inv_rpow two_pos.le, Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp : Real.exp (-(Real.log 2 * ((t + 1) / 2))) ≤ Real.exp (-(Real.log 2 / 2) * t) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    calc
      (2 / 3 : ℝ) * Real.exp (-(Real.log 2 * ((t + 1) / 2)))
        ≤ 2 * Real.exp (-(Real.log 2 * ((t + 1) / 2))) := by gcongr; norm_num
      _ ≤ 2 * Real.exp (-(Real.log 2 / 2) * t) := by gcongr
  · push Not at ht1
    have hle1 : μ.real {x | t * (3 * I) < N x} ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := μ) (s := {x | t * (3 * I) < N x}))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrhs : (1 : ℝ) ≤ 2 * Real.exp (-(Real.log 2 / 2) * t) := by
      have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-(Real.log 2 / 2) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.exp_neg, Real.exp_log two_pos] at h1
      linarith
    exact hle1.trans hrhs

/-- Elementary pointwise bound `u ^ α * exp (-u) ≤ α ^ α` for all `α ≥ 0, u ≥ 0`. -/
private lemma rpow_mul_exp_neg_le {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    u ^ α * Real.exp (-u) ≤ α ^ α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  · have h1 : u / α ≤ Real.exp (u / α) := by
      linarith [Real.add_one_le_exp (u / α)]
    have h2 : (u / α) ^ α ≤ Real.exp u := by
      calc
        (u / α) ^ α ≤ (Real.exp (u / α)) ^ α :=
          Real.rpow_le_rpow (div_nonneg hu hα) h1 hα
        _ = Real.exp u := by rw [← Real.exp_mul, div_mul_cancel₀ _ hα_pos.ne']
    rw [Real.div_rpow hu hα, div_le_iff₀ (Real.rpow_pos_of_pos hα_pos α)] at h2
    calc
      u ^ α * Real.exp (-u) ≤ (Real.exp u * α ^ α) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = α ^ α := by rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

/-- **Kahane–Khintchine / Reverse Hölder Inequality for Log-Concave Measures:**
for any log-concave probability measure `μ`, measurable seminorm `N`, and real `p ≥ 1`:
$$\left(\int_E N(x)^p\,d\mu(x)\right)^{1/p} \le \frac{24}{\log 2}\,p \int_E N(x)\,d\mu(x),$$
and `x ↦ N(x)^p` is `μ`-integrable. -/
theorem logConcave_lp_le_l1_seminorm {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (N : Seminorm ℝ E) (hNm : Measurable N)
    (hNint : Integrable N μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x => N x ^ p) μ ∧
      (∫ x, N x ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, N x ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set I := ∫ x, N x ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun x => apply_nonneg N x
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hae : N =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => apply_nonneg N x) hNint).mp hI0.symm
    have haep : (fun x => N x ^ p) =ᵐ[μ] (fun _ => (0 : ℝ)) :=
      hae.mono fun x hx => by simp [hx, Real.zero_rpow hp0.ne']
    refine ⟨(integrable_const (0 : ℝ)).congr haep.symm, ?_⟩
    rw [integral_congr_ae haep, integral_zero, Real.zero_rpow (one_div_pos.mpr hp0).ne',
      ← hI0, mul_zero]
  · let M : ℝ := 3 * I
    have hM : 0 < M := by positivity
    let c : ℝ := Real.log 2 / 2
    have hc : 0 < c := by dsimp only [c]; positivity
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (ae_of_all μ fun x => apply_nonneg N x) hNm.aemeasurable hp0
    have htail : ∀ s : ℝ, 0 < s →
        μ {x | s < N x} ≤ ENNReal.ofReal (2 * Real.exp (-(c / M) * s)) := fun s hs => by
      have h := borell_exp_tail_seminorm hμ N hNm hNint hI_pos (s / M)
      have hset : {x | s / M * M < N x} = {x | s < N x} := by
        ext x; simp [div_mul_cancel₀ _ hM.ne']
      have hexp_eq : -(Real.log 2 / 2) * (s / M) = -(c / M) * s := by
        dsimp only [c]; ring
      rw [hset, hexp_eq] at h
      have hfin : μ {x | s < N x} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal h
    let a : ℝ := c / (2 * M)
    have ha : 0 < a := by positivity
    have hpoint : ∀ s : ℝ, 0 < s →
        2 * Real.exp (-(c / M) * s) * s ^ (p - 1) ≤
          2 * (p / a) ^ (p - 1) * Real.exp (-a * s) := fun s hs => by
      have h1 := rpow_mul_exp_neg_le (sub_nonneg.mpr hp) (mul_nonneg ha.le hs.le)
      rw [Real.mul_rpow ha.le hs.le] at h1
      have h2 : (p - 1) ^ (p - 1) ≤ p ^ (p - 1) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hp) (by linarith) (sub_nonneg.mpr hp)
      have h3 : s ^ (p - 1) * Real.exp (-a * s) ≤ (p / a) ^ (p - 1) := by
        rw [Real.div_rpow hp0.le ha.le, le_div_iff₀' (Real.rpow_pos_of_pos ha _)]
        calc
          a ^ (p - 1) * (s ^ (p - 1) * Real.exp (-a * s))
            = a ^ (p - 1) * s ^ (p - 1) * Real.exp (-(a * s)) := by ring_nf
          _ ≤ (p - 1) ^ (p - 1) := h1
          _ ≤ p ^ (p - 1) := h2
      have hexp_split : Real.exp (-(c / M) * s) = Real.exp (-a * s) * Real.exp (-a * s) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [a]
        field_simp [hM.ne']
        ring
      rw [hexp_split]
      calc
        2 * (Real.exp (-a * s) * Real.exp (-a * s)) * s ^ (p - 1)
          = 2 * (s ^ (p - 1) * Real.exp (-a * s)) * Real.exp (-a * s) := by ring
        _ ≤ 2 * (p / a) ^ (p - 1) * Real.exp (-a * s) := by gcongr
    have hexp_int : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * s)) =
        ENNReal.ofReal (a⁻¹) := by
      have hint : IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
      have hval : ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) = a⁻¹ := by
        have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
        simpa [neg_div, neg_neg, one_div] using h
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun s => (Real.exp_pos _).le), hval]
    have hlint_bound : ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ ≤
        ENNReal.ofReal (2 * (p / a) ^ p) := by
      rw [hlc]
      calc
        ENNReal.ofReal p * ∫⁻ s in Ioi 0, μ {x | s < N x} * ENNReal.ofReal (s ^ (p - 1))
          ≤ ENNReal.ofReal p * ∫⁻ s in Ioi 0,
              ENNReal.ofReal (2 * (p / a) ^ (p - 1) * Real.exp (-a * s)) := by
            have hmono :
                ∫⁻ s in Ioi (0 : ℝ), μ {x | s < N x} * ENNReal.ofReal (s ^ (p - 1)) ≤
                ∫⁻ s in Ioi (0 : ℝ),
                  ENNReal.ofReal (2 * (p / a) ^ (p - 1) * Real.exp (-a * s)) := by
              refine setLIntegral_mono_ae' (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
                (ae_of_all _ fun s hs => ?_)
              calc
                μ {x | s < N x} * ENNReal.ofReal (s ^ (p - 1))
                  ≤ ENNReal.ofReal (2 * Real.exp (-(c / M) * s)) *
                      ENNReal.ofReal (s ^ (p - 1)) := by
                    gcongr; exact htail s hs
                _ = ENNReal.ofReal (2 * Real.exp (-(c / M) * s) * s ^ (p - 1)) :=
                    (ENNReal.ofReal_mul (by positivity)).symm
                _ ≤ ENNReal.ofReal (2 * (p / a) ^ (p - 1) * Real.exp (-a * s)) :=
                    ENNReal.ofReal_le_ofReal (hpoint s hs)
            gcongr
        _ = ENNReal.ofReal p * (ENNReal.ofReal (2 * (p / a) ^ (p - 1)) *
              ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-a * s))) := by
            congr 1
            have hcongr : ∫⁻ s in Ioi (0 : ℝ),
                ENNReal.ofReal (2 * (p / a) ^ (p - 1) * Real.exp (-a * s)) =
                ∫⁻ s in Ioi (0 : ℝ),
                  ENNReal.ofReal (2 * (p / a) ^ (p - 1)) * ENNReal.ofReal (Real.exp (-a * s)) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
              rw [ENNReal.ofReal_mul (by positivity)]
            have hm_exp : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-a * s))) :=
              ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).measurable
            rw [hcongr, lintegral_const_mul _ hm_exp]
        _ = ENNReal.ofReal (2 * (p / a) ^ p) := by
            rw [hexp_int, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hp0.le]
            congr 1
            have hpa : 0 < p / a := by positivity
            have hpow_eq : (p / a) ^ p = (p / a) ^ (p - 1) * (p / a) := by
              rw [← Real.rpow_add_one hpa.ne', sub_add_cancel]
            rw [hpow_eq, div_eq_mul_inv]
            ring
    have hint_p : Integrable (fun x => N x ^ p) μ := by
      refine ⟨(hNm.pow_const p).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x => Real.rpow_nonneg (apply_nonneg N x) p)]
      exact hlint_bound.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_p, ?_⟩
    have hint_le : ∫ x, N x ^ p ∂μ ≤ 2 * (p / a) ^ p := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_p
          (ae_of_all μ fun x => Real.rpow_nonneg (apply_nonneg N x) p)]
      exact hlint_bound
    have hrpow_le := Real.rpow_le_rpow
      (integral_nonneg fun x => Real.rpow_nonneg (apply_nonneg N x) p)
      hint_le (one_div_pos.mpr hp0).le
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg (by positivity) p),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow_le
    have h2_le : (2 : ℝ) ^ (1 / p) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hp0).mpr hp)
        _ = 2 := Real.rpow_one 2
    refine hrpow_le.trans ?_
    have hpa_eq : p / a = (12 / Real.log 2) * p * I := by
      dsimp only [a, c, M]
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog]
      ring
    rw [hpa_eq]
    have hnn : 0 ≤ (12 / Real.log 2) * p * I := by
      have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    calc
      (2 : ℝ) ^ (1 / p) * ((12 / Real.log 2) * p * I)
        ≤ 2 * ((12 / Real.log 2) * p * I) := mul_le_mul_of_nonneg_right h2_le hnn
      _ = (24 / Real.log 2) * p * I := by ring

/-- **Reverse Hölder / Kahane–Khintchine for linear functionals** `x ↦ |⟪x, u⟫|` under any
log-concave probability measure `μ`. -/
theorem logConcave_lp_le_l1_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] (hμ : IsLogConcaveMeasure μ)
    (u : F) (hint : Integrable (fun x : F => |⟪x, u⟫|) μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : F => |⟪x, u⟫| ^ p) μ ∧
      (∫ x, |⟪x, u⟫| ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, |⟪x, u⟫| ∂μ := by
  let N : Seminorm ℝ F :=
    { toFun := fun x => |⟪x, u⟫|
      map_zero' := by simp
      add_le' := fun x y => by rw [inner_add_left]; exact abs_add_le _ _
      neg' := fun x => by simp [inner_neg_left]
      smul' := fun c x => by
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul, Real.norm_eq_abs] }
  have hNm : Measurable N := (continuous_id.inner continuous_const).abs.measurable
  exact logConcave_lp_le_l1_seminorm hμ N hNm hint hp

end ReverseHolder

end

end ConvexGeom
