/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.LogConcave
public import ConvexGeom.Util.Measure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Real-Valued Log-Concave Functions and 1D Log-Concave Inequalities

This module provides a unified `ℝ`-valued log-concavity predicate `IsLogConcaveReal`, bridge
lemmas to `IsLogConcaveFun` (`ℝ≥0∞`-valued) and compact-interval log-concavity, automatic
measurability and polynomial-moment integrability on `ℝ`, and the 1-dimensional Fradelizi and
Hensley inequalities used in `Affine.Isotropic`.

## Main definitions

* `ConvexGeom.IsLogConcaveReal`: a function `f : E → ℝ` is nonnegative and satisfies
  `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y` and `t ∈ (0, 1)`.

## Main statements

* `ConvexGeom.isLogConcaveReal_iff_isLogConcaveFun`, `ConvexGeom.isLogConcaveReal_of_Icc`,
  `ConvexGeom.IsLogConcaveReal.comp_neg`, `ConvexGeom.IsLogConcaveReal.const_mul`,
  `ConvexGeom.IsLogConcaveReal.div_const`: bridges and algebraic closure.
* `ConvexGeom.IsLogConcaveReal.measurable`, `ConvexGeom.IsLogConcaveReal.integrable_pow_mul`:
  every integrable real log-concave function on `ℝ` is Borel measurable and has integrable
  polynomial moments `t ↦ t ^ k * f t` for all `k : ℕ`.
* `ConvexGeom.fradelizi_one_dim`: Fradelizi's 1D peak inequality `f t ≤ e * f 0`.
* `ConvexGeom.hensley_lower_one_dim`, `ConvexGeom.hensley_upper_half_one_dim`: 1D Hensley
  lower and half-line upper second-moment bounds.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Real-Valued Log-Concave Functions and Bridges -/

section RealLogConcave

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is **log-concave** if it is nonnegative everywhere and
satisfies `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y ∈ E` and `t ∈ (0, 1)`.
-/
@[expose]
def IsLogConcaveReal (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
    ∀ (x y : E) {t : ℝ}, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

lemma IsLogConcaveReal.nonneg {f : E → ℝ} (hf : IsLogConcaveReal f) (x : E) : 0 ≤ f x :=
  hf.1 x

/-- Bridge between real-valued `IsLogConcaveReal` and `ℝ≥0∞`-valued `IsLogConcaveFun`. -/
theorem isLogConcaveReal_iff_isLogConcaveFun {f : E → ℝ} :
    IsLogConcaveReal f ↔
      (∀ x, 0 ≤ f x) ∧ IsLogConcaveFun (fun x => ENNReal.ofReal (f x)) := by
  constructor
  · rintro ⟨hnn, hlc⟩
    refine ⟨hnn, fun x y t ht0 ht1 => ?_⟩
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) (sub_nonneg.mpr ht1.le),
      ENNReal.ofReal_rpow_of_nonneg (hnn y) ht0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn x) _)]
    exact ENNReal.ofReal_le_ofReal (hlc x y ht0 ht1)
  · rintro ⟨hnn, hlc⟩
    refine ⟨hnn, fun x y t ht0 ht1 => ?_⟩
    have h := hlc x y ht0 ht1
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) (sub_nonneg.mpr ht1.le),
      ENNReal.ofReal_rpow_of_nonneg (hnn y) ht0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn x) _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hnn _)).mp h

lemma IsLogConcaveReal.isLogConcaveFun {f : E → ℝ} (hf : IsLogConcaveReal f) :
    IsLogConcaveFun (fun x => ENNReal.ofReal (f x)) :=
  (isLogConcaveReal_iff_isLogConcaveFun.mp hf).2

lemma IsLogConcaveReal.const_mul {f : E → ℝ} (hf : IsLogConcaveReal f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcaveReal (fun x => c * f x) := by
  refine ⟨fun x => mul_nonneg hc (hf.1 x), fun x y t ht0 ht1 => ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [Real.zero_rpow (sub_pos.mpr ht1).ne']
  · rw [Real.mul_rpow hc (hf.1 x), Real.mul_rpow hc (hf.1 y)]
    calc
      c ^ (1 - t) * f x ^ (1 - t) * (c ^ t * f y ^ t)
        = (c ^ (1 - t) * c ^ t) * (f x ^ (1 - t) * f y ^ t) := by ring
      _ = c * (f x ^ (1 - t) * f y ^ t) := by
          rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ c * f ((1 - t) • x + t • y) :=
          mul_le_mul_of_nonneg_left (hf.2 x y ht0 ht1) hc

lemma IsLogConcaveReal.div_const {f : E → ℝ} (hf : IsLogConcaveReal f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcaveReal (fun x => f x / c) := by
  simpa only [div_eq_inv_mul] using hf.const_mul (inv_nonneg.mpr hc)

lemma IsLogConcaveReal.convex_superlevel {f : E → ℝ} (hf : IsLogConcaveReal f) (c : ℝ) :
    Convex ℝ {x : E | c ≤ f x} := by
  rcases le_or_gt c 0 with hc | hc
  · have huniv : {x : E | c ≤ f x} = Set.univ := by
      ext x; simp [hc.trans (hf.1 x)]
    rw [huniv]
    exact convex_univ
  · have heq : {x : E | c ≤ f x} = {x : E | ENNReal.ofReal c ≤ ENNReal.ofReal (f x)} := by
      ext x
      simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (hf.1 x)]
    rw [heq]
    exact hf.isLogConcaveFun.convex_superlevel (ENNReal.ofReal c)

end RealLogConcave

section RealLogConcaveGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma IsLogConcaveReal.comp_neg {f : E → ℝ} (hf : IsLogConcaveReal f) :
    IsLogConcaveReal (fun x => f (-x)) := by
  refine ⟨fun x => hf.1 (-x), fun x y t ht0 ht1 => ?_⟩
  have harg : (1 - t) • (-x) + t • (-y) = -((1 - t) • x + t • y) := by
    rw [smul_neg, smul_neg, ← neg_add]
  simpa only [harg] using hf.2 (-x) (-y) ht0 ht1

end RealLogConcaveGroup

/-! ### 2. 1D Measurability, Compact-Support Bridge, and Moment Integrability -/

section OneDimMoments

/-- A nonnegative function `f : ℝ → ℝ` that vanishes outside `Icc a b` and is log-concave on
`Icc a b` is globally `IsLogConcaveReal`. -/
theorem isLogConcaveReal_of_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_lc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ θ : ℝ, 0 < θ → θ < 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)) :
    IsLogConcaveReal f := by
  refine ⟨hf_nn, fun x y t ht0 ht1 => ?_⟩
  by_cases hx : x ∈ Icc a b
  · by_cases hy : y ∈ Icc a b
    · simpa only [smul_eq_mul] using hf_lc x hx y hy t ht0 ht1
    · rw [hf_zero y hy, Real.zero_rpow ht0.ne', mul_zero]
      exact hf_nn _
  · rw [hf_zero x hx, Real.zero_rpow (sub_pos.mpr ht1).ne', zero_mul]
    exact hf_nn _

/-- Every 1-dimensional real log-concave function is Borel measurable (its superlevel sets are
intervals). -/
lemma IsLogConcaveReal.measurable {f : ℝ → ℝ} (hf : IsLogConcaveReal f) : Measurable f :=
  measurable_of_Ici fun c => (hf.convex_superlevel c).ordConnected.measurableSet

/-- **Polynomial Moment Integrability for 1D Log-Concave Densities:**
for any integrable real log-concave function `f : ℝ → ℝ` and every `k : ℕ`,
`t ↦ t ^ k * f t` is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem IsLogConcaveReal.integrable_pow_mul {f : ℝ → ℝ} (hf : IsLogConcaveReal f)
    (hf_int : Integrable f volume) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * f t) volume := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hf_int
  have hZ_nn : 0 ≤ ∫ t : ℝ, f t := integral_nonneg hf.1
  rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
  · have hae : f =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hf.1 hf_int).mp hZ0.symm
    refine (integrable_zero ℝ ℝ volume).congr ?_
    filter_upwards [hae] with t ht
    simp [ht]
  · set Z : ℝ := ∫ t : ℝ, f t
    let p : ℝ → ℝ := fun t => f t / Z
    have hp_lc : IsLogConcaveReal p := hf.div_const hZ_pos.le
    have hp_meas : Measurable p := hp_lc.measurable
    have hp_int : Integrable p volume := hf_int.div_const Z
    have hp_tot : ∫⁻ t : ℝ, ENNReal.ofReal (p t) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_lc.1)]
      have h1 : ∫ t : ℝ, p t = 1 := by
        dsimp only [p]; rw [integral_div, div_self hZ_pos.ne']
      rw [h1, ENNReal.ofReal_one]
    let μ : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (p t))
    have : IsProbabilityMeasure μ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hp_tot]⟩
    have hμ_lc : IsLogConcaveMeasure μ :=
      isLogConcaveMeasure_withDensity volume hp_meas.ennreal_ofReal hp_lc.isLogConcaveFun
    let N : Seminorm ℝ ℝ :=
      { toFun := fun t => |t|
        map_zero' := abs_zero
        add_le' := abs_add_le
        neg' := abs_neg
        smul' := fun c t => by rw [smul_eq_mul, abs_mul, Real.norm_eq_abs] }
    have hNm : Measurable N := continuous_abs.measurable
    -- Choose `M = n + 1 > 0` with `μ.real {t | |t| ≤ M} ≥ 2 / 3`.
    have hmono : Monotone fun n : ℕ => {t : ℝ | N t ≤ (n : ℝ) + 1} := fun m n hmn t ht => by
      change N t ≤ (m : ℝ) + 1 at ht
      change N t ≤ (n : ℝ) + 1
      exact ht.trans (by gcongr)
    have hunion : (⋃ n : ℕ, {t : ℝ | N t ≤ (n : ℝ) + 1}) = Set.univ := by
      ext t; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (N t)
      exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n : ℕ => μ {t : ℝ | N t ≤ (n : ℝ) + 1}) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rwa [hunion, measure_univ] at h
    have hlt : ENNReal.ofReal (2 / 3 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
    set M : ℝ := (n : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hθ : (2 / 3 : ℝ) ≤ μ.real {t : ℝ | N t ≤ M} := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ _) hn.le
      rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] at h1
    -- Exponential tail decay for `N` via `borell_tail_seminorm`, yielding `Integrable N μ`.
    set c : ℝ := Real.log 2 / (2 * M)
    have hc_pos : 0 < c := div_pos (Real.log_pos one_lt_two) (by positivity)
    have htail : ∀ s : ℝ, 0 < s →
        μ {t : ℝ | s < N t} ≤ ENNReal.ofReal (2 * Real.exp (-c * s)) := fun s _ => by
      have hreal : μ.real {t : ℝ | s < N t} ≤ 2 * Real.exp (-c * s) := by
        by_cases hgt : 1 < s / M
        · have hB := borell_tail_seminorm hμ_lc N hNm (by norm_num : (0 : ℝ) < 2 / 3) hθ hgt
          have hset : {t : ℝ | s / M * M < N t} = {t : ℝ | s < N t} := by
            ext t; simp [div_mul_cancel₀ _ hM_pos.ne']
          rw [hset] at hB
          refine hB.trans ?_
          have hratio : (1 - (2 / 3 : ℝ)) / (2 / 3) = (2 : ℝ)⁻¹ := by norm_num
          rw [hratio, Real.inv_rpow two_pos.le, Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
          have hexp : Real.exp (-(Real.log 2 * ((s / M + 1) / 2))) ≤ Real.exp (-c * s) := by
            refine Real.exp_le_exp.mpr ?_
            have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
            have heq : -c * s = -(Real.log 2 * (s / M / 2)) := by
              dsimp only [c]; field_simp [hM_pos.ne']
            rw [heq]; nlinarith
          calc
            (2 / 3 : ℝ) * Real.exp (-(Real.log 2 * ((s / M + 1) / 2)))
              ≤ 2 * Real.exp (-(Real.log 2 * ((s / M + 1) / 2))) := by gcongr; norm_num
            _ ≤ 2 * Real.exp (-c * s) := by gcongr
        · push Not at hgt
          have hle1 : μ.real {t : ℝ | s < N t} ≤ 1 := by
            simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
              (prob_le_one (μ := μ) (s := {t : ℝ | s < N t}))
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hrhs : (1 : ℝ) ≤ 2 * Real.exp (-c * s) := by
            have hcs : -Real.log 2 ≤ -c * s := by
              have h1 : c * s = (Real.log 2 / 2) * (s / M) := by
                dsimp only [c]; field_simp [hM_pos.ne']
              rw [neg_mul, h1]; nlinarith
            have h2 := Real.exp_le_exp.mpr hcs
            rw [Real.exp_neg, Real.exp_log two_pos] at h2
            linarith
          exact hle1.trans hrhs
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hN_int : Integrable N μ := by
      refine ⟨hNm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => apply_nonneg N t),
        lintegral_eq_lintegral_meas_lt (μ := μ) (ae_of_all _ fun t => apply_nonneg N t)
          hNm.aemeasurable]
      have hmono_int : ∫⁻ s in Ioi (0 : ℝ), μ {t : ℝ | s < N t} ≤
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-c * s)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ htail)
      have hexp_int : IntegrableOn (fun s : ℝ => 2 * Real.exp (-c * s)) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0).const_mul 2
      have hfin : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-c * s)) < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
          (ae_of_all _ fun s => by positivity)]
        exact ENNReal.ofReal_lt_top
      exact hmono_int.trans_lt hfin
    -- Upgrade to `k`-th moment via `logConcave_lp_le_l1_seminorm`.
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have hNk_int : Integrable (fun t : ℝ => N t ^ (k : ℝ)) μ :=
      (logConcave_lp_le_l1_seminorm hμ_lc N hNm hN_int hk1).1
    have hNk_nat : Integrable (fun t : ℝ => |t| ^ k) μ := by
      refine hNk_int.congr (ae_of_all _ fun t => ?_)
      dsimp only
      rw [Real.rpow_natCast]
      rfl
    have hvol_int : Integrable (fun t : ℝ => p t • |t| ^ k) volume :=
      (integrable_withDensity_iff_integrable_smul₀'
        (μ := (volume : Measure ℝ))
        (f := fun t => ENNReal.ofReal (p t))
        hp_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hNk_nat |>.congr (ae_of_all _ fun t => by
          simp [ENNReal.toReal_ofReal (hp_lc.1 t)])
    refine (hvol_int.const_mul Z).mono'
      ((continuous_pow k).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.1 t)]
    have heq : Z * (p t • |t| ^ k) = |t| ^ k * f t := by
      dsimp only [p]; rw [smul_eq_mul]; field_simp [hZ_pos.ne']
    rw [heq]

end OneDimMoments

/-! ### 3. One-Dimensional Fradelizi and Hensley Inequalities -/

section OneDimLogConcave

/-- **Fradelizi's One-Dimensional Inequality (1997):**
if `f : ℝ → ℝ` is nonnegative, vanishes outside `[a, b]` (`a < 0 < b`), is log-concave on
`[a, b]`, integrable, satisfies `∫ t * f t = 0`, and `f 0 > 0`, then `f t ≤ e * f 0` for all
`t : ℝ`. -/
theorem fradelizi_one_dim {a b : ℝ} (ha : a < 0) (hb : 0 < b) {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_lc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ θ : ℝ, 0 < θ → θ < 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y))
    (hf_int : Integrable f volume) (hf0 : 0 < f 0) (hf_cent : ∫ t, t * f t = 0) :
    ∀ t : ℝ, f t ≤ Real.exp 1 * f 0 := by
  -- Helper proving the bound for any `t₀ > 0` (then apply to `t ↦ f (-t)` for `t₀ < 0`).
  have hpos_side : ∀ {a' b' : ℝ} (_ha' : a' < 0) (_hb' : 0 < b') {g : ℝ → ℝ}
      (_hg_nn : ∀ t, 0 ≤ g t) (_hg_zero : ∀ t, t ∉ Icc a' b' → g t = 0)
      (_hg_lc : ∀ x ∈ Icc a' b', ∀ y ∈ Icc a' b', ∀ θ : ℝ, 0 < θ → θ < 1 →
        g x ^ (1 - θ) * g y ^ θ ≤ g ((1 - θ) * x + θ * y))
      (_hg_int : Integrable g volume) (_hg0 : 0 < g 0) (_hg_cent : ∫ t, t * g t = 0)
      {t₀ : ℝ} (_ht₀ : 0 < t₀), g t₀ ≤ Real.exp 1 * g 0 := by
    intro a' b' ha' hb' g hg_nn hg_zero hg_lc hg_int hg0 hg_cent t₀ ht₀
    by_cases hle : g t₀ ≤ g 0
    · exact hle.trans (le_mul_of_one_le_left hg0.le (Real.one_le_exp zero_le_one))
    have hgt : g 0 < g t₀ := not_le.mp hle
    have ht₀_le : t₀ ≤ b' := by
      by_contra hnb
      have := hg_zero t₀ (fun hm => hnb hm.2)
      linarith
    have ht₀_mem : t₀ ∈ Icc a' b' := ⟨ha'.le.trans ht₀.le, ht₀_le⟩
    have h0_mem : (0 : ℝ) ∈ Icc a' b' := ⟨ha'.le, hb'.le⟩
    set α : ℝ := Real.log (g t₀ / g 0) / t₀
    have hratio : 1 < g t₀ / g 0 := (one_lt_div hg0).mpr hgt
    have hα_pos : 0 < α := div_pos (Real.log_pos hratio) ht₀
    have hg_t0_eq : g t₀ = g 0 * Real.exp (α * t₀) := by
      have : α * t₀ = Real.log (g t₀ / g 0) := div_mul_cancel₀ _ ht₀.ne'
      rw [this, Real.exp_log (div_pos (hg0.trans hgt) hg0), mul_div_cancel₀ _ hg0.ne']
    -- Upper bound on `[a', 0)`: `g t ≤ g 0 * exp (α * t)`.
    have hupper_neg : ∀ t ∈ Icc a' 0, g t ≤ g 0 * Real.exp (α * t) := fun t ht => by
      rcases ht.2.eq_or_lt with rfl | ht_neg
      · simp
      by_cases hgt0 : g t = 0
      · rw [hgt0]; positivity
      have hgt_pos : 0 < g t := lt_of_le_of_ne (hg_nn t) (Ne.symm hgt0)
      have ht_mem : t ∈ Icc a' b' := ⟨ht.1, ht_neg.le.trans hb'.le⟩
      have hden : 0 < t₀ - t := by linarith
      set θ : ℝ := (-t) / (t₀ - t)
      have hθ0 : 0 < θ := div_pos (neg_pos.mpr ht_neg) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
      have h1θ : 1 - θ = t₀ / (t₀ - t) := by dsimp only [θ]; field_simp [hden.ne']; ring
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
      have hcomb := hg_lc t ht_mem t₀ ht₀_mem θ hθ0 hθ1
      have harg : (1 - θ) * t + θ * t₀ = 0 := by
        rw [h1θ]; dsimp only [θ]; field_simp [hden.ne']; ring
      rw [harg, hg_t0_eq, Real.mul_rpow hg0.le (Real.exp_pos _).le, ← Real.exp_mul] at hcomb
      have hpow1 : g 0 = g 0 ^ (1 - θ) * g 0 ^ θ := by
        rw [← Real.rpow_add hg0, sub_add_cancel, Real.rpow_one]
      have hdiv : g t ^ (1 - θ) * Real.exp (α * t₀ * θ) ≤ g 0 ^ (1 - θ) := by
        have h' : g t ^ (1 - θ) * Real.exp (α * t₀ * θ) * g 0 ^ θ ≤
            g 0 ^ (1 - θ) * g 0 ^ θ := by
          calc
            g t ^ (1 - θ) * Real.exp (α * t₀ * θ) * g 0 ^ θ
              = g t ^ (1 - θ) * (g 0 ^ θ * Real.exp (α * t₀ * θ)) := by ring
            _ ≤ g 0 := hcomb
            _ = g 0 ^ (1 - θ) * g 0 ^ θ := hpow1
        exact le_of_mul_le_mul_right h' (Real.rpow_pos_of_pos hg0 θ)
      have hrp := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr h1θ_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hgt_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul hgt_pos.le, ← Real.rpow_mul hg0.le, mul_inv_cancel₀ h1θ_pos.ne',
        Real.rpow_one, Real.rpow_one, ← Real.exp_mul] at hrp
      have hexp_eq : α * t₀ * θ * (1 - θ)⁻¹ = -(α * t) := by
        rw [h1θ]; dsimp only [θ]; field_simp [hden.ne', ht₀.ne']
      rw [hexp_eq] at hrp
      have hmul := mul_le_mul_of_nonneg_right hrp (Real.exp_pos (α * t)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    -- Lower bound on `[0, t₀]`: `g 0 * exp (α * t) ≤ g t`.
    have hlower_pos : ∀ t ∈ Icc 0 t₀, g 0 * Real.exp (α * t) ≤ g t := fun t ht => by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · exact hg_t0_eq.ge
      set θ : ℝ := t / t₀
      have hθ0 : 0 < θ := div_pos ht_pos ht₀
      have hθ1 : θ < 1 := (div_lt_one ht₀).mpr ht_lt
      have hcomb := hg_lc 0 h0_mem t₀ ht₀_mem θ hθ0 hθ1
      have harg : (1 - θ) * 0 + θ * t₀ = t := by
        dsimp only [θ]; rw [mul_zero, zero_add, div_mul_cancel₀ _ ht₀.ne']
      rw [harg, hg_t0_eq, Real.mul_rpow hg0.le (Real.exp_pos _).le, ← Real.exp_mul] at hcomb
      have hlhs : g 0 ^ (1 - θ) * (g 0 ^ θ * Real.exp (α * t₀ * θ)) = g 0 * Real.exp (α * t) := by
        rw [← mul_assoc, ← Real.rpow_add hg0, sub_add_cancel, Real.rpow_one]
        congr 2; dsimp only [θ]; field_simp [ht₀.ne']
      rwa [hlhs] at hcomb
    -- Integrate `t * g t` on `[a', 0]` and `[0, t₀]` via finite FTC.
    have htg_int : Integrable (fun t : ℝ => t * g t) volume :=
      integrable_continuous_mul_of_eq_zero_outside_Icc hg_int hg_zero continuous_id
    set F : ℝ → ℝ := fun t => ((α * t - 1) / α ^ 2) * Real.exp (α * t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (t * Real.exp (α * t)) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => (α * x - 1) / α ^ 2) (α / α ^ 2) t := by
        have := (((hasDerivAt_id t).const_mul α).fun_sub (hasDerivAt_const t (1 : ℝ))).div_const
          (α ^ 2)
        simpa only [id_eq, mul_one, sub_zero] using this
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (α * x)) (Real.exp (α * t) * α) t := by
        have := ((hasDerivAt_id t).const_mul α).exp
        simpa only [id_eq, mul_one] using this
      have hm := h1.fun_mul h2
      convert hm using 1
      field_simp [hα_pos.ne']
      ring
    have hexp_cont : Continuous (fun t : ℝ => t * Real.exp (α * t)) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    -- Split `0 = ∫ t * g t = ∫_{a'}^0 t * g t + ∫_0^{b'} t * g t`.
    have htot_Icc : ∫ t, t * g t =
        (∫ t in Ioc a' 0, t * g t) + ∫ t in Ioc 0 b', t * g t := by
      have hsupp : (fun t : ℝ => t * g t) = (Icc a' b').indicator (fun t => t * g t) := by
        ext t; by_cases ht : t ∈ Icc a' b' <;> simp [hg_zero, ht]
      have hunion : Ioc a' 0 ∪ Ioc 0 b' = Ioc a' b' := Ioc_union_Ioc_eq_Ioc ha'.le hb'.le
      have hdisj : Disjoint (Ioc a' 0) (Ioc 0 b') :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
      have hIcc : ∫ t, t * g t = ∫ t in Icc a' b', t * g t := by
        conv_lhs => rw [hsupp]
        exact integral_indicator measurableSet_Icc
      rw [hIcc, integral_Icc_eq_integral_Ioc, ← hunion,
        setIntegral_union hdisj measurableSet_Ioc htg_int.integrableOn htg_int.integrableOn]
    have hneg_ge : g 0 * (F 0 - F a') ≤ ∫ t in Ioc a' 0, t * g t := by
      have hftc : ∫ t in Ioc a' 0, g 0 * (t * Real.exp (α * t)) = g 0 * (F 0 - F a') := by
        rw [← intervalIntegral.integral_of_le ha'.le, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
            (hexp_cont.intervalIntegrable a' 0)]
      rw [← hftc]
      refine setIntegral_mono_on
        ((continuous_const.mul hexp_cont).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        htg_int.integrableOn measurableSet_Ioc fun t ht => ?_
      have hle' := hupper_neg t (Ioc_subset_Icc_self ht)
      have ht_le : t ≤ 0 := ht.2
      nlinarith
    have hpos_ge : g 0 * (F t₀ - F 0) ≤ ∫ t in Ioc 0 b', t * g t := by
      have hsub : ∫ t in Ioc 0 t₀, t * g t ≤ ∫ t in Ioc 0 b', t * g t :=
        setIntegral_mono_set htg_int.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg ht.1.le (hg_nn t))
          (Eventually.of_forall (Ioc_subset_Ioc_right ht₀_le))
      have hftc : ∫ t in Ioc 0 t₀, g 0 * (t * Real.exp (α * t)) = g 0 * (F t₀ - F 0) := by
        rw [← intervalIntegral.integral_of_le ht₀.le, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
            (hexp_cont.intervalIntegrable 0 t₀)]
      refine le_trans ?_ hsub
      rw [← hftc]
      refine setIntegral_mono_on
        ((continuous_const.mul hexp_cont).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        htg_int.integrableOn measurableSet_Ioc fun t ht => ?_
      have hge' := hlower_pos t (Ioc_subset_Icc_self ht)
      have ht_nn : 0 ≤ t := ht.1.le
      nlinarith
    have hFa_neg : F a' < 0 := by
      dsimp only [F]
      have hnum : α * a' - 1 < 0 := by nlinarith [mul_neg_of_pos_of_neg hα_pos ha']
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum (sq_pos_of_pos hα_pos))
        (Real.exp_pos _)
    have hFt0_le : F t₀ ≤ 0 := by
      have hsum_le : g 0 * (F t₀ - F a') ≤ 0 := by linarith [htot_Icc, hg_cent]
      have hdiff_le : F t₀ - F a' ≤ 0 := nonpos_of_mul_nonpos_right hsum_le hg0
      linarith
    have hαt0_le : α * t₀ ≤ 1 := by
      dsimp only [F] at hFt0_le
      have h1 : (α * t₀ - 1) / α ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hFt0_le (Real.exp_pos _)
      have h2 : α * t₀ - 1 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg α)
        rwa [div_mul_cancel₀ _ (sq_pos_of_pos hα_pos).ne'] at this
      linarith
    rw [hg_t0_eq, mul_comm (g 0)]
    gcongr
  intro t
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · -- Apply `hpos_side` to the reflected density `g s = f (-s)`.
    let g : ℝ → ℝ := fun s => f (-s)
    have hg_nn : ∀ s, 0 ≤ g s := fun s => hf_nn (-s)
    have hg_zero : ∀ s, s ∉ Icc (-b) (-a) → g s = 0 := fun s hs =>
      hf_zero (-s) fun hmem => hs ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hg_lc : ∀ x ∈ Icc (-b) (-a), ∀ y ∈ Icc (-b) (-a), ∀ θ : ℝ, 0 < θ → θ < 1 →
        g x ^ (1 - θ) * g y ^ θ ≤ g ((1 - θ) * x + θ * y) := fun x hx y hy θ hθ0 hθ1 => by
      have h1 := hf_lc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ θ hθ0 hθ1
      have harg : (1 - θ) * -x + θ * -y = -((1 - θ) * x + θ * y) := by ring
      simpa only [g, harg] using h1
    have hg_int : Integrable g volume := hf_int.comp_neg
    have hg0 : 0 < g 0 := by simpa [g] using hf0
    have hg_cent : ∫ s, s * g s = 0 := by
      have h1 : ∫ s : ℝ, s * f (-s) = ∫ u : ℝ, (-u) * f u := by
        simpa only [neg_neg] using integral_neg_eq_self (fun u : ℝ => (-u) * f u) volume
      rw [show (∫ s, s * g s) = ∫ s, s * f (-s) from rfl, h1]
      have h2 : (fun u : ℝ => (-u) * f u) = fun u => -(u * f u) := by ext u; ring
      rw [h2, integral_neg, hf_cent, neg_zero]
    simpa [g] using hpos_side (neg_lt_zero.mpr hb) (neg_pos.mpr ha) hg_nn hg_zero hg_lc
      hg_int hg0 hg_cent (neg_pos.mpr ht_neg)
  · exact le_mul_of_one_le_left hf0.le (Real.one_le_exp zero_le_one)
  · exact hpos_side ha hb hf_nn hf_zero hf_lc hf_int hf0 hf_cent ht_pos

/-- **One-Dimensional Hensley Lower Bound:**
for any nonnegative compactly supported integrable density `f : ℝ → ℝ` with `∫ f = 1` and
`f ≤ M` everywhere (`0 < M`), `1 / (12 * M²) ≤ ∫ t, t² * f t`. -/
theorem hensley_lower_one_dim {a b M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, f t ≤ M) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_int : Integrable f volume) (hf_one : ∫ t, f t = 1) :
    1 / (12 * M ^ 2) ≤ ∫ t, t ^ 2 * f t := by
  set r : ℝ := 1 / (2 * M)
  have hr_pos : 0 < r := by positivity
  set h : ℝ → ℝ := (Icc (-r) r).indicator (fun _ => M)
  have hh_int : Integrable h volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have hth2_int : Integrable (fun t : ℝ => t ^ 2 * h t) volume := by
    have heq : (fun t : ℝ => t ^ 2 * h t) = (Icc (-r) r).indicator (fun t => M * t ^ 2) := by
      ext t; by_cases ht : t ∈ Icc (-r) r <;> simp [h, ht, mul_comm]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have htf2_int : Integrable (fun t : ℝ => t ^ 2 * f t) volume :=
    integrable_pow_mul_of_eq_zero_outside_Icc hf_int hf_zero 2
  have hh_one : ∫ t, h t = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [r]; field_simp [hM.ne']; ring
  have hh_sq : ∫ t, t ^ 2 * h t = 1 / (12 * M ^ 2) := by
    have heq : (fun t : ℝ => t ^ 2 * h t) = (Icc (-r) r).indicator (fun t => M * t ^ 2) := by
      ext t; by_cases ht : t ∈ Icc (-r) r <;> simp [h, ht, mul_comm]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_const_mul, integral_pow]
    have hmul : 2 * M * r = 1 := by dsimp only [r]; field_simp [hM.ne']
    have hval : M * ((r ^ (2 + 1) - (-r) ^ (2 + 1)) / ((2 : ℕ) + 1)) = 2 * M * r ^ 3 / 3 := by
      norm_num; ring
    rw [hval]
    have h1 : 12 * M ^ 2 * (2 * M * r ^ 3 / 3) = (2 * M * r) ^ 3 := by ring
    rw [hmul, one_pow] at h1
    field_simp [hM.ne']
    linarith
  have hpoint : ∀ t : ℝ, 0 ≤ (t ^ 2 - r ^ 2) * (f t - h t) := fun t => by
    by_cases ht : t ∈ Icc (-r) r
    · have ht_sq : t ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
      have hht : h t = M := indicator_of_mem ht _
      rw [hht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht_sq) (sub_nonpos.mpr (hf_le t))
    · have ht_gt : r < |t| := by
        by_contra hle; exact ht (abs_le.mp (not_lt.mp hle))
      have ht_sq : r ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hr_pos.le ht_gt.le 2
      have hht : h t = 0 := indicator_of_notMem ht _
      rw [hht, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr ht_sq) (hf_nn t)
  have hint_diff : 0 ≤ ∫ t, (t ^ 2 - r ^ 2) * (f t - h t) := integral_nonneg hpoint
  have hsplit : (fun t : ℝ => (t ^ 2 - r ^ 2) * (f t - h t)) =
      fun t => (t ^ 2 * f t - t ^ 2 * h t) - r ^ 2 * (f t - h t) := by ext t; ring
  have h1 : Integrable (fun t : ℝ => t ^ 2 * f t - t ^ 2 * h t) volume :=
    htf2_int.sub hth2_int
  have h2 : Integrable (fun t : ℝ => r ^ 2 * (f t - h t)) volume :=
    (hf_int.sub hh_int).const_mul (r ^ 2)
  rw [hsplit, integral_sub h1 h2, integral_sub htf2_int hth2_int, integral_const_mul,
    integral_sub hf_int hh_int, hf_one, hh_one, sub_self, mul_zero, sub_zero, hh_sq] at hint_diff
  linarith

/-- **One-Dimensional Hensley Half-Line Upper Bound:**
if `f : ℝ → ℝ` is nonnegative, vanishes outside `[a, b]` (`a < 0 < b`), is log-concave on
`[a, b]`, integrable, with `f 0 > 0` and `I_pos = ∫_{Ioi 0} f > 0`, then
`∫ t in Ioi 0, t² * f t ≤ 2 * I_pos³ / f 0²`. -/
theorem hensley_upper_half_one_dim {a b : ℝ} (ha : a < 0) (hb : 0 < b) {f : ℝ → ℝ}
    (_hf_nn : ∀ t, 0 ≤ f t) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_lc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ θ : ℝ, 0 < θ → θ < 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y))
    (hf_int : Integrable f volume) (hf0 : 0 < f 0)
    (hI_pos : 0 < ∫ t in Ioi (0 : ℝ), f t) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * f t ≤ 2 * (∫ t in Ioi (0 : ℝ), f t) ^ 3 / f 0 ^ 2 := by
  set I_pos : ℝ := ∫ t in Ioi (0 : ℝ), f t
  set lam : ℝ := f 0 / I_pos
  have hlam : 0 < lam := div_pos hf0 hI_pos
  set h : ℝ → ℝ := fun t => f 0 * Real.exp (-lam * t)
  have hh_cont : Continuous h :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  -- Antiderivatives for `h t` and `t² * h t`.
  set G : ℝ → ℝ := fun t => -(I_pos) * Real.exp (-lam * t)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (h t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => -lam * x) (-lam) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-lam)
    have h2 := h1.exp.const_mul (-I_pos)
    convert h2 using 1
    dsimp only [h, lam]; field_simp [hI_pos.ne']
  set F : ℝ → ℝ := fun t =>
    -((lam ^ 2 * t ^ 2 + 2 * lam * t + 2) / lam ^ 3) * Real.exp (-lam * t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun x => f 0 * F x) (t ^ 2 * h t) t := fun t => by
    have hp : HasDerivAt (fun x : ℝ => -(lam ^ 2 * x ^ 2 + 2 * lam * x + 2) / lam ^ 3)
        (-(2 * lam ^ 2 * t + 2 * lam) / lam ^ 3) t := by
      have ha1 : HasDerivAt (fun x : ℝ => lam ^ 2 * x ^ 2) (lam ^ 2 * (2 * t)) t := by
        convert (hasDerivAt_pow 2 t).const_mul (lam ^ 2) using 1
        norm_num
      have ha2 : HasDerivAt (fun x : ℝ => 2 * lam * x) (2 * lam) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * lam)
      have ha3 := ((ha1.fun_add ha2).fun_add (hasDerivAt_const t (2 : ℝ))).neg.div_const
        (lam ^ 3)
      convert ha3 using 1; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-lam * x))
        (Real.exp (-lam * t) * (-lam)) t := by
      have := ((hasDerivAt_id t).const_mul (-lam)).exp
      simpa only [id_eq, mul_one] using this
    have hmul := (hp.fun_mul he).const_mul (f 0)
    have hF_eq : (fun x : ℝ => f 0 * F x) =
        fun x => f 0 * (-(lam ^ 2 * x ^ 2 + 2 * lam * x + 2) / lam ^ 3 * Real.exp (-lam * x)) := by
      ext x; simp only [F]; ring
    rw [hF_eq]
    convert hmul using 1
    dsimp only [h]
    field_simp [hlam.ne']
    ring
  have hI_pos_Ioc : ∀ N : ℝ, b ≤ N → ∫ t in Ioc 0 N, f t = I_pos := fun N hN => by
    dsimp only [I_pos]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases htN : t ≤ N
      · rw [indicator_of_mem (⟨ht0, htN⟩ : t ∈ Ioc 0 N), indicator_of_mem ht0]
      · rw [indicator_of_notMem (fun (hm : t ∈ Ioc 0 N) => htN hm.2), indicator_of_mem ht0,
          hf_zero t (fun hm => htN (hm.2.trans hN))]
    · rw [indicator_of_notMem (fun (hm : t ∈ Ioc 0 N) => ht0 hm.1), indicator_of_notMem ht0]
  have hI_pos_sq_Ioc : ∀ N : ℝ, b ≤ N →
      ∫ t in Ioc 0 N, t ^ 2 * f t = ∫ t in Ioi (0 : ℝ), t ^ 2 * f t := fun N hN => by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases htN : t ≤ N
      · rw [indicator_of_mem (⟨ht0, htN⟩ : t ∈ Ioc 0 N), indicator_of_mem ht0]
      · rw [indicator_of_notMem (fun (hm : t ∈ Ioc 0 N) => htN hm.2), indicator_of_mem ht0,
          hf_zero t (fun hm => htN (hm.2.trans hN)), mul_zero]
    · rw [indicator_of_notMem (fun (hm : t ∈ Ioc 0 N) => ht0 hm.1), indicator_of_notMem ht0]
  -- Crossing point `t₁ = sSup {t ∈ Ioc 0 b | h t ≤ f t}`.
  set S : Set ℝ := {t ∈ Ioc 0 b | h t ≤ f t}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hle_h : ∀ t ∈ Ioc 0 b, f t ≤ h t := fun t ht => by
      by_contra hgt
      have hmem : t ∈ S := ⟨ht, (not_le.mp hgt).le⟩
      rw [hS_empty] at hmem; exact hmem
    have hint_le : ∫ t in Ioc 0 b, f t ≤ ∫ t in Ioc 0 b, h t :=
      setIntegral_mono_on hf_int.integrableOn
        ((hh_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc hle_h
    have hh_int_b : ∫ t in Ioc 0 b, h t = I_pos * (1 - Real.exp (-lam * b)) := by
      rw [← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
          (hh_cont.intervalIntegrable 0 b)]
      simp only [G, mul_zero, Real.exp_zero, mul_one]; ring
    rw [hI_pos_Ioc b le_rfl, hh_int_b] at hint_le
    have hexp_pos : 0 < Real.exp (-lam * b) := Real.exp_pos _
    nlinarith
  have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  set t₁ : ℝ := sSup S
  have hpoint : ∀ t ∈ Ioi (0 : ℝ), (t ^ 2 - t₁ ^ 2) * (f t - h t) ≤ 0 := fun t ht => by
    have ht_pos : 0 < t := ht
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hu_pos : 0 < u := huS.1.1
      set θ : ℝ := t / u
      have hθ0 : 0 < θ := div_pos ht_pos hu_pos
      have hθ1 : θ < 1 := (div_lt_one hu_pos).mpr htu
      have hcomb := hf_lc 0 ⟨ha.le, hb.le⟩ u ⟨ha.le.trans hu_pos.le, huS.1.2⟩ θ hθ0 hθ1
      have harg : (1 - θ) * 0 + θ * u = t := by
        dsimp only [θ]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hu_pos.ne']
      rw [harg] at hcomb
      have hge : h t ≤ f t := by
        calc
          h t = f 0 * Real.exp (-lam * u * θ) := by
            dsimp only [h, θ]; congr 2; field_simp [hu_pos.ne']
          _ = f 0 ^ (1 - θ) * (f 0 * Real.exp (-lam * u)) ^ θ := by
            rw [Real.mul_rpow hf0.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc,
              ← Real.rpow_add hf0, sub_add_cancel, Real.rpow_one]
          _ ≤ f 0 ^ (1 - θ) * f u ^ θ := by
            gcongr; exact huS.2
          _ ≤ f t := hcomb
      have hsq_le : t ^ 2 ≤ t₁ ^ 2 := pow_le_pow_left₀ ht_pos.le hlt.le 2
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq_le) (sub_nonneg.mpr hge)
    · simp
    · have hle : f t ≤ h t := by
        by_cases htb : t ≤ b
        · have hnotS : t ∉ S := fun hm => not_lt_of_ge (le_csSup hS_bdd hm) hgt
          by_contra hgt'
          exact hnotS ⟨⟨ht_pos, htb⟩, (not_le.mp hgt').le⟩
        · rw [hf_zero t (fun hm => htb hm.2)]
          dsimp only [h]; positivity
      have ht₁_nn : 0 ≤ t₁ := by
        obtain ⟨u₀, hu₀S⟩ := hS_ne
        exact hu₀S.1.1.le.trans (le_csSup hS_bdd hu₀S)
      have hsq_ge : t₁ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₁_nn hgt.le 2
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsq_ge) (sub_nonpos.mpr hle)
  -- For every `N ≥ b`, integrate `(t² - t₁²) * (f t - h t) ≤ 0` on `Ioc 0 N` and let `N → ∞`.
  have htf2_int : Integrable (fun t : ℝ => t ^ 2 * f t) volume :=
    integrable_pow_mul_of_eq_zero_outside_Icc hf_int hf_zero 2
  have hN_bound : ∀ N : ℝ, b ≤ N →
      ∫ t in Ioi (0 : ℝ), t ^ 2 * f t ≤
        2 * I_pos ^ 3 / f 0 ^ 2 + t₁ ^ 2 * I_pos * Real.exp (-lam * N) := fun N hN => by
    have hN_pos : 0 < N := hb.trans_le hN
    have hint_neg : ∫ t in Ioc 0 N, (t ^ 2 - t₁ ^ 2) * (f t - h t) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioc fun t ht => hpoint t ht.1
    have hsplit : (fun t : ℝ => (t ^ 2 - t₁ ^ 2) * (f t - h t)) =
        fun t => (t ^ 2 * f t - t ^ 2 * h t) - t₁ ^ 2 * (f t - h t) := by ext t; ring
    have hh_Ioc : IntegrableOn h (Ioc 0 N) volume :=
      (hh_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hth2_Ioc : IntegrableOn (fun t : ℝ => t ^ 2 * h t) (Ioc 0 N) volume :=
      (((continuous_id.pow 2).mul hh_cont).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hsub1 : IntegrableOn (fun t : ℝ => t ^ 2 * f t - t ^ 2 * h t) (Ioc 0 N) volume :=
      htf2_int.integrableOn.sub hth2_Ioc
    have hsub2 : IntegrableOn (fun t : ℝ => t₁ ^ 2 * (f t - h t)) (Ioc 0 N) volume :=
      (hf_int.integrableOn.sub hh_Ioc).const_mul (t₁ ^ 2)
    rw [hsplit, integral_sub hsub1 hsub2, integral_sub htf2_int.integrableOn hth2_Ioc,
      integral_const_mul, integral_sub hf_int.integrableOn hh_Ioc, hI_pos_Ioc N hN,
      hI_pos_sq_Ioc N hN] at hint_neg
    have hh_val : ∫ t in Ioc 0 N, h t = I_pos * (1 - Real.exp (-lam * N)) := by
      rw [← intervalIntegral.integral_of_le hN_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
          (hh_cont.intervalIntegrable 0 N)]
      simp only [G, mul_zero, Real.exp_zero, mul_one]; ring
    have hth2_val : ∫ t in Ioc 0 N, t ^ 2 * h t = f 0 * F N - f 0 * F 0 := by
      rw [← intervalIntegral.integral_of_le hN_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
          (((continuous_id.pow 2).mul hh_cont).intervalIntegrable 0 N)]
    have hFN_nonpos : F N ≤ 0 := by
      dsimp only [F]
      have hnum : 0 ≤ lam ^ 2 * N ^ 2 + 2 * lam * N + 2 := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hnum (by positivity)))
        (Real.exp_pos _).le
    have hF0_val : -(f 0 * F 0) = 2 * I_pos ^ 3 / f 0 ^ 2 := by
      have hF0 : F 0 = -(2 / lam ^ 3) := by simp [F]
      rw [hF0, mul_neg, neg_neg]
      dsimp only [lam]
      field_simp [hf0.ne', hI_pos.ne']
    rw [hh_val, hth2_val] at hint_neg
    have h1 : I_pos - I_pos * (1 - Real.exp (-lam * N)) = I_pos * Real.exp (-lam * N) := by ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hf0.le hFN_nonpos]
  -- Let `N → ∞`: `exp (-lam * N) → 0`.
  have htend : Tendsto (fun N : ℝ => 2 * I_pos ^ 3 / f 0 ^ 2 +
      t₁ ^ 2 * I_pos * Real.exp (-lam * N)) atTop (𝓝 (2 * I_pos ^ 3 / f 0 ^ 2)) := by
    have h1 : Tendsto (fun N : ℝ => -lam * N) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have h2 : Tendsto (fun N : ℝ => Real.exp (-lam * N)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (h2.const_mul (t₁ ^ 2 * I_pos))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨b, hN_bound⟩)

end OneDimLogConcave

end

end ConvexGeom
