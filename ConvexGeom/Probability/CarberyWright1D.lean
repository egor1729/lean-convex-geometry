/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.LogConcave
public import ConvexGeom.Probability.Remez
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# One-Dimensional Carbery–Wright Anticoncentration Inequality

This file proves the **one-dimensional Carbery–Wright anticoncentration inequality** for
univariate polynomials under compactly supported 1D log-concave probability measures, via:

1. **Bounded measurable log-concave densities (`carbery_wright_1d_density`):** superlevel-set
   exponential tail decay, exterior polynomial growth (`polynomial_exterior_growth_1d`), and a
   grid partition combined with the 1D Remez inequality (`remez_inequality_1d`).
2. **Arbitrary compactly supported 1D log-concave probability measures (`carbery_wright_1d`):**
   smoothing by convolution with `Unif[-δ, δ]` and continuous cutoff approximation as `δ → 0⁺`.

## Main Definitions & Results

* `ConvexGeom.carberyWrightConst`: explicit universal constant `432 * 60 * Real.exp 5`.
* `ConvexGeom.carbery_wright_1d_density`: 1D Carbery–Wright for bounded measurable log-concave
  probability densities.
* `ConvexGeom.carbery_wright_1d`: 1D Carbery–Wright for all compactly supported 1D log-concave
  probability measures.
-/

public section

namespace ConvexGeom

open MeasureTheory Metric Set Filter Topology Polynomial
open scoped ENNReal Pointwise

/-! ### 1. Gamma Integrals, Exponential Tails, and Bounded Log-Concave Densities -/

section CarberyWright1DDensity

/-- Explicit universal constant in the Carbery–Wright anticoncentration inequality. -/
@[expose]
noncomputable def carberyWrightConst : ℝ := 432 * 60 * Real.exp 5

lemma carberyWrightConst_pos : 0 < carberyWrightConst := by
  unfold carberyWrightConst; positivity

private lemma integrableOn_pow_mul_exp_neg_half (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)) (Ioi 0) volume := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := (2 : ℝ)⁻¹)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos (by norm_num)
  refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

private lemma one_add_pow_mul_exp_neg_half_le (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u) ≤
      (2 : ℝ) ^ k * (Real.exp (-(2 : ℝ)⁻¹ * u) + u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)) := by
  have h1u : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
    rcases le_total u 1 with hle | hge
    · calc (1 + u) ^ k ≤ (2 * 1) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * 1 := by rw [mul_pow, one_pow]
        _ ≤ 2 ^ k * (1 + u ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hu0 k]) (by positivity)
    · calc (1 + u) ^ k ≤ (2 * u) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * u ^ k := mul_pow 2 u k
        _ ≤ 2 ^ k * (1 + u ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)
      ≤ (2 : ℝ) ^ k * (1 + u ^ k) * Real.exp (-(2 : ℝ)⁻¹ * u) :=
        mul_le_mul_of_nonneg_right h1u (Real.exp_pos _).le
    _ = (2 : ℝ) ^ k * (Real.exp (-(2 : ℝ)⁻¹ * u) + u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)) := by ring

private lemma integrableOn_one_add_pow_mul_exp_neg_half (k : ℕ) :
    IntegrableOn (fun u : ℝ => (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)) (Ioi 0) volume := by
  have hint_const : IntegrableOn (fun u : ℝ => Real.exp (-(2 : ℝ)⁻¹ * u)) (Ioi 0) volume := by
    simpa using integrableOn_pow_mul_exp_neg_half 0
  refine ((hint_const.add (integrableOn_pow_mul_exp_neg_half k)).const_mul ((2 : ℝ) ^ k)).mono'
    (((continuous_const.add continuous_id).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le)]
  exact one_add_pow_mul_exp_neg_half_le k hu0

private lemma integral_one_add_pow_mul_exp_neg_half_le {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Ioi (0 : ℝ), (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u) ≤ 4 * (4 * (k : ℝ)) ^ k := by
  have hint_const : IntegrableOn (fun u : ℝ => Real.exp (-(2 : ℝ)⁻¹ * u)) (Ioi 0) volume := by
    simpa using integrableOn_pow_mul_exp_neg_half 0
  have hint_pow := integrableOn_pow_mul_exp_neg_half k
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u) ≤
        (2 : ℝ) ^ k * (Real.exp (-(2 : ℝ)⁻¹ * u) + u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)) :=
    fun _ hu => one_add_pow_mul_exp_neg_half_le k (le_of_lt hu)
  have hint_sum : IntegrableOn
      (fun u : ℝ => Real.exp (-(2 : ℝ)⁻¹ * u) + u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u))
      (Ioi 0) volume := hint_const.add hint_pow
  have hmono := setIntegral_mono_on (integrableOn_one_add_pow_mul_exp_neg_half k)
    (hint_sum.const_mul ((2 : ℝ) ^ k)) measurableSet_Ioi hpt
  rw [integral_const_mul, integral_add hint_const hint_pow] at hmono
  have hI0 : ∫ u in Ioi (0 : ℝ), Real.exp (-(2 : ℝ)⁻¹ * u) = 2 := by
    have h := integral_exp_neg_mul_rpow (p := 1) (b := (2 : ℝ)⁻¹) one_pos (by norm_num)
    simp only [Real.rpow_one, div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one] at h
    rw [show ((2 : ℝ)⁻¹ : ℝ) ^ (-1 : ℝ) = 2 by rw [Real.rpow_neg_one, inv_inv]] at h
    simpa [neg_mul] using h
  have hIk : ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(2 : ℝ)⁻¹ * u) =
      (2 : ℝ) ^ (k + 1) * (k.factorial : ℝ) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) (b := (2 : ℝ)⁻¹)
      one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    simp only [Real.rpow_one, div_one, Real.Gamma_nat_eq_factorial] at h
    have hpow : ((2 : ℝ)⁻¹ : ℝ) ^ (-((k : ℝ) + 1)) = (2 : ℝ) ^ (k + 1) := by
      rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv,
        show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow, mul_one] at h
    convert h using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Real.rpow_natCast, neg_mul]
  rw [hI0, hIk] at hmono
  refine hmono.trans ?_
  have hfact_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1_le_pow : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ k := one_le_pow₀ (by linarith)
  calc (2 : ℝ) ^ k * (2 + 2 ^ (k + 1) * (k.factorial : ℝ))
      ≤ (2 : ℝ) ^ k * (2 + 2 ^ (k + 1) * (k : ℝ) ^ k) := by gcongr
    _ = (2 : ℝ) ^ k * (2 + 2 * (2 * (k : ℝ)) ^ k) := by rw [pow_succ, mul_pow]; ring
    _ ≤ (2 : ℝ) ^ k * (2 * (2 * (k : ℝ)) ^ k + 2 * (2 * (k : ℝ)) ^ k) := by gcongr; linarith
    _ = 4 * (4 * (k : ℝ)) ^ k := by
        rw [mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma nat_add_one_mul_exp_neg_half_le (n : ℕ) :
    ((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2)) ≤ 4 * (Real.exp (-(1 / 4 : ℝ))) ^ n := by
  have h4 : (n : ℝ) + 1 ≤ 4 * Real.exp ((n : ℝ) / 4) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / 4)]
  calc ((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))
      ≤ 4 * Real.exp ((n : ℝ) / 4) * Real.exp (-((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 4 * Real.exp ((n : ℝ) * (-(1 / 4 : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = 4 * (Real.exp (-(1 / 4 : ℝ))) ^ n := by rw [Real.exp_natCast_mul]

private lemma summable_nat_add_one_mul_exp_neg_half :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))) := by
  have hr_lt1 : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) nat_add_one_mul_exp_neg_half_le
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left 4)

private lemma tsum_nat_add_one_mul_exp_neg_half_le :
    ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2)) ≤ 20 := by
  have hr_nonneg : 0 ≤ Real.exp (-(1 / 4 : ℝ)) := (Real.exp_pos _).le
  have hr_lt1 : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom_sum : Summable (fun n : ℕ => 4 * (Real.exp (-(1 / 4 : ℝ))) ^ n) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left 4
  have hle := summable_nat_add_one_mul_exp_neg_half.tsum_le_tsum
    nat_add_one_mul_exp_neg_half_le hgeom_sum
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1] at hle
  have hr_ub : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hdiv : (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ ≤ 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma tendsto_rpow_geom_mean_at_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun s : ℝ => u ^ (1 - s) * v ^ s) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have h1 : Tendsto (fun s : ℝ => u ^ (1 - s) * v ^ s) (𝓝 (0 : ℝ))
      (𝓝 (u ^ (1 - (0 : ℝ)) * v ^ (0 : ℝ))) :=
    ((tendsto_const_nhds (x := u)).rpow
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
      (Or.inl hu.ne')).mul
      ((tendsto_const_nhds (x := v)).rpow (tendsto_id (x := 𝓝 (0 : ℝ))) (Or.inl hv.ne'))
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- One-sided exponential tail decay for a log-concave density past the right endpoint of its
superlevel set `{x | e⁻¹ M ≤ f x}`. -/
private lemma logConcave_density_tail_right {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_lc : ∀ x y t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y))
    {M a b x₀ : ℝ} (hM_pos : 0 < M) (hab : a < b)
    (hx₀_lo : a ≤ x₀) (hx₀_hi : x₀ ≤ b) (hx₀ : Real.exp (-(1 / 2 : ℝ)) * M < f x₀)
    (hout : ∀ z, b < z → f z < Real.exp (-1) * M)
    {x : ℝ} (hbx : b < x) :
    f x ≤ M * Real.exp (-((x - b) / (2 * (b - a)))) := by
  set w : ℝ := b - a
  have hw_pos : 0 < w := sub_pos.mpr hab
  by_cases hfx0 : f x = 0
  · rw [hfx0]; positivity
  have hfx_pos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hfx0)
  have hfx0_pos : 0 < f x₀ := lt_trans (by positivity) hx₀
  have hx₀_lt_b : x₀ < b := by
    refine lt_of_le_of_ne hx₀_hi ?_
    intro heq
    have hlim := tendsto_rpow_geom_mean_at_zero hfx0_pos hfx_pos
    have hgt : Real.exp (-1) * M < f x₀ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hM_pos.le) hx₀
    obtain ⟨s, hs_gt, hs0, hs1⟩ :=
      ((hlim.eventually (Ioi_mem_nhds hgt)).and (Ioo_mem_nhdsGT one_pos)).exists
    have hbz : b < (1 - s) * x₀ + s * x := by rw [heq]; nlinarith
    linarith [hout _ hbz, hf_lc x₀ x s hs0 hs1]
  have hbound_z : ∀ z ∈ Ioo b x, f x ≤ M * Real.exp (-((x - b) / (2 * (w + (z - b))))) := by
    intro z ⟨hbz, hzx⟩
    have hfz := hout z hbz
    set s : ℝ := (z - x₀) / (x - x₀)
    have hx_x₀ : 0 < x - x₀ := by linarith
    have hz_x₀ : 0 < z - x₀ := by linarith
    have hs0 : 0 < s := div_pos hz_x₀ hx_x₀
    have hs1 : s < 1 := (div_lt_one hx_x₀).mpr (by linarith)
    have hz_eq : (1 - s) * x₀ + s * x = z := by dsimp only [s]; field_simp [hx_x₀.ne']; ring
    have hlc := hf_lc x₀ x s hs0 hs1
    rw [hz_eq] at hlc
    have h1 : (Real.exp (-(1 / 2 : ℝ)) * M) ^ (1 - s) * f x ^ s ≤ Real.exp (-1) * M :=
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hx₀.le (by linarith)) (by positivity)).trans
        (hlc.trans hfz.le)
    rw [Real.mul_rpow (Real.exp_pos _).le hM_pos.le] at h1
    have h2 : (f x / M) ^ s ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hfx_pos.le hM_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hM_pos s)]
      have hM_split : M = M ^ (1 - s) * M ^ s := by
        rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
      have hexp_s : Real.exp (-1) =
          (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * Real.exp (-(1 + s) / 2) := by
        rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      have hle_exp : Real.exp (-(1 + s) / 2) ≤ Real.exp (-(1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hcancel : (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * M ^ (1 - s) * f x ^ s ≤
          (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * M ^ (1 - s) *
            (Real.exp (-(1 / 2 : ℝ)) * M ^ s) := by
        calc (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * M ^ (1 - s) * f x ^ s ≤ Real.exp (-1) * M := h1
          _ = ((Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * Real.exp (-(1 + s) / 2)) *
                (M ^ (1 - s) * M ^ s) := by rw [← hexp_s, ← hM_split]
          _ = (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * M ^ (1 - s) *
                (Real.exp (-(1 + s) / 2) * M ^ s) := by ring
          _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (1 - s) * M ^ (1 - s) *
                (Real.exp (-(1 / 2 : ℝ)) * M ^ s) := by gcongr
      exact le_of_mul_le_mul_left hcancel (by positivity)
    have h3 : f x / M ≤ Real.exp (-(1 / (2 * s))) := by
      have hr := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr hs0.le)
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hs0.ne', Real.rpow_one,
        ← Real.exp_mul] at hr
      convert hr using 2; field_simp [hs0.ne']
    rw [div_le_iff₀ hM_pos, mul_comm] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le)
    rw [neg_le_neg_iff]
    have hinv_s : 1 / (2 * s) = (x - x₀) / (2 * (z - x₀)) := by
      dsimp only [s]; field_simp [hx_x₀.ne', hz_x₀.ne']
    rw [hinv_s]
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hlim : Tendsto (fun z : ℝ => M * Real.exp (-((x - b) / (2 * (w + (z - b))))))
      (𝓝[>] b) (𝓝 (M * Real.exp (-((x - b) / (2 * (w + (b - b))))))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hden_ne : 2 * (w + (b - b)) ≠ 0 := by simp [hw_pos.ne']
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.div
        (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_id.sub tendsto_const_nhds)))
        hden_ne).neg))
  simp only [sub_self, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hbx) hbound_z)

/-- Right-tail `L¹` integral bound for `|P| * f` past `b` given exponential decay of `f`. -/
private lemma integral_Ioi_poly_mul_tail_le {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b M S₀ : ℝ} (hab : a < b) (hMw : M * (b - a) ≤ Real.exp 1)
    (hP_le : ∀ y ∈ Icc a b, |P.eval y| ≤ S₀)
    (htail : ∀ x, b < x → f x ≤ M * Real.exp (-((x - b) / (2 * (b - a))))) :
    IntegrableOn (fun x => |P.eval x| * f x) (Ioi b) volume ∧
      ∫ x in Ioi b, |P.eval x| * f x ≤ 4 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k * S₀ := by
  set w : ℝ := b - a
  have hw_pos : 0 < w := sub_pos.mpr hab
  have hS₀_nonneg : 0 ≤ S₀ := (abs_nonneg _).trans (hP_le a ⟨le_rfl, hab.le⟩)
  let g0 : ℝ → ℝ := fun u => (1 + u) ^ k * Real.exp (-(2 : ℝ)⁻¹ * u)
  have hg0_int : IntegrableOn g0 (Ioi 0) volume := integrableOn_one_add_pow_mul_exp_neg_half k
  have hscaled_int : IntegrableOn (fun y : ℝ => g0 (w⁻¹ * y)) (Ioi 0) volume := by
    have h1 := (hg0_int.integrable_indicator measurableSet_Ioi).comp_mul_left'
      (inv_ne_zero hw_pos.ne')
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : (0 : ℝ) < y
    · have hy' : (0 : ℝ) < w⁻¹ * y := mul_pos (inv_pos.mpr hw_pos) hy
      simp [hy, hy']
    · have hy' : ¬ (0 : ℝ) < w⁻¹ * y :=
        fun h => hy (pos_of_mul_pos_right h (inv_nonneg.mpr hw_pos.le))
      simp [hy, hy']
  have hsub_mp := measurePreserving_sub_right (volume : Measure ℝ) b
  have hsub_emb := (Homeomorph.subRight b).measurableEmbedding
  have hpre_sub : (fun x : ℝ => x - b) ⁻¹' Ioi (0 : ℝ) = Ioi b := by
    ext x; simp
  have hshift_int : IntegrableOn (fun x : ℝ => g0 (w⁻¹ * (x - b))) (Ioi b) volume := by
    have h1 := (hsub_mp.integrableOn_comp_preimage hsub_emb (s := Ioi 0)
      (f := fun y => g0 (w⁻¹ * y))).mpr hscaled_int
    rwa [hpre_sub] at h1
  have hdom : IntegrableOn (fun x : ℝ => (2 * Real.exp 1) ^ k *
      (1 + (x - b) / w) ^ k * S₀ * (M * Real.exp (-((x - b) / (2 * w))))) (Ioi b) volume := by
    refine IntegrableOn.congr_fun (hshift_int.const_mul ((2 * Real.exp 1) ^ k * S₀ * M))
      (fun x _ => ?_) measurableSet_Ioi
    dsimp only [g0]
    rw [show w⁻¹ * (x - b) = (x - b) / w by simp only [div_eq_mul_inv]; ring, neg_mul,
      show (2 : ℝ)⁻¹ * ((x - b) / w) = (x - b) / (2 * w) by
        simp only [div_eq_mul_inv, mul_inv]; ring]
    ring
  have hpt : ∀ x ∈ Ioi b, |P.eval x| * f x ≤
      (2 * Real.exp 1) ^ k * (1 + (x - b) / w) ^ k * S₀ *
        (M * Real.exp (-((x - b) / (2 * w)))) := by
    intro x hx
    have hxb : 0 ≤ (x - b) / w := div_nonneg (by linarith [mem_Ioi.mp hx]) hw_pos.le
    have hgrow := polynomial_exterior_growth_1d hk P hdeg hab hP_le x
    have hmax : max 0 (max (a - x) (x - b)) = x - b := by
      rw [max_eq_right (by linarith [mem_Ioi.mp hx] : a - x ≤ x - b),
        max_eq_right (by linarith [mem_Ioi.mp hx] : 0 ≤ x - b)]
    rw [hmax] at hgrow
    exact mul_le_mul hgrow (htail x hx) (hf_nonneg x) (by positivity)
  have hPf_int : IntegrableOn (fun x => |P.eval x| * f x) (Ioi b) volume :=
    hdom.mono' ((continuous_abs.comp P.continuous).measurable.mul hf_meas).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf_nonneg x))]
        exact hpt x hx)
  refine ⟨hPf_int, ?_⟩
  have hmono := setIntegral_mono_on hPf_int hdom measurableSet_Ioi hpt
  have hshift_eq : ∫ x in Ioi b, g0 (w⁻¹ * (x - b)) = ∫ y in Ioi (0 : ℝ), g0 (w⁻¹ * y) := by
    have h1 := hsub_mp.setIntegral_preimage_emb hsub_emb (fun y => g0 (w⁻¹ * y)) (Ioi 0)
    rwa [hpre_sub] at h1
  have heval_dom :
      ∫ x in Ioi b, (2 * Real.exp 1) ^ k * (1 + (x - b) / w) ^ k * S₀ *
          (M * Real.exp (-((x - b) / (2 * w)))) =
        (2 * Real.exp 1) ^ k * S₀ * (M * w) * ∫ u in Ioi (0 : ℝ), g0 u := by
    have hrew : (fun x : ℝ => (2 * Real.exp 1) ^ k * (1 + (x - b) / w) ^ k * S₀ *
          (M * Real.exp (-((x - b) / (2 * w))))) =
        (fun x : ℝ => ((2 * Real.exp 1) ^ k * S₀ * M) * g0 (w⁻¹ * (x - b))) := by
      ext x; dsimp only [g0]
      rw [show w⁻¹ * (x - b) = (x - b) / w by simp only [div_eq_mul_inv]; ring, neg_mul,
        show (2 : ℝ)⁻¹ * ((x - b) / w) = (x - b) / (2 * w) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
      ring
    rw [hrew, integral_const_mul, hshift_eq,
      integral_comp_mul_left_Ioi g0 0 (inv_pos.mpr hw_pos), mul_zero, smul_eq_mul, inv_inv]
    ring
  rw [heval_dom] at hmono
  refine hmono.trans ?_
  have hI : ∫ u in Ioi (0 : ℝ), g0 u ≤ 4 * (4 * (k : ℝ)) ^ k :=
    integral_one_add_pow_mul_exp_neg_half_le hk
  have hI0 : 0 ≤ ∫ u in Ioi (0 : ℝ), g0 u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hu]) k) (Real.exp_pos _).le
  calc (2 * Real.exp 1) ^ k * S₀ * (M * w) * ∫ u in Ioi (0 : ℝ), g0 u
      ≤ (2 * Real.exp 1) ^ k * S₀ * Real.exp 1 * (4 * (4 * (k : ℝ)) ^ k) := by gcongr
    _ = 4 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k * S₀ := by
        rw [show (8 * Real.exp 1 * (k : ℝ)) = (2 * Real.exp 1) * (4 * (k : ℝ)) by ring,
          mul_pow (2 * Real.exp 1) (4 * (k : ℝ)) k]
        ring

/-- Extract the core interval `[a, b]` (`a < b`) and two-sided exponential tail bounds from a
bounded measurable log-concave probability density `f` (`∫ f = 1`). -/
private lemma logConcave_density_core_interval {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_bdd : ∃ B : ℝ, ∀ x, f x ≤ B)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : ∀ x y t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y)) :
    ∃ (a b M : ℝ), a < b ∧ 0 < M ∧ M * (b - a) ≤ Real.exp 1 ∧
      (∀ x, f x ≤ M) ∧
      (∀ x, b < x → f x ≤ M * Real.exp (-((x - b) / (2 * (b - a))))) ∧
      (∀ x, x < a → f x ≤ M * Real.exp (-((a - x) / (2 * (b - a))))) := by
  obtain ⟨B, hB⟩ := hf_bdd
  have hrange_bdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  set M : ℝ := sSup (Set.range f)
  have hf_le_M : ∀ x : ℝ, f x ≤ M := fun x => le_csSup hrange_bdd ⟨x, rfl⟩
  have hM_pos : 0 < M := by
    by_contra hle; push Not at hle
    have hf0 : ∀ x, f x = 0 := fun x => le_antisymm ((hf_le_M x).trans hle) (hf_nonneg x)
    simp [hf0] at hf_one
  have hex_xstar : ∃ x₀ : ℝ, Real.exp (-(1 / 2 : ℝ)) * M < f x₀ := by
    have hlt : Real.exp (-(1 / 2 : ℝ)) * M < M := by
      have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) hlt
    exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hex_xstar
  let K : Set ℝ := {x : ℝ | Real.exp (-1) * M ≤ f x}
  have hx₀_K : x₀ ∈ K := by
    change Real.exp (-1) * M ≤ f x₀
    have : Real.exp (-1 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
    nlinarith
  have hK_conv : Convex ℝ K := by
    intro x hx y hy α β hα hβ hαβ
    change Real.exp (-1) * M ≤ f (α * x + β * y)
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have : β = 1 := by linarith
      subst this; rw [zero_mul, one_mul, zero_add]; exact hy
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have : α = 1 := by linarith
      subst this; rw [zero_mul, one_mul, add_zero]; exact hx
    have hα_eq : α = 1 - β := by linarith
    have hβ1 : 0 ≤ 1 - β := by linarith
    rw [hα_eq]
    have h1 : (Real.exp (-1) * M) ^ (1 - β) * (Real.exp (-1) * M) ^ β = Real.exp (-1) * M := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    rw [← h1]
    exact (mul_le_mul (Real.rpow_le_rpow (by positivity) hx hβ1)
      (Real.rpow_le_rpow (by positivity) hy hβ)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hf_nonneg x) _)).trans
      (hf_lc x y β hβ_pos (by linarith))
  have hK_len : ∀ u ∈ K, ∀ v ∈ K, v - u ≤ Real.exp 1 / M := by
    intro u hu v hv
    rcases le_total v u with hle | hle
    · linarith [div_pos (Real.exp_pos 1) hM_pos]
    have hsub : Icc u v ⊆ K := hK_conv.ordConnected.out hu hv
    have hint_sub : ∫ x in Icc u v, Real.exp (-1) * M ≤ ∫ x in Icc u v, f x :=
      setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hf_int.integrableOn measurableSet_Icc (fun x hx => hsub hx)
    have hint_le_one : ∫ x in Icc u v, f x ≤ 1 := by
      rw [← hf_one]; exact setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hle] at hint_sub
    have h1 : (v - u) * (Real.exp (-1) * M) ≤ 1 := hint_sub.trans hint_le_one
    rw [le_div_iff₀ hM_pos]
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have hK_bddAbove : BddAbove K :=
    ⟨x₀ + Real.exp 1 / M, fun y hy => by linarith [hK_len x₀ hx₀_K y hy]⟩
  have hK_bddBelow : BddBelow K :=
    ⟨x₀ - Real.exp 1 / M, fun y hy => by linarith [hK_len y hy x₀ hx₀_K]⟩
  set a : ℝ := sInf K
  set b : ℝ := sSup K
  have ha_le_x₀ : a ≤ x₀ := csInf_le hK_bddBelow hx₀_K
  have hx₀_le_b : x₀ ≤ b := le_csSup hK_bddAbove hx₀_K
  have hab : a < b := by
    have hex_y : ∃ y : ℝ, y ≠ x₀ ∧ 0 < f y := by
      by_contra hall; push Not at hall
      have hae0 : ∀ᵐ y ∂volume, f y = 0 := by
        have hne : ∀ᵐ y ∂volume, y ≠ x₀ := by rw [ae_iff]; simp
        filter_upwards [hne] with y hy; exact le_antisymm (hall y hy) (hf_nonneg y)
      rw [integral_eq_zero_of_ae hae0] at hf_one; exact zero_ne_one hf_one
    obtain ⟨y, hy_ne, hfy_pos⟩ := hex_y
    have hlim := tendsto_rpow_geom_mean_at_zero (lt_trans (by positivity) hx₀) hfy_pos
    have hgt : Real.exp (-1) * M < f x₀ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hM_pos.le) hx₀
    obtain ⟨s, hs_gt, hs0, hs1⟩ :=
      ((hlim.eventually (Ioi_mem_nhds hgt)).and (Ioo_mem_nhdsGT one_pos)).exists
    let z : ℝ := (1 - s) * x₀ + s * y
    have hz_K : z ∈ K := le_trans hs_gt.le (hf_lc x₀ y s hs0 hs1)
    have hz_ne : z ≠ x₀ := by
      intro hz; have : s * (y - x₀) = 0 := by dsimp only [z] at hz; linarith
      rcases mul_eq_zero.mp this with rfl | hsub
      · exact hs0.ne' rfl
      · exact hy_ne (sub_eq_zero.mp hsub)
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt'
    · exact lt_of_le_of_lt (csInf_le hK_bddBelow hz_K) (lt_of_lt_of_le hlt hx₀_le_b)
    · exact lt_of_le_of_lt ha_le_x₀ (lt_of_lt_of_le hgt' (le_csSup hK_bddAbove hz_K))
  have hMw_le : M * (b - a) ≤ Real.exp 1 := by
    have hIoo_sub : Ioo a b ⊆ K := by
      intro x ⟨hax, hxb⟩
      obtain ⟨u, huK, hux⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀_K⟩ hax
      obtain ⟨v, hvK, hxv⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀_K⟩ hxb
      exact hK_conv.ordConnected.out huK hvK ⟨hux.le, hxv.le⟩
    have hint_sub : ∫ x in Ioo a b, Real.exp (-1) * M ≤ ∫ x in Ioo a b, f x :=
      setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        hf_int.integrableOn measurableSet_Ioo (fun x hx => hIoo_sub hx)
    have hint_le_one : ∫ x in Ioo a b, f x ≤ 1 := by
      rw [← hf_one]; exact setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le] at hint_sub
    have h1 : (b - a) * (Real.exp (-1) * M) ≤ 1 := hint_sub.trans hint_le_one
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have htail_right : ∀ x, b < x → f x ≤ M * Real.exp (-((x - b) / (2 * (b - a)))) := fun x hbx =>
    logConcave_density_tail_right hf_nonneg hf_lc hM_pos hab ha_le_x₀ hx₀_le_b hx₀
      (fun z hz => lt_of_not_ge fun hzK => not_lt_of_ge (le_csSup hK_bddAbove hzK) hz) hbx
  have htail_left : ∀ x, x < a → f x ≤ M * Real.exp (-((a - x) / (2 * (b - a)))) := fun x hxa => by
    have h := logConcave_density_tail_right (f := fun y => f (-y))
      (fun y => hf_nonneg (-y))
      (fun u v s hs0 hs1 => by
        simpa [show -((1 - s) * u + s * v) = (1 - s) * (-u) + s * (-v) by ring] using
          hf_lc (-u) (-v) s hs0 hs1)
      hM_pos (neg_lt_neg hab) (neg_le_neg hx₀_le_b) (neg_le_neg ha_le_x₀)
      (by simpa using hx₀)
      (fun z hz => lt_of_not_ge fun hzK =>
        not_lt_of_ge (csInf_le hK_bddBelow hzK) (by linarith : -z < a))
      (neg_lt_neg hxa)
    simpa [show -x - -a = a - x by ring, show -a - -b = b - a by ring] using h
  exact ⟨a, b, M, hab, hM_pos, hMw_le, hf_le_M, htail_right, htail_left⟩

/-- Moment bound `∫ |P| f ≤ (72 e² k)^k * S₀` from core interval bounds and two-sided tails. -/
private lemma logConcave_density_moment_bound {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b M S₀ : ℝ} (hab : a < b) (hMw_le : M * (b - a) ≤ Real.exp 1)
    (hf_le_M : ∀ x, f x ≤ M)
    (htail_right : ∀ x, b < x → f x ≤ M * Real.exp (-((x - b) / (2 * (b - a)))))
    (htail_left : ∀ x, x < a → f x ≤ M * Real.exp (-((a - x) / (2 * (b - a)))))
    (hP_le_S₀ : ∀ y ∈ Icc a b, |P.eval y| ≤ S₀) :
    ∫ x, |P.eval x| * f x ≤ (72 * Real.exp 1 ^ 2 * k) ^ k * S₀ := by
  set w : ℝ := b - a
  have hS₀_nonneg : 0 ≤ S₀ := (abs_nonneg _).trans (hP_le_S₀ a ⟨le_rfl, hab.le⟩)
  have hP_cont : Continuous (fun x : ℝ => |P.eval x|) := continuous_abs.comp P.continuous
  have ⟨hint_right_ok, hint_right⟩ :=
    integral_Ioi_poly_mul_tail_le hf_meas hf_nonneg hk P hdeg hab hMw_le hP_le_S₀ htail_right
  have ⟨hint_left_ok, hint_left⟩ :
      IntegrableOn (fun x => |P.eval x| * f x) (Iio a) volume ∧
        ∫ x in Iio a, |P.eval x| * f x ≤ 4 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k * S₀ := by
    let Q : Polynomial ℝ := P.comp (-Polynomial.X)
    have hQ_deg : Q.natDegree ≤ k := by
      calc Q.natDegree ≤ P.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ k * 1 := by
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]; exact Nat.mul_le_mul_right 1 hdeg
        _ = k := mul_one k
    have hQ_eval : ∀ y, Q.eval y = P.eval (-y) := fun y => by simp [Q, Polynomial.eval_comp]
    have hres := integral_Ioi_poly_mul_tail_le (f := fun y => f (-y))
      (hf_meas.comp measurable_neg) (fun y => hf_nonneg (-y)) hk Q hQ_deg
      (neg_lt_neg hab) (by simpa [show -a - -b = w by ring] using hMw_le)
      (fun y hy => by rw [hQ_eval]; exact hP_le_S₀ (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun y hy => by
        simpa [show y - -a = a - -y by ring, show -a - -b = w by ring] using
          htail_left (-y) (by linarith))
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Ioi (-a) = Iio a := by ext x; simp
    have hint_eq : IntegrableOn (fun x => |P.eval x| * f x) (Iio a) volume := by
      have h1 := (hmp.integrableOn_comp_preimage hemb (s := Ioi (-a))
        (f := fun y => |Q.eval y| * f (-y))).mpr hres.1
      rw [hpre] at h1
      exact h1.congr_fun (fun x _ => by simp [Function.comp_apply, hQ_eval]) measurableSet_Iio
    have hval_eq : ∫ x in Iio a, |P.eval x| * f x = ∫ y in Ioi (-a), |Q.eval y| * f (-y) := by
      have h1 := hmp.setIntegral_preimage_emb hemb (fun y => |Q.eval y| * f (-y)) (Ioi (-a))
      rw [hpre] at h1; rw [← h1]
      exact setIntegral_congr_fun measurableSet_Iio fun x _ => by simp [hQ_eval]
    exact ⟨hint_eq, hval_eq.le.trans hres.2⟩
  have hint_mid_ok : IntegrableOn (fun x => |P.eval x| * f x) (Icc a b) volume :=
    (integrableOn_const (C := S₀ * M) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
      ((hP_cont.measurable.mul hf_meas).aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf_nonneg x))]
        exact mul_le_mul (hP_le_S₀ x hx) (hf_le_M x) (hf_nonneg x) hS₀_nonneg)
  have hint_mid : ∫ x in Icc a b, |P.eval x| * f x ≤ Real.exp 1 * S₀ := by
    have hle := setIntegral_mono_on hint_mid_ok
      (integrableOn_const (C := S₀ * M) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc
      (fun x hx => mul_le_mul (hP_le_S₀ x hx) (hf_le_M x) (hf_nonneg x) hS₀_nonneg)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le] at hle
    calc ∫ x in Icc a b, |P.eval x| * f x ≤ w * (S₀ * M) := hle
      _ = (M * w) * S₀ := by ring
      _ ≤ Real.exp 1 * S₀ := mul_le_mul_of_nonneg_right hMw_le hS₀_nonneg
  have hunion1 : Iio a ∪ Icc a b = Iic b := Iio_union_Icc_eq_Iic hab.le
  have hunion2 : Iic b ∪ Ioi b = Set.univ := Iic_union_Ioi
  have hdisj1 : Disjoint (Iio a) (Icc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1
  have hdisj2 : Disjoint (Iic b) (Ioi b) := Iic_disjoint_Ioi le_rfl
  have hint_Iic : IntegrableOn (fun x => |P.eval x| * f x) (Iic b) volume := by
    rw [← hunion1]; exact hint_left_ok.union hint_mid_ok
  have hsplit : ∫ x, |P.eval x| * f x = (∫ x in Iio a, |P.eval x| * f x) +
      (∫ x in Icc a b, |P.eval x| * f x) + (∫ x in Ioi b, |P.eval x| * f x) := by
    rw [← setIntegral_univ, ← hunion2, setIntegral_union hdisj2 measurableSet_Ioi hint_Iic
      hint_right_ok, ← hunion1, setIntegral_union hdisj1 measurableSet_Icc hint_left_ok
      hint_mid_ok]
  have hsum_le : ∫ x, |P.eval x| * f x ≤
      (Real.exp 1 + 8 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k) * S₀ := by linarith
  refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ hS₀_nonneg)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hbase : (1 : ℝ) ≤ (8 * Real.exp 1 * (k : ℝ)) ^ k := one_le_pow₀ (by nlinarith)
  have h9e : Real.exp 1 + 8 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k ≤
      9 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k := by nlinarith
  have h9e_pow : 9 * Real.exp 1 ≤ (9 * Real.exp 1) ^ k := by
    calc 9 * Real.exp 1 = (9 * Real.exp 1) ^ 1 := (pow_one _).symm
      _ ≤ (9 * Real.exp 1) ^ k := pow_le_pow_right₀ (by nlinarith) hk
  calc Real.exp 1 + 8 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k
      ≤ 9 * Real.exp 1 * (8 * Real.exp 1 * k) ^ k := h9e
    _ ≤ (9 * Real.exp 1) ^ k * (8 * Real.exp 1 * k) ^ k :=
        mul_le_mul_of_nonneg_right h9e_pow (by positivity)
    _ = (72 * Real.exp 1 ^ 2 * k) ^ k := by rw [← mul_pow]; congr 1; ring

private lemma carbery_wright_1d_density_pos_halfline {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    {a b M : ℝ} (hab : a < b) (hM_pos : 0 < M)
    (hf_le_M : ∀ x, f x ≤ M)
    (htail_right : ∀ x, b < x → f x ≤ M * Real.exp (-((x - b) / (2 * (b - a)))))
    {k : ℕ} {E₀ t : ℝ} (hE₀_pos : 0 < E₀) (ht : 0 ≤ t)
    {Eset : Set ℝ} (hEm : MeasurableSet Eset)
    (hlen_bound : ∀ {L_int c d : ℝ}, c < d → d - c = L_int → Icc a b ⊆ Icc c d →
      ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Eset → A ⊆ Icc c d →
      volume.real A * E₀ ^ (1 / (k : ℝ)) ≤
        432 * Real.exp 1 ^ 3 * k * L_int * t ^ (1 / (k : ℝ))) :
    (∫ x in Eset ∩ Ici a, f x) * E₀ ^ (1 / (k : ℝ)) ≤
      (432 * Real.exp 1 ^ 3 * k * (M * (b - a) * Real.exp (1 / 2)) * t ^ (1 / (k : ℝ))) * 20 := by
  set w : ℝ := b - a
  have hw_pos : 0 < w := sub_pos.mpr hab
  let Ipos : ℕ → Set ℝ := fun n => Ico (a + (n : ℝ) * w) (a + ((n : ℝ) + 1) * w)
  set C0 : ℝ := 432 * Real.exp 1 ^ 3 * k * (M * w * Real.exp (1 / 2)) * t ^ (1 / (k : ℝ))
  have hC0_nonneg : 0 ≤ C0 := by positivity
  have hpos_piece : ∀ n : ℕ,
      (∫ x in Eset ∩ Ipos n, f x) * E₀ ^ (1 / (k : ℝ)) ≤
        C0 * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))) := by
    intro n
    have hfn_le : ∀ x ∈ Eset ∩ Ipos n, f x ≤ M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2)) := by
      intro x ⟨_, hx_lo, _⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
        exact (hf_le_M x).trans (le_mul_of_one_le_right hM_pos.le (Real.one_le_exp (by norm_num)))
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        have hnw : w ≤ (n : ℝ) * w := le_mul_of_one_le_left hw_pos.le hn1
        rcases eq_or_lt_of_le (show b ≤ x by linarith) with rfl | hbx
        · have hnw_eq : (n : ℝ) * w = w := le_antisymm (by linarith) hnw
          have hn_eq : (n : ℝ) = 1 := mul_right_cancel₀ hw_pos.ne' (by linarith)
          rw [hn_eq]
          have h1 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          rw [mul_assoc, h1, mul_one]; exact hf_le_M b
        · refine (htail_right x hbx).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le
          have hdiv : ((n : ℝ) - 1) / 2 ≤ (x - b) / (2 * w) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have h1 : ((n : ℝ) - 1) * w = (n : ℝ) * w - w := by ring
            linarith
          linarith
    have hint_le : ∫ x in Eset ∩ Ipos n, f x ≤
        volume.real (Eset ∩ Ipos n) * (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) := by
      have hfin : volume (Eset ∩ Ipos n) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_right)
      have h1 := setIntegral_mono_on hf_int.integrableOn (integrableOn_const hfin)
        (hEm.inter measurableSet_Ico) hfn_le
      rwa [setIntegral_const, smul_eq_mul] at h1
    have hnw_pos : 0 < ((n : ℝ) + 1) * w := mul_pos (by positivity) hw_pos
    have hnw_ge : w ≤ ((n : ℝ) + 1) * w :=
      le_mul_of_one_le_left hw_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hvol := hlen_bound (c := a) (d := a + ((n : ℝ) + 1) * w) (L_int := ((n : ℝ) + 1) * w)
      (by linarith) (by ring) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
      (Eset ∩ Ipos n) (hEm.inter measurableSet_Ico) inter_subset_left
      (fun y hy => ⟨by linarith [hy.2.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw_pos.le],
        hy.2.2.le⟩)
    calc (∫ x in Eset ∩ Ipos n, f x) * E₀ ^ (1 / (k : ℝ))
        ≤ (volume.real (Eset ∩ Ipos n) * E₀ ^ (1 / (k : ℝ))) *
            (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) := by
          have := mul_le_mul_of_nonneg_right hint_le (by positivity : 0 ≤ E₀ ^ (1 / (k : ℝ)))
          linarith
      _ ≤ (432 * Real.exp 1 ^ 3 * k * (((n : ℝ) + 1) * w) * t ^ (1 / (k : ℝ))) *
            (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = C0 * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))) := by dsimp only [C0]; ring
  have hIpos_union : ⋃ n : ℕ, Ipos n = Ici a := by
    ext x; simp only [mem_iUnion, Ipos, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨n, h1, _⟩; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw_pos.le]
    · intro hax
      refine ⟨⌊(x - a) / w⌋₊, ?_, ?_⟩
      · have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) hw_pos.le)
        rw [le_div_iff₀ hw_pos] at this; linarith
      · have := Nat.lt_floor_add_one ((x - a) / w)
        rw [div_lt_iff₀ hw_pos] at this; linarith
  have hIpos_disj : Pairwise (Function.onFun Disjoint Ipos) := fun m n hne => by
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmn : ((m : ℝ) + 1) * w ≤ (n : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hw_pos.le
      linarith [hxm.2, hxn.1]
    · have hnm : ((n : ℝ) + 1) * w ≤ (m : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hw_pos.le
      linarith [hxm.1, hxn.2]
  have hint_pos_sum : ∫ x in Eset ∩ Ici a, f x = ∑' n : ℕ, ∫ x in Eset ∩ Ipos n, f x := by
    rw [← hIpos_union, Set.inter_iUnion]
    exact integral_iUnion (fun n => hEm.inter measurableSet_Ico)
      (fun m n hmn => (hIpos_disj hmn).mono inter_subset_right inter_subset_right)
      hf_int.integrableOn
  rw [hint_pos_sum, ← tsum_mul_right]
  have hsumm : Summable (fun n : ℕ => (∫ x in Eset ∩ Ipos n, f x) * E₀ ^ (1 / (k : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (setIntegral_nonneg (hEm.inter measurableSet_Ico)
        fun x _ => hf_nonneg x) (by positivity))
      hpos_piece (summable_nat_add_one_mul_exp_neg_half.mul_left C0)
  have hle := hsumm.tsum_le_tsum hpos_piece (summable_nat_add_one_mul_exp_neg_half.mul_left C0)
  rw [tsum_mul_left] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left tsum_nat_add_one_mul_exp_neg_half_le hC0_nonneg)

private lemma carbery_wright_1d_density_neg_halfline {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    {a b M : ℝ} (hab : a < b) (hM_pos : 0 < M)
    (hf_le_M : ∀ x, f x ≤ M)
    (htail_left : ∀ x, x < a → f x ≤ M * Real.exp (-((a - x) / (2 * (b - a)))))
    {k : ℕ} {E₀ t : ℝ} (hE₀_pos : 0 < E₀) (ht : 0 ≤ t)
    {Eset : Set ℝ} (hEm : MeasurableSet Eset)
    (hlen_bound : ∀ {L_int c d : ℝ}, c < d → d - c = L_int → Icc a b ⊆ Icc c d →
      ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Eset → A ⊆ Icc c d →
      volume.real A * E₀ ^ (1 / (k : ℝ)) ≤
        432 * Real.exp 1 ^ 3 * k * L_int * t ^ (1 / (k : ℝ))) :
    (∫ x in Eset ∩ Iic a, f x) * E₀ ^ (1 / (k : ℝ)) ≤
      2 * ((432 * Real.exp 1 ^ 3 * k * (M * (b - a) * Real.exp (1 / 2)) *
        t ^ (1 / (k : ℝ))) * 20) := by
  set w : ℝ := b - a
  have hw_pos : 0 < w := sub_pos.mpr hab
  let Ineg : ℕ → Set ℝ := fun n => Ioc (a - ((n : ℝ) + 1) * w) (a - (n : ℝ) * w)
  set C0 : ℝ := 432 * Real.exp 1 ^ 3 * k * (M * w * Real.exp (1 / 2)) * t ^ (1 / (k : ℝ))
  have hC0_nonneg : 0 ≤ C0 := by positivity
  have hneg_piece : ∀ n : ℕ,
      (∫ x in Eset ∩ Ineg n, f x) * E₀ ^ (1 / (k : ℝ)) ≤
        (2 * C0) * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))) := by
    intro n
    have hfn_le : ∀ x ∈ Eset ∩ Ineg n, f x ≤ M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2)) := by
      intro x ⟨_, _, hx_hi⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
        exact (hf_le_M x).trans (le_mul_of_one_le_right hM_pos.le (Real.one_le_exp (by norm_num)))
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        have hnw_pos : 0 < (n : ℝ) * w := mul_pos (by linarith) hw_pos
        have hxa : x < a := by linarith
        refine (htail_left x hxa).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le
        have hdiv : (n : ℝ) / 2 ≤ (a - x) / (2 * w) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
    have hint_le : ∫ x in Eset ∩ Ineg n, f x ≤
        volume.real (Eset ∩ Ineg n) * (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) := by
      have hfin : volume (Eset ∩ Ineg n) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_right)
      have h1 := setIntegral_mono_on hf_int.integrableOn (integrableOn_const hfin)
        (hEm.inter measurableSet_Ioc) hfn_le
      rwa [setIntegral_const, smul_eq_mul] at h1
    have hnw_pos : 0 < ((n : ℝ) + 1) * w := mul_pos (by positivity) hw_pos
    have hvol := hlen_bound (c := a - ((n : ℝ) + 1) * w) (d := b) (L_int := ((n : ℝ) + 2) * w)
      (by linarith) (by dsimp only [w]; ring) (fun y hy => ⟨by linarith [hy.1], hy.2⟩)
      (Eset ∩ Ineg n) (hEm.inter measurableSet_Ioc) inter_subset_left
      (fun y hy => ⟨hy.2.1.le,
        by linarith [hy.2.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw_pos.le]⟩)
    have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    calc (∫ x in Eset ∩ Ineg n, f x) * E₀ ^ (1 / (k : ℝ))
        ≤ (volume.real (Eset ∩ Ineg n) * E₀ ^ (1 / (k : ℝ))) *
            (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) := by
          have := mul_le_mul_of_nonneg_right hint_le (by positivity : 0 ≤ E₀ ^ (1 / (k : ℝ)))
          linarith
      _ ≤ (432 * Real.exp 1 ^ 3 * k * (((n : ℝ) + 2) * w) * t ^ (1 / (k : ℝ))) *
            (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ ≤ (432 * Real.exp 1 ^ 3 * k * (2 * ((n : ℝ) + 1) * w) * t ^ (1 / (k : ℝ))) *
            (M * Real.exp (1 / 2) * Real.exp (-((n : ℝ) / 2))) := by gcongr
      _ = (2 * C0) * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2))) := by dsimp only [C0]; ring
  have hIneg_union : ⋃ n : ℕ, Ineg n = Iic a := by
    ext x; simp only [mem_iUnion, Ineg, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨n, _, h2⟩; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw_pos.le]
    · intro hxa
      refine ⟨⌊(a - x) / w⌋₊, ?_, ?_⟩
      · have := Nat.lt_floor_add_one ((a - x) / w)
        rw [div_lt_iff₀ hw_pos] at this; linarith
      · have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hxa) hw_pos.le)
        rw [le_div_iff₀ hw_pos] at this; linarith
  have hIneg_disj : Pairwise (Function.onFun Disjoint Ineg) := fun m n hne => by
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmn : ((m : ℝ) + 1) * w ≤ (n : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hw_pos.le
      linarith [hxm.1, hxn.2]
    · have hnm : ((n : ℝ) + 1) * w ≤ (m : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hw_pos.le
      linarith [hxm.2, hxn.1]
  have hint_neg_sum : ∫ x in Eset ∩ Iic a, f x = ∑' n : ℕ, ∫ x in Eset ∩ Ineg n, f x := by
    rw [← hIneg_union, Set.inter_iUnion]
    exact integral_iUnion (fun n => hEm.inter measurableSet_Ioc)
      (fun m n hmn => (hIneg_disj hmn).mono inter_subset_right inter_subset_right)
      hf_int.integrableOn
  rw [hint_neg_sum, ← tsum_mul_right]
  have hsumm : Summable (fun n : ℕ => (∫ x in Eset ∩ Ineg n, f x) * E₀ ^ (1 / (k : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (setIntegral_nonneg (hEm.inter measurableSet_Ioc)
        fun x _ => hf_nonneg x) (by positivity))
      hneg_piece (summable_nat_add_one_mul_exp_neg_half.mul_left (2 * C0))
  have hle := hsumm.tsum_le_tsum hneg_piece
    (summable_nat_add_one_mul_exp_neg_half.mul_left (2 * C0))
  rw [tsum_mul_left] at hle
  have h2 : 2 * C0 * ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-((n : ℝ) / 2)) ≤ 2 * C0 * 20 :=
    mul_le_mul_of_nonneg_left tsum_nat_add_one_mul_exp_neg_half_le (by positivity)
  linarith

/-- **1D Carbery–Wright Inequality for Bounded Measurable Log-Concave Probability Densities:**
if `f : ℝ → ℝ` is a bounded, nonnegative, measurable log-concave probability density (`∫ f = 1`),
then for every polynomial `P` of degree at most `k` (`1 ≤ k`) and every `t ≥ 0`,
`(∫ x in {|P(x)| ≤ t}, f x) * (∫ x, |P(x)| * f x)^(1/k) ≤ carberyWrightConst * k * t^(1/k)`. -/
theorem carbery_wright_1d_density {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_bdd : ∃ B : ℝ, ∀ x, f x ≤ B)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : ∀ x y t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y))
    {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in {x : ℝ | |P.eval x| ≤ t}, f x) * (∫ x, |P.eval x| * f x) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set E₀ : ℝ := ∫ x, |P.eval x| * f x
  have hE₀_nonneg : 0 ≤ E₀ := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hf_nonneg x)
  by_cases hE₀_zero : E₀ = 0
  · rw [hE₀_zero, Real.zero_rpow (one_div_pos.mpr hk_pos).ne', mul_zero]
    have hC := carberyWrightConst_pos; positivity
  have hE₀_pos : 0 < E₀ := lt_of_le_of_ne hE₀_nonneg (Ne.symm hE₀_zero)
  obtain ⟨a, b, M, hab, hM_pos, hMw_le, hf_le_M, htail_right, htail_left⟩ :=
    logConcave_density_core_interval hf_nonneg hf_bdd hf_int hf_one hf_lc
  set w : ℝ := b - a
  have hP_cont : Continuous (fun x : ℝ => |P.eval x|) := continuous_abs.comp P.continuous
  obtain ⟨xm, hxm_I, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab.le⟩⟩ hP_cont.continuousOn
  set S₀ : ℝ := |P.eval xm|
  have hP_le_S₀ : ∀ y ∈ Icc a b, |P.eval y| ≤ S₀ := fun y hy => hxm_max hy
  have hE₀_le : E₀ ≤ (72 * Real.exp 1 ^ 2 * k) ^ k * S₀ :=
    logConcave_density_moment_bound hf_meas hf_nonneg hk P hdeg hab hMw_le hf_le_M
      htail_right htail_left hP_le_S₀
  set Eset : Set ℝ := {x : ℝ | |P.eval x| ≤ t}
  have hEm : MeasurableSet Eset := (isClosed_le hP_cont continuous_const).measurableSet
  have hlen_bound : ∀ {L_int c d : ℝ}, c < d → d - c = L_int → Icc a b ⊆ Icc c d →
      ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Eset → A ⊆ Icc c d →
      volume.real A * E₀ ^ (1 / (k : ℝ)) ≤
        432 * Real.exp 1 ^ 3 * k * L_int * t ^ (1 / (k : ℝ)) := by
    intro L_int c d hcd hlen hsubI A hAm hAE hAI
    have hL_pos : 0 < L_int := hlen ▸ sub_pos.mpr hcd
    by_cases hA0 : volume.real A = 0
    · rw [hA0, zero_mul]; positivity
    have hA_pos : 0 < volume.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
    have hrem : S₀ ≤ (6 * Real.exp 1 * L_int / volume.real A) ^ k * t := by
      have h1 := remez_inequality_1d hk P hdeg hcd hAm hAI hA_pos (fun y hy => hAE hy)
      simpa [S₀, hlen] using h1 xm (hsubI hxm_I)
    have hE₀_rem : E₀ ≤ (432 * Real.exp 1 ^ 3 * k * L_int / volume.real A) ^ k * t := by
      refine hE₀_le.trans ?_
      calc (72 * Real.exp 1 ^ 2 * k) ^ k * S₀
          ≤ (72 * Real.exp 1 ^ 2 * k) ^ k *
              ((6 * Real.exp 1 * L_int / volume.real A) ^ k * t) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = (432 * Real.exp 1 ^ 3 * k * L_int / volume.real A) ^ k * t := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
    have hr := Real.rpow_le_rpow hE₀_pos.le hE₀_rem (one_div_pos.mpr hk_pos).le
    rw [Real.mul_rpow (by positivity) ht, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hr
    have hmul := mul_le_mul_of_nonneg_left hr hA_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hA_pos.ne'] at hmul
    linarith
  set C0 : ℝ := 432 * Real.exp 1 ^ 3 * k * (M * w * Real.exp (1 / 2)) * t ^ (1 / (k : ℝ))
  have hpos_sum_le : (∫ x in Eset ∩ Ici a, f x) * E₀ ^ (1 / (k : ℝ)) ≤ C0 * 20 :=
    carbery_wright_1d_density_pos_halfline hf_nonneg hf_int hab hM_pos hf_le_M htail_right
      hE₀_pos ht hEm hlen_bound
  have hneg_sum_le : (∫ x in Eset ∩ Iic a, f x) * E₀ ^ (1 / (k : ℝ)) ≤ 2 * (C0 * 20) :=
    carbery_wright_1d_density_neg_halfline hf_nonneg hf_int hab hM_pos hf_le_M htail_left
      hE₀_pos ht hEm hlen_bound
  have hE_split : ∫ x in Eset, f x ≤ (∫ x in Eset ∩ Ici a, f x) + (∫ x in Eset ∩ Iic a, f x) := by
    have hunion : Eset = (Eset ∩ Iio a) ∪ (Eset ∩ Ici a) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
      constructor
      · intro hx; exact (lt_or_ge x a).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (Eset ∩ Iio a) (Eset ∩ Ici a) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2
    rw [hunion, setIntegral_union hdisj (hEm.inter measurableSet_Ici)
      hf_int.integrableOn hf_int.integrableOn, ← hunion]
    have hle : ∫ x in Eset ∩ Iio a, f x ≤ ∫ x in Eset ∩ Iic a, f x :=
      setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nonneg)
        (Eventually.of_forall (Set.inter_subset_inter_right Eset Iio_subset_Iic_self))
    linarith
  have htot : (∫ x in Eset, f x) * E₀ ^ (1 / (k : ℝ)) ≤ 60 * C0 := by
    have h1 := mul_le_mul_of_nonneg_right hE_split (by positivity : 0 ≤ E₀ ^ (1 / (k : ℝ)))
    rw [add_mul] at h1; linarith
  refine htot.trans ?_
  dsimp only [C0, carberyWrightConst]
  have hexp_comb : Real.exp 1 ^ 3 * (M * w * Real.exp (1 / 2)) ≤ Real.exp 5 := by
    calc Real.exp 1 ^ 3 * (M * w * Real.exp (1 / 2))
        ≤ Real.exp 1 ^ 3 * (Real.exp 1 * Real.exp (1 / 2)) := by gcongr
      _ = Real.exp (9 / 2 : ℝ) := by
          rw [show Real.exp 1 ^ 3 = Real.exp 3 by rw [← Real.exp_natCast_mul]; norm_num,
            ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      _ ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  calc 60 * (432 * Real.exp 1 ^ 3 * k * (M * w * Real.exp (1 / 2)) * t ^ (1 / (k : ℝ)))
      = 432 * 60 * (Real.exp 1 ^ 3 * (M * w * Real.exp (1 / 2))) * k * t ^ (1 / (k : ℝ)) := by ring
    _ ≤ 432 * 60 * Real.exp 5 * k * t ^ (1 / (k : ℝ)) := by gcongr

end CarberyWright1DDensity

/-! ### 2. 1D Carbery–Wright for Arbitrary Compactly Supported Log-Concave Measures -/

section CarberyWright1D

private lemma map_add_smul_uniform_eq_withDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) :
    let u1 : Measure ℝ := (ENNReal.ofReal 2)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)
    let fδ : ℝ → ℝ := fun x => (2 * δ)⁻¹ * ν.real (Icc (x - δ) (x + δ))
    Measurable fδ ∧
      (ν.prod u1).map (fun p : ℝ × ℝ => p.1 + δ * p.2) =
        volume.withDensity (fun x => ENNReal.ofReal (fδ x)) := by
  intro u1 fδ
  let addδ : ℝ × ℝ → ℝ := fun p => p.1 + δ * p.2
  have haddδ_cont : Continuous addδ := continuous_fst.add (continuous_const.mul continuous_snd)
  have hfδ_meas : Measurable fδ := by
    have hm_set : Measurable (fun x : ℝ => ν {y : ℝ | x - δ ≤ y ∧ y ≤ x + δ}) := by
      have hind : Measurable (fun p : ℝ × ℝ =>
          ({q : ℝ × ℝ | q.1 - δ ≤ q.2 ∧ q.2 ≤ q.1 + δ}).indicator (fun _ => (1 : ℝ≥0∞)) p) :=
        measurable_const.indicator
          ((isClosed_le (continuous_fst.sub continuous_const) continuous_snd).measurableSet.inter
            (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet)
      have hlint := hind.lintegral_prod_right' (ν := ν)
      have hlint_eq : (fun x : ℝ => ∫⁻ y,
          ({q : ℝ × ℝ | q.1 - δ ≤ q.2 ∧ q.2 ≤ q.1 + δ}).indicator (fun _ => (1 : ℝ≥0∞)) (x, y)
            ∂ν) = fun x : ℝ => ν {y : ℝ | x - δ ≤ y ∧ y ≤ x + δ} := by
        ext x
        have hmx : MeasurableSet {y : ℝ | x - δ ≤ y ∧ y ≤ x + δ} :=
          (isClosed_le continuous_const continuous_id).measurableSet.inter
            (isClosed_le continuous_id continuous_const).measurableSet
        rw [← lintegral_indicator_one hmx]
        refine lintegral_congr fun y => ?_
        by_cases h : x - δ ≤ y ∧ y ≤ x + δ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      rwa [hlint_eq] at hlint
    exact measurable_const.mul (ENNReal.measurable_toReal.comp hm_set)
  have hm_mul : Measurable (fun z : ℝ => δ * z) := measurable_const.mul measurable_id
  have hmap_mul : (volume : Measure ℝ).map (fun z : ℝ => δ * z) =
      ENNReal.ofReal δ⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply hm_mul hs, smul_apply, smul_eq_mul]
    have hpre : (fun z : ℝ => δ * z) ⁻¹' s = δ⁻¹ • s := by
      ext z
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hδ.ne'),
        inv_inv, smul_eq_mul]
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hδ)]
  refine ⟨hfδ_meas, ?_⟩
  ext S hSm
  rw [Measure.map_apply haddδ_cont.measurable hSm, withDensity_apply _ hSm]
  have hmeas_ind : Measurable
      (fun p : ℝ × ℝ => (addδ ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator (haddδ_cont.measurable hSm)
  rw [← lintegral_indicator_one (haddδ_cont.measurable hSm)]
  change ∫⁻ p : ℝ × ℝ, (addδ ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) p ∂(ν.prod u1) = _
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ y : ℝ,
      ∫⁻ z, (addδ ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (y, z) ∂u1 =
        ∫⁻ x in S, ENNReal.ofReal (2 * δ)⁻¹ *
          (Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    dsimp only [u1]
    rw [lintegral_smul_measure]
    have hvol_e : ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ z, g (y + δ * z) = ENNReal.ofReal δ⁻¹ * ∫⁻ x, g x := by
      intro g hg
      have hgy : Measurable (fun t : ℝ => g (y + t)) :=
        hg.comp (measurable_const.add measurable_id)
      have h1 := lintegral_map hgy hm_mul (μ := (volume : Measure ℝ))
      rw [hmap_mul, lintegral_smul_measure, smul_eq_mul,
        lintegral_add_left_eq_self g y] at h1
      exact h1.symm
    have hmeas_g : Measurable (fun x : ℝ =>
        (Icc (y - δ) (y + δ)).indicator (fun _ => (1 : ℝ≥0∞)) x *
          S.indicator (fun _ => (1 : ℝ≥0∞)) x) :=
      (measurable_const.indicator measurableSet_Icc).mul (measurable_const.indicator hSm)
    have hlhs_eq :
        ∫⁻ z in Icc (-1 : ℝ) 1, (addδ ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (y, z) =
          ∫⁻ z, (Icc (y - δ) (y + δ)).indicator (fun _ => (1 : ℝ≥0∞)) (y + δ * z) *
            S.indicator (fun _ => (1 : ℝ≥0∞)) (y + δ * z) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ Icc (-1 : ℝ) 1 <;> by_cases hS : y + δ * z ∈ S
      · have hmem : y + δ * z ∈ Icc (y - δ) (y + δ) :=
          ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
        simp [hz, hS, hmem, addδ]
      · have hmem : y + δ * z ∈ Icc (y - δ) (y + δ) :=
          ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
        simp [hz, hS, hmem, addδ]
      · have hnot : y + δ * z ∉ Icc (y - δ) (y + δ) := fun h =>
          hz ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
        simp [hz, hnot]
      · have hnot : y + δ * z ∉ Icc (y - δ) (y + δ) := fun h =>
          hz ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
        simp [hz, hnot]
    rw [hlhs_eq, hvol_e _ hmeas_g, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ)⁻¹ * δ⁻¹ = (2 * δ)⁻¹ by ring, ← lintegral_const_mul _ hmeas_g,
      ← lintegral_indicator hSm]
    refine lintegral_congr fun x => ?_
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, mul_one]
      by_cases hxy : y ∈ Icc (x - δ) (x + δ)
      · have hmem : x ∈ Icc (y - δ) (y + δ) := ⟨by linarith [hxy.2], by linarith [hxy.1]⟩
        simp [hxy, hmem]
      · have hnot : x ∉ Icc (y - δ) (y + δ) := fun h =>
          hxy ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [hxy, hnot]
    · simp [hxS]
  simp_rw [hinner]
  let K : ℝ → ℝ → ℝ≥0∞ := fun y x => ENNReal.ofReal (2 * δ)⁻¹ *
      (Icc (x - δ) (x + δ)).indicator (fun _ => (1 : ℝ≥0∞)) y
  have hmeas_K : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K = fun p : ℝ × ℝ => ENNReal.ofReal (2 * δ)⁻¹ *
        ({q : ℝ × ℝ | q.2 - δ ≤ q.1 ∧ q.1 ≤ q.2 + δ}).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      ext ⟨y, x⟩; rfl
    rw [heq]
    exact measurable_const.mul (measurable_const.indicator
      ((isClosed_le (continuous_snd.sub continuous_const) continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst (continuous_snd.add continuous_const)).measurableSet))
  change ∫⁻ y, ∫⁻ x, K y x ∂(volume.restrict S) ∂ν = _
  rw [lintegral_lintegral_swap hmeas_K.aemeasurable]
  dsimp only [K]
  refine setLIntegral_congr_fun hSm fun x _ => ?_
  rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc)]
  change ENNReal.ofReal (2 * δ)⁻¹ * ∫⁻ a, (Icc (x - δ) (x + δ)).indicator 1 a ∂ν = _
  rw [lintegral_indicator_one measurableSet_Icc]
  dsimp only [fδ, Measure.real]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma carbery_wright_1d_conv_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lc : IsLogConcaveMeasure ν)
    {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_le1 : ∀ x, φ x ≤ 1)
    {s0 : ℝ} (hs0 : 0 ≤ s0) (hφ_supp : ∀ x, s0 < |P.eval x| → φ x = 0) :
    let u1 : Measure ℝ := (ENNReal.ofReal 2)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)
    (∫ p : ℝ × ℝ, φ (p.1 + δ * p.2) ∂(ν.prod u1)) *
      (∫ p : ℝ × ℝ, |P.eval (p.1 + δ * p.2)| ∂(ν.prod u1)) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * s0 ^ (1 / (k : ℝ)) := by
  intro u1
  have hu1_prob : IsProbabilityMeasure u1 := ⟨by
    dsimp only [u1]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top]⟩
  let fδ : ℝ → ℝ := fun x => (2 * δ)⁻¹ * ν.real (Icc (x - δ) (x + δ))
  have hfδ_nonneg : ∀ x, 0 ≤ fδ x := fun _ => mul_nonneg (by positivity) measureReal_nonneg
  have hfδ_le : ∀ x, fδ x ≤ (2 * δ)⁻¹ := fun x => by
    dsimp only [fδ]
    have h1 : ν.real (Icc (x - δ) (x + δ)) ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    nlinarith [inv_pos.mpr (show 0 < 2 * δ by linarith)]
  let addδ : ℝ × ℝ → ℝ := fun p => p.1 + δ * p.2
  have haddδ_cont : Continuous addδ := continuous_fst.add (continuous_const.mul continuous_snd)
  obtain ⟨hfδ_meas, hmap_eq_wd⟩ := map_add_smul_uniform_eq_withDensity (ν := ν) hδ
  have huniv : ∫⁻ x, ENNReal.ofReal (fδ x) = 1 := by
    have h := congrArg (fun m => m Set.univ) hmap_eq_wd
    rw [Measure.map_apply haddδ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hfδ_int : Integrable fδ volume := by
    refine ⟨hfδ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖fδ x‖ₑ = ∫⁻ x, ENNReal.ofReal (fδ x) :=
      lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal (hfδ_nonneg x)]
    rw [heq, huniv]; exact ENNReal.one_lt_top
  have hfδ_one : ∫ x, fδ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfδ_nonneg)
      hfδ_meas.aestronglyMeasurable, huniv, ENNReal.toReal_one]
  have hfδ_lc : ∀ x y r : ℝ, 0 < r → r < 1 →
      fδ x ^ (1 - r) * fδ y ^ r ≤ fδ ((1 - r) * x + r * y) := by
    intro x y r hr0 hr1
    have hsub : (1 - r) • Icc (x - δ) (x + δ) + r • Icc (y - δ) (y + δ) ⊆
        Icc (((1 - r) * x + r * y) - δ) (((1 - r) * x + r * y) + δ) := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      simp only [smul_eq_mul, mem_Icc] at hu hv ⊢
      constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
    have hlc_enn := (hν_lc measurableSet_Icc measurableSet_Icc hr0 hr1).trans (measure_mono hsub)
    have hlc_real := ENNReal.toReal_mono (measure_ne_top _ _) hlc_enn
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hlc_real
    dsimp only [fδ, Measure.real]
    rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    have hinv_split : (2 * δ)⁻¹ ^ (1 - r) * (2 * δ)⁻¹ ^ r = (2 * δ)⁻¹ := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    calc (2 * δ)⁻¹ ^ (1 - r) * (ν (Icc (x - δ) (x + δ))).toReal ^ (1 - r) *
          ((2 * δ)⁻¹ ^ r * (ν (Icc (y - δ) (y + δ))).toReal ^ r)
        = ((2 * δ)⁻¹ ^ (1 - r) * (2 * δ)⁻¹ ^ r) *
            ((ν (Icc (x - δ) (x + δ))).toReal ^ (1 - r) *
              (ν (Icc (y - δ) (y + δ))).toReal ^ r) := by ring
      _ = (2 * δ)⁻¹ * ((ν (Icc (x - δ) (x + δ))).toReal ^ (1 - r) *
            (ν (Icc (y - δ) (y + δ))).toReal ^ r) := by rw [hinv_split]
      _ ≤ (2 * δ)⁻¹ * (ν (Icc (((1 - r) * x + r * y) - δ) (((1 - r) * x + r * y) + δ))).toReal :=
          mul_le_mul_of_nonneg_left hlc_real (by positivity)
  have hint_transfer : ∀ {ψ : ℝ → ℝ}, Continuous ψ →
      ∫ p : ℝ × ℝ, ψ (p.1 + δ * p.2) ∂(ν.prod u1) = ∫ x, ψ x * fδ x := by
    intro ψ hψ
    have h1 : ∫ p : ℝ × ℝ, ψ (addδ p) ∂(ν.prod u1) = ∫ x, ψ x ∂((ν.prod u1).map addδ) :=
      (integral_map haddδ_cont.measurable.aemeasurable hψ.aestronglyMeasurable).symm
    rw [h1, hmap_eq_wd]
    change (∫ x, ψ x ∂volume.withDensity (ENNReal.ofReal ∘ fδ)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hfδ_meas)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (ENNReal.ofReal (fδ x)).toReal • ψ x = ψ x * fδ x
    rw [ENNReal.toReal_ofReal (hfδ_nonneg x), smul_eq_mul, mul_comm]
  rw [hint_transfer hφ_cont,
    hint_transfer (ψ := fun x => |P.eval x|) (continuous_abs.comp P.continuous)]
  have hφ_le_ind : ∫ x, φ x * fδ x ≤ ∫ x in {x : ℝ | |P.eval x| ≤ s0}, fδ x := by
    have hmS : MeasurableSet {x : ℝ | |P.eval x| ≤ s0} :=
      (isClosed_le (continuous_abs.comp P.continuous) continuous_const).measurableSet
    rw [← integral_indicator hmS]
    have hφf_int : Integrable (fun x => φ x * fδ x) volume :=
      hfδ_int.mono' (hφ_cont.measurable.mul hfδ_meas).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (hφ_nonneg x) (hfδ_nonneg x))]
          exact mul_le_of_le_one_left (hfδ_nonneg x) (hφ_le1 x))
    refine integral_mono hφf_int (hfδ_int.indicator hmS) fun x => ?_
    by_cases hx : |P.eval x| ≤ s0
    · rw [indicator_of_mem hx]; exact mul_le_of_le_one_left (hfδ_nonneg x) (hφ_le1 x)
    · rw [indicator_of_notMem hx, hφ_supp x (lt_of_not_ge hx), zero_mul]
  have hcw := carbery_wright_1d_density hfδ_meas hfδ_nonneg ⟨(2 * δ)⁻¹, hfδ_le⟩ hfδ_int hfδ_one
    hfδ_lc hk P hdeg hs0
  exact (mul_le_mul_of_nonneg_right hφ_le_ind (by positivity)).trans hcw

/-- **1D Carbery–Wright Inequality:** for any compactly supported 1D log-concave probability
measure `ν`, polynomial `P` of degree at most `k` (`1 ≤ k`), and `t ≥ 0`,
`ν.real {|P| ≤ t} * (∫ |P| ∂ν)^(1/k) ≤ carberyWrightConst * k * t^(1/k)`. -/
theorem carbery_wright_1d {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lc : IsLogConcaveMeasure ν) {A B : ℝ} (hAB : A ≤ B) (hν_supp : ν (Icc A B)ᶜ = 0)
    {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    ν.real {s : ℝ | |P.eval s| ≤ t} * (∫ s, |P.eval s| ∂ν) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set E₀ : ℝ := ∫ s, |P.eval s| ∂ν
  have hE₀_nonneg : 0 ≤ E₀ := integral_nonneg fun _ => abs_nonneg _
  by_cases hE₀_zero : E₀ = 0
  · rw [hE₀_zero, Real.zero_rpow (one_div_pos.mpr hk_pos).ne', mul_zero]
    have hC := carberyWrightConst_pos; positivity
  have hE₀_pos : 0 < E₀ := lt_of_le_of_ne hE₀_nonneg (Ne.symm hE₀_zero)
  let u1 : Measure ℝ := (ENNReal.ofReal 2)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)
  have hu1_prob : IsProbabilityMeasure u1 := ⟨by
    dsimp only [u1]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top]⟩
  have hconv_bound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      ∀ {s0 : ℝ}, 0 ≤ s0 → (∀ x, s0 < |P.eval x| → φ x = 0) →
      (∫ p : ℝ × ℝ, φ (p.1 + δ * p.2) ∂(ν.prod u1)) *
        (∫ p : ℝ × ℝ, |P.eval (p.1 + δ * p.2)| ∂(ν.prod u1)) ^ (1 / (k : ℝ)) ≤
        carberyWrightConst * k * s0 ^ (1 / (k : ℝ)) := by
    intro δ hδ _ φ hφ_cont hφ_nonneg hφ_le1 s0 hs0 hφ_supp
    exact carbery_wright_1d_conv_bound hν_lc hk P hdeg hδ hφ_cont hφ_nonneg hφ_le1 hs0 hφ_supp
  have hstep_η : ∀ η : ℝ, 0 < η →
      ν.real {s : ℝ | |P.eval s| ≤ t} * E₀ ^ (1 / (k : ℝ)) ≤
        carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := by
    intro η hη
    let φ : ℝ → ℝ := fun x => max 0 (min 1 ((t + η - |P.eval x|) / η))
    have hφ_cont : Continuous φ :=
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_abs.comp P.continuous)).div_const η))
    have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ => le_max_left _ _
    have hφ_le1 : ∀ x, φ x ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
    have hφ_one : ∀ x, |P.eval x| ≤ t → φ x = 1 := fun x hx => by
      dsimp only [φ]
      have hge1 : 1 ≤ (t + η - |P.eval x|) / η := (one_le_div hη).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have hφ_zero : ∀ x, t + η < |P.eval x| → φ x = 0 := fun x hx => by
      dsimp only [φ]
      have hle0 : (t + η - |P.eval x|) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    have hlim_int : ∀ {ψ : ℝ → ℝ}, Continuous ψ →
        Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, ψ (p.1 + ((n : ℝ) + 1)⁻¹ * p.2) ∂(ν.prod u1))
          atTop (𝓝 (∫ s, ψ s ∂ν)) := by
      intro ψ hψ
      obtain ⟨Mψ, _, hMψ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (A - 1) (B + 1), |ψ y| ≤ M := by
        obtain ⟨y₀, _, hy₀⟩ := (isCompact_Icc (a := A - 1) (b := B + 1)).exists_isMaxOn
          ⟨A, by linarith, by linarith⟩ (continuous_abs.comp hψ).continuousOn
        exact ⟨|ψ y₀|, abs_nonneg _, fun y hy => hy₀ hy⟩
      have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(ν.prod u1), p.1 ∈ Icc A B ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
        have h1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod u1), p.1 ∈ Icc A B := by
          rw [ae_iff]
          have hsub : {p : ℝ × ℝ | p.1 ∉ Icc A B} = (Icc A B)ᶜ ×ˢ Set.univ := by ext p; simp
          rw [hsub, Measure.prod_prod, hν_supp, zero_mul]
        have h2 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod u1), p.2 ∈ Icc (-1 : ℝ) 1 := by
          rw [ae_iff]
          have hsub : {p : ℝ × ℝ | p.2 ∉ Icc (-1 : ℝ) 1} = Set.univ ×ˢ (Icc (-1 : ℝ) 1)ᶜ := by
            ext p; simp
          have hu1_supp : u1 (Icc (-1 : ℝ) 1)ᶜ = 0 := by
            dsimp only [u1]
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
              Set.compl_inter_self, measure_empty, mul_zero]
          rw [hsub, Measure.prod_prod, hu1_supp, mul_zero]
        exact h1.and h2
      have hlim_prod : Tendsto
          (fun n : ℕ => ∫ p : ℝ × ℝ, ψ (p.1 + ((n : ℝ) + 1)⁻¹ * p.2) ∂(ν.prod u1))
          atTop (𝓝 (∫ p : ℝ × ℝ, ψ p.1 ∂(ν.prod u1))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => Mψ)
          (fun n => (hψ.comp (continuous_fst.add
            (continuous_const.mul continuous_snd))).aestronglyMeasurable)
          (integrable_const Mψ) (fun n => by
            filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
            rw [Real.norm_eq_abs]
            have hinv : 0 ≤ ((n : ℝ) + 1)⁻¹ ∧ ((n : ℝ) + 1)⁻¹ ≤ 1 :=
              ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
            exact hMψ _ ⟨by nlinarith [hp1.1, hp2.1], by nlinarith [hp1.2, hp2.2]⟩)
          (Eventually.of_forall fun p => by
            have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have harg : Tendsto (fun n : ℕ => p.1 + ((n : ℝ) + 1)⁻¹ * p.2) atTop (𝓝 p.1) := by
              simpa using (tendsto_const_nhds (x := p.1)).add
                (hinv0.mul (tendsto_const_nhds (x := p.2)))
            exact (hψ.continuousAt.tendsto.comp harg : _))
      have hprod_eq : ∫ p : ℝ × ℝ, ψ p.1 ∂(ν.prod u1) = ∫ s, ψ s ∂ν := by
        have hψ_int : Integrable (fun p : ℝ × ℝ => ψ p.1) (ν.prod u1) :=
          Integrable.of_bound (hψ.comp continuous_fst).aestronglyMeasurable Mψ
            (by filter_upwards [hae_prod] with p ⟨hp1, _⟩
                rw [Real.norm_eq_abs]; exact hMψ _ ⟨by linarith [hp1.1], by linarith [hp1.2]⟩)
        rw [integral_prod _ hψ_int]
        simp [integral_const]
      rwa [hprod_eq] at hlim_prod
    have hlim_lhs : Tendsto
        (fun n : ℕ => (∫ p : ℝ × ℝ, φ (p.1 + ((n : ℝ) + 1)⁻¹ * p.2) ∂(ν.prod u1)) *
          (∫ p : ℝ × ℝ, |P.eval (p.1 + ((n : ℝ) + 1)⁻¹ * p.2)| ∂(ν.prod u1)) ^ (1 / (k : ℝ)))
        atTop (𝓝 ((∫ s, φ s ∂ν) * E₀ ^ (1 / (k : ℝ)))) :=
      (hlim_int hφ_cont).mul
        ((hlim_int (continuous_abs.comp P.continuous)).rpow_const (Or.inl hE₀_pos.ne'))
    have hbound_n : ∀ n : ℕ,
        (∫ p : ℝ × ℝ, φ (p.1 + ((n : ℝ) + 1)⁻¹ * p.2) ∂(ν.prod u1)) *
          (∫ p : ℝ × ℝ, |P.eval (p.1 + ((n : ℝ) + 1)⁻¹ * p.2)| ∂(ν.prod u1)) ^ (1 / (k : ℝ)) ≤
          carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := fun n =>
      hconv_bound (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hφ_cont hφ_nonneg hφ_le1
        (by linarith) hφ_zero
    have hφ_bound : (∫ s, φ s ∂ν) * E₀ ^ (1 / (k : ℝ)) ≤
        carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) :=
      le_of_tendsto hlim_lhs (Eventually.of_forall hbound_n)
    have hmeas_le_φ : ν.real {s : ℝ | |P.eval s| ≤ t} ≤ ∫ s, φ s ∂ν := by
      have hm : MeasurableSet {s : ℝ | |P.eval s| ≤ t} :=
        (isClosed_le (continuous_abs.comp P.continuous) continuous_const).measurableSet
      rw [← integral_indicator_one hm]
      have hφ_int : Integrable φ ν :=
        Integrable.of_bound hφ_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hφ_nonneg x)]; exact hφ_le1 x)
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) hφ_int fun s => ?_
      by_cases hs : |P.eval s| ≤ t
      · rw [indicator_of_mem hs, Pi.one_apply, hφ_one s hs]
      · rw [indicator_of_notMem hs]; exact hφ_nonneg s
    exact (mul_le_mul_of_nonneg_right hmeas_le_φ (by positivity)).trans hφ_bound
  have hlim_rhs : Tendsto
      (fun n : ℕ => carberyWrightConst * k * (t + ((n : ℝ) + 1)⁻¹) ^ (1 / (k : ℝ)))
      atTop (𝓝 (carberyWrightConst * k * t ^ (1 / (k : ℝ)))) := by
    have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_lim : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add hinv0
    exact tendsto_const_nhds.mul (ht_lim.rpow_const (Or.inr (one_div_pos.mpr hk_pos).le))
  exact ge_of_tendsto hlim_rhs
    (Eventually.of_forall fun n => hstep_η ((n : ℝ) + 1)⁻¹ (by positivity))

end CarberyWright1D

end ConvexGeom
