/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# 1D Cumulative Distribution Functions, Quantile Inverses, and Monotone Transport

One-dimensional monotone transport infrastructure shared by Brunn–Minkowski equality
(Kneser–Süss height-quantile matching), Barthe's geometric Brascamp–Lieb and reverse
Brascamp–Lieb inequalities, and the Meyer–Pajor slice-volume proof of Blaschke–Santaló.

## Main definitions

* `ConvexGeom.cdfOn`: cumulative distribution function `cdfOn I f t = ∫ x in I ∩ Iic t, f x`.

## Main statements

* `ConvexGeom.cdfOn_properties`: strict monotonicity, `HasDerivAt` equal to `f t`, and
  image `Ioo 0 1` for a continuous, strictly positive probability density on an open interval.
* `ConvexGeom.exists_inverse_of_strictMonoOn_Ioo`: continuous strictly increasing inverse on
  `Ioo 0 1` of a strictly increasing map sending an open set `I` onto `Ioo 0 1`.
* `ConvexGeom.exists_cdf_quantile_inverse_on`: normalized differentiable quantile function
  `G : Ioo 0 1 → I` with `G'(τ) = V / f (G τ)` for any continuous strictly positive density `f`
  on an open connected interval `I` with total mass `V = ∫ t in I, f t`.
* `ConvexGeom.exists_cdf_quantile_inverse`: unnormalized quantile inverse on `Ioo 0 V` for
  a bounded continuous strictly positive density on `Ioo 0 M`.
* `ConvexGeom.exists_gaussian_transport`: Barthe's 1D mutually inverse differentiable monotone
  transport maps between a continuous strictly positive density on an open interval and the
  standard 1D Gaussian density `gaussianPDFReal 0 1`.
* `ConvexGeom.exists_gaussian_quantile_transport`: strictly increasing generalized quantile
  transport from `gaussianPDFReal 0 1` to any measurable integrable probability density on `ℝ`,
  differentiable a.e. with derivative `γ(y) / g(S(y))`.

## References

* [F. Barthe, *On a reverse form of the Brascamp–Lieb inequality*][barthe1998].
* [M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*][meyerpajor1990].
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace ConvexGeom

/-- Cumulative distribution function on an open connected nonempty interval `I ⊆ ℝ`:
`cdfOn I f t = ∫ x in I ∩ Iic t, f x`. -/
@[expose]
noncomputable def cdfOn (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in I ∩ Iic t, f x

private lemma cdfOn_sub_eq_intervalIntegral {I : Set ℝ} (hIconn : IsPreconnected I)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f I volume) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) :
    cdfOn I f b - cdfOn I f a = ∫ x in a..b, f x := by
  have hIoc_sub : Ioc a b ⊆ I :=
    Ioc_subset_Icc_self.trans (hIconn.ordConnected.out ha hb)
  have hunion : I ∩ Iic b = (I ∩ Iic a) ∪ Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hxI, hxb⟩
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨hxI, hxa⟩
      · exact Or.inr ⟨lt_of_not_ge hxa, hxb⟩
    · rintro (⟨hxI, hxa⟩ | ⟨hax, hxb⟩)
      · exact ⟨hxI, hxa.trans hab⟩
      · exact ⟨hIoc_sub ⟨hax, hxb⟩, hxb⟩
  have hdisj : Disjoint (I ∩ Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr fun x ⟨_, hxa⟩ ⟨hax, _⟩ => not_lt_of_ge hxa hax
  have hint1 : IntegrableOn f (I ∩ Iic a) volume := hf_int.mono_set inter_subset_left
  have hint2 : IntegrableOn f (Ioc a b) volume := hf_int.mono_set hIoc_sub
  have hadd : ∫ x in I ∩ Iic b, f x = (∫ x in I ∩ Iic a, f x) + ∫ x in Ioc a b, f x := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  rw [intervalIntegral.integral_of_le hab]
  dsimp only [cdfOn]
  linarith

private lemma exists_seq_eventually_lt_of_isOpen {I : Set ℝ} (hIopen : IsOpen I)
    (hIne : I.Nonempty) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ I) ∧ ∀ x ∈ I, ∀ᶠ n in atTop, a n < x := by
  by_cases hbdd : BddBelow I
  · set L := sInf I
    have hL_not : L ∉ I := by
      intro hLI
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIopen L hLI
      have hmem : L - δ / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith)
      linarith [csInf_le hbdd hmem]
    have hchoose : ∀ n : ℕ, ∃ t ∈ I, t < L + 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨t, ht, hlt⟩ :=
        Real.lt_sInf_add_pos hIne (show 0 < 1 / ((n : ℝ) + 1) by positivity)
      exact ⟨t, ht, hlt⟩
    choose a haI halt using hchoose
    refine ⟨a, haI, fun x hx => ?_⟩
    have hLx : L < x := lt_of_le_of_ne (csInf_le hbdd hx) (fun h => hL_not (h ▸ hx))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hLx)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [halt n]
  · have hchoose : ∀ n : ℕ, ∃ t ∈ I, t < -(n : ℝ) := fun n => by
      by_contra hnot
      push Not at hnot
      exact hbdd ⟨-(n : ℝ), fun t ht => hnot t ht⟩
    choose a haI halt using hchoose
    refine ⟨a, haI, fun x _ => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [halt n]

private lemma exists_seq_eventually_gt_of_isOpen {I : Set ℝ} (hIopen : IsOpen I)
    (hIne : I.Nonempty) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ I) ∧ ∀ x ∈ I, ∀ᶠ n in atTop, x < b n := by
  by_cases hbdd : BddAbove I
  · set U := sSup I
    have hU_not : U ∉ I := by
      intro hUI
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIopen U hUI
      have hmem : U + δ / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith)
      linarith [le_csSup hbdd hmem]
    have hchoose : ∀ n : ℕ, ∃ t ∈ I, U - 1 / ((n : ℝ) + 1) < t := fun n => by
      obtain ⟨t, ht, hlt⟩ := Real.add_neg_lt_sSup hIne
        (show -(1 / ((n : ℝ) + 1)) < 0 by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      exact ⟨t, ht, by linarith⟩
    choose b hbI hbgt using hchoose
    refine ⟨b, hbI, fun x hx => ?_⟩
    have hxU : x < U := lt_of_le_of_ne (le_csSup hbdd hx) (fun h => hU_not (h ▸ hx))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hxU)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [hbgt n]
  · have hchoose : ∀ n : ℕ, ∃ t ∈ I, (n : ℝ) < t := fun n => by
      by_contra hnot
      push Not at hnot
      exact hbdd ⟨(n : ℝ), fun t ht => hnot t ht⟩
    choose b hbI hbgt using hchoose
    refine ⟨b, hbI, fun x _ => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt x
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [hbgt n]

/-- Key properties of `cdfOn I f` for a continuous, strictly positive probability density `f`
on an open preconnected nonempty set `I ⊆ ℝ`: strictly increasing on `I`, `HasDerivAt` equal to
`f t` at every `t ∈ I`, and `cdfOn I f '' I = Ioo 0 1`. -/
theorem cdfOn_properties {I : Set ℝ} (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (hIne : I.Nonempty) {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_pos : ∀ t ∈ I, 0 < f t) (hf_int : IntegrableOn f I volume)
    (hf_one : ∫ t in I, f t = 1) :
    StrictMonoOn (cdfOn I f) I ∧
    (∀ t ∈ I, HasDerivAt (cdfOn I f) (f t) t) ∧
    cdfOn I f '' I = Ioo 0 1 := by
  have hIord : I.OrdConnected := hIconn.ordConnected
  have hdiff : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b →
      cdfOn I f b - cdfOn I f a = ∫ x in a..b, f x :=
    cdfOn_sub_eq_intervalIntegral hIconn hf_int
  have hstrict : StrictMonoOn (cdfOn I f) I := by
    intro a ha b hb hab
    have hd := hdiff ha hb hab.le
    have hIcc_sub : Icc a b ⊆ I := hIord.out ha hb
    have hpos_int : 0 < ∫ x in a..b, f x :=
      intervalIntegral.integral_pos hab (hf_cont.mono hIcc_sub)
        (fun x hx => (hf_pos x (hIcc_sub (Ioc_subset_Icc_self hx))).le)
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
          hf_pos _ (hIcc_sub ⟨by linarith, by linarith⟩)⟩
    linarith
  have hderiv : ∀ t ∈ I, HasDerivAt (cdfOn I f) (f t) t := by
    intro t ht
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIopen t ht
    have hsub_ball : Ioo (t - δ) (t + δ) ⊆ I := by
      intro x hx
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have heq_nhds : cdfOn I f =ᶠ[𝓝 t] fun s => cdfOn I f t + ∫ x in t..s, f x := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with s hs
      have hsI : s ∈ I := hsub_ball hs
      rcases le_total t s with hts | hst
      · linarith [hdiff ht hsI hts]
      · have := hdiff hsI ht hst
        rw [intervalIntegral.integral_symm s t]
        linarith
    have hint_f : IntervalIntegrable f volume t t := IntervalIntegrable.refl
    have hcont_at : ContinuousAt f t := hf_cont.continuousAt (hIopen.mem_nhds ht)
    have hmeas_at : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      hf_cont.stronglyMeasurableAtFilter hIopen t ht
    have hd0 : HasDerivAt (fun s => cdfOn I f t + ∫ x in t..s, f x) (f t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hint_f hmeas_at hcont_at).const_add
        (cdfOn I f t)
    exact hd0.congr_of_eventuallyEq heq_nhds
  have hsub_Ioo : cdfOn I f '' I ⊆ Ioo 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIopen t ht
    have ht1 : t - δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have ht2 : t + δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hnn : ∀ x ∈ I, 0 ≤ f x := fun x hx => (hf_pos x hx).le
    have h0_le : 0 ≤ cdfOn I f (t - δ / 2) :=
      setIntegral_nonneg (hIopen.measurableSet.inter measurableSet_Iic)
        (fun x hx => hnn x hx.1)
    have hle_1 : cdfOn I f (t + δ / 2) ≤ 1 := by
      rw [← hf_one]
      exact setIntegral_mono_set hf_int
        (ae_restrict_of_forall_mem hIopen.measurableSet hnn)
        (Eventually.of_forall inter_subset_left)
    exact ⟨lt_of_le_of_lt h0_le (hstrict ht1 ht (by linarith)),
      lt_of_lt_of_le (hstrict ht ht2 (by linarith)) hle_1⟩
  have hIoo_sub : Ioo 0 1 ⊆ cdfOn I f '' I := by
    intro y hy
    have hex_low : ∃ t₁ ∈ I, cdfOn I f t₁ < y := by
      obtain ⟨a, haI, ha_lt⟩ := exists_seq_eventually_lt_of_isOpen hIopen hIne
      have htend : Tendsto (fun n => cdfOn I f (a n)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _ in I, (0 : ℝ) := by simp
        rw [h0]
        have hrew : ∀ n, cdfOn I f (a n) = ∫ x in I, (Iic (a n)).indicator f x := fun n => by
          dsimp only [cdfOn]
          rw [setIntegral_indicator measurableSet_Iic]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun x => f x)
          (fun n => (hf_int.aestronglyMeasurable.indicator measurableSet_Iic))
          hf_int ?_ ?_
        · intro n
          filter_upwards [ae_restrict_mem hIopen.measurableSet] with x hx
          by_cases hxa : x ≤ a n
          · rw [indicator_of_mem (mem_Iic.mpr hxa), Real.norm_eq_abs, abs_of_pos (hf_pos x hx)]
          · rw [indicator_of_notMem (show x ∉ Iic (a n) from hxa), norm_zero]
            exact (hf_pos x hx).le
        · filter_upwards [ae_restrict_mem hIopen.measurableSet] with x hx
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ha_lt x hx] with n hn
          rw [indicator_of_notMem (show x ∉ Iic (a n) from not_le.mpr hn)]
      obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hy.1)).exists
      exact ⟨a n, haI n, hn⟩
    have hex_high : ∃ t₂ ∈ I, y < cdfOn I f t₂ := by
      obtain ⟨b, hbI, hb_gt⟩ := exists_seq_eventually_gt_of_isOpen hIopen hIne
      have htend : Tendsto (fun n => cdfOn I f (b n)) atTop (𝓝 1) := by
        rw [← hf_one]
        have hrew : ∀ n, cdfOn I f (b n) = ∫ x in I, (Iic (b n)).indicator f x := fun n => by
          dsimp only [cdfOn]
          rw [setIntegral_indicator measurableSet_Iic]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun x => f x)
          (fun n => (hf_int.aestronglyMeasurable.indicator measurableSet_Iic))
          hf_int ?_ ?_
        · intro n
          filter_upwards [ae_restrict_mem hIopen.measurableSet] with x hx
          by_cases hxb : x ≤ b n
          · rw [indicator_of_mem (mem_Iic.mpr hxb), Real.norm_eq_abs, abs_of_pos (hf_pos x hx)]
          · rw [indicator_of_notMem (show x ∉ Iic (b n) from hxb), norm_zero]
            exact (hf_pos x hx).le
        · filter_upwards [ae_restrict_mem hIopen.measurableSet] with x hx
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hb_gt x hx] with n hn
          rw [indicator_of_mem (mem_Iic.mpr hn.le)]
      obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hy.2)).exists
      exact ⟨b n, hbI n, hn⟩
    obtain ⟨t₁, ht₁, hlt₁⟩ := hex_low
    obtain ⟨t₂, ht₂, hgt₂⟩ := hex_high
    have hcont : ContinuousOn (cdfOn I f) I := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    have hmem_Icc : y ∈ Icc (cdfOn I f t₁) (cdfOn I f t₂) := ⟨hlt₁.le, hgt₂.le⟩
    exact hIconn.intermediate_value ht₁ ht₂ hcont hmem_Icc
  exact ⟨hstrict, hderiv, Subset.antisymm hsub_Ioo hIoo_sub⟩

/-- Continuous inverse on `Ioo 0 1` of a strictly increasing continuous map `F` mapping an open
interval `I` onto `Ioo 0 1`. -/
theorem exists_inverse_of_strictMonoOn_Ioo {I : Set ℝ} (hIopen : IsOpen I)
    {F : ℝ → ℝ} (hmono : StrictMonoOn F I) (himg : F '' I = Ioo 0 1) :
    ∃ G : ℝ → ℝ,
      (∀ y ∈ Ioo 0 1, G y ∈ I) ∧
      (∀ y ∈ Ioo 0 1, F (G y) = y) ∧
      (∀ t ∈ I, G (F t) = t) ∧
      StrictMonoOn G (Ioo 0 1) ∧
      (∀ y ∈ Ioo 0 1, ContinuousAt G y) := by
  have hex : ∀ y : ℝ, ∃ t : ℝ, y ∈ Ioo 0 1 → t ∈ I ∧ F t = y := fun y => by
    by_cases hy : y ∈ Ioo 0 1
    · rw [← himg] at hy
      obtain ⟨t, ht, hFt⟩ := hy
      exact ⟨t, fun _ => ⟨ht, hFt⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose G hG using hex
  have hG_mem : ∀ y ∈ Ioo 0 1, G y ∈ I := fun y hy => (hG y hy).1
  have hFG : ∀ y ∈ Ioo 0 1, F (G y) = y := fun y hy => (hG y hy).2
  have hGF : ∀ t ∈ I, G (F t) = t := fun t ht => by
    have hFt : F t ∈ Ioo 0 1 := himg ▸ ⟨t, ht, rfl⟩
    exact hmono.injOn (hG_mem _ hFt) ht (hFG _ hFt)
  have hG_mono : StrictMonoOn G (Ioo 0 1) := fun y₁ hy₁ y₂ hy₂ hlt => by
    by_contra hnot
    have hle : G y₂ ≤ G y₁ := not_lt.mp hnot
    have hFle : F (G y₂) ≤ F (G y₁) := hmono.monotoneOn (hG_mem y₂ hy₂) (hG_mem y₁ hy₁) hle
    rw [hFG y₂ hy₂, hFG y₁ hy₁] at hFle
    linarith
  have hG_cont : ∀ y ∈ Ioo 0 1, ContinuousAt G y := fun y hy => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIopen (G y) (hG_mem y hy)
    set r := min (δ / 2) (ε / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε)
    have ht_lo : G y - r ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have ht_hi : G y + r ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hFlo_mem : F (G y - r) ∈ Ioo 0 1 := himg ▸ ⟨_, ht_lo, rfl⟩
    have hFhi_mem : F (G y + r) ∈ Ioo 0 1 := himg ▸ ⟨_, ht_hi, rfl⟩
    have hFlo_lt : F (G y - r) < y := by
      have := hmono ht_lo (hG_mem y hy) (by linarith)
      rwa [hFG y hy] at this
    have hFhi_gt : y < F (G y + r) := by
      have := hmono (hG_mem y hy) ht_hi (by linarith)
      rwa [hFG y hy] at this
    set η := min (y - F (G y - r)) (F (G y + r) - y)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hFlo_lt) (sub_pos.mpr hFhi_gt)
    refine ⟨η, hη_pos, fun y' hy' => ?_⟩
    rw [Real.dist_eq, abs_lt] at hy' ⊢
    have h1 : F (G y - r) < y' := by linarith [min_le_left (y - F (G y - r)) (F (G y + r) - y)]
    have h2 : y' < F (G y + r) := by linarith [min_le_right (y - F (G y - r)) (F (G y + r) - y)]
    have hy'_mem : y' ∈ Ioo 0 1 := ⟨hFlo_mem.1.trans h1, h2.trans hFhi_mem.2⟩
    have hG1 : G y - r < G y' := by
      rw [← hGF (G y - r) ht_lo]
      exact hG_mono hFlo_mem hy'_mem h1
    have hG2 : G y' < G y + r := by
      rw [← hGF (G y + r) ht_hi]
      exact hG_mono hy'_mem hFhi_mem h2
    have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    exact ⟨by linarith, by linarith⟩
  exact ⟨G, hG_mem, hFG, hGF, hG_mono, hG_cont⟩

/-- **Normalized 1D Quantile Function Lemma:**
for a continuous, strictly positive integrable density `f` on a nonempty open connected set `I ⊆ ℝ`
with total mass `V = ∫ t in I, f t > 0`, there exists a strictly increasing differentiable quantile
function `G : ℝ → ℝ` sending `Ioo 0 1` bijectively onto `I` with `cdfOn I f (G τ) = τ * V` and
`G'(τ) = V / f (G τ)`. -/
theorem exists_cdf_quantile_inverse_on {I : Set ℝ} (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (hIne : I.Nonempty) {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_pos : ∀ t ∈ I, 0 < f t) (hf_int : IntegrableOn f I volume) :
    let V : ℝ := ∫ t in I, f t
    0 < V ∧ ∃ G : ℝ → ℝ,
      G '' Ioo 0 1 = I ∧
      StrictMonoOn G (Ioo 0 1) ∧
      (∀ τ ∈ Ioo 0 1, cdfOn I f (G τ) = τ * V) ∧
      (∀ τ ∈ Ioo 0 1, HasDerivAt G (V / f (G τ)) τ) := by
  set V : ℝ := ∫ t in I, f t
  have hV_pos : 0 < V :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hIopen.measurableSet fun x hx => (hf_pos x hx).le)
      hf_int).mpr <| by
      have hsub : I ⊆ Function.support f ∩ I := fun x hx => ⟨(hf_pos x hx).ne', hx⟩
      exact (hIopen.measure_pos volume hIne).trans_le (measure_mono hsub)
  let g : ℝ → ℝ := fun t => f t / V
  have hg_cont : ContinuousOn g I := hf_cont.div_const V
  have hg_pos : ∀ t ∈ I, 0 < g t := fun t ht => div_pos (hf_pos t ht) hV_pos
  have hg_int : IntegrableOn g I volume := hf_int.div_const V
  have hg_one : ∫ t in I, g t = 1 := by
    dsimp only [g]
    rw [integral_div, div_self hV_pos.ne']
  obtain ⟨hF_mono, hF_deriv, hF_img⟩ :=
    cdfOn_properties hIopen hIconn hIne hg_cont hg_pos hg_int hg_one
  obtain ⟨G, hG_mem, hFG, hGF, hG_mono, hG_cont⟩ :=
    exists_inverse_of_strictMonoOn_Ioo hIopen hF_mono hF_img
  refine ⟨hV_pos, G, ?_, hG_mono, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨τ, hτ, rfl⟩; exact hG_mem τ hτ
    · intro t ht
      exact ⟨cdfOn I g t, hF_img ▸ ⟨t, ht, rfl⟩, hGF t ht⟩
  · intro τ hτ
    have h1 := hFG τ hτ
    dsimp only [cdfOn, g] at h1 ⊢
    rw [integral_div, div_eq_iff hV_pos.ne'] at h1
    exact h1
  · intro τ hτ
    have hcomp : cdfOn I g ∘ G =ᶠ[𝓝 τ] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with y hy
      exact hFG y hy
    have hd := HasDerivAt.of_comp_left (hG_cont τ hτ) (hF_deriv (G τ) (hG_mem τ hτ))
      (hasDerivAt_id τ) (hg_pos (G τ) (hG_mem τ hτ)).ne' hcomp
    simpa [g, div_eq_mul_inv, inv_div] using hd

/-- **1D Quantile Function Lemma on `Ioo 0 M`:**
given a bounded measurable density `f : ℝ → ℝ` that is continuous and strictly positive on `Ioo 0 M`
with integral `V = ∫ t in Ioo 0 M, f t`, there exists a differentiable inverse `s : ℝ → ℝ` on
`Ioo 0 V` mapping into `Ioo 0 M` with `∫ t in 0..s r, f t = r` and `s'(r) = (f (s r))⁻¹`. -/
theorem exists_cdf_quantile_inverse {M C : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ t : ℝ, 0 ≤ f t ∧ f t ≤ C)
    (hf_cont : ContinuousOn f (Ioo 0 M))
    (hf_pos : ∀ t ∈ Ioo 0 M, 0 < f t) :
    let V : ℝ := ∫ t in Ioo 0 M, f t
    0 < V ∧ ∃ s : ℝ → ℝ,
      (∀ r ∈ Ioo 0 V, s r ∈ Ioo 0 M) ∧
      (∀ r ∈ Ioo 0 V, (∫ t in (0 : ℝ)..(s r), f t) = r) ∧
      (∀ r ∈ Ioo 0 V, HasDerivAt s (f (s r))⁻¹ r) := by
  have hf_int : IntegrableOn f (Ioo 0 M) volume :=
    (integrableOn_const (C := C) (by simp : volume (Ioo (0 : ℝ) M) ≠ ⊤)).mono'
      hf_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd t).1]
        exact (hf_bdd t).2)
  obtain ⟨hV_pos, G, hG_img, _, hG_cdf, hG_deriv⟩ :=
    exists_cdf_quantile_inverse_on isOpen_Ioo isPreconnected_Ioo ⟨M / 2, by linarith, by linarith⟩
      hf_cont hf_pos hf_int
  set V : ℝ := ∫ t in Ioo 0 M, f t
  refine ⟨hV_pos, fun r => G (r / V), ?_, ?_, ?_⟩
  · intro r hr
    have hτ : r / V ∈ Ioo 0 1 := ⟨div_pos hr.1 hV_pos, (div_lt_one hV_pos).mpr hr.2⟩
    rw [← hG_img]; exact ⟨r / V, hτ, rfl⟩
  · intro r hr
    have hτ : r / V ∈ Ioo 0 1 := ⟨div_pos hr.1 hV_pos, (div_lt_one hV_pos).mpr hr.2⟩
    have hmem : G (r / V) ∈ Ioo 0 M := by rw [← hG_img]; exact ⟨r / V, hτ, rfl⟩
    have h1 := hG_cdf (r / V) hτ
    rw [div_mul_cancel₀ _ hV_pos.ne'] at h1
    have hset : Ioc 0 (G (r / V)) = Ioo 0 M ∩ Iic (G (r / V)) := by
      ext x; simp only [mem_Ioc, mem_inter_iff, mem_Ioo, mem_Iic]
      exact ⟨fun ⟨hx0, hxs⟩ => ⟨⟨hx0, lt_of_le_of_lt hxs hmem.2⟩, hxs⟩,
        fun ⟨⟨hx0, _⟩, hxs⟩ => ⟨hx0, hxs⟩⟩
    rw [intervalIntegral.integral_of_le hmem.1.le, hset]
    exact h1
  · intro r hr
    have hτ : r / V ∈ Ioo 0 1 := ⟨div_pos hr.1 hV_pos, (div_lt_one hV_pos).mpr hr.2⟩
    have hd := (hG_deriv (r / V) hτ).comp r ((hasDerivAt_id r).div_const V)
    have hval : V / f (G (r / V)) * (1 / V) = (f (G (r / V)))⁻¹ := by
      have hfp : f (G (r / V)) ≠ 0 := (hf_pos _ (by rw [← hG_img]; exact ⟨r / V, hτ, rfl⟩)).ne'
      field_simp [hV_pos.ne', hfp]
    rw [hval] at hd
    exact hd

/-- **1D Monotone Gaussian Transport (Barthe 1998):**
for any continuous, strictly positive probability density `f` on an open preconnected nonempty
interval `I ⊆ ℝ` (`∫ t in I, f t = 1`), there exist mutually inverse strictly increasing
differentiable transport maps `T : I → ℝ` and `S : ℝ → I` satisfying:
- `T` pushes `f` forward to `γ := gaussianPDFReal 0 1`: `T'(t) = f(t) / γ(T(t))` on `I`;
- `S` pushes `γ` forward to `f`: `S'(y) = γ(y) / f(S(y))` on `ℝ`. -/
theorem exists_gaussian_transport {I : Set ℝ} (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (hIne : I.Nonempty) {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_pos : ∀ t ∈ I, 0 < f t) (hf_int : IntegrableOn f I volume)
    (hf_one : ∫ t in I, f t = 1) :
    ∃ (T S : ℝ → ℝ),
      StrictMonoOn T I ∧
      StrictMono S ∧
      (∀ y : ℝ, S y ∈ I) ∧
      (∀ t ∈ I, S (T t) = t) ∧
      (∀ y : ℝ, T (S y) = y) ∧
      (∀ t ∈ I, HasDerivAt T (f t / gaussianPDFReal 0 1 (T t)) t) ∧
      (∀ y : ℝ, HasDerivAt S (gaussianPDFReal 0 1 y / f (S y)) y) := by
  let γ : ℝ → ℝ := gaussianPDFReal 0 1
  have hγ_cont : ContinuousOn γ Set.univ := by
    have : Continuous γ := by
      unfold γ gaussianPDFReal
      fun_prop
    exact this.continuousOn
  have hγ_pos : ∀ y ∈ (Set.univ : Set ℝ), 0 < γ y :=
    fun y _ => gaussianPDFReal_pos 0 1 y one_ne_zero
  have hγ_int : IntegrableOn γ Set.univ volume :=
    integrableOn_univ.mpr (integrable_gaussianPDFReal 0 1)
  have hγ_one : ∫ y in (Set.univ : Set ℝ), γ y = 1 := by
    rw [Measure.restrict_univ]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  obtain ⟨hF_mono, hF_deriv, hF_img⟩ :=
    cdfOn_properties hIopen hIconn hIne hf_cont hf_pos hf_int hf_one
  obtain ⟨hΦ_mono, hΦ_deriv, hΦ_img⟩ :=
    cdfOn_properties isOpen_univ isPreconnected_univ ⟨0, trivial⟩ hγ_cont hγ_pos hγ_int hγ_one
  obtain ⟨GF, hGF_mem, hFGF, hGFF, hGF_mono, hGF_cont⟩ :=
    exists_inverse_of_strictMonoOn_Ioo hIopen hF_mono hF_img
  obtain ⟨GΦ, _, hΦGΦ, hGΦΦ, hGΦ_mono, hGΦ_cont⟩ :=
    exists_inverse_of_strictMonoOn_Ioo isOpen_univ hΦ_mono hΦ_img
  let T : ℝ → ℝ := fun t => GΦ (cdfOn I f t)
  let S : ℝ → ℝ := fun y => GF (cdfOn Set.univ γ y)
  have hF_mem : ∀ t ∈ I, cdfOn I f t ∈ Ioo 0 1 := fun t ht => hF_img ▸ ⟨t, ht, rfl⟩
  have hΦ_mem : ∀ y : ℝ, cdfOn Set.univ γ y ∈ Ioo 0 1 := fun y => hΦ_img ▸ ⟨y, trivial, rfl⟩
  refine ⟨T, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact hGΦ_mono (hF_mem a ha) (hF_mem b hb) (hF_mono ha hb hab)
  · intro a b hab
    exact hGF_mono (hΦ_mem a) (hΦ_mem b) (hΦ_mono trivial trivial hab)
  · intro y
    exact hGF_mem _ (hΦ_mem y)
  · intro t ht
    dsimp only [T, S]
    rw [hΦGΦ _ (hF_mem t ht), hGFF t ht]
  · intro y
    dsimp only [T, S]
    rw [hFGF _ (hΦ_mem y), hGΦΦ y trivial]
  · intro t ht
    have hT_cont : ContinuousAt T t :=
      (hGΦ_cont _ (hF_mem t ht)).comp (hF_deriv t ht).continuousAt
    have hcomp : cdfOn Set.univ γ ∘ T =ᶠ[𝓝 t] cdfOn I f := by
      filter_upwards [hIopen.mem_nhds ht] with s hs
      exact hΦGΦ _ (hF_mem s hs)
    exact HasDerivAt.of_comp_left hT_cont (hΦ_deriv (T t) trivial) (hF_deriv t ht)
      (hγ_pos (T t) trivial).ne' hcomp
  · intro y
    have hS_cont : ContinuousAt S y :=
      (hGF_cont _ (hΦ_mem y)).comp (hΦ_deriv y trivial).continuousAt
    have hcomp : cdfOn I f ∘ S =ᶠ[𝓝 y] cdfOn Set.univ γ := by
      filter_upwards with z
      exact hFGF _ (hΦ_mem z)
    exact HasDerivAt.of_comp_left hS_cont (hF_deriv (S y) (hGF_mem _ (hΦ_mem y)))
      (hΦ_deriv y trivial) (hf_pos (S y) (hGF_mem _ (hΦ_mem y))).ne' hcomp

private lemma cdf_univ_eq_add_intervalIntegral {g : ℝ → ℝ} (hg_int : Integrable g volume) (t : ℝ) :
    (∫ x in Iic t, g x) = (∫ x in Iic (0 : ℝ), g x) + ∫ x in (0 : ℝ)..t, g x := by
  rcases le_total 0 t with ht | ht
  · have hunion : Iic t = Iic 0 ∪ Ioc 0 t := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun hxt => by
          by_cases hx0 : x ≤ 0
          · exact Or.inl hx0
          · exact Or.inr ⟨lt_of_not_ge hx0, hxt⟩,
        fun h => h.elim (fun hx0 => hx0.trans ht) (fun h => h.2)⟩
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
      Set.disjoint_left.mpr fun x hx0 hxt => not_lt_of_ge hx0 hxt.1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
      hg_int.integrableOn, intervalIntegral.integral_of_le ht]
  · have hunion : Iic (0 : ℝ) = Iic t ∪ Ioc t 0 := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun hx0 => by
          by_cases hxt : x ≤ t
          · exact Or.inl hxt
          · exact Or.inr ⟨lt_of_not_ge hxt, hx0⟩,
        fun h => h.elim (fun hxt => hxt.trans ht) (fun h => h.2)⟩
    have hdisj : Disjoint (Iic t) (Ioc t (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hxt hx0 => not_lt_of_ge hxt hx0.1
    have hadd : ∫ x in Iic (0 : ℝ), g x = (∫ x in Iic t, g x) + ∫ x in Ioc t 0, g x := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
        hg_int.integrableOn]
    rw [intervalIntegral.integral_of_ge ht]
    linarith

private lemma tendsto_cdf_univ_neg_nat {g : ℝ → ℝ} (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hg_int : Integrable g volume) :
    Tendsto (fun n : ℕ => ∫ x in Iic (-(n : ℝ)), g x) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h0]
  have hrew : ∀ n : ℕ, (∫ x in Iic (-(n : ℝ)), g x) =
      ∫ x : ℝ, (Iic (-(n : ℝ))).indicator g x := fun _ => by
    rw [integral_indicator measurableSet_Iic]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence g
    (fun _ => hg_int.aestronglyMeasurable.indicator measurableSet_Iic) hg_int ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ≤ -(n : ℝ)
    · rw [indicator_of_mem (mem_Iic.mpr hx), Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    · rw [indicator_of_notMem (show x ∉ Iic (-(n : ℝ)) from hx), norm_zero]; exact hg_nn x
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hlt : -(n : ℝ) < x := by
      have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    rw [indicator_of_notMem (show x ∉ Iic (-(n : ℝ)) from not_le.mpr hlt)]

private lemma tendsto_cdf_univ_nat {g : ℝ → ℝ} (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hg_int : Integrable g volume) (hg_one : ∫ t : ℝ, g t = 1) :
    Tendsto (fun n : ℕ => ∫ x in Iic (n : ℝ), g x) atTop (𝓝 1) := by
  rw [← hg_one]
  have hrew : ∀ n : ℕ, (∫ x in Iic (n : ℝ), g x) = ∫ x : ℝ, (Iic (n : ℝ)).indicator g x :=
    fun _ => by rw [integral_indicator measurableSet_Iic]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence g
    (fun _ => hg_int.aestronglyMeasurable.indicator measurableSet_Iic) hg_int ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ≤ (n : ℝ)
    · rw [indicator_of_mem (mem_Iic.mpr hx), Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    · rw [indicator_of_notMem (show x ∉ Iic (n : ℝ) from hx), norm_zero]; exact hg_nn x
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : x ≤ (n : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    rw [indicator_of_mem (mem_Iic.mpr hle)]

private lemma apply_sInf_Ici_eq {F : ℝ → ℝ} (hF_cont : Continuous F) {p : ℝ}
    (hne : {t : ℝ | p ≤ F t}.Nonempty) (hbdd : BddBelow {t : ℝ | p ≤ F t}) :
    F (sInf {t : ℝ | p ≤ F t}) = p := by
  have hclosed : IsClosed {t : ℝ | p ≤ F t} := isClosed_Ici.preimage hF_cont
  have hge : p ≤ F (sInf {t : ℝ | p ≤ F t}) := hclosed.csInf_mem hne hbdd
  have hle : F (sInf {t : ℝ | p ≤ F t}) ≤ p := by
    have hlt_seq : ∀ n : ℕ, F (sInf {t : ℝ | p ≤ F t} - 1 / ((n : ℝ) + 1)) ≤ p := fun n => by
      by_contra hnot
      have hmem : sInf {t : ℝ | p ≤ F t} - 1 / ((n : ℝ) + 1) ∈ {t : ℝ | p ≤ F t} :=
        le_of_lt (not_le.mp hnot)
      have h1 : sInf {t : ℝ | p ≤ F t} ≤ sInf {t : ℝ | p ≤ F t} - 1 / ((n : ℝ) + 1) :=
        csInf_le hbdd hmem
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have htend :
        Tendsto (fun n : ℕ => sInf {t : ℝ | p ≤ F t} - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (sInf {t : ℝ | p ≤ F t})) := by
      simpa using (tendsto_const_nhds (x := sInf {t : ℝ | p ≤ F t})).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp htend) (Eventually.of_forall hlt_seq)
  exact le_antisymm hle hge

/-- **Measurable 1D Monotone Gaussian Quantile Transport:**
for any measurable nonnegative probability density `g : ℝ → ℝ` (`∀ t, 0 ≤ g t`, `Integrable g`,
`∫ t, g t = 1`), there exist a strictly increasing map `S : ℝ → ℝ` and a measurable full-measure
set `E_good ⊆ ℝ` (`volume E_goodᶜ = 0`) such that for every `y ∈ E_good`:
- `0 < g (S y)`, and
- `HasDerivAt S (gaussianPDFReal 0 1 y / g (S y)) y`. -/
theorem exists_gaussian_quantile_transport {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ t : ℝ, 0 ≤ g t) (hg_int : Integrable g volume) (hg_one : ∫ t : ℝ, g t = 1) :
    ∃ (S : ℝ → ℝ) (E_good : Set ℝ),
      StrictMono S ∧
      MeasurableSet E_good ∧
      volume E_goodᶜ = 0 ∧
      (∀ y ∈ E_good, 0 < g (S y)) ∧
      (∀ y ∈ E_good, HasDerivAt S (gaussianPDFReal 0 1 y / g (S y)) y) := by
  let γ : ℝ → ℝ := gaussianPDFReal 0 1
  have hγ_cont : Continuous γ := by unfold γ gaussianPDFReal; fun_prop
  have hγ_pos : ∀ y : ℝ, 0 < γ y := fun y => gaussianPDFReal_pos 0 1 y one_ne_zero
  have hγ_int : Integrable γ volume := integrable_gaussianPDFReal 0 1
  have hγ_one : ∫ y : ℝ, γ y = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  obtain ⟨hΦ_mono, hΦ_deriv, hΦ_img⟩ :=
    cdfOn_properties isOpen_univ isPreconnected_univ ⟨0, trivial⟩ hγ_cont.continuousOn
      (fun y _ => hγ_pos y) (integrableOn_univ.mpr hγ_int)
      (by rw [Measure.restrict_univ]; exact hγ_one)
  let Φ : ℝ → ℝ := cdfOn Set.univ γ
  have hΦ_strict : StrictMono Φ := fun a b hab => hΦ_mono trivial trivial hab
  have hΦ_mem : ∀ y : ℝ, Φ y ∈ Ioo 0 1 := fun y => hΦ_img ▸ ⟨y, trivial, rfl⟩
  let F : ℝ → ℝ := fun t => ∫ x in Iic t, g x
  have hF_diff : ∀ t : ℝ, F t = F 0 + ∫ x in (0 : ℝ)..t, g x :=
    cdf_univ_eq_add_intervalIntegral hg_int
  have hF_cont : Continuous F := by
    have heq : F = fun t => F 0 + ∫ x in (0 : ℝ)..t, g x := funext hF_diff
    rw [heq]
    exact continuous_const.add (hg_int.continuous_primitive 0)
  have hF_mono : Monotone F := fun a b hab =>
    setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn)
      (Eventually.of_forall (Iic_subset_Iic.mpr hab))
  have hF_bounds : ∀ t : ℝ, 0 ≤ F t ∧ F t ≤ 1 := fun t => by
    refine ⟨setIntegral_nonneg measurableSet_Iic fun x _ => hg_nn x, ?_⟩
    rw [← hg_one, ← setIntegral_univ]
    exact setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn)
      (Eventually.of_forall (subset_univ _))
  have hF_neg_tend : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (𝓝 0) :=
    tendsto_cdf_univ_neg_nat hg_nn hg_int
  have hF_pos_tend : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (𝓝 1) :=
    tendsto_cdf_univ_nat hg_nn hg_int hg_one
  have hF_ae_deriv : ∀ᵐ t : ℝ, HasDerivAt F (g t) t := by
    have heq : F = fun t => F 0 + ∫ x in (0 : ℝ)..t, g x := funext hF_diff
    rw [heq]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable] with t ht
    simpa using (ht 0).const_add (F 0)
  let S : ℝ → ℝ := fun y => sInf {t : ℝ | Φ y ≤ F t}
  have hS_ne : ∀ y : ℝ, {t : ℝ | Φ y ≤ F t}.Nonempty := fun y => by
    obtain ⟨n, hn⟩ := (hF_pos_tend.eventually (Ioi_mem_nhds (hΦ_mem y).2)).exists
    exact ⟨(n : ℝ), le_of_lt hn⟩
  have hS_bdd : ∀ y : ℝ, BddBelow {t : ℝ | Φ y ≤ F t} := fun y => by
    obtain ⟨n, hn⟩ := (hF_neg_tend.eventually (Iio_mem_nhds (hΦ_mem y).1)).exists
    refine ⟨-(n : ℝ), fun t ht => ?_⟩
    by_contra hlt
    have h1 : F t ≤ F (-(n : ℝ)) := hF_mono (le_of_lt (not_le.mp hlt))
    linarith [show Φ y ≤ F t from ht, show F (-(n : ℝ)) < Φ y from hn]
  have hFS : ∀ y : ℝ, F (S y) = Φ y := fun y =>
    apply_sInf_Ici_eq hF_cont (hS_ne y) (hS_bdd y)
  have hS_strict : StrictMono S := fun y₁ y₂ hlt => by
    by_contra hnot
    have hle : F (S y₂) ≤ F (S y₁) := hF_mono (not_lt.mp hnot)
    rw [hFS y₂, hFS y₁] at hle
    exact not_lt_of_ge hle (hΦ_strict hlt)
  have hS_meas : Measurable S := hS_strict.monotone.measurable
  have hS_pre_Iic : ∀ t : ℝ, S ⁻¹' Iic t = {y : ℝ | Φ y ≤ F t} := fun t => by
    ext y
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    exact ⟨fun h => by rw [← hFS y]; exact hF_mono h, fun h => csInf_le (hS_bdd y) h⟩
  let μ_γ : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (γ y))
  let μ_g : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (g t))
  have hμ_γ_Iic : ∀ a : ℝ, μ_γ (Iic a) = ENNReal.ofReal (Φ a) := fun a => by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hγ_int.integrableOn
        (ae_of_all _ fun y => (hγ_pos y).le)]
    simp [Φ, cdfOn]
  have hμ_γ_univ : μ_γ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hγ_int (ae_of_all _ fun y => (hγ_pos y).le),
      hγ_one, ENNReal.ofReal_one]
  have hμ_g_Iic : ∀ t : ℝ, μ_g (Iic t) = ENNReal.ofReal (F t) := fun t => by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun x => hg_nn x)]
  have : IsFiniteMeasure μ_γ := ⟨by rw [hμ_γ_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (Measure.map S μ_γ) :=
    ⟨by rw [Measure.map_apply hS_meas MeasurableSet.univ]; exact measure_lt_top μ_γ _⟩
  have hmap_eq : Measure.map S μ_γ = μ_g := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply hS_meas measurableSet_Iic, hS_pre_Iic, hμ_g_Iic]
    rcases (hF_bounds t).1.eq_or_lt with h0 | hpos
    · have hempty : {y : ℝ | Φ y ≤ F t} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, ← h0]
        exact (hΦ_mem y).1
      rw [hempty, measure_empty, ← h0, ENNReal.ofReal_zero]
    · rcases (hF_bounds t).2.eq_or_lt with h1 | hlt1
      · have huniv : {y : ℝ | Φ y ≤ F t} = Set.univ := by
          ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, h1]
          exact (hΦ_mem y).2.le
        rw [huniv, hμ_γ_univ, h1, ENNReal.ofReal_one]
      · have hmem_img : F t ∈ Φ '' Set.univ := hΦ_img.symm ▸ ⟨hpos, hlt1⟩
        obtain ⟨y₀, _, hy₀⟩ := hmem_img
        have hset : {y : ℝ | Φ y ≤ F t} = Iic y₀ := by
          ext y
          simp only [mem_ofPred_eq, mem_Iic, ← hy₀]
          exact hΦ_strict.le_iff_le
        rw [hset, hμ_γ_Iic, hy₀]
  let N_F : Set ℝ := toMeasurable volume {t : ℝ | ¬ HasDerivAt F (g t) t}
  have hNF_meas : MeasurableSet N_F := measurableSet_toMeasurable volume _
  have hNF_null : volume N_F = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hF_ae_deriv
  let N_S : Set ℝ := toMeasurable volume {y : ℝ | ¬ DifferentiableAt ℝ S y}
  have hNS_meas : MeasurableSet N_S := measurableSet_toMeasurable volume _
  have hNS_null : volume N_S = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hS_strict.monotone.ae_differentiableAt
  let Z_g : Set ℝ := {t : ℝ | g t ≤ 0}
  have hZg_meas : MeasurableSet Z_g := measurableSet_le hg_meas measurable_const
  let B_bad : Set ℝ := N_F ∪ Z_g
  have hB_meas : MeasurableSet B_bad := hNF_meas.union hZg_meas
  have hμg_bad : μ_g B_bad = 0 := by
    have h1 : μ_g N_F = 0 := by
      rw [withDensity_apply _ hNF_meas, setLIntegral_measure_zero _ _ hNF_null]
    have h2 : μ_g Z_g = 0 := by
      rw [withDensity_apply_eq_zero hg_meas.ennreal_ofReal]
      have hempty : {t : ℝ | ENNReal.ofReal (g t) ≠ 0} ∩ Z_g = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_le, Z_g]
        intro hne
        exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
      rw [hempty, measure_empty]
    exact measure_union_null h1 h2
  have hS_bad_null : volume (S ⁻¹' B_bad) = 0 := by
    have hμγ_bad : μ_γ (S ⁻¹' B_bad) = 0 := by
      rw [← Measure.map_apply hS_meas hB_meas, hmap_eq, hμg_bad]
    rw [withDensity_apply_eq_zero hγ_cont.measurable.ennreal_ofReal] at hμγ_bad
    have huniv : {y : ℝ | ENNReal.ofReal (γ y) ≠ 0} = Set.univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (hγ_pos y)).ne'
    rwa [huniv, univ_inter] at hμγ_bad
  let E_good : Set ℝ := (S ⁻¹' B_bad ∪ N_S)ᶜ
  have hE_meas : MeasurableSet E_good := ((hS_meas hB_meas).union hNS_meas).compl
  have hE_null : volume E_goodᶜ = 0 := by
    rw [compl_compl]
    exact measure_union_null hS_bad_null hNS_null
  have hE_pos : ∀ y ∈ E_good, 0 < g (S y) := fun y hy => by
    simp only [E_good, B_bad, Z_g, mem_compl_iff, mem_union, mem_preimage, mem_ofPred_eq,
      not_or, not_le] at hy
    exact hy.1.2
  have hE_deriv : ∀ y ∈ E_good, HasDerivAt S (γ y / g (S y)) y := fun y hy => by
    have hpos : 0 < g (S y) := hE_pos y hy
    simp only [E_good, B_bad, mem_compl_iff, mem_union, mem_preimage, not_or] at hy
    have hF_d : HasDerivAt F (g (S y)) (S y) := by
      by_contra hnot
      exact hy.1.1 (subset_toMeasurable volume _ hnot)
    have hS_diff : DifferentiableAt ℝ S y := by
      by_contra hnot
      exact hy.2 (subset_toMeasurable volume _ hnot)
    have hS_d : HasDerivAt S (deriv S y) y := hS_diff.hasDerivAt
    have hcomp : HasDerivAt (F ∘ S) (g (S y) * deriv S y) y := hF_d.comp y hS_d
    have hFS_fun : F ∘ S = Φ := funext hFS
    rw [hFS_fun] at hcomp
    have huniq : g (S y) * deriv S y = γ y := hcomp.unique (hΦ_deriv y trivial)
    have hderiv_eq : deriv S y = γ y / g (S y) := by
      rw [eq_div_iff hpos.ne', mul_comm]
      exact huniq
    rwa [hderiv_eq] at hS_d
  exact ⟨S, E_good, hS_strict, hE_meas, hE_null, hE_pos, hE_deriv⟩

end ConvexGeom
