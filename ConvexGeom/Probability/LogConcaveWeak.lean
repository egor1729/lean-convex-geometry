/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.LogConcave
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Structural Properties and Weak-Limit Closure of Log-Concave Measures

This module establishes the 1D support structure, hyperplane nullity, and weak-topology closure of
log-concave probability measures needed for localization and anti-concentration arguments.

## Main statements

* `ConvexGeom.measure_singleton_eq_zero_of_Ioi_pos`,
  `ConvexGeom.measure_singleton_eq_zero_of_Iio_pos`: a 1D finite log-concave measure has no atoms
  unless it is concentrated on a single point.
* `ConvexGeom.measure_hyperplane_eq_zero_or_compl_eq_zero`: for any finite log-concave measure `μ`
  and continuous linear functional `ℓ`, either `μ {x | ℓ x = c} = 0` or `μ {x | ℓ x ≠ c} = 0`.
* `ConvexGeom.measure_Ioo_pos_of_Iic_pos_of_Ioi_pos`: connected support (strict monotonicity of
  the CDF) for 1D log-concave measures.
* `ConvexGeom.isLogConcaveMeasure_of_tendsto`, `ConvexGeom.isClosed_setOf_isLogConcaveMeasure`:
  weak-limit closure of log-concave probability measures.

## References

* [C. Borell, *Convex set functions in $d$-space*][borell1975].
* [M. Fradelizi and O. Guédon, *The extreme points of subsets of $s$-concave probabilities and a
  geometric localization theorem*][fradeliziguedon2004].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ConvexGeom

public section

/-! ### 1. Hyperplane Nullity, Atoms, and Connected Support for Log-Concave Measures -/

section Structure1D

private lemma ennreal_min_le_rpow_mul_rpow {a b : ℝ≥0∞} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    min a b ≤ a ^ (1 - t) * b ^ t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  calc
    min a b = min a b ^ (1 - t) * min a b ^ t := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h1t ht0.le, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ a ^ (1 - t) * b ^ t :=
      mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) h1t)
        (ENNReal.rpow_le_rpow (min_le_right _ _) ht0.le)

/-- A 1D finite log-concave measure assigning positive mass to `(c, ∞)` gives zero mass to `{c}`. -/
theorem measure_singleton_eq_zero_of_Ioi_pos {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : IsLogConcaveMeasure ν) {c : ℝ} (hpos : 0 < ν (Ioi c)) : ν {c} = 0 := by
  by_contra hc
  have hc_pos : 0 < ν {c} := pos_iff_ne_zero.mpr hc
  have hcover : Ioi c = ⋃ k : ℤ, Ico (c + (2 : ℝ) ^ k) (c + (2 : ℝ) ^ (k + 1)) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ico]
    constructor
    · intro hy
      have hd : 0 < y - c := sub_pos.mpr hy
      set k : ℤ := ⌊Real.log (y - c) / Real.log 2⌋
      refine ⟨k, ?_, ?_⟩
      · have hle : (k : ℝ) ≤ Real.log (y - c) / Real.log 2 := Int.floor_le _
        have hmul : (k : ℝ) * Real.log 2 ≤ Real.log (y - c) :=
          (le_div_iff₀ (Real.log_pos one_lt_two)).mp hle
        have hexp : Real.exp ((k : ℝ) * Real.log 2) ≤ y - c := by
          simpa [Real.exp_log hd] using Real.exp_le_exp.mpr hmul
        have hpow : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]
        linarith
      · have hlt : Real.log (y - c) / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : Real.log (y - c) < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ (Real.log_pos one_lt_two)).mp hlt
        have hexp : y - c < Real.exp (((k : ℝ) + 1) * Real.log 2) := by
          simpa [Real.exp_log hd] using Real.exp_lt_exp.mpr hmul
        have hpow : (2 : ℝ) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
          rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one, Real.rpow_def_of_pos two_pos,
            mul_comm]
        linarith
    · rintro ⟨k, hk, _⟩
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      linarith
  have hex : ∃ k : ℤ, 0 < ν (Ico (c + (2 : ℝ) ^ k) (c + (2 : ℝ) ^ (k + 1))) := by
    by_contra hnone
    push Not at hnone
    have hzero : ν (Ioi c) = 0 := by
      rw [hcover]
      exact measure_iUnion_null fun k => le_antisymm (hnone k) zero_le
    exact hpos.ne' hzero
  obtain ⟨k, hk_pos⟩ := hex
  set r : ℝ := (2 : ℝ) ^ k
  have hr : 0 < r := zpow_pos two_pos k
  have h2r : (2 : ℝ) ^ (k + 1) = 2 * r := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  rw [h2r] at hk_pos
  let B : Set ℝ := Ico (c + r) (c + 2 * r)
  let I : ℕ → Set ℝ := fun m => Ico (c + (2 : ℝ)⁻¹ ^ (m + 1) * r) (c + (2 : ℝ)⁻¹ ^ m * r)
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hpow : (2 : ℝ)⁻¹ ^ m₂ ≤ (2 : ℝ)⁻¹ ^ (m₁ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have h1 : c + (2 : ℝ)⁻¹ ^ m₂ * r ≤ c + (2 : ℝ)⁻¹ ^ (m₁ + 1) * r := by
      nlinarith
    linarith [hx₁.1, hx₂.2]
  set η : ℝ≥0∞ := min (ν {c}) (ν B)
  have hη_pos : 0 < η := lt_min hc_pos hk_pos
  have hlower : ∀ m : ℕ, η ≤ ν (I m) := fun m => by
    set t : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero m)
    have hsub : (1 - t) • ({c} : Set ℝ) + t • B ⊆ I m := by
      rintro z ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at ha
      rw [ha]
      have ht2 : 2 * t = (2 : ℝ)⁻¹ ^ m := by
        dsimp only [t]; rw [pow_succ]; ring
      have hcomb : (1 - t) • c + t • b = c + t * (b - c) := by simp [smul_eq_mul]; ring
      dsimp only
      rw [hcomb]
      refine ⟨?_, ?_⟩
      · have : r ≤ b - c := by linarith [hb.1]
        change c + t * r ≤ c + t * (b - c)
        nlinarith [ht0]
      · have : b - c < 2 * r := by linarith [hb.2]
        have : t * (b - c) < (2 * t) * r := by nlinarith [ht0]
        rw [ht2] at this
        linarith
    calc
      η ≤ ν {c} ^ (1 - t) * ν B ^ t := ennreal_min_le_rpow_mul_rpow ht0 ht1
      _ ≤ ν ((1 - t) • ({c} : Set ℝ) + t • B) :=
        hν (measurableSet_singleton c) measurableSet_Ico ht0 ht1
      _ ≤ ν (I m) := measure_mono hsub
  have hsum_le : (∑' _ : ℕ, η) ≤ ν Set.univ := by
    calc
      (∑' _ : ℕ, η) ≤ ∑' m : ℕ, ν (I m) := tsum_le_tsum hlower
      _ = ν (⋃ m : ℕ, I m) := (measure_iUnion hdisj fun _ => measurableSet_Ico).symm
      _ ≤ ν Set.univ := measure_mono (subset_univ _)
  have hsum_top : (∑' _ : ℕ, η) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hη_pos.ne'
  rw [hsum_top] at hsum_le
  exact (measure_lt_top ν Set.univ).not_ge hsum_le

/-- A 1D finite log-concave measure assigning positive mass to `(-∞, c)` gives zero mass to
`{c}`. -/
theorem measure_singleton_eq_zero_of_Iio_pos {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : IsLogConcaveMeasure ν) {c : ℝ} (hpos : 0 < ν (Iio c)) : ν {c} = 0 := by
  let L : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
  have hLm : Measurable L := continuous_neg.measurable
  have hmap_lc : IsLogConcaveMeasure (ν.map L) := hν.map_linearMap hLm
  have hpos' : 0 < (ν.map L) (Ioi (-c)) := by
    rw [Measure.map_apply hLm measurableSet_Ioi]
    have hpre : L ⁻¹' Ioi (-c) = Iio c := by ext x; simp [L]
    rwa [hpre]
  have hzero := measure_singleton_eq_zero_of_Ioi_pos hmap_lc hpos'
  rw [Measure.map_apply hLm (measurableSet_singleton (-c))] at hzero
  have hpre : L ⁻¹' {-c} = {c} := by ext x; simp [L]
  rwa [hpre] at hzero

/-- **Connected support of 1D log-concave measures:** if `a < b`, `0 < ν (-∞, a]`, and
`0 < ν (b, ∞)`, then `0 < ν (a, b)`. -/
theorem measure_Ioo_pos_of_Iic_pos_of_Ioi_pos {ν : Measure ℝ} (hν : IsLogConcaveMeasure ν)
    {a b : ℝ} (hab : a < b) (ha : 0 < ν (Iic a)) (hb : 0 < ν (Ioi b)) : 0 < ν (Ioo a b) := by
  set δ : ℝ := (b - a) / 4
  have hδ : 0 < δ := by positivity
  have hcoverA : Iic a = ⋃ n : ℕ, Ioc (a - ((n : ℝ) + 1) * δ) (a - (n : ℝ) * δ) := by
    ext x
    simp only [mem_Iic, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      set n : ℕ := ⌊(a - x) / δ⌋₊
      have hdiv : 0 ≤ (a - x) / δ := div_nonneg (sub_nonneg.mpr hx) hδ.le
      have h1 : (n : ℝ) ≤ (a - x) / δ := Nat.floor_le hdiv
      have h2 : (a - x) / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨n, ?_, ?_⟩
      · have := (div_lt_iff₀ hδ).mp h2; linarith
      · have := (le_div_iff₀ hδ).mp h1; linarith
    · rintro ⟨n, _, hx2⟩
      have : (0 : ℝ) ≤ (n : ℝ) * δ := by positivity
      linarith
  have hcoverB : Ioi b = ⋃ m : ℕ, Ioc (b + (m : ℝ) * δ) (b + ((m : ℝ) + 1) * δ) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hy
      set m : ℕ := ⌊(y - b) / δ⌋₊
      have hdiv : 0 < (y - b) / δ := div_pos (sub_pos.mpr hy) hδ
      by_cases hInt : (y - b) / δ = (m : ℝ)
      · have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', Nat.cast_zero] at hInt
          exact hdiv.ne' hInt
        refine ⟨m - 1, ?_, ?_⟩
        · have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm_pos, Nat.cast_one]
          rw [hm_cast]
          have : y - b = (m : ℝ) * δ := (div_eq_iff hδ.ne').mp hInt
          linarith
        · have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
          rw [hm_cast]
          have : y - b = (m : ℝ) * δ := (div_eq_iff hδ.ne').mp hInt
          linarith
      · have h1 : (m : ℝ) < (y - b) / δ :=
          lt_of_le_of_ne (Nat.floor_le hdiv.le) (Ne.symm hInt)
        have h2 : (y - b) / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        refine ⟨m, ?_, ?_⟩
        · have := (lt_div_iff₀ hδ).mp h1; linarith
        · have := (div_lt_iff₀ hδ).mp h2; linarith
    · rintro ⟨m, hy1, _⟩
      have : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
      linarith
  have hexA : ∃ n : ℕ, 0 < ν (Ioc (a - ((n : ℝ) + 1) * δ) (a - (n : ℝ) * δ)) := by
    by_contra hnone; push Not at hnone
    have h0 : ν (Iic a) = 0 := by
      rw [hcoverA]; exact measure_iUnion_null fun n => le_antisymm (hnone n) zero_le
    exact ha.ne' h0
  have hexB : ∃ m : ℕ, 0 < ν (Ioc (b + (m : ℝ) * δ) (b + ((m : ℝ) + 1) * δ)) := by
    by_contra hnone; push Not at hnone
    have h0 : ν (Ioi b) = 0 := by
      rw [hcoverB]; exact measure_iUnion_null fun m => le_antisymm (hnone m) zero_le
    exact hb.ne' h0
  obtain ⟨n, hn_pos⟩ := hexA
  obtain ⟨m, hm_pos⟩ := hexB
  set a₀ : ℝ := a - (n : ℝ) * δ
  set b₀ : ℝ := b + (m : ℝ) * δ
  have ha₀ : a₀ ≤ a := by dsimp only [a₀]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb₀ : b ≤ b₀ := by dsimp only [b₀]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let A : Set ℝ := Ioc (a₀ - δ) a₀
  let B : Set ℝ := Ioc b₀ (b₀ + δ)
  have hA_eq : Ioc (a - ((n : ℝ) + 1) * δ) (a - (n : ℝ) * δ) = A := by
    dsimp only [A, a₀]; congr 1; ring
  have hB_eq : Ioc (b + (m : ℝ) * δ) (b + ((m : ℝ) + 1) * δ) = B := by
    dsimp only [B, b₀]; congr 1; ring
  rw [hA_eq] at hn_pos
  rw [hB_eq] at hm_pos
  set mid : ℝ := (a + b) / 2
  have hden : 0 < b₀ - a₀ := by linarith
  set t : ℝ := (mid - a₀) / (b₀ - a₀)
  have ht0 : 0 < t := div_pos (by dsimp only [mid]; linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by dsimp only [mid]; linarith)
  have hmid_eq : (1 - t) * a₀ + t * b₀ = mid := by
    dsimp only [t]; field_simp [hden.ne']; ring
  have hsub : (1 - t) • A + t • B ⊆ Ioo a b := by
    rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [smul_eq_mul]
    have hx1 : a₀ - x < δ := by linarith [hx.1]
    have hx2 : 0 ≤ a₀ - x := by linarith [hx.2]
    have hy1 : 0 < y - b₀ := by linarith [hy.1]
    have hy2 : y - b₀ ≤ δ := by linarith [hy.2]
    have hdecomp : (1 - t) * x + t * y = mid - (1 - t) * (a₀ - x) + t * (y - b₀) := by
      linarith [hmid_eq]
    rw [hdecomp]
    refine ⟨?_, ?_⟩
    · have h1 : (1 - t) * (a₀ - x) < δ := by nlinarith [ht0, ht1]
      have h2 : 0 < t * (y - b₀) := mul_pos ht0 hy1
      dsimp only [mid, δ] at *; linarith
    · have h1 : 0 ≤ (1 - t) * (a₀ - x) := mul_nonneg (sub_nonneg.mpr ht1.le) hx2
      have h2 : t * (y - b₀) < δ := by nlinarith [ht0, ht1]
      dsimp only [mid, δ] at *; linarith
  have hmin : 0 < min (ν A) (ν B) := lt_min hn_pos hm_pos
  calc
    0 < min (ν A) (ν B) := hmin
    _ ≤ ν A ^ (1 - t) * ν B ^ t := ennreal_min_le_rpow_mul_rpow ht0 ht1
    _ ≤ ν ((1 - t) • A + t • B) := hν measurableSet_Ioc measurableSet_Ioc ht0 ht1
    _ ≤ ν (Ioo a b) := measure_mono hsub

/-- For any finite log-concave measure `μ` on a normed space and any continuous linear functional
`ℓ : E →L[ℝ] ℝ`, if `μ {x | c < ℓ x} > 0` then `μ {x | ℓ x = c} = 0`. -/
theorem measure_hyperplane_eq_zero_of_Ioi_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (ℓ : E →L[ℝ] ℝ) {c : ℝ}
    (hpos : 0 < μ {x : E | c < ℓ x}) : μ {x : E | ℓ x = c} = 0 := by
  have hLm : Measurable (ℓ : E → ℝ) := ℓ.continuous.measurable
  have hmap : IsLogConcaveMeasure (μ.map ℓ) := hμ.map_linearMap (L := ℓ.toLinearMap) hLm
  have hpos' : 0 < (μ.map ℓ) (Ioi c) := by
    rw [Measure.map_apply hLm measurableSet_Ioi]; exact hpos
  have h0 := measure_singleton_eq_zero_of_Ioi_pos hmap hpos'
  rwa [Measure.map_apply hLm (measurableSet_singleton c)] at h0

/-- For any finite log-concave measure `μ` on a normed space and any continuous linear functional
`ℓ : E →L[ℝ] ℝ`, if `μ {x | ℓ x < c} > 0` then `μ {x | ℓ x = c} = 0`. -/
theorem measure_hyperplane_eq_zero_of_Iio_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (ℓ : E →L[ℝ] ℝ) {c : ℝ}
    (hpos : 0 < μ {x : E | ℓ x < c}) : μ {x : E | ℓ x = c} = 0 := by
  have hLm : Measurable (ℓ : E → ℝ) := ℓ.continuous.measurable
  have hmap : IsLogConcaveMeasure (μ.map ℓ) := hμ.map_linearMap (L := ℓ.toLinearMap) hLm
  have hpos' : 0 < (μ.map ℓ) (Iio c) := by
    rw [Measure.map_apply hLm measurableSet_Iio]; exact hpos
  have h0 := measure_singleton_eq_zero_of_Iio_pos hmap hpos'
  rwa [Measure.map_apply hLm (measurableSet_singleton c)] at h0

/-- Dichotomy for hyperplanes under a finite log-concave measure: either the hyperplane has
measure zero, or its complement has measure zero. -/
theorem measure_hyperplane_eq_zero_or_compl_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    μ {x : E | ℓ x = c} = 0 ∨ μ {x : E | ℓ x ≠ c} = 0 := by
  by_cases hgt : 0 < μ {x : E | c < ℓ x}
  · exact Or.inl (measure_hyperplane_eq_zero_of_Ioi_pos hμ ℓ hgt)
  by_cases hlt : 0 < μ {x : E | ℓ x < c}
  · exact Or.inl (measure_hyperplane_eq_zero_of_Iio_pos hμ ℓ hlt)
  right
  have hgt0 : μ {x : E | c < ℓ x} = 0 := le_antisymm (not_lt.mp hgt) zero_le
  have hlt0 : μ {x : E | ℓ x < c} = 0 := le_antisymm (not_lt.mp hlt) zero_le
  have hunion : {x : E | ℓ x ≠ c} = {x : E | ℓ x < c} ∪ {x : E | c < ℓ x} := by
    ext x; exact ne_iff_lt_or_gt
  rw [hunion]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hlt0, hgt0, add_zero])) zero_le

end Structure1D

/-! ### 2. Weak-Limit Closure of Log-Concave Probability Measures -/

section WeakLimitClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma thickening_convex_add_subset {K₁ K₂ : Set E} {δ t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • thickening δ K₁ + t • thickening δ K₂ ⊆
      cthickening δ ((1 - t) • K₁ + t • K₂) := by
  rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_thickening_iff_exists_edist_lt] at hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hδ : 0 < δ := by
    by_contra h
    have h0 : ENNReal.ofReal δ = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp h)
    rw [h0] at hxa
    exact not_lt_zero hxa
  have hxa' : dist x a < δ := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hxa
  have hyb' : dist y b < δ := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hyb
  refine thickening_subset_cthickening δ _ ?_
  rw [mem_thickening_iff_exists_edist_lt]
  refine ⟨(1 - t) • a + t • b,
    Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb), ?_⟩
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ, dist_eq_norm]
  have hdiff : ((1 - t) • x + t • y) - ((1 - t) • a + t • b) =
      (1 - t) • (x - a) + t • (y - b) := by
    rw [smul_sub, smul_sub]; abel
  rw [hdiff]
  calc
    ‖(1 - t) • (x - a) + t • (y - b)‖
      ≤ ‖(1 - t) • (x - a)‖ + ‖t • (y - b)‖ := norm_add_le _ _
    _ = (1 - t) * dist x a + t * dist y b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
          Real.norm_of_nonneg ht0.le, dist_eq_norm, dist_eq_norm]
    _ < (1 - t) * δ + t * δ :=
        add_lt_add (mul_lt_mul_of_pos_left hxa' (sub_pos.mpr ht1))
          (mul_lt_mul_of_pos_left hyb' ht0)
    _ = δ := by ring

private lemma ennreal_le_of_mul_one_sub_inv_le {x y : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : ∀ n : ℕ, ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹) * x ≤ y) : x ≤ y := by
  by_cases hy : y = ⊤
  · rw [hy]; exact le_top
  have hreal : ∀ n : ℕ, (1 - ((n : ℝ) + 2)⁻¹) * x.toReal ≤ y.toReal := fun n => by
    have hnn : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hto := ENNReal.toReal_mono hy (h n)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at hto
  have hlim : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) * x.toReal) atTop (𝓝 x.toReal) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa using hsub.mul (tendsto_const_nhds (x := x.toReal))
  have hle : x.toReal ≤ y.toReal := le_of_tendsto' hlim hreal
  exact (ENNReal.toReal_le_toReal hx hy).mp hle

/-- Weak limits of log-concave probability measures are log-concave. -/
theorem isLogConcaveMeasure_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hlim : Tendsto μs L (𝓝 μ))
    (hlc : ∀ᶠ i in L, IsLogConcaveMeasure (μs i : Measure E)) :
    IsLogConcaveMeasure (μ : Measure E) := by
  have hcompact : ∀ {K₁ K₂ : Set E}, IsCompact K₁ → IsCompact K₂ → ∀ {t : ℝ}, 0 < t → t < 1 →
      (μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t ≤
        (μ : Measure E) ((1 - t) • K₁ + t • K₂) := by
    intro K₁ K₂ hK₁ hK₂ t ht0 ht1
    by_cases h1 : (μ : Measure E) K₁ = 0
    · rw [h1, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1), zero_mul]; exact zero_le
    by_cases h2 : (μ : Measure E) K₂ = 0
    · rw [h2, ENNReal.zero_rpow_of_pos ht0, mul_zero]; exact zero_le
    have hK₁_fin : (μ : Measure E) K₁ ≠ ⊤ := measure_ne_top _ _
    have hK₂_fin : (μ : Measure E) K₂ ≠ ⊤ := measure_ne_top _ _
    have hC_comp : IsCompact ((1 - t) • K₁ + t • K₂) :=
      (hK₁.smul (1 - t)).add (hK₂.smul t)
    have hC_closed : IsClosed ((1 - t) • K₁ + t • K₂) := hC_comp.isClosed
    have hstep : ∀ {r₁ r₂ : ℝ≥0∞}, r₁ < (μ : Measure E) K₁ → r₂ < (μ : Measure E) K₂ →
        r₁ ^ (1 - t) * r₂ ^ t ≤ (μ : Measure E) ((1 - t) • K₁ + t • K₂) := by
      intro r₁ r₂ hr₁ hr₂
      have hthick : ∀ δ : ℝ, 0 < δ →
          r₁ ^ (1 - t) * r₂ ^ t ≤ (μ : Measure E) (cthickening δ ((1 - t) • K₁ + t • K₂)) := by
        intro δ hδ
        have hopen₁ : (μ : Measure E) (thickening δ K₁) ≤
            L.liminf fun i => (μs i : Measure E) (thickening δ K₁) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_thickening
        have hopen₂ : (μ : Measure E) (thickening δ K₂) ≤
            L.liminf fun i => (μs i : Measure E) (thickening δ K₂) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_thickening
        have hlt₁ : r₁ < L.liminf fun i => (μs i : Measure E) (thickening δ K₁) :=
          hr₁.trans_le ((measure_mono (self_subset_thickening hδ K₁)).trans hopen₁)
        have hlt₂ : r₂ < L.liminf fun i => (μs i : Measure E) (thickening δ K₂) :=
          hr₂.trans_le ((measure_mono (self_subset_thickening hδ K₂)).trans hopen₂)
        have hev₁ : ∀ᶠ i in L, r₁ < (μs i : Measure E) (thickening δ K₁) :=
          eventually_lt_of_lt_liminf hlt₁
        have hev₂ : ∀ᶠ i in L, r₂ < (μs i : Measure E) (thickening δ K₂) :=
          eventually_lt_of_lt_liminf hlt₂
        have hev_le : ∀ᶠ i in L, r₁ ^ (1 - t) * r₂ ^ t ≤
            (μs i : Measure E) (cthickening δ ((1 - t) • K₁ + t • K₂)) := by
          filter_upwards [hev₁, hev₂, hlc] with i hi₁ hi₂ hilc
          calc
            r₁ ^ (1 - t) * r₂ ^ t
              ≤ (μs i : Measure E) (thickening δ K₁) ^ (1 - t) *
                  (μs i : Measure E) (thickening δ K₂) ^ t :=
                mul_le_mul' (ENNReal.rpow_le_rpow hi₁.le (sub_nonneg.mpr ht1.le))
                  (ENNReal.rpow_le_rpow hi₂.le ht0.le)
            _ ≤ (μs i : Measure E) ((1 - t) • thickening δ K₁ + t • thickening δ K₂) :=
                hilc isOpen_thickening.measurableSet isOpen_thickening.measurableSet ht0 ht1
            _ ≤ (μs i : Measure E) (cthickening δ ((1 - t) • K₁ + t • K₂)) :=
                measure_mono (thickening_convex_add_subset ht0 ht1)
        have hlimsup : r₁ ^ (1 - t) * r₂ ^ t ≤
            L.limsup fun i => (μs i : Measure E) (cthickening δ ((1 - t) • K₁ + t • K₂)) :=
          le_limsup_of_frequently_le hev_le.frequently
        exact hlimsup.trans
          (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_cthickening)
      have hinter : (1 - t) • K₁ + t • K₂ =
          ⋂ n : ℕ, cthickening ((n : ℝ) + 1)⁻¹ ((1 - t) • K₁ + t • K₂) := by
        have h1 := Metric.closure_eq_iInter_cthickening' ((1 - t) • K₁ + t • K₂)
          (Set.range fun n : ℕ => ((n : ℝ) + 1)⁻¹) (fun ε hε => by
            obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
            refine ⟨((n : ℝ) + 1)⁻¹, ⟨n, rfl⟩, by positivity, ?_⟩
            have h1 : ε⁻¹ < (n : ℝ) + 1 := by linarith
            exact ((inv_lt_comm₀ hε (by positivity)).mp h1).le)
        rw [hC_closed.closure_eq, Set.biInter_range] at h1
        exact h1
      have hanti : Antitone fun n : ℕ => cthickening ((n : ℝ) + 1)⁻¹ ((1 - t) • K₁ + t • K₂) :=
        fun m n hmn => cthickening_mono (inv_anti₀ (by positivity) (by gcongr)) _
      have htend := tendsto_measure_iInter_atTop (μ := (μ : Measure E))
        (fun _ => isClosed_cthickening.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter]
      exact ge_of_tendsto' htend fun n => hthick ((n : ℝ) + 1)⁻¹ (by positivity)
    have hprod_fin : (μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ht1.le) hK₁_fin)
        (ENNReal.rpow_ne_top_of_nonneg ht0.le hK₂_fin)
    refine ennreal_le_of_mul_one_sub_inv_le hprod_fin fun n => ?_
    set α : ℝ≥0∞ := ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹)
    have hα_lt : α < 1 := by
      rw [← ENNReal.ofReal_one]
      have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    have hr₁ : α * (μ : Measure E) K₁ < (μ : Measure E) K₁ := by
      rw [mul_comm]; simpa using ENNReal.mul_lt_mul_right h1 hK₁_fin hα_lt
    have hr₂ : α * (μ : Measure E) K₂ < (μ : Measure E) K₂ := by
      rw [mul_comm]; simpa using ENNReal.mul_lt_mul_right h2 hK₂_fin hα_lt
    have hα_split : α * ((μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t) =
        (α * (μ : Measure E) K₁) ^ (1 - t) * (α * (μ : Measure E) K₂) ^ t := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht1.le),
        ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
      calc
        α * ((μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t)
          = (α ^ (1 - t) * α ^ t) * ((μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel,
                ENNReal.rpow_one]
        _ = α ^ (1 - t) * (μ : Measure E) K₁ ^ (1 - t) *
              (α ^ t * (μ : Measure E) K₂ ^ t) := by ring
    rw [hα_split]
    exact hstep hr₁ hr₂
  intro A B hA hB t ht0 ht1
  by_cases h1 : (μ : Measure E) A = 0
  · rw [h1, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1), zero_mul]; exact zero_le
  by_cases h2 : (μ : Measure E) B = 0
  · rw [h2, ENNReal.zero_rpow_of_pos ht0, mul_zero]; exact zero_le
  have hA_fin : (μ : Measure E) A ≠ ⊤ := measure_ne_top _ _
  have hB_fin : (μ : Measure E) B ≠ ⊤ := measure_ne_top _ _
  have hprod_fin : (μ : Measure E) A ^ (1 - t) * (μ : Measure E) B ^ t ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ht1.le) hA_fin)
      (ENNReal.rpow_ne_top_of_nonneg ht0.le hB_fin)
  refine ennreal_le_of_mul_one_sub_inv_le hprod_fin fun n => ?_
  set α : ℝ≥0∞ := ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹)
  have hα_lt : α < 1 := by
    rw [← ENNReal.ofReal_one]
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hr₁ : α * (μ : Measure E) A < (μ : Measure E) A := by
    rw [mul_comm]; simpa using ENNReal.mul_lt_mul_right h1 hA_fin hα_lt
  have hr₂ : α * (μ : Measure E) B < (μ : Measure E) B := by
    rw [mul_comm]; simpa using ENNReal.mul_lt_mul_right h2 hB_fin hα_lt
  obtain ⟨K₁, hK₁A, hK₁c, hK₁m⟩ := hA.exists_lt_isCompact_of_ne_top hA_fin hr₁
  obtain ⟨K₂, hK₂B, hK₂c, hK₂m⟩ := hB.exists_lt_isCompact_of_ne_top hB_fin hr₂
  have hsub : (1 - t) • K₁ + t • K₂ ⊆ (1 - t) • A + t • B :=
    Set.add_subset_add (Set.smul_set_mono hK₁A) (Set.smul_set_mono hK₂B)
  have hα_split : α * ((μ : Measure E) A ^ (1 - t) * (μ : Measure E) B ^ t) =
      (α * (μ : Measure E) A) ^ (1 - t) * (α * (μ : Measure E) B) ^ t := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht1.le),
      ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
    calc
      α * ((μ : Measure E) A ^ (1 - t) * (μ : Measure E) B ^ t)
        = (α ^ (1 - t) * α ^ t) * ((μ : Measure E) A ^ (1 - t) * (μ : Measure E) B ^ t) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel,
              ENNReal.rpow_one]
      _ = α ^ (1 - t) * (μ : Measure E) A ^ (1 - t) * (α ^ t * (μ : Measure E) B ^ t) := by ring
  rw [hα_split]
  calc
    (α * (μ : Measure E) A) ^ (1 - t) * (α * (μ : Measure E) B) ^ t
      ≤ (μ : Measure E) K₁ ^ (1 - t) * (μ : Measure E) K₂ ^ t :=
        mul_le_mul' (ENNReal.rpow_le_rpow hK₁m.le (sub_nonneg.mpr ht1.le))
          (ENNReal.rpow_le_rpow hK₂m.le ht0.le)
    _ ≤ (μ : Measure E) ((1 - t) • K₁ + t • K₂) := hcompact hK₁c hK₂c ht0 ht1
    _ ≤ (μ : Measure E) ((1 - t) • A + t • B) := measure_mono hsub

/-- The set of log-concave probability measures on `E` is closed in the weak topology. -/
theorem isClosed_setOf_isLogConcaveMeasure :
    IsClosed {μ : ProbabilityMeasure E | IsLogConcaveMeasure (μ : Measure E)} := by
  let S : Set (ProbabilityMeasure E) := {ν | IsLogConcaveMeasure (ν : Measure E)}
  rw [isClosed_iff_clusterPt]
  intro μ hμ
  have : (𝓝 μ ⊓ 𝓟 S).NeBot := hμ
  change IsLogConcaveMeasure (μ : Measure E)
  exact isLogConcaveMeasure_of_tendsto (L := 𝓝 μ ⊓ 𝓟 S) (tendsto_inf_left tendsto_id)
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h))

end WeakLimitClosure

end

end ConvexGeom
