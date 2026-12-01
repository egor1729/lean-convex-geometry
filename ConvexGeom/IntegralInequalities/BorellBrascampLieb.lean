/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Volume.BrunnMinkowski
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The Borell–Brascamp–Lieb Inequality

This module formalizes the **Borell–Brascamp–Lieb inequality** (Borell 1975; Brascamp–Lieb 1976),
generalizing the Prékopa–Leindler inequality (`p = 0`) and Brunn–Minkowski inequality (`p = ∞`)
to weighted $p$-means `powerMean p t a b` for all exponents `p ∈ [-1/d, ∞]`.

## Main definitions

* `ConvexGeom.powerMean`: weighted $p$-mean $M_p^t(a, b)$ on `ℝ≥0∞` for `p : EReal` and `t : ℝ`,
  taking value `0` whenever `a = 0` or `b = 0`.
* `ConvexGeom.bblExponent`: the dimension-reduced exponent $p / (1 + d p) \in [-\infty, \infty]$
  for $p \in [-1/d, \infty]$ and $d \in \mathbb{N}$.

## Main statements

* `ConvexGeom.borell_brascamp_lieb_one_dim`: 1D Borell–Brascamp–Lieb inequality for all
  `p ∈ [-1, ∞]` and arbitrary measurable `f, g, h : ℝ → ℝ≥0∞`.
* `ConvexGeom.borell_brascamp_lieb_pi`: `d`-dimensional Borell–Brascamp–Lieb on `Fin d → ℝ`.
* `ConvexGeom.borell_brascamp_lieb`, `ConvexGeom.borell_brascamp_lieb_addHaar`:
  Borell–Brascamp–Lieb on any finite-dimensional nontrivial real inner product space `E` for
  `volume` and for an arbitrary additive Haar measure `μ`.
* `ConvexGeom.borell_brascamp_lieb_neg_inv_finrank`, `ConvexGeom.borell_brascamp_lieb_top`:
  endpoint specializations at $p = -1/d$ (minimum) and $p = +\infty$ ($1/d$-mean).

## References

* [C. Borell, *Convex set functions in $d$-space*][borell1975].
* [H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler
  theorems*][brascamplieb1976].
* [R. J. Gardner, *The Brunn–Minkowski inequality*][gardner2002], Section 10.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Weighted $p$-Means and Dimension-Reduced Exponents -/

/-- Weighted $p$-mean $M_p^t(a, b)$ on `ℝ≥0∞` for `p : EReal` and weight `t ∈ (0, 1)`.
Following the Borell–Brascamp–Lieb convention, `powerMean p t a b = 0` whenever `a = 0` or `b = 0`,
and for `a, b > 0`:
* `p = ⊥`: `min a b`
* `p = ⊤`: `max a b`
* `p = 0`: `a ^ (1 - t) * b ^ t`
* `p = (r : ℝ)` with `r ≠ 0`: `((1 - t) * a ^ r + t * b ^ r) ^ r⁻¹`. -/
@[expose]
noncomputable def powerMean (p : EReal) (t : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else if p = ⊥ then min a b
  else if p = ⊤ then max a b
  else if p.toReal = 0 then a ^ (1 - t) * b ^ t
  else (ENNReal.ofReal (1 - t) * a ^ p.toReal + ENNReal.ofReal t * b ^ p.toReal) ^ p.toReal⁻¹

/-- The Borell–Brascamp–Lieb output exponent $q = p / (1 + d p) \in [-\infty, \infty]$
associated to input exponent `p : EReal` and dimension `d : ℕ`. -/
@[expose]
noncomputable def bblExponent (p : EReal) (d : ℕ) : EReal :=
  if d = 0 then p
  else if p = ⊥ then ⊥
  else if p = ⊤ then (((d : ℝ)⁻¹ : ℝ) : EReal)
  else if 0 < 1 + (d : ℝ) * p.toReal then ((p.toReal / (1 + (d : ℝ) * p.toReal) : ℝ) : EReal)
  else ⊥

@[simp]
lemma powerMean_zero_left (p : EReal) (t : ℝ) (b : ℝ≥0∞) : powerMean p t 0 b = 0 := by
  simp [powerMean]

@[simp]
lemma powerMean_zero_right (p : EReal) (t : ℝ) (a : ℝ≥0∞) : powerMean p t a 0 = 0 := by
  simp [powerMean]

lemma powerMean_bot (t : ℝ) (a b : ℝ≥0∞) : powerMean ⊥ t a b = min a b := by
  by_cases h : a = 0 ∨ b = 0
  · rcases h with rfl | rfl <;> simp
  · simp [powerMean, h]

lemma powerMean_top (t : ℝ) (a b : ℝ≥0∞) :
    powerMean ⊤ t a b = if a = 0 ∨ b = 0 then 0 else max a b := by
  simp [powerMean]

lemma powerMean_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (a b : ℝ≥0∞) :
    powerMean 0 t a b = a ^ (1 - t) * b ^ t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  unfold powerMean
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [ENNReal.zero_rpow_of_pos h1t, zero_mul]
    · rw [ENNReal.zero_rpow_of_pos ht0, mul_zero]
  · simp at *
  · simp at *
  · rfl
  · simp at *

lemma powerMean_coe_of_ne_zero {r t : ℝ} (hr : r ≠ 0) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    powerMean (r : EReal) t a b =
      (ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r) ^ r⁻¹ := by
  simp [powerMean, ha, hb, hr]

@[simp]
lemma bblExponent_zero_dim (p : EReal) : bblExponent p 0 = p := by
  simp [bblExponent]

@[simp]
lemma bblExponent_zero_exp (d : ℕ) : bblExponent 0 d = 0 := by
  unfold bblExponent
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd]

lemma bblExponent_top_of_pos {d : ℕ} (hd : 0 < d) :
    bblExponent ⊤ d = (((d : ℝ)⁻¹ : ℝ) : EReal) := by
  simp [bblExponent, hd.ne']

lemma bblExponent_neg_inv_of_pos {d : ℕ} (hd : 0 < d) :
    bblExponent ((-(d : ℝ)⁻¹ : ℝ) : EReal) d = ⊥ := by
  simp [bblExponent, hd.ne']

/-- Composition law `bblExponent (bblExponent p d) 1 = bblExponent p (d + 1)` whenever
`p ≥ -1 / (d + 1)`. -/
lemma bblExponent_succ {d : ℕ} {p : EReal}
    (hp : ((-((d + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) ≤ p) :
    bblExponent (bblExponent p d) 1 = bblExponent p (d + 1) := by
  by_cases hd : d = 0
  · subst hd; simp [bblExponent]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd1_r : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  cases p using EReal.rec with
  | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [bblExponent_top_of_pos hd_pos, bblExponent_top_of_pos (Nat.succ_pos d)]
    have hpos : 0 < 1 + (d : ℝ)⁻¹ := by positivity
    simp only [bblExponent, one_ne_zero, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top,
      EReal.toReal_coe, Nat.cast_one, one_mul, hpos]
    congr 1
    have hsum : 1 + (d : ℝ)⁻¹ = ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
      push_cast; field_simp [hd_r.ne']
    rw [hsum]
    field_simp [hd_r.ne', hd1_r.ne']
  | coe r =>
    have hr : -((d + 1 : ℕ) : ℝ)⁻¹ ≤ r := EReal.coe_le_coe_iff.mp hp
    have h1dr_pos : 0 < 1 + (d : ℝ) * r := by
      have hmul : (d : ℝ) * (-((d + 1 : ℕ) : ℝ)⁻¹) ≤ (d : ℝ) * r :=
        mul_le_mul_of_nonneg_left hr hd_r.le
      have hval : 1 + (d : ℝ) * (-((d + 1 : ℕ) : ℝ)⁻¹) = ((d + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hd1_r.ne']; ring
      linarith [inv_pos.mpr hd1_r]
    have hq : bblExponent (r : EReal) d = ((r / (1 + (d : ℝ) * r) : ℝ) : EReal) := by
      simp [bblExponent, hd, h1dr_pos]
    rw [hq]
    have h1q : 1 + r / (1 + (d : ℝ) * r) =
        (1 + ((d + 1 : ℕ) : ℝ) * r) / (1 + (d : ℝ) * r) := by
      rw [eq_div_iff h1dr_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ h1dr_pos.ne']
      push_cast; ring
    by_cases h1d1 : 0 < 1 + ((d + 1 : ℕ) : ℝ) * r
    · have h1q_pos : 0 < 1 + r / (1 + (d : ℝ) * r) := by
        rw [h1q]; exact div_pos h1d1 h1dr_pos
      simp only [bblExponent, one_ne_zero, Nat.add_eq_zero_iff, and_false, ↓reduceIte,
        EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe, Nat.cast_one, one_mul, h1q_pos, h1d1]
      congr 1
      rw [h1q, div_div_div_cancel_right₀ h1dr_pos.ne']
    · have h1q_nonpos : ¬ (0 < 1 + r / (1 + (d : ℝ) * r)) := by
        rw [h1q, div_pos_iff_of_pos_right h1dr_pos]; exact h1d1
      simp only [bblExponent, one_ne_zero, Nat.add_eq_zero_iff, and_false, ↓reduceIte,
        EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe, Nat.cast_one, one_mul, h1q_nonpos,
        h1d1]

/-- For `p ≥ -1 / (d + 1)`, the `d`-step reduced exponent satisfies `bblExponent p d ≥ -1`. -/
lemma neg_one_le_bblExponent {d : ℕ} {p : EReal}
    (hp : ((-((d + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) ≤ p) :
    (-1 : EReal) ≤ bblExponent p d := by
  by_cases hd : d = 0
  · subst hd
    simpa [bblExponent] using hp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd1_r : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  cases p using EReal.rec with
  | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [bblExponent_top_of_pos hd_pos]
    change ((-1 : ℝ) : EReal) ≤ (((d : ℝ)⁻¹ : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (by linarith [inv_pos.mpr hd_r])
  | coe r =>
    have hr : -((d + 1 : ℕ) : ℝ)⁻¹ ≤ r := EReal.coe_le_coe_iff.mp hp
    have h1dr_pos : 0 < 1 + (d : ℝ) * r := by
      have hmul : (d : ℝ) * (-((d + 1 : ℕ) : ℝ)⁻¹) ≤ (d : ℝ) * r :=
        mul_le_mul_of_nonneg_left hr hd_r.le
      have hval : 1 + (d : ℝ) * (-((d + 1 : ℕ) : ℝ)⁻¹) = ((d + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hd1_r.ne']; ring
      linarith [inv_pos.mpr hd1_r]
    simp only [bblExponent, hd, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe,
      h1dr_pos]
    change ((-1 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff, le_div_iff₀ h1dr_pos]
    have hmul : ((d + 1 : ℕ) : ℝ) * (-((d + 1 : ℕ) : ℝ)⁻¹) ≤ ((d + 1 : ℕ) : ℝ) * r :=
      mul_le_mul_of_nonneg_left hr hd1_r.le
    rw [mul_neg, mul_inv_cancel₀ hd1_r.ne'] at hmul
    push_cast at hmul
    linarith

private lemma ennreal_rpow_le_rpow_of_neg {a b : ℝ≥0∞} {r : ℝ} (h : a ≤ b) (hr : r < 0) :
    b ^ r ≤ a ^ r := by
  have h1 : b ^ r = (b⁻¹) ^ (-r) := by rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
  have h2 : a ^ r = (a⁻¹) ^ (-r) := by rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
  rw [h1, h2]
  exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr h) (neg_pos.mpr hr).le

private lemma ennreal_rpow_ne_top_of_neg {a : ℝ≥0∞} {r : ℝ} (ha : a ≠ 0) (hr : r < 0) :
    a ^ r ≠ ⊤ := by
  have h1 : a ^ r = (a⁻¹) ^ (-r) := by rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
  rw [h1]
  exact ENNReal.rpow_ne_top_of_nonneg (neg_pos.mpr hr).le (ENNReal.inv_ne_top.mpr ha)

private lemma ennreal_rpow_pos_of_neg {a : ℝ≥0∞} {r : ℝ} (ha : a ≠ ⊤) (hr : r < 0) :
    0 < a ^ r := by
  have h1 : a ^ r = (a⁻¹) ^ (-r) := by rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
  rw [h1]
  exact ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr ha))
    (neg_pos.mpr hr).le

lemma powerMean_mono {p : EReal} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    powerMean p t a₁ b₁ ≤ powerMean p t a₂ b₂ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases h1 : a₁ = 0 ∨ b₁ = 0
  · rcases h1 with rfl | rfl <;> simp
  push Not at h1
  have ha₂ : a₂ ≠ 0 := (pos_iff_ne_zero.mpr h1.1 |>.trans_le ha).ne'
  have hb₂ : b₂ ≠ 0 := (pos_iff_ne_zero.mpr h1.2 |>.trans_le hb).ne'
  cases p using EReal.rec with
  | bot =>
    rw [powerMean_bot, powerMean_bot]
    exact min_le_min ha hb
  | top =>
    simp only [powerMean_top, h1.1, h1.2, ha₂, hb₂, or_self, ↓reduceIte]
    exact max_le_max ha hb
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      change powerMean 0 t a₁ b₁ ≤ powerMean 0 t a₂ b₂
      rw [powerMean_zero ht0 ht1, powerMean_zero ht0 ht1]
      exact mul_le_mul' (ENNReal.rpow_le_rpow ha h1t.le) (ENNReal.rpow_le_rpow hb ht0.le)
    · rw [powerMean_coe_of_ne_zero hr h1.1 h1.2, powerMean_coe_of_ne_zero hr ha₂ hb₂]
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · exact ennreal_rpow_le_rpow_of_neg
          (add_le_add (mul_le_mul_right (ennreal_rpow_le_rpow_of_neg ha hrneg) _)
            (mul_le_mul_right (ennreal_rpow_le_rpow_of_neg hb hrneg) _))
          (inv_lt_zero.mpr hrneg)
      · exact ENNReal.rpow_le_rpow
          (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow ha hrpos.le) _)
            (mul_le_mul_right (ENNReal.rpow_le_rpow hb hrpos.le) _))
          (inv_pos.mpr hrpos).le

lemma powerMean_pos {p : EReal} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < powerMean p t a b := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  cases p using EReal.rec with
  | bot =>
    rw [powerMean_bot]
    exact lt_min (pos_iff_ne_zero.mpr ha) (pos_iff_ne_zero.mpr hb)
  | top =>
    simp only [powerMean_top, ha, hb, or_self, ↓reduceIte]
    exact lt_max_of_lt_left (pos_iff_ne_zero.mpr ha)
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      change 0 < powerMean 0 t a b
      rw [powerMean_zero ht0 ht1]
      exact ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr ha) h1t.le).ne'
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hb) ht0.le).ne'
    · rw [powerMean_coe_of_ne_zero hr ha hb]
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · have hne_top : ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r ≠ ⊤ :=
          ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ennreal_rpow_ne_top_of_neg ha hrneg),
             ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ennreal_rpow_ne_top_of_neg hb hrneg)⟩
        exact ennreal_rpow_pos_of_neg hne_top (inv_lt_zero.mpr hrneg)
      · have hpos : 0 < ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r :=
          lt_of_lt_of_le
            (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1t).ne'
              (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr ha) hrpos.le).ne')
            le_self_add
        exact ENNReal.rpow_pos_of_nonneg hpos (inv_pos.mpr hrpos).le

lemma powerMean_ne_top {p : EReal} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    powerMean p t a b ≠ ⊤ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases h0 : a = 0 ∨ b = 0
  · rcases h0 with rfl | rfl <;> simp
  push Not at h0
  cases p using EReal.rec with
  | bot =>
    rw [powerMean_bot]
    exact ne_top_of_le_ne_top ha (min_le_left _ _)
  | top =>
    simp only [powerMean_top, h0.1, h0.2, or_self, ↓reduceIte]
    exact max_ne_top ha hb
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      change powerMean 0 t a b ≠ ⊤
      rw [powerMean_zero ht0 ht1]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1t.le ha)
        (ENNReal.rpow_ne_top_of_nonneg ht0.le hb)
    · rw [powerMean_coe_of_ne_zero hr h0.1 h0.2]
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · have hpos : 0 < ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r :=
          lt_of_lt_of_le
            (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1t).ne'
              (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0.1) ha).ne')
            le_self_add
        exact ennreal_rpow_ne_top_of_neg hpos.ne' (inv_lt_zero.mpr hrneg)
      · have hfin : ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r ≠ ⊤ :=
          ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hrpos.le ha),
             ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hrpos.le hb)⟩
        exact ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hrpos).le hfin

/-- Positive homogeneity of `powerMean` for positive finite scalars `c : ℝ≥0∞`. -/
lemma powerMean_mul_left {p : EReal} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (a b : ℝ≥0∞) :
    powerMean p t (c * a) (c * b) = c * powerMean p t a b := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases h0 : a = 0 ∨ b = 0
  · rcases h0 with rfl | rfl <;> simp
  push Not at h0
  have hca : c * a ≠ 0 := mul_ne_zero hc0 h0.1
  have hcb : c * b ≠ 0 := mul_ne_zero hc0 h0.2
  cases p using EReal.rec with
  | bot =>
    rw [powerMean_bot, powerMean_bot]
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_right h c)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_right h c)]
  | top =>
    simp only [powerMean_top, h0.1, h0.2, hca, hcb, or_self, ↓reduceIte]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_right h c)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_right h c)]
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      change powerMean 0 t (c * a) (c * b) = c * powerMean 0 t a b
      rw [powerMean_zero ht0 ht1, powerMean_zero ht0 ht1,
        ENNReal.mul_rpow_of_nonneg _ _ h1t.le, ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
      calc
        c ^ (1 - t) * a ^ (1 - t) * (c ^ t * b ^ t)
          = (c ^ (1 - t) * c ^ t) * (a ^ (1 - t) * b ^ t) := by ring
        _ = c * (a ^ (1 - t) * b ^ t) := by
            rw [← ENNReal.rpow_add _ _ hc0 hc, sub_add_cancel, ENNReal.rpow_one]
    · rw [powerMean_coe_of_ne_zero hr hca hcb, powerMean_coe_of_ne_zero hr h0.1 h0.2,
        ENNReal.mul_rpow_of_ne_zero hc0 h0.1, ENNReal.mul_rpow_of_ne_zero hc0 h0.2]
      have hfactor :
          ENNReal.ofReal (1 - t) * (c ^ r * a ^ r) + ENNReal.ofReal t * (c ^ r * b ^ r) =
          c ^ r * (ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r) := by ring
      rw [hfactor]
      have hcr_ne0 : c ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hc).ne'
      have hcr_top : c ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hc0 hc
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · have hsum_ne_top : ENNReal.ofReal (1 - t) * a ^ r + ENNReal.ofReal t * b ^ r ≠ ⊤ :=
          ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ennreal_rpow_ne_top_of_neg h0.1 hrneg),
             ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ennreal_rpow_ne_top_of_neg h0.2 hrneg)⟩
        rw [ENNReal.mul_rpow_of_ne_top hcr_top hsum_ne_top, ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hr, ENNReal.rpow_one]
      · rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hrpos).le, ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hr, ENNReal.rpow_one]

/-- `powerMean` preserves suprema of monotone increasing sequences. -/
lemma powerMean_iSup_of_monotone {p : EReal} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {A B : ℕ → ℝ≥0∞} (hA : Monotone A) (hB : Monotone B) :
    powerMean p t (⨆ n, A n) (⨆ n, B n) = ⨆ n, powerMean p t (A n) (B n) := by
  refine le_antisymm ?_ (iSup_le fun n => powerMean_mono ht0 ht1 (le_iSup A n) (le_iSup B n))
  by_cases h0 : (⨆ n, A n) = 0 ∨ (⨆ n, B n) = 0
  · rcases h0 with h | h <;> simp [h]
  push Not at h0
  obtain ⟨N₁, hN₁⟩ : ∃ N, A N ≠ 0 := by
    by_contra hall; push Not at hall
    exact h0.1 (by simp [hall])
  obtain ⟨N₂, hN₂⟩ : ∃ N, B N ≠ 0 := by
    by_contra hall; push Not at hall
    exact h0.2 (by simp [hall])
  let N := max N₁ N₂
  have hApos : ∀ n ≥ N, A n ≠ 0 := fun n hn =>
    (pos_iff_ne_zero.mpr hN₁ |>.trans_le (hA ((le_max_left _ _).trans hn))).ne'
  have hBpos : ∀ n ≥ N, B n ≠ 0 := fun n hn =>
    (pos_iff_ne_zero.mpr hN₂ |>.trans_le (hB ((le_max_right _ _).trans hn))).ne'
  have htA : Tendsto A atTop (𝓝 (⨆ n, A n)) := tendsto_atTop_iSup hA
  have htB : Tendsto B atTop (𝓝 (⨆ n, B n)) := tendsto_atTop_iSup hB
  have htM : Tendsto (fun n => powerMean p t (A n) (B n)) atTop
      (𝓝 (powerMean p t (⨆ n, A n) (⨆ n, B n))) := by
    cases p using EReal.rec with
    | bot =>
      simp_rw [powerMean_bot]
      exact htA.min htB
    | top =>
      have hev : (fun n => powerMean ⊤ t (A n) (B n)) =ᶠ[atTop] fun n => max (A n) (B n) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [powerMean_top, hApos n hn, hBpos n hn]
      rw [powerMean_top]
      simp only [h0.1, h0.2, or_self, ↓reduceIte]
      exact (htA.max htB).congr' hev.symm
    | coe r =>
      by_cases hr : r = 0
      · subst hr
        have h1t : 0 < 1 - t := sub_pos.mpr ht1
        have hfun : ∀ n, powerMean 0 t (A n) (B n) = A n ^ (1 - t) * B n ^ t :=
          fun n => powerMean_zero ht0 ht1 _ _
        change Tendsto (fun n => powerMean 0 t (A n) (B n)) atTop
          (𝓝 (powerMean 0 t (⨆ n, A n) (⨆ n, B n)))
        simp_rw [hfun]
        rw [powerMean_zero ht0 ht1]
        have h1 : Tendsto (fun n => A n ^ (1 - t)) atTop (𝓝 ((⨆ n, A n) ^ (1 - t))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp htA
        have h2 : Tendsto (fun n => B n ^ t) atTop (𝓝 ((⨆ n, B n) ^ t)) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp htB
        have hne1 : (⨆ n, A n) ^ (1 - t) ≠ 0 :=
          (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr h0.1) h1t.le).ne'
        have hne2 : (⨆ n, B n) ^ t ≠ 0 :=
          (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr h0.2) ht0.le).ne'
        exact ENNReal.Tendsto.mul h1 (Or.inl hne1) h2 (Or.inl hne2)
      · have hev : (fun n => powerMean (r : EReal) t (A n) (B n)) =ᶠ[atTop]
            fun n => (ENNReal.ofReal (1 - t) * A n ^ r + ENNReal.ofReal t * B n ^ r) ^ r⁻¹ := by
          filter_upwards [eventually_ge_atTop N] with n hn
          exact powerMean_coe_of_ne_zero hr (hApos n hn) (hBpos n hn)
        rw [powerMean_coe_of_ne_zero hr h0.1 h0.2]
        refine ((ENNReal.continuous_rpow_const.tendsto _).comp ?_).congr' hev.symm
        have h1 : Tendsto (fun n => ENNReal.ofReal (1 - t) * A n ^ r) atTop
            (𝓝 (ENNReal.ofReal (1 - t) * (⨆ n, A n) ^ r)) :=
          ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp htA)
            (Or.inr ENNReal.ofReal_ne_top)
        have h2 : Tendsto (fun n => ENNReal.ofReal t * B n ^ r) atTop
            (𝓝 (ENNReal.ofReal t * (⨆ n, B n) ^ r)) :=
          ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp htB)
            (Or.inr ENNReal.ofReal_ne_top)
        exact h1.add h2
  exact le_of_tendsto htM (Eventually.of_forall fun n =>
    le_iSup (fun m => powerMean p t (A m) (B m)) n)

/-! ### 2. The Core 2-Term Hölder Inequality for $p$-Means -/

/-- Real-number core of the 2-term Hölder inequality: for `p > 0`, `q = p / (1 + p)`, and
positive reals `a, b, x, y > 0`,
`((1 - t) (a x)^q + t (b y)^q)^(1 / q) ≤ ((1 - t) a^p + t b^p)^(1 / p) * ((1 - t) x + t y)`. -/
private lemma powerMean_holder_pos {p t a b x y : ℝ} (hp : 0 < p) (ht0 : 0 < t) (ht1 : t < 1)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    ((1 - t) * (a * x) ^ (p / (1 + p)) + t * (b * y) ^ (p / (1 + p))) ^ (p / (1 + p))⁻¹ ≤
      ((1 - t) * a ^ p + t * b ^ p) ^ p⁻¹ * ((1 - t) * x + t * y) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1p : 0 < 1 + p := by linarith
  set q : ℝ := p / (1 + p)
  have hq : 0 < q := div_pos hp h1p
  set P : ℝ := (1 - t) * a ^ p + t * b ^ p
  set X : ℝ := (1 - t) * x + t * y
  have hP : 0 < P := by positivity
  have hX : 0 < X := by positivity
  set w₁ : ℝ := 1 / (1 + p)
  set w₂ : ℝ := p / (1 + p)
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hws : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [h1p.ne']
  have hterm : ∀ {u v : ℝ}, 0 < u → 0 < v →
      (u * v) ^ q / (P ^ w₁ * X ^ w₂) ≤ w₁ * (u ^ p / P) + w₂ * (v / X) := fun {u v} hu hv => by
    have hsplit : (u * v) ^ q / (P ^ w₁ * X ^ w₂) = (u ^ p / P) ^ w₁ * (v / X) ^ w₂ := by
      rw [Real.div_rpow (Real.rpow_pos_of_pos hu p).le hP.le, Real.div_rpow hv.le hX.le,
        ← Real.rpow_mul hu.le, Real.mul_rpow hu.le hv.le]
      have hpw : p * w₁ = q := by dsimp only [w₁, q]; ring
      rw [hpw, mul_div_mul_comm]
    rw [hsplit]
    exact Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg (Real.rpow_pos_of_pos hu p).le hP.le) (div_nonneg hv.le hX.le) hws
  have h1 := hterm ha hx
  have h2 := hterm hb hy
  have hsum : ((1 - t) * (a * x) ^ q + t * (b * y) ^ q) / (P ^ w₁ * X ^ w₂) ≤ 1 := by
    calc
      ((1 - t) * (a * x) ^ q + t * (b * y) ^ q) / (P ^ w₁ * X ^ w₂)
        = (1 - t) * ((a * x) ^ q / (P ^ w₁ * X ^ w₂)) +
            t * ((b * y) ^ q / (P ^ w₁ * X ^ w₂)) := by ring
      _ ≤ (1 - t) * (w₁ * (a ^ p / P) + w₂ * (x / X)) +
            t * (w₁ * (b ^ p / P) + w₂ * (y / X)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 h1t.le) (mul_le_mul_of_nonneg_left h2 ht0.le)
      _ = w₁ * (P / P) + w₂ * (X / X) := by dsimp only [P, X]; ring
      _ = w₁ * 1 + w₂ * 1 := by rw [div_self hP.ne', div_self hX.ne']
      _ = 1 := by rw [mul_one, mul_one, hws]
  have hpow_le : (1 - t) * (a * x) ^ q + t * (b * y) ^ q ≤ P ^ w₁ * X ^ w₂ :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hP w₁) (Real.rpow_pos_of_pos hX w₂))).mp hsum
  calc
    ((1 - t) * (a * x) ^ q + t * (b * y) ^ q) ^ q⁻¹
      ≤ (P ^ w₁ * X ^ w₂) ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hpow_le (inv_pos.mpr hq).le
    _ = P ^ (w₁ * q⁻¹) * X ^ (w₂ * q⁻¹) := by
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hP w₁).le (Real.rpow_pos_of_pos hX w₂).le,
          ← Real.rpow_mul hP.le, ← Real.rpow_mul hX.le]
    _ = P ^ p⁻¹ * X := by
        have hw1q : w₁ * q⁻¹ = p⁻¹ := by dsimp only [w₁, q]; field_simp [hp.ne', h1p.ne']
        have hw2q : w₂ * q⁻¹ = 1 := by dsimp only [w₂, q]; exact mul_inv_cancel₀ hq.ne'
        rw [hw1q, hw2q, Real.rpow_one]

/-- Real-number core for `-1 < p < 0`: with `q = p / (1 + p) < 0` and positive `a, b, x, y > 0`,
`((1 - t) (a x)^q + t (b y)^q)^(1 / q) ≤ ((1 - t) a^p + t b^p)^(1 / p) * ((1 - t) x + t y)`. -/
private lemma powerMean_holder_neg {p t a b x y : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    (ht0 : 0 < t) (ht1 : t < 1) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    ((1 - t) * (a * x) ^ (p / (1 + p)) + t * (b * y) ^ (p / (1 + p))) ^ (p / (1 + p))⁻¹ ≤
      ((1 - t) * a ^ p + t * b ^ p) ^ p⁻¹ * ((1 - t) * x + t * y) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1p : 0 < 1 + p := by linarith
  set r : ℝ := -p
  have hr0 : 0 < r := neg_pos.mpr hp0
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set s : ℝ := r / (1 - r)
  have hs0 : 0 < s := div_pos hr0 h1r
  have hq_eq : p / (1 + p) = -s := by
    dsimp only [r, s]; field_simp [h1p.ne', h1r.ne']; ring
  have hp_eq : p = -r := by dsimp only [r]; ring
  rw [hq_eq, hp_eq]
  set P : ℝ := (1 - t) * a ^ (-r) + t * b ^ (-r)
  set Q : ℝ := (1 - t) * (a * x) ^ (-s) + t * (b * y) ^ (-s)
  set X : ℝ := (1 - t) * x + t * y
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hX : 0 < X := by positivity
  have hterm : ∀ {u v : ℝ}, 0 < u → 0 < v →
      u ^ (-r) / (Q ^ (1 - r) * X ^ r) ≤ (1 - r) * ((u * v) ^ (-s) / Q) + r * (v / X) :=
    fun {u v} hu hv => by
    have hsplit : u ^ (-r) / (Q ^ (1 - r) * X ^ r) =
        ((u * v) ^ (-s) / Q) ^ (1 - r) * (v / X) ^ r := by
      rw [Real.div_rpow (Real.rpow_pos_of_pos (mul_pos hu hv) _).le hQ.le,
        Real.div_rpow hv.le hX.le, ← Real.rpow_mul (mul_pos hu hv).le, div_mul_div_comm]
      congr 1
      have hsr : -s * (1 - r) = -r := by dsimp only [s]; field_simp [h1r.ne']
      rw [hsr, Real.mul_rpow hu.le hv.le, mul_assoc, ← Real.rpow_add hv, neg_add_cancel,
        Real.rpow_zero, mul_one]
    rw [hsplit]
    exact Real.geom_mean_le_arith_mean2_weighted h1r.le hr0.le
      (div_nonneg (Real.rpow_pos_of_pos (mul_pos hu hv) _).le hQ.le)
      (div_nonneg hv.le hX.le) (sub_add_cancel 1 r)
  have h1 := hterm ha hx
  have h2 := hterm hb hy
  have hsum : P / (Q ^ (1 - r) * X ^ r) ≤ 1 := by
    calc
      P / (Q ^ (1 - r) * X ^ r)
        = (1 - t) * (a ^ (-r) / (Q ^ (1 - r) * X ^ r)) +
            t * (b ^ (-r) / (Q ^ (1 - r) * X ^ r)) := by dsimp only [P]; ring
      _ ≤ (1 - t) * ((1 - r) * ((a * x) ^ (-s) / Q) + r * (x / X)) +
            t * ((1 - r) * ((b * y) ^ (-s) / Q) + r * (y / X)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 h1t.le) (mul_le_mul_of_nonneg_left h2 ht0.le)
      _ = (1 - r) * (Q / Q) + r * (X / X) := by dsimp only [Q, X]; ring
      _ = (1 - r) * 1 + r * 1 := by rw [div_self hQ.ne', div_self hX.ne']
      _ = 1 := by ring
  have hPle : P ≤ Q ^ (1 - r) * X ^ r :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hX _))).mp hsum
  have hPr : P ^ r⁻¹ ≤ Q ^ s⁻¹ * X := by
    calc
      P ^ r⁻¹ ≤ (Q ^ (1 - r) * X ^ r) ^ r⁻¹ :=
        Real.rpow_le_rpow hP.le hPle (inv_pos.mpr hr0).le
      _ = Q ^ ((1 - r) * r⁻¹) * X ^ (r * r⁻¹) := by
          rw [Real.mul_rpow (Real.rpow_pos_of_pos hQ _).le (Real.rpow_pos_of_pos hX _).le,
            ← Real.rpow_mul hQ.le, ← Real.rpow_mul hX.le]
      _ = Q ^ s⁻¹ * X := by
          have hs_inv : (1 - r) * r⁻¹ = s⁻¹ := by dsimp only [s]; field_simp [hr0.ne', h1r.ne']
          rw [hs_inv, mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  have hQinv : Q ^ (-s)⁻¹ = (Q ^ s⁻¹)⁻¹ := by rw [inv_neg, Real.rpow_neg hQ.le]
  have hPinv : P ^ (-r)⁻¹ = (P ^ r⁻¹)⁻¹ := by rw [inv_neg, Real.rpow_neg hP.le]
  rw [hQinv, hPinv]
  have hQp : 0 < Q ^ s⁻¹ := Real.rpow_pos_of_pos hQ _
  have hPp : 0 < P ^ r⁻¹ := Real.rpow_pos_of_pos hP _
  rw [inv_mul_eq_div, le_div_iff₀ hPp]
  calc
    (Q ^ s⁻¹)⁻¹ * P ^ r⁻¹ ≤ (Q ^ s⁻¹)⁻¹ * (Q ^ s⁻¹ * X) :=
      mul_le_mul_of_nonneg_left hPr (inv_pos.mpr hQp).le
    _ = X := by rw [← mul_assoc, inv_mul_cancel₀ hQp.ne', one_mul]

/-- **2-Term Hölder Inequality for Weighted $p$-Means (`ℝ≥0∞`):**
for `t ∈ (0, 1)`, `p ∈ [-1, ∞]`, positive finite `a, b`, and arbitrary `A, B : ℝ≥0∞`:
$$M_{p / (1 + p)}^t(A, B) \le M_p^t(a, b) \cdot \left((1 - t)\frac{A}{a} + t\frac{B}{b}\right).$$ -/
lemma powerMean_mul_arithMean_ge {p : EReal} (hp : (-1 : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (hb0 : b ≠ 0) (hb : b ≠ ⊤) (A B : ℝ≥0∞) :
    powerMean (bblExponent p 1) t A B ≤
      powerMean p t a b * (ENNReal.ofReal (1 - t) * (a⁻¹ * A) + ENNReal.ofReal t * (b⁻¹ * B)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases hAB0 : A = 0 ∨ B = 0
  · rcases hAB0 with rfl | rfl <;> simp
  push Not at hAB0
  by_cases hABtop : A = ⊤ ∨ B = ⊤
  · have hMpos : powerMean p t a b ≠ 0 := (powerMean_pos ht0 ht1 ha0 hb0).ne'
    have hrhs_top : ENNReal.ofReal (1 - t) * (a⁻¹ * A) + ENNReal.ofReal t * (b⁻¹ * B) = ⊤ := by
      rcases hABtop with rfl | rfl
      · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ha),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1t).ne', top_add]
      · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hb),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht0).ne', add_top]
    rw [hrhs_top, ENNReal.mul_top hMpos]
    exact le_top
  push Not at hABtop
  set ar : ℝ := a.toReal
  set br : ℝ := b.toReal
  have ha_pos : 0 < ar := ENNReal.toReal_pos ha0 ha
  have hb_pos : 0 < br := ENNReal.toReal_pos hb0 hb
  have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hAB0.1 hABtop.1
  have hB_pos : 0 < B.toReal := ENNReal.toReal_pos hAB0.2 hABtop.2
  let x : ℝ := A.toReal / ar
  let y : ℝ := B.toReal / br
  have hx_pos : 0 < x := div_pos hA_pos ha_pos
  have hy_pos : 0 < y := div_pos hB_pos hb_pos
  have ha_eq : a = ENNReal.ofReal ar := (ENNReal.ofReal_toReal ha).symm
  have hb_eq : b = ENNReal.ofReal br := (ENNReal.ofReal_toReal hb).symm
  have hA_eq : A = ENNReal.ofReal (ar * x) := by
    dsimp only [x]; rw [mul_div_cancel₀ _ ha_pos.ne', ENNReal.ofReal_toReal hABtop.1]
  have hB_eq : B = ENNReal.ofReal (br * y) := by
    dsimp only [y]; rw [mul_div_cancel₀ _ hb_pos.ne', ENNReal.ofReal_toReal hABtop.2]
  have hlin_eq : ENNReal.ofReal (1 - t) * (a⁻¹ * A) + ENNReal.ofReal t * (b⁻¹ * B) =
      ENNReal.ofReal ((1 - t) * x + t * y) := by
    have h1 : a⁻¹ * A = ENNReal.ofReal x := by
      rw [ha_eq, ← ENNReal.ofReal_toReal hABtop.1,
        ← ENNReal.ofReal_inv_of_pos ha_pos, ← ENNReal.ofReal_mul (inv_pos.mpr ha_pos).le,
        inv_mul_eq_div]
    have h2 : b⁻¹ * B = ENNReal.ofReal y := by
      rw [hb_eq, ← ENNReal.ofReal_toReal hABtop.2,
        ← ENNReal.ofReal_inv_of_pos hb_pos, ← ENNReal.ofReal_mul (inv_pos.mpr hb_pos).le,
        inv_mul_eq_div]
    rw [h1, h2, ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul ht0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hlin_eq]
  cases p using EReal.rec with
  | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    have hq : bblExponent ⊤ 1 = ((1 : ℝ) : EReal) := by
      rw [bblExponent_top_of_pos one_pos]; simp
    rw [hq, powerMean_coe_of_ne_zero one_ne_zero hAB0.1 hAB0.2, powerMean_top]
    simp only [ha0, hb0, or_self, ↓reduceIte, inv_one, ENNReal.rpow_one]
    rw [hA_eq, hB_eq, ha_eq, hb_eq, ← ENNReal.ofReal_max, ← ENNReal.ofReal_mul h1t.le,
      ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (le_max_of_le_left ha_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (1 - t) * (ar * x) + t * (br * y)
        ≤ (1 - t) * (max ar br * x) + t * (max ar br * y) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max ar br * ((1 - t) * x + t * y) := by ring
  | coe r =>
    have hr1 : -1 ≤ r := EReal.coe_le_coe_iff.mp hp
    by_cases hr0 : r = 0
    · subst hr0
      change powerMean (bblExponent 0 1) t A B ≤
        powerMean 0 t a b * ENNReal.ofReal ((1 - t) * x + t * y)
      rw [bblExponent_zero_exp, powerMean_zero ht0 ht1, powerMean_zero ht0 ht1,
        hA_eq, hB_eq, ha_eq, hb_eq,
        ENNReal.ofReal_rpow_of_pos (mul_pos ha_pos hx_pos),
        ENNReal.ofReal_rpow_of_pos (mul_pos hb_pos hy_pos),
        ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow ha_pos.le hx_pos.le, Real.mul_rpow hb_pos.le hy_pos.le]
      have hgm := Real.geom_mean_le_arith_mean2_weighted h1t.le ht0.le hx_pos.le hy_pos.le
        (sub_add_cancel 1 t)
      calc
        ar ^ (1 - t) * x ^ (1 - t) * (br ^ t * y ^ t)
          = (ar ^ (1 - t) * br ^ t) * (x ^ (1 - t) * y ^ t) := by ring
        _ ≤ (ar ^ (1 - t) * br ^ t) * ((1 - t) * x + t * y) := by gcongr
    · by_cases hrm1 : r = -1
      · subst hrm1
        have hq : bblExponent ((-1 : ℝ) : EReal) 1 = ⊥ := by
          simpa using bblExponent_neg_inv_of_pos (d := 1) one_pos
        rw [hq, powerMean_bot, powerMean_coe_of_ne_zero (by norm_num) ha0 hb0,
          hA_eq, hB_eq, ha_eq, hb_eq, ← ENNReal.ofReal_min]
        have hS_pos : 0 < (1 - t) * ar ^ (-1 : ℝ) + t * br ^ (-1 : ℝ) := by positivity
        have hP_eq : (ENNReal.ofReal (1 - t) * ENNReal.ofReal ar ^ (-1 : ℝ) +
            ENNReal.ofReal t * ENNReal.ofReal br ^ (-1 : ℝ)) ^ (-1 : ℝ)⁻¹ =
            ENNReal.ofReal (((1 - t) * ar ^ (-1 : ℝ) + t * br ^ (-1 : ℝ)) ^ (-1 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
            ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul ht0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            show (-1 : ℝ)⁻¹ = -1 by norm_num, ENNReal.ofReal_rpow_of_pos hS_pos]
        rw [hP_eq, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, inv_mul_eq_div,
          le_div_iff₀ (by positivity : 0 < (1 - t) * ar⁻¹ + t * br⁻¹)]
        calc
          min (ar * x) (br * y) * ((1 - t) * ar⁻¹ + t * br⁻¹)
            = (1 - t) * (min (ar * x) (br * y) * ar⁻¹) +
                t * (min (ar * x) (br * y) * br⁻¹) := by ring
          _ ≤ (1 - t) * ((ar * x) * ar⁻¹) + t * ((br * y) * br⁻¹) := by
              gcongr
              · exact min_le_left _ _
              · exact min_le_right _ _
          _ = (1 - t) * x + t * y := by field_simp [ha_pos.ne', hb_pos.ne']
      · have hr_gt : -1 < r := lt_of_le_of_ne hr1 (Ne.symm hrm1)
        have h1r_pos : 0 < 1 + r := by linarith
        set q : ℝ := r / (1 + r)
        have hq_ne : q ≠ 0 := div_ne_zero hr0 h1r_pos.ne'
        have hbq : bblExponent (r : EReal) 1 = (q : EReal) := by
          simp [bblExponent, h1r_pos, q]
        rw [hbq, powerMean_coe_of_ne_zero hq_ne hAB0.1 hAB0.2,
          powerMean_coe_of_ne_zero hr0 ha0 hb0, hA_eq, hB_eq, ha_eq, hb_eq]
        have hlhs : (ENNReal.ofReal (1 - t) * ENNReal.ofReal (ar * x) ^ q +
            ENNReal.ofReal t * ENNReal.ofReal (br * y) ^ q) ^ q⁻¹ =
            ENNReal.ofReal (((1 - t) * (ar * x) ^ q + t * (br * y) ^ q) ^ q⁻¹) := by
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos ha_pos hx_pos),
            ENNReal.ofReal_rpow_of_pos (mul_pos hb_pos hy_pos),
            ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul ht0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity)]
        have hrhs : (ENNReal.ofReal (1 - t) * ENNReal.ofReal ar ^ r +
            ENNReal.ofReal t * ENNReal.ofReal br ^ r) ^ r⁻¹ =
            ENNReal.ofReal (((1 - t) * ar ^ r + t * br ^ r) ^ r⁻¹) := by
          rw [ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
            ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul ht0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity)]
        rw [hlhs, hrhs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
        · exact powerMean_holder_neg hr_gt hr_neg ht0 ht1 ha_pos hb_pos hx_pos hy_pos
        · exact powerMean_holder_pos hr_pos ht0 ht1 ha_pos hb_pos hx_pos hy_pos

/-! ### 3. One-Dimensional Borell–Brascamp–Lieb Inequality -/

/-- 1D Brunn–Minkowski for nonempty measurable subsets of `ℝ`, proved directly from
`brunn_minkowski_compact` and inner regularity of Lebesgue measure. -/
private lemma brunn_minkowski_one_dim_meas {A B : Set ℝ}
    (hAm : MeasurableSet A) (hAne : A.Nonempty) (hBm : MeasurableSet B) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hcomp : ∀ K ⊆ A, IsCompact K → ∀ L ⊆ B, IsCompact L →
      volume K + volume L ≤ volume (A + B) := fun K hKA hKc L hLB hLc => by
    let K' := insert a₀ K
    let L' := insert b₀ L
    have hK'c : IsCompact K' := hKc.insert a₀
    have hL'c : IsCompact L' := hLc.insert b₀
    have hbm := brunn_minkowski_compact hK'c ⟨a₀, mem_insert a₀ K⟩ hL'c ⟨b₀, mem_insert b₀ L⟩
    simp only [Module.finrank_self, Nat.cast_one, div_one, ENNReal.rpow_one] at hbm
    have hK'A : K' ⊆ A := insert_subset ha₀ hKA
    have hL'B : L' ⊆ B := insert_subset hb₀ hLB
    calc
      volume K + volume L ≤ volume K' + volume L' :=
        add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))
      _ ≤ volume (K' + L') := hbm
      _ ≤ volume (A + B) := measure_mono (Set.add_subset_add hK'A hL'B)
  have hA_eq : volume A = ⨆ (K : Set ℝ) (_ : K ⊆ A) (_ : IsCompact K), volume K :=
    hAm.measure_eq_iSup_isCompact volume
  have hB_eq : volume B = ⨆ (L : Set ℝ) (_ : L ⊆ B) (_ : IsCompact L), volume L :=
    hBm.measure_eq_iSup_isCompact volume
  rw [hA_eq, hB_eq]
  have hstep1 : ∀ K ⊆ A, IsCompact K →
      volume K + (⨆ (L : Set ℝ) (_ : L ⊆ B) (_ : IsCompact L), volume L) ≤ volume (A + B) := by
    intro K hKA hKc
    have hK_le : volume K ≤ volume (A + B) := by
      simpa using hcomp K hKA hKc ∅ (empty_subset B) isCompact_empty
    rw [ENNReal.add_iSup]
    refine iSup_le fun L => ?_
    by_cases hLB : L ⊆ B
    · by_cases hLc : IsCompact L
      · simp only [hLB, hLc, iSup_pos]; exact hcomp K hKA hKc L hLB hLc
      · simp [hLB, hLc, hK_le]
    · simp [hLB, hK_le]
  rw [ENNReal.iSup_add]
  refine iSup_le fun K => ?_
  have hB_le : (⨆ (L : Set ℝ) (_ : L ⊆ B) (_ : IsCompact L), volume L) ≤ volume (A + B) := by
    simpa using hstep1 ∅ (empty_subset A) isCompact_empty
  by_cases hKA : K ⊆ A
  · by_cases hKc : IsCompact K
    · simp only [hKA, hKc, iSup_pos]; exact hstep1 K hKA hKc
    · simpa [hKA, hKc] using hB_le
  · simpa [hKA] using hB_le

/-- Bounded 1D Borell–Brascamp–Lieb via layer-cake + 1D Brunn–Minkowski + 2-term Hölder. -/
private lemma borell_brascamp_lieb_one_dim_bounded {p : EReal} (hp : (-1 : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hfM : ∀ x, f x ≤ M) (hgM : ∀ y, g y ≤ M)
    (hcond : ∀ x y : ℝ, powerMean p t (f x) (g y) ≤ h ((1 - t) * x + t * y)) :
    powerMean (bblExponent p 1) t (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases hf0 : ∫⁻ x, f x = 0
  · rw [hf0, powerMean_zero_left]; exact zero_le
  by_cases hg0 : ∫⁻ y, g y = 0
  · rw [hg0, powerMean_zero_right]; exact zero_le
  let a : ℝ≥0∞ := ⨆ x, f x
  let b : ℝ≥0∞ := ⨆ y, g y
  have ha0 : a ≠ 0 := fun h0 => hf0 (by
    have hall : ∀ x, f x = 0 := fun x => le_antisymm ((le_iSup f x).trans_eq h0) zero_le
    simp [hall])
  have hb0 : b ≠ 0 := fun h0 => hg0 (by
    have hall : ∀ y, g y = 0 := fun y => le_antisymm ((le_iSup g y).trans_eq h0) zero_le
    simp [hall])
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top hM (iSup_le hfM)
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top hM (iSup_le hgM)
  let C : ℝ≥0∞ := powerMean p t a b
  have hC0 : C ≠ 0 := (powerMean_pos ht0 ht1 ha0 hb0).ne'
  have hC_top : C ≠ ⊤ := powerMean_ne_top ht0 ht1 ha_top hb_top
  let f' : ℝ → ℝ := fun x => (a⁻¹ * f x).toReal
  let g' : ℝ → ℝ := fun y => (b⁻¹ * g y).toReal
  let h' : ℝ → ℝ := fun z => (min (1 : ℝ≥0∞) (C⁻¹ * h z)).toReal
  have hf'_m : Measurable f' := (hf.const_mul a⁻¹).ennreal_toReal
  have hg'_m : Measurable g' := (hg.const_mul b⁻¹).ennreal_toReal
  have hh'_m : Measurable h' := (measurable_const.min (hh.const_mul C⁻¹)).ennreal_toReal
  have hf'_le1 : ∀ x, f' x ≤ 1 := fun x => by
    have hle : a⁻¹ * f x ≤ 1 :=
      (mul_le_mul_right (le_iSup f x) a⁻¹).trans_eq (ENNReal.inv_mul_cancel ha0 ha_top)
    simpa [f'] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hg'_le1 : ∀ y, g' y ≤ 1 := fun y => by
    have hle : b⁻¹ * g y ≤ 1 :=
      (mul_le_mul_right (le_iSup g y) b⁻¹).trans_eq (ENNReal.inv_mul_cancel hb0 hb_top)
    simpa [g'] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hf'_ofReal : ∀ x, ENNReal.ofReal (f' x) = a⁻¹ * f x := fun x =>
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0)
      (ne_top_of_le_ne_top ha_top (le_iSup f x)))
  have hg'_ofReal : ∀ y, ENNReal.ofReal (g' y) = b⁻¹ * g y := fun y =>
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb0)
      (ne_top_of_le_ne_top hb_top (le_iSup g y)))
  have hh'_ofReal : ∀ z, ENNReal.ofReal (h' z) = min (1 : ℝ≥0∞) (C⁻¹ * h z) := fun z =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
  have hnonempty : ∀ {u : ℝ → ℝ≥0∞} {U : ℝ≥0∞}, U = ⨆ x, u x → U ≠ 0 → U ≠ ⊤ →
      ∀ {s : ℝ}, s < 1 → {x : ℝ | s < (U⁻¹ * u x).toReal}.Nonempty := by
    intro u U hU hU0 hUtop s hs1
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ x, u x ≤ U * ENNReal.ofReal s := fun x => by
      have hnot : ¬ s < (U⁻¹ * u x).toReal := by
        have hx : x ∉ {x : ℝ | s < (U⁻¹ * u x).toReal} := by rw [hemp]; exact notMem_empty x
        exact hx
      push Not at hnot
      have hfin : U⁻¹ * u x ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hU0)
        (ne_top_of_le_ne_top hUtop (hU ▸ le_iSup u x))
      have h1 : U⁻¹ * u x ≤ ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hnot
      calc
        u x = U * (U⁻¹ * u x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hU0 hUtop, one_mul]
        _ ≤ U * ENNReal.ofReal s := by gcongr
    have hUle : U ≤ U * ENNReal.ofReal s := by
      rw [hU]; exact iSup_le fun x => (hle x).trans (by rw [hU])
    have hlt : U * ENNReal.ofReal s < U * 1 :=
      ENNReal.mul_lt_mul_right hU0 hUtop (ENNReal.ofReal_lt_one.mpr hs1)
    rw [mul_one] at hlt
    exact not_lt_of_ge hUle hlt
  have hlevel : ∀ s ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - t) * volume {x : ℝ | s < f' x} +
        ENNReal.ofReal t * volume {y : ℝ | s < g' y} ≤
        volume {z : ℝ | s < h' z} := by
    rintro s ⟨hs0, hs1⟩
    let As := {x : ℝ | s < f' x}
    let Bs := {y : ℝ | s < g' y}
    let Cs := {z : ℝ | s < h' z}
    have hAs_m : MeasurableSet As := measurableSet_lt measurable_const hf'_m
    have hBs_m : MeasurableSet Bs := measurableSet_lt measurable_const hg'_m
    have hAs_ne : As.Nonempty := hnonempty rfl ha0 ha_top hs1
    have hBs_ne : Bs.Nonempty := hnonempty rfl hb0 hb_top hs1
    have hsub : (1 - t) • As + t • Bs ⊆ Cs := by
      intro z hz
      rcases Set.mem_add.mp hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hx' : s < f' x := hx
      have hy' : s < g' y := hy
      change s < h' ((1 - t) * x + t * y)
      let s' : ℝ := (s + min (f' x) (g' y)) / 2
      have hss' : s < s' := by
        have : s < min (f' x) (g' y) := lt_min hx' hy'
        dsimp only [s']; linarith
      have hs'pos : 0 < s' := hs0.trans hss'
      have hs'x : ENNReal.ofReal s' * a ≤ f x := by
        have hs'lt : s' < f' x := by
          have h1 : s' < min (f' x) (g' y) := by dsimp only [s']; linarith [lt_min hx' hy']
          exact h1.trans_le (min_le_left _ _)
        have h1 : ENNReal.ofReal s' ≤ a⁻¹ * f x := by
          rw [← hf'_ofReal x]; exact ENNReal.ofReal_le_ofReal hs'lt.le
        calc
          ENNReal.ofReal s' * a ≤ (a⁻¹ * f x) * a := mul_le_mul_left h1 a
          _ = (a * a⁻¹) * f x := by ring
          _ = f x := by rw [ENNReal.mul_inv_cancel ha0 ha_top, one_mul]
      have hs'y : ENNReal.ofReal s' * b ≤ g y := by
        have hs'lt : s' < g' y := by
          have h1 : s' < min (f' x) (g' y) := by dsimp only [s']; linarith [lt_min hx' hy']
          exact h1.trans_le (min_le_right _ _)
        have h1 : ENNReal.ofReal s' ≤ b⁻¹ * g y := by
          rw [← hg'_ofReal y]; exact ENNReal.ofReal_le_ofReal hs'lt.le
        calc
          ENNReal.ofReal s' * b ≤ (b⁻¹ * g y) * b := mul_le_mul_left h1 b
          _ = (b * b⁻¹) * g y := by ring
          _ = g y := by rw [ENNReal.mul_inv_cancel hb0 hb_top, one_mul]
      have hge : ENNReal.ofReal s < C⁻¹ * h ((1 - t) * x + t * y) := by
        have h1 : ENNReal.ofReal s' * C ≤ h ((1 - t) * x + t * y) := by
          calc
            ENNReal.ofReal s' * C
              = powerMean p t (ENNReal.ofReal s' * a) (ENNReal.ofReal s' * b) :=
                (powerMean_mul_left ht0 ht1 (ENNReal.ofReal_pos.mpr hs'pos).ne'
                  ENNReal.ofReal_ne_top a b).symm
            _ ≤ powerMean p t (f x) (g y) := powerMean_mono ht0 ht1 hs'x hs'y
            _ ≤ h ((1 - t) * x + t * y) := hcond x y
        calc
          ENNReal.ofReal s < ENNReal.ofReal s' := (ENNReal.ofReal_lt_ofReal_iff hs'pos).mpr hss'
          _ = C⁻¹ * (ENNReal.ofReal s' * C) := by
              rw [mul_comm (ENNReal.ofReal s') C, ← mul_assoc, ENNReal.inv_mul_cancel hC0 hC_top,
                one_mul]
          _ ≤ C⁻¹ * h ((1 - t) * x + t * y) := by gcongr
      have hmin : ENNReal.ofReal s < ENNReal.ofReal (h' ((1 - t) * x + t * y)) := by
        rw [hh'_ofReal]
        exact lt_min (ENNReal.ofReal_lt_one.mpr hs1) hge
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hmin; exact not_lt_zero hmin)).mp hmin
    have hsmul_meas : ∀ {S : Set ℝ} {c : ℝ}, MeasurableSet S → c ≠ 0 → MeasurableSet (c • S) := by
      intro S c hSm hc
      have hpre : c • S = (fun x : ℝ => c⁻¹ * x) ⁻¹' S := by
        ext x; simp only [Set.mem_smul_set, smul_eq_mul, mem_preimage]
        exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, inv_mul_cancel_left₀ hc]; exact hy,
          fun hx => ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hc x⟩⟩
      rw [hpre]
      exact hSm.preimage (measurable_const.mul measurable_id)
    calc
      ENNReal.ofReal (1 - t) * volume As + ENNReal.ofReal t * volume Bs
        = volume ((1 - t) • As) + volume (t • Bs) := by
            rw [Measure.addHaar_smul, Measure.addHaar_smul]
            simp [abs_of_nonneg h1t.le, abs_of_nonneg ht0.le]
      _ ≤ volume ((1 - t) • As + t • Bs) :=
            brunn_minkowski_one_dim_meas (hsmul_meas hAs_m h1t.ne') hAs_ne.smul_set
              (hsmul_meas hBs_m ht0.ne') hBs_ne.smul_set
      _ ≤ volume Cs := measure_mono hsub
  have hlc_unit : ∀ {u : ℝ → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ 1) →
      ∫⁻ s in Ioo (0 : ℝ) 1, volume {x : ℝ | s < u x} = ∫⁻ x, ENNReal.ofReal (u x) := by
    intro u hum hunn hule1
    rw [lintegral_eq_lintegral_meas_lt (μ := volume) (Filter.Eventually.of_forall hunn)
      hum.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro hs
        rcases lt_or_ge s 1 with h1 | h1
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr h1
      · rintro (⟨hs, _⟩ | h1)
        · exact hs
        · linarith
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      Set.disjoint_left.mpr fun s ⟨_, h1⟩ h2 => not_lt_of_ge h2 h1
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have hzero : ∫⁻ s in Ici (1 : ℝ), volume {x : ℝ | s < u x} = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ici fun s hs => ?_
      have hemp : {x : ℝ | s < u x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hule1 x).trans hs
      simp [hemp]
    rw [hzero, add_zero]
  have hIoo_f : ∫⁻ s in Ioo (0 : ℝ) 1, volume {x : ℝ | s < f' x} = a⁻¹ * ∫⁻ x, f x := by
    rw [hlc_unit hf'_m (fun _ => ENNReal.toReal_nonneg) hf'_le1]
    simp_rw [hf'_ofReal]; exact lintegral_const_mul _ hf
  have hIoo_g : ∫⁻ s in Ioo (0 : ℝ) 1, volume {y : ℝ | s < g' y} = b⁻¹ * ∫⁻ y, g y := by
    rw [hlc_unit hg'_m (fun _ => ENNReal.toReal_nonneg) hg'_le1]
    simp_rw [hg'_ofReal]; exact lintegral_const_mul _ hg
  have hIoo_h : ∫⁻ s in Ioo (0 : ℝ) 1, volume {z : ℝ | s < h' z} ≤ C⁻¹ * ∫⁻ z, h z := by
    have hlc := lintegral_eq_lintegral_meas_lt (μ := volume) (f := h')
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hh'_m.aemeasurable
    calc
      ∫⁻ s in Ioo (0 : ℝ) 1, volume {z : ℝ | s < h' z}
        ≤ ∫⁻ s in Ioi (0 : ℝ), volume {z : ℝ | s < h' z} := lintegral_mono_set Ioo_subset_Ioi_self
      _ = ∫⁻ z, ENNReal.ofReal (h' z) := hlc.symm
      _ ≤ ∫⁻ z, C⁻¹ * h z := lintegral_mono fun z => (hh'_ofReal z).trans_le (min_le_right _ _)
      _ = C⁻¹ * ∫⁻ z, h z := lintegral_const_mul _ hh
  have hm_f : Measurable (fun s : ℝ => volume {x : ℝ | s < f' x}) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx
  have hm_g : Measurable (fun s : ℝ => volume {y : ℝ | s < g' y}) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hy => lt_of_le_of_lt h hy
  have hlin : ENNReal.ofReal (1 - t) * (a⁻¹ * ∫⁻ x, f x) +
      ENNReal.ofReal t * (b⁻¹ * ∫⁻ y, g y) ≤ C⁻¹ * ∫⁻ z, h z := by
    calc
      ENNReal.ofReal (1 - t) * (a⁻¹ * ∫⁻ x, f x) + ENNReal.ofReal t * (b⁻¹ * ∫⁻ y, g y)
        = (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - t) * volume {x : ℝ | s < f' x}) +
            (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal t * volume {y : ℝ | s < g' y}) := by
            rw [← hIoo_f, ← hIoo_g, lintegral_const_mul _ hm_f, lintegral_const_mul _ hm_g]
      _ = ∫⁻ s in Ioo (0 : ℝ) 1, (ENNReal.ofReal (1 - t) * volume {x : ℝ | s < f' x} +
            ENNReal.ofReal t * volume {y : ℝ | s < g' y}) := by
            rw [lintegral_add_left (hm_f.const_mul _)]
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, volume {z : ℝ | s < h' z} :=
            setLIntegral_mono' measurableSet_Ioo hlevel
      _ ≤ C⁻¹ * ∫⁻ z, h z := hIoo_h
  calc
    powerMean (bblExponent p 1) t (∫⁻ x, f x) (∫⁻ y, g y)
      ≤ C * (ENNReal.ofReal (1 - t) * (a⁻¹ * ∫⁻ x, f x) +
          ENNReal.ofReal t * (b⁻¹ * ∫⁻ y, g y)) :=
        powerMean_mul_arithMean_ge hp ht0 ht1 ha0 ha_top hb0 hb_top _ _
    _ ≤ C * (C⁻¹ * ∫⁻ z, h z) := by gcongr
    _ = ∫⁻ z, h z := by rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hC_top, one_mul]

private lemma ennreal_iSup_min_natCast (x : ℝ≥0∞) : (⨆ n : ℕ, min x n) = x := by
  apply le_antisymm (iSup_le fun _ => min_le_left _ _)
  rcases eq_or_ne x ⊤ with rfl | hfin
  · rw [top_le_iff, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
    refine le_iSup_of_le n ?_
    simp only [min_eq_right le_top]
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hr)]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt x.toReal
    refine le_iSup_of_le n (le_min le_rfl ?_)
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans (by simp)

/-- **One-Dimensional Borell–Brascamp–Lieb Inequality:**
for `p ∈ [-1, ∞]`, `t ∈ (0, 1)`, and arbitrary measurable `f, g, h : ℝ → ℝ≥0∞` satisfying
`powerMean p t (f x) (g y) ≤ h ((1 - t) * x + t * y)` for all `x, y : ℝ`:
$$M_{p / (1 + p)}^t\!\left(\int_{\mathbb{R}} f,\; \int_{\mathbb{R}} g\right)
  \le \int_{\mathbb{R}} h.$$ -/
theorem borell_brascamp_lieb_one_dim {p : EReal} (hp : (-1 : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ, powerMean p t (f x) (g y) ≤ h ((1 - t) * x + t * y)) :
    powerMean (bblExponent p 1) t (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n x => min (f x) n
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n y => min (g y) n
  have hfn_m : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hgn_m : ∀ n, Measurable (gn n) := fun n => hg.min measurable_const
  have hfn_mono : Monotone fn := fun _ _ h x => min_le_min le_rfl (Nat.cast_le.mpr h)
  have hgn_mono : Monotone gn := fun _ _ h y => min_le_min le_rfl (Nat.cast_le.mpr h)
  have hstep : ∀ n : ℕ,
      powerMean (bblExponent p 1) t (∫⁻ x, fn n x) (∫⁻ y, gn n y) ≤ ∫⁻ z, h z := fun n =>
    borell_brascamp_lieb_one_dim_bounded hp ht0 ht1 (hfn_m n) (hgn_m n) hh
      (ENNReal.natCast_ne_top n) (fun _ => min_le_right _ _) (fun _ => min_le_right _ _)
      fun x y => (powerMean_mono ht0 ht1 (min_le_left _ _) (min_le_left _ _)).trans (hcond x y)
  have hf_sup : (⨆ n, ∫⁻ x, fn n x) = ∫⁻ x, f x := by
    rw [← lintegral_iSup hfn_m hfn_mono]
    exact lintegral_congr fun x => ennreal_iSup_min_natCast (f x)
  have hg_sup : (⨆ n, ∫⁻ y, gn n y) = ∫⁻ y, g y := by
    rw [← lintegral_iSup hgn_m hgn_mono]
    exact lintegral_congr fun y => ennreal_iSup_min_natCast (g y)
  rw [← hf_sup, ← hg_sup,
    powerMean_iSup_of_monotone ht0 ht1
      (fun _ _ h => lintegral_mono (hfn_mono h))
      (fun _ _ h => lintegral_mono (hgn_mono h))]
  exact iSup_le hstep

/-! ### 4. Arbitrary-Dimension Borell–Brascamp–Lieb via Fubini Induction -/

/-- **`d`-Dimensional Borell–Brascamp–Lieb Inequality on `Fin d → ℝ`:**
for any `d : ℕ`, `p : EReal` with `d = 0 ∨ -1/d ≤ p`, `t ∈ (0, 1)`, and measurable
`f, g, h : (Fin d → ℝ) → ℝ≥0∞` satisfying `powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)`:
$$M_{p / (1 + d p)}^t\!\left(\int f,\; \int g\right) \le \int h.$$ -/
theorem borell_brascamp_lieb_pi : ∀ {d : ℕ} {p : EReal},
    (d = 0 ∨ (-(d : ℝ)⁻¹ : ℝ) ≤ p) →
    ∀ {t : ℝ}, 0 < t → t < 1 →
    ∀ {f g h : (Fin d → ℝ) → ℝ≥0∞}, Measurable f → Measurable g → Measurable h →
    (∀ x y : Fin d → ℝ, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) →
    powerMean (bblExponent p d) t (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z
  | 0, p, _, _, _, _, f, g, h, _, _, _, hcond => by
      simp only [bblExponent_zero_dim]
      rw [Measure.volume_pi_eq_dirac 0, lintegral_dirac, lintegral_dirac, lintegral_dirac]
      simpa using hcond 0 0
  | d + 1, p, hp, t, ht0, ht1, f, g, h, hf, hg, hh, hcond => by
      have hp' : ((-((d + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) ≤ p :=
        hp.resolve_left (Nat.succ_ne_zero d)
      have hp_d : d = 0 ∨ ((-(d : ℝ)⁻¹ : ℝ) : EReal) ≤ p := by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · refine Or.inr (le_trans (EReal.coe_le_coe_iff.mpr ?_) hp')
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          have hle : ((d + 1 : ℕ) : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ :=
            inv_anti₀ hd_pos (by exact_mod_cast Nat.le_succ d)
          linarith
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      have he : MeasurePreserving e volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      have hf_eq : ∫⁻ x, f x = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin d → ℝ, f (e (x₀, x')) := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
        exact lintegral_prod (f ∘ e) (hf.comp e.measurable).aemeasurable
      have hg_eq : ∫⁻ y, g y = ∫⁻ y₀ : ℝ, ∫⁻ y' : Fin d → ℝ, g (e (y₀, y')) := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
        exact lintegral_prod (g ∘ e) (hg.comp e.measurable).aemeasurable
      have hh_eq : ∫⁻ z, h z = ∫⁻ z₀ : ℝ, ∫⁻ z' : Fin d → ℝ, h (e (z₀, z')) := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
        exact lintegral_prod (h ∘ e) (hh.comp e.measurable).aemeasurable
      rw [hf_eq, hg_eq, hh_eq, ← bblExponent_succ hp']
      have hF : Measurable (fun x₀ : ℝ => ∫⁻ x' : Fin d → ℝ, f (e (x₀, x'))) :=
        (hf.comp e.measurable).lintegral_prod_right'
      have hG : Measurable (fun y₀ : ℝ => ∫⁻ y' : Fin d → ℝ, g (e (y₀, y'))) :=
        (hg.comp e.measurable).lintegral_prod_right'
      have hH : Measurable (fun z₀ : ℝ => ∫⁻ z' : Fin d → ℝ, h (e (z₀, z'))) :=
        (hh.comp e.measurable).lintegral_prod_right'
      refine borell_brascamp_lieb_one_dim (neg_one_le_bblExponent hp') ht0 ht1 hF hG hH
        fun x₀ y₀ => ?_
      refine borell_brascamp_lieb_pi hp_d ht0 ht1
        (hf.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
        (hg.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
        (hh.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
        fun x' y' => ?_
      have hlin : e ((1 - t) * x₀ + t * y₀, (1 - t) • x' + t • y') =
          (1 - t) • e (x₀, x') + t • e (y₀, y') := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hlin]
      exact hcond (e (x₀, x')) (e (y₀, y'))

/-! ### 5. Borell–Brascamp–Lieb in Finite-Dimensional Inner Product Spaces -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Borell–Brascamp–Lieb Inequality (Borell 1975; Brascamp–Lieb 1976):**
for any nontrivial finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E`,
exponent `p : EReal` with `-1/d ≤ p`, weight `t ∈ (0, 1)`, and measurable functions
`f, g, h : E → ℝ≥0∞` satisfying `powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)` for all
`x, y : E`:
$$M_{p / (1 + d p)}^t\!\left(\int_E f,\; \int_E g\right) \le \int_E h.$$ -/
theorem borell_brascamp_lieb [Nontrivial E] {p : EReal}
    (hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    powerMean (bblExponent p (Module.finrank ℝ E)) t (∫⁻ x : E, f x) (∫⁻ y : E, g y) ≤
      ∫⁻ z : E, h z := by
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let φ : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toMeasurableEquiv
  have hφ : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).trans b.repr.symm.measurePreserving
  have hφ_lin : ∀ (u v : Fin d → ℝ),
      φ ((1 - t) • u + t • v) = (1 - t) • φ u + t • φ v := fun u v => by
    change b.repr.symm (WithLp.toLp 2 ((1 - t) • u + t • v)) =
      (1 - t) • b.repr.symm (WithLp.toLp 2 u) + t • b.repr.symm (WithLp.toLp 2 v)
    rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, map_add, map_smul, map_smul]
  rw [← hφ.lintegral_comp_emb φ.measurableEmbedding,
    ← hφ.lintegral_comp_emb φ.measurableEmbedding,
    ← hφ.lintegral_comp_emb φ.measurableEmbedding]
  refine borell_brascamp_lieb_pi (Or.inr hp) ht0 ht1
    (hf.comp φ.measurable) (hg.comp φ.measurable) (hh.comp φ.measurable) fun u v => ?_
  rw [hφ_lin]
  exact hcond (φ u) (φ v)

/-- **Borell–Brascamp–Lieb Inequality (arbitrary additive Haar measure `μ`):**
for any additive Haar measure `μ` on a nontrivial finite-dimensional real inner product space `E`,
`p ≥ -1 / finrank ℝ E`, `t ∈ (0, 1)`, and measurable `f, g, h : E → ℝ≥0∞`:
$$M_{p / (1 + d p)}^t\!\left(\int_E f\,d\mu,\; \int_E g\,d\mu\right) \le \int_E h\,d\mu.$$ -/
theorem borell_brascamp_lieb_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {p : EReal} (hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    powerMean (bblExponent p (Module.finrank ℝ E)) t (∫⁻ x : E, f x ∂μ) (∫⁻ y : E, g y ∂μ) ≤
      ∫⁻ z : E, h z ∂μ := by
  let c : ℝ≥0∞ := (Measure.addHaarScalarFactor μ (volume : Measure E) : ℝ≥0∞)
  have hμ : μ = c • (volume : Measure E) := by
    have h := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
    ext s _
    rw [congrArg (fun m : Measure E => m s) h, smul_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul]
  have hc0 : c ≠ 0 := by
    intro h0
    have hpos : 0 < μ (Metric.ball (0 : E) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
    rw [hμ, h0, zero_smul] at hpos
    exact lt_irrefl 0 hpos
  rw [hμ]
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [powerMean_mul_left ht0 ht1 hc0 ENNReal.coe_ne_top]
  gcongr
  exact borell_brascamp_lieb hp ht0 ht1 hf hg hh hcond

/-- **Endpoint Borell–Brascamp–Lieb Inequality (`p = -1 / d`):**
if `powerMean (-1 / d) t (f x) (g y) ≤ h ((1 - t) • x + t • y)`, then
`min (∫⁻ f ∂μ) (∫⁻ g ∂μ) ≤ ∫⁻ h ∂μ`. -/
theorem borell_brascamp_lieb_neg_inv_finrank (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E,
      powerMean ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) t (f x) (g y) ≤
        h ((1 - t) • x + t • y)) :
    min (∫⁻ x : E, f x ∂μ) (∫⁻ y : E, g y ∂μ) ≤ ∫⁻ z : E, h z ∂μ := by
  have h := borell_brascamp_lieb_addHaar μ le_rfl ht0 ht1 hf hg hh hcond
  rwa [bblExponent_neg_inv_of_pos Module.finrank_pos, powerMean_bot] at h

/-- **Endpoint Borell–Brascamp–Lieb Inequality (`p = +∞`):**
if `f x ≠ 0 → g y ≠ 0 → max (f x) (g y) ≤ h ((1 - t) • x + t • y)`, then
`powerMean (1 / d) t (∫⁻ f ∂μ) (∫⁻ g ∂μ) ≤ ∫⁻ h ∂μ`. -/
theorem borell_brascamp_lieb_top (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, f x ≠ 0 → g y ≠ 0 → max (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    powerMean (((Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) t
        (∫⁻ x : E, f x ∂μ) (∫⁻ y : E, g y ∂μ) ≤
      ∫⁻ z : E, h z ∂μ := by
  have h := borell_brascamp_lieb_addHaar μ (p := ⊤) le_top ht0 ht1 hf hg hh fun x y => by
    simp only [powerMean_top]
    split_ifs with h0
    · exact zero_le
    · push Not at h0; exact hcond x y h0.1 h0.2
  rwa [bblExponent_top_of_pos Module.finrank_pos] at h

/-- **Prékopa–Leindler Specialization (`p = 0`) of Borell–Brascamp–Lieb:**
if `f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)` for all `x, y : E`, then
`(∫⁻ f ∂μ) ^ (1 - t) * (∫⁻ g ∂μ) ^ t ≤ ∫⁻ h ∂μ`. -/
theorem borell_brascamp_lieb_zero (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x : E, f x ∂μ) ^ (1 - t) * (∫⁻ y : E, g y ∂μ) ^ t ≤ ∫⁻ z : E, h z ∂μ := by
  have hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ (0 : EReal) := by
    change ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (by positivity |> fun h => neg_nonpos.mpr h)
  have h := borell_brascamp_lieb_addHaar μ hp ht0 ht1 hf hg hh fun x y => by
    rw [powerMean_zero ht0 ht1]
    exact hcond x y
  rwa [bblExponent_zero_exp, powerMean_zero ht0 ht1] at h

end InnerProductSpace

end

end ConvexGeom
