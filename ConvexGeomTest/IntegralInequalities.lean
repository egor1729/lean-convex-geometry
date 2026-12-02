/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.IntegralInequalities

/-! Checks for `ConvexGeom.IntegralInequalities`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory
open scoped ENNReal

/-- `p = 0` power mean is the geometric mean. -/
example (a b : ℝ≥0∞) :
    powerMean 0 (1 / 2 : ℝ) a b = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
  rw [powerMean_zero (by norm_num) (by norm_num)]
  norm_num

/-- `p = -1/d` endpoint of Borell–Brascamp–Lieb in dimension `1`. -/
example {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ,
      powerMean ((-1 : ℝ) : EReal) (1 / 2 : ℝ) (f x) (g y) ≤
        h ((1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    min (∫⁻ x : ℝ, f x) (∫⁻ y : ℝ, g y) ≤ ∫⁻ z : ℝ, h z := by
  have h1 : ((-(Module.finrank ℝ ℝ : ℝ)⁻¹ : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by
    simp
  exact borell_brascamp_lieb_neg_inv_finrank (volume : Measure ℝ) (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) hf hg hh (by simpa [h1] using hcond)

/-- `p = +∞` endpoint of Borell–Brascamp–Lieb with arbitrary additive Haar measure. -/
example (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ, f x ≠ 0 → g y ≠ 0 →
      max (f x) (g y) ≤ h ((1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    powerMean ((1 : ℝ) : EReal) (1 / 2 : ℝ) (∫⁻ x : ℝ, f x ∂μ) (∫⁻ y : ℝ, g y ∂μ) ≤
      ∫⁻ z : ℝ, h z ∂μ := by
  simpa using borell_brascamp_lieb_top μ (by norm_num) (by norm_num) hf hg hh hcond

/-- Borell–Brascamp–Lieb general API check (`p = 1`). -/
example {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ,
      powerMean ((1 : ℝ) : EReal) (1 / 2 : ℝ) (f x) (g y) ≤
        h ((1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    powerMean (bblExponent ((1 : ℝ) : EReal) (Module.finrank ℝ ℝ)) (1 / 2 : ℝ)
        (∫⁻ x : ℝ, f x) (∫⁻ y : ℝ, g y) ≤
      ∫⁻ z : ℝ, h z :=
  borell_brascamp_lieb (EReal.coe_le_coe_iff.mpr (by simp))
    (by norm_num) (by norm_num) hf hg hh hcond

/-- Measurable rank-1 reverse Brascamp–Lieb API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z :=
  reverse_brascamp_lieb_rankOne h hf hdom

/-- Higher-rank geometric Brascamp–Lieb API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  brascamp_lieb_geometric h hf

end ConvexGeomChecks
