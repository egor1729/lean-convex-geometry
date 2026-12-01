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

/-- `p = 0` Prékopa–Leindler specialization of Borell–Brascamp–Lieb. -/
example {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : ℝ,
      f x ^ (1 - 1 / 2 : ℝ) * g y ^ (1 / 2 : ℝ) ≤
        h ((1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    (∫⁻ x : ℝ, f x) ^ (1 - 1 / 2 : ℝ) * (∫⁻ y : ℝ, g y) ^ (1 / 2 : ℝ) ≤ ∫⁻ z : ℝ, h z :=
  borell_brascamp_lieb_zero volume (by norm_num) (by norm_num) hf hg hh hcond

/-- Measurable rank-1 reverse Brascamp–Lieb API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z :=
  reverse_brascamp_lieb_rankOne_measurable h hf hdom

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

/-- BCCT finiteness characterization API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    brascampLiebGaussianConst B c < ⊤ ↔
      (∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ)) ∧
      (∀ V : Submodule ℝ E,
        (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :=
  brascampLiebGaussianConst_lt_top_iff hc

/-- General (higher-rank, non-geometric) Brascamp–Lieb inequality API check. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hfin : brascampLiebGaussianConst B c < ⊤)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  brascamp_lieb hc hfin hf

/-- Surjective general Brascamp–Lieb API check (finite or infinite constant). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hsurj : ∀ i, Function.Surjective (B i))
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  brascamp_lieb_of_surjective hc hsurj hf

/-- Gaussian exhaustion optimality and geometric constant = 1 API checks. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) {C : ℝ≥0∞}
    (hC : ∀ (f : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ C * ∏ i, (∫⁻ y : F i, f i y) ^ c i) :
    brascampLiebGaussianConst B c ≤ C :=
  brascampLiebGaussianConst_le hc hC

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c) :
    brascampLiebGaussianConst B c = 1 :=
  brascampLiebGaussianConst_eq_one_of_geometric h

end ConvexGeomChecks
