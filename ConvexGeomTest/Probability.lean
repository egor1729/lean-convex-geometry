/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Probability

/-! Checks for `ConvexGeom.Probability`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace

/-- Standard Gaussian second moment and Gaussian-width proportionality on `bodyClosedBall 0 3`. -/
example :
    (∫ x : ℝ, ‖x‖ ^ 2 ∂stdGaussian ℝ) = 1 ∧
      gaussianWidth (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)) =
        3 * ∫ x : ℝ, ‖x‖ ∂stdGaussian ℝ := by
  refine ⟨by simpa using integral_norm_sq_stdGaussian (E := ℝ), ?_⟩
  rw [gaussianWidth_eq_integral_norm_mul_meanWidth, meanWidth_bodyClosedBall, mul_comm]

/-- `ProbabilityTheory.stdGaussian` agrees with `volume.withDensity` of `stdGaussianDensity`. -/
example :
    stdGaussian ℝ = volume.withDensity (fun x : ℝ => ENNReal.ofReal (stdGaussianDensity x)) :=
  stdGaussian_eq_withDensity

/-- Standard Gaussian density and measure, and uniform measures on convex bodies, are
log-concave. -/
example :
    IsLogConcaveFun (fun x : ℝ => ENNReal.ofReal (stdGaussianDensity x)) ∧
      IsLogConcaveMeasure (stdGaussian ℝ) :=
  ⟨isLogConcaveFun_stdGaussianDensity, isLogConcaveMeasure_stdGaussian⟩

example (K : ConvexBody ℝ) :
    IsLogConcaveMeasure ((volume (K : Set ℝ))⁻¹ • (volume : Measure ℝ).restrict (K : Set ℝ)) :=
  isLogConcaveMeasure_uniform_convexBody volume K

/-- Borell's lemma and Kahane–Khintchine reverse Hölder for log-concave probability measures. -/
example {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsLogConcaveMeasure μ)
    {A : Set ℝ} (hAm : MeasurableSet A) (hAc : Convex ℝ A) (hAs : IsOriginSymmetric A)
    (hA_pos : 0 < μ.real A) {t : ℝ} (ht : 1 < t) (htA : MeasurableSet (t • A)) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) :=
  borell_lemma_isOriginSymmetric hμ hAm hAc hAs hA_pos ht htA

example {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsLogConcaveMeasure μ)
    (u : ℝ) (hint : Integrable (fun x : ℝ => |⟪x, u⟫|) μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : ℝ => |⟪x, u⟫| ^ p) μ ∧
      (∫ x, |⟪x, u⟫| ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, |⟪x, u⟫| ∂μ :=
  logConcave_lp_le_l1_inner hμ u hint hp

/-- Fourth and sixth moments of the 1D standard Gaussian equal `3` and `15`. -/
example :
    (∫ x : ℝ, ‖x‖ ^ 4 ∂stdGaussian ℝ) = 3 ∧
      (∫ x : ℝ, ‖x‖ ^ 6 ∂stdGaussian ℝ) = 15 := by
  refine ⟨?_, ?_⟩
  · rw [integral_norm_pow_four_stdGaussian, Module.finrank_self]; norm_num
  · rw [integral_norm_pow_six_stdGaussian, Module.finrank_self]; norm_num

/-- Weak-topology closedness of log-concave probability measures (`LogConcaveWeak`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    IsClosed {μ : ProbabilityMeasure E | IsLogConcaveMeasure (μ : Measure E)} :=
  isClosed_setOf_isLogConcaveMeasure

/-- Lovász–Simonovits / Fradelizi–Guédon needle localization (`Localization`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hμ₀_lc : IsLogConcaveMeasure μ₀) (hμ₀_supp : μ₀ Kᶜ = 0)
    (hμ₀_g : 0 ≤ ∫ x, g x ∂μ₀)
    (hneedle : ∀ (x₀ v : E) (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ),
      a ≤ b → IsLogConcaveMeasure ν → ν (Set.Icc a b)ᶜ = 0 →
      (∀ t ∈ Set.Icc a b, x₀ + t • v ∈ K) →
      0 ≤ ∫ t, g (x₀ + t • v) ∂ν →
      ∫ t, f (x₀ + t • v) ∂ν ≤ 0) :
    ∫ x, f x ∂μ₀ ≤ 0 :=
  localization_theorem_nonpos hKc hKconv hf hg hμ₀_lc hμ₀_supp hμ₀_g hneedle

/-- One-dimensional Remez polynomial inequality (`Remez`). -/
example {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc a b)
    (hSpos : 0 < volume.real S) {M : ℝ} (hM : ∀ y ∈ S, |P.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |P.eval x| ≤ (6 * Real.exp 1 * (b - a) / volume.real S) ^ k * M :=
  remez_inequality_1d hk P hdeg hab hSm hSsub hSpos hM x hx

/-- Multivariate Carbery–Wright anticoncentration in `L¹` and `L²` forms (`CarberyWright`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p μ)
    {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) :=
  carbery_wright hμ_lc hp_cont hp_int hk hp_deg ht

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp2_int : Integrable (fun x => p x ^ 2) μ)
    {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, p x ^ 2 ∂μ) ^ (1 / (2 * (k : ℝ))) ≤
      2 * carberyWrightConst * k * t ^ (1 / (k : ℝ)) :=
  carbery_wright_l2 hμ_lc hp_cont hp2_int hk hp_deg ht

/-- Wendel's theorem for uniform points on the sphere. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E) (N : ℕ) :
    (Measure.pi fun _ : Fin N => sphereProb (volume : Measure E)).real
        {x | (0 : E) ∉ interior (convexHull ℝ (Set.range fun i => (x i : E)))} =
      wendelProb (Module.finrank ℝ E) N :=
  measureReal_zero_notMem_interior_convexHull_sphereProb volume hd N

end ConvexGeomChecks
