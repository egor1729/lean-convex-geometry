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

end ConvexGeomChecks
