/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Probability.GaussianMeasure

/-! Checks for `ConvexGeom.Probability.GaussianMeasure`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory ProbabilityTheory
open scoped ENNReal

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

end ConvexGeomChecks
