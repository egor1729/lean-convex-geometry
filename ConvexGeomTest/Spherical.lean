/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Spherical.Integration
import ConvexGeom.Spherical.HausdorffMeasure

/-! Checks for `ConvexGeom.Spherical`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Metric
open scoped ENNReal

/-- Haar-rescaling invariance of `sphereProb`. -/
example : sphereProb ((2 : ℝ≥0∞) • (volume : Measure ℝ)) = sphereProb volume :=
  sphereProb_smul volume (by norm_num) (by norm_num)

/-- Mean breadth equals `2 * meanWidth` on `bodyClosedBall 0 3`. -/
example :
    ∫ u : sphere (0 : ℝ) 1, width (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)) u.1
      ∂(sphereProb (volume : Measure ℝ)) = 6 := by
  rw [integral_width_eq_two_mul_meanWidth, meanWidth_bodyClosedBall]
  norm_num

/-- Uniqueness of the `O(E)`-invariant Borel probability measure on `Metric.sphere 0 1`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν = ν) :
    ν = sphereProb (volume : Measure E) :=
  eq_sphereProb_of_isOrthogonalInvariant ν hinv

/-- Normalized `(d - 1)`-dimensional Euclidean Hausdorff measure on `S^{d-1}` equals
`sphereProb volume`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ((μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) =
    sphereProb (volume : Measure E) :=
  normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb

end ConvexGeomChecks
