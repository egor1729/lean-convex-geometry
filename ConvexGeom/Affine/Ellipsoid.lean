/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.OriginSymmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ellipsoids

Centered ellipsoids as linear images of the Euclidean unit ball, with formulas for their
polars and volumes.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A centered ellipsoid in `E`: the image of the closed unit ball under `T : E ≃ₗ[ℝ] E`. -/
@[expose]
def ellipsoid (T : E ≃ₗ[ℝ] E) : Set E :=
  T '' closedBall (0 : E) 1

lemma convex_ellipsoid (T : E ≃ₗ[ℝ] E) : Convex ℝ (ellipsoid T) :=
  (convex_closedBall (0 : E) 1).linear_image T.toLinearMap

lemma isOriginSymmetric_ellipsoid (T : E ≃ₗ[ℝ] E) : IsOriginSymmetric (ellipsoid T) :=
  isOriginSymmetric_linearMap_image T.toLinearMap (isOriginSymmetric_closedBall 1)

lemma isCompact_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    IsCompact (ellipsoid T) :=
  (isCompact_closedBall (0 : E) 1).image T.toContinuousLinearEquiv.continuous

lemma zero_mem_interior_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    (0 : E) ∈ interior (ellipsoid T) := by
  let hT : E ≃ₜ E := T.toContinuousLinearEquiv.toHomeomorph
  have heq : ellipsoid T = hT '' closedBall (0 : E) 1 := rfl
  rw [heq, ← hT.image_interior]
  refine ⟨0, ?_, map_zero T⟩
  exact mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall, isOpen_ball,
    mem_ball_self zero_lt_one⟩

/-- The polar of an ellipsoid is the dual ellipsoid:
`(T(B₁))° = (T⁻¹)†(B₁)`. -/
theorem polarBody_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    polarBody (ellipsoid T) = ellipsoid (adjointLinearEquiv T.symm) := by
  rw [ellipsoid, polarBody_linearEquiv_image, polarBody_closedBall one_pos, inv_one, ellipsoid]

/-- Add-Haar volume of an ellipsoid: `μ (T(B₁)) = |det T| * μ (B₁)`. -/
theorem addHaar_ellipsoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃ₗ[ℝ] E) :
    μ (ellipsoid T) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| * μ (closedBall (0 : E) 1) := by
  change μ ((T : E →ₗ[ℝ] E) '' closedBall (0 : E) 1) = _
  exact Measure.addHaar_image_linearMap μ (T : E →ₗ[ℝ] E) (closedBall (0 : E) 1)

end

end ConvexGeom
