/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Integral

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Centroids of convex bodies

The centroid is the average of the identity with respect to the restricted measure.
For a body of positive measure, Jensen's inequality puts the centroid in the body.
-/

open MeasureTheory
open scoped ENNReal

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]

/-- The centroid of `K` with respect to `μ`, using Mathlib's set average. -/
noncomputable def centroid (μ : Measure E) (K : ConvexBody E) : E :=
  ⨍ x in (K : Set E), x ∂μ

/-- Scaling the measure by a positive finite constant preserves the centroid. -/
theorem centroid_smul_measure (μ : Measure E) (K : ConvexBody E)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    centroid (c • μ) K = centroid μ K := by
  unfold centroid
  rw [setAverage_eq', setAverage_eq', smul_apply, smul_eq_mul, Measure.restrict_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hct), smul_smul, mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc hct, mul_one]

variable [CompleteSpace E] [BorelSpace E]

/-- The centroid lies in a convex body of positive measure. -/
theorem centroid_mem (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (K : ConvexBody E)
    (hK : μ (K : Set E) ≠ 0) : centroid μ K ∈ (K : Set E) :=
  K.convex.set_average_mem K.isClosed hK K.isCompact.measure_lt_top.ne
    (ae_restrict_mem K.isClosed.measurableSet)
    (continuous_id.continuousOn.integrableOn_compact K.isCompact)

/-- Continuous linear maps commute with averaging over a convex body. -/
theorem map_centroid (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (K : ConvexBody E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) :
    L (centroid μ K) = ⨍ x in (K : Set E), L x ∂μ := by
  have hi : IntegrableOn (fun x : E => x) (K : Set E) μ :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  rw [centroid, setAverage_eq, setAverage_eq, map_smul, L.integral_comp_comm hi]

end

end ConvexGeom
