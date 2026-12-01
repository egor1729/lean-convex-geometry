/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Intrinsic
public import ConvexGeom.Volume.BrunnConcavity
public import ConvexGeom.Volume.Isoperimetric

/-!
# Intrinsic-Dimension Volumetric Inequalities

Using `ConvexGeom.Metric.Intrinsic`, every non-singleton `ConvexBody E` (including degenerate
bodies with empty ambient interior) pulls back to a full-dimensional convex body `intrinsicBody K`
inside `intrinsicDirection K`. This module packages the resulting intrinsic-hull versions of the
Rogers–Shephard and Euclidean isoperimetric inequalities.

## Main statements

* `ConvexGeom.rogers_shephard_intrinsic`: Rogers–Shephard inequality on `intrinsicDirection K`.
* `ConvexGeom.isoperimetric_inequality_intrinsic`: Euclidean isoperimetric inequality on
  `intrinsicDirection K` for any non-singleton `ConvexBody E`.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace ConvexGeom

public section

section IntrinsicVolumeTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Intrinsic Rogers–Shephard Inequality:**
for any `K : ConvexBody E` (possibly with empty ambient interior) and any `x₀ ∈ K`, the pulled-back
body `K_V = intrinsicBody K hx₀` inside `V = intrinsicDirection K` satisfies
`2 ^ k * vol_V(K_V) ≤ vol_V(K_V - K_V) ≤ C(2k, k) * vol_V(K_V)` where `k = finrank ℝ V`. -/
theorem rogers_shephard_intrinsic (K : ConvexBody E) {x₀ : E} (hx₀ : x₀ ∈ (K : Set E)) :
    let K_V : Set (intrinsicDirection K) := (intrinsicBody K hx₀ : Set (intrinsicDirection K))
    let k := Module.finrank ℝ (intrinsicDirection K)
    (2 : ℝ≥0∞) ^ k * volume K_V ≤ volume (K_V - K_V) ∧
      volume (K_V - K_V) ≤ (Nat.choose (2 * k) k : ℝ≥0∞) * volume K_V :=
  ⟨two_pow_mul_volume_le_volume_diff (intrinsicBody K hx₀).isCompact,
    rogers_shephard (intrinsicBody K hx₀).convex (intrinsicBody K hx₀).isCompact⟩

/-- **Intrinsic Euclidean Isoperimetric Inequality:**
for any non-singleton `K : ConvexBody E` (possibly with empty ambient interior) and any `x₀ ∈ K`,
`intrinsicBody K hx₀` satisfies the Euclidean isoperimetric inequality in `intrinsicDirection K`. -/
theorem isoperimetric_inequality_intrinsic (K : ConvexBody E) (hns : ¬ (K : Set E).Subsingleton)
    {x₀ : E} (hx₀ : x₀ ∈ (K : Set E)) :
    let V := intrinsicDirection K
    let k := Module.finrank ℝ V
    (k : ℝ≥0∞) *
        volume (intrinsicBody K hx₀ : Set V) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        volume (Metric.closedBall (0 : V) 1) ^ (1 / (k : ℝ)) ≤
      minkowskiSurfaceArea (intrinsicBody K hx₀ : Set V) := by
  have : Nontrivial (intrinsicDirection K) := (nontrivial_intrinsicDirection_iff K).mpr hns
  exact isoperimetric_inequality (intrinsicBody K hx₀).isCompact (intrinsicBody K hx₀).nonempty

end IntrinsicVolumeTheorems

end

end ConvexGeom
