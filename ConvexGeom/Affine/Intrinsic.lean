/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.BlaschkeSantalo
public import ConvexGeom.Affine.LoewnerEllipsoid
public import ConvexGeom.Metric.Intrinsic

/-!
# Intrinsic-Dimension Affine Convex Geometry Theorems

Using `ConvexGeom.Metric.Intrinsic`, every non-singleton `ConvexBody E` (including degenerate
bodies with empty ambient interior) pulls back to a full-dimensional convex body `intrinsicBody K`
with `0 ∈ interior` inside `intrinsicDirection K`. This module packages the resulting
intrinsic-hull versions of Fritz John's theorem, Löwner's theorem, and Blaschke–Santaló.

## Main statements

* `ConvexGeom.john_theorem_intrinsic`, `ConvexGeom.loewner_theorem_intrinsic`: Fritz John and
  Löwner ellipsoid sandwich theorems on `intrinsicDirection K` for any non-singleton `ConvexBody E`.
* `ConvexGeom.blaschke_santalo_intrinsic`: Blaschke–Santaló inequality on `intrinsicDirection K`
  for any non-singleton `ConvexBody E`.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace ConvexGeom

public section

section IntrinsicTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Intrinsic Fritz John Theorem:**
for any non-singleton `K : ConvexBody E` (without ambient nonempty-interior hypothesis) and any
`x₀ ∈ intrinsicInterior ℝ K`, `intrinsicBody K` admits an affine equivalence in
`intrinsicDirection K` placing it in John's position with `B₁ ⊆ A(K_V) ⊆ k • B₁`. -/
theorem john_theorem_intrinsic (K : ConvexBody E) (hns : ¬ (K : Set E).Subsingleton)
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) :
    let V := intrinsicDirection K
    let K_V := intrinsicBody K (intrinsicInterior_subset hx₀)
    ∃ A : V ≃ᵃ[ℝ] V,
      IsJohnPosition (A '' (K_V : Set V)) ∧
      closedBall (0 : V) 1 ⊆ A '' (K_V : Set V) ∧
      A '' (K_V : Set V) ⊆ (Module.finrank ℝ V : ℝ) • closedBall (0 : V) 1 := by
  have : Nontrivial (intrinsicDirection K) := (nontrivial_intrinsicDirection_iff K).mpr hns
  exact john_theorem (intrinsicBody K (intrinsicInterior_subset hx₀))
    ⟨0, zero_mem_interior_intrinsicBody K hx₀⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Intrinsic Löwner Theorem:**
for any non-singleton `K : ConvexBody E` (without ambient nonempty-interior hypothesis) and any
`x₀ ∈ intrinsicInterior ℝ K`, `intrinsicBody K` admits an affine equivalence in
`intrinsicDirection K` placing it in Löwner's position with `k⁻¹ • B₁ ⊆ A(K_V) ⊆ B₁`. -/
theorem loewner_theorem_intrinsic (K : ConvexBody E) (hns : ¬ (K : Set E).Subsingleton)
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) :
    let V := intrinsicDirection K
    let K_V := intrinsicBody K (intrinsicInterior_subset hx₀)
    ∃ A : V ≃ᵃ[ℝ] V,
      IsLoewnerPosition (A '' (K_V : Set V)) ∧
      (Module.finrank ℝ V : ℝ)⁻¹ • closedBall (0 : V) 1 ⊆ A '' (K_V : Set V) ∧
      A '' (K_V : Set V) ⊆ closedBall (0 : V) 1 := by
  have : Nontrivial (intrinsicDirection K) := (nontrivial_intrinsicDirection_iff K).mpr hns
  exact loewner_theorem (intrinsicBody K (intrinsicInterior_subset hx₀))
    ⟨0, zero_mem_interior_intrinsicBody K hx₀⟩

/-- **Intrinsic Blaschke–Santaló Inequality:**
for any non-singleton `K : ConvexBody E` (without ambient nonempty-interior hypothesis) and any
`x₀ ∈ intrinsicInterior ℝ K`, `intrinsicBody K` satisfies Blaschke–Santaló in
`intrinsicDirection K`. -/
theorem blaschke_santalo_intrinsic (K : ConvexBody E) (hns : ¬ (K : Set E).Subsingleton)
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) :
    let V := intrinsicDirection K
    let K_V := intrinsicBody K (intrinsicInterior_subset hx₀)
    santaloMahlerVolume (volume : Measure V) (K_V : Set V) ≤
      volume (closedBall (0 : V) 1) ^ 2 := by
  have : Nontrivial (intrinsicDirection K) := (nontrivial_intrinsicDirection_iff K).mpr hns
  exact blaschke_santalo (intrinsicBody K (intrinsicInterior_subset hx₀))
    ⟨0, zero_mem_interior_intrinsicBody K hx₀⟩

end IntrinsicTheorems

end

end ConvexGeom
