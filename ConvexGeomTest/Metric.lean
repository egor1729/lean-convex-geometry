/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Metric

/-! Checks for `ConvexGeom.Metric`. -/

namespace ConvexGeomChecks

open ConvexGeom Metric Set
open scoped RealInnerProductSpace

/-- Off-set convention test: `normalCone S y` contains `0` even when `y ∉ S`,
whereas `strictNormalCone S y = ∅` whenever `y ∉ S`. -/
example : (0 : ℝ) ∈ normalCone (closedBall (0 : ℝ) 1) 2 := by
  intro x _
  simp

example : strictNormalCone (closedBall (0 : ℝ) 1) 2 = ∅ :=
  strictNormalCone_of_notMem (by norm_num [mem_closedBall])

/-- Halfspace characterization on `bodyClosedBall 0 1`: `x ∈ [-1, 1]` iff `∀ u, x * u ≤ |u|`. -/
example (x : ℝ) :
    x ∈ (bodyClosedBall (0 : ℝ) zero_le_one : Set ℝ) ↔ ∀ u : ℝ, ⟪x, u⟫ ≤ |u| := by
  rw [SetLike.mem_coe, mem_iff_forall_inner_le_supportFn]
  simp [supportFn_bodyClosedBall, Real.norm_eq_abs]

/-- `bodyOfSupportFn` round-trip for `h(u) = |u|` recovers the unit ball's support function. -/
example (u : ℝ) :
    supportFn (bodyOfSupportFn (fun v : ℝ => ‖v‖)
      (fun c hc x => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc])
      (fun x y => norm_add_le x y)) u = ‖u‖ :=
  congrFun (supportFn_bodyOfSupportFn _ _ _) u

/-- `mapLinear` composition identity on `ConvexBody ℝ`. -/
example (K : ConvexBody ℝ) :
    mapLinear (ContinuousLinearMap.id ℝ ℝ) K = K :=
  mapLinear_id K

/-- Polar of a closed ball of radius `r = 2` in `ℝ` is the closed ball of radius `1 / 2`. -/
example : polarBody (closedBall (0 : ℝ) 2) = closedBall (0 : ℝ) (2 : ℝ)⁻¹ :=
  polarBody_closedBall (by norm_num)

/-- Bipolar theorem on a non-symmetric closed convex interval `[-1, 2]` containing `0`. -/
example : polarBody (polarBody (Icc (-1 : ℝ) 2)) = Icc (-1 : ℝ) 2 :=
  polarBody_polarBody (convex_Icc (-1) 2) isClosed_Icc (by norm_num)

/-- Every convex body has nonempty intrinsic interior, and centering there puts `0` in the
interior of `intrinsicBody`. -/
example (K : ConvexBody ℝ) : ∃ x₀, x₀ ∈ intrinsicInterior ℝ (K : Set ℝ) :=
  exists_mem_intrinsicInterior K

example (K : ConvexBody ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set ℝ)) :
    (0 : intrinsicDirection K) ∈
      interior (intrinsicBody K (intrinsicInterior_subset hx₀) : Set (intrinsicDirection K)) :=
  zero_mem_interior_intrinsicBody K hx₀

/-- Legendre–Fenchel self-duality of `‖·‖² / 2` and convex-indicator / support-function
conjugation. -/
example (y : ℝ) :
    legendreTransform (fun x : ℝ => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 : ℝ) : EReal) :=
  legendreTransform_half_norm_sq y

example (K : ConvexBody ℝ) (x y : ℝ) :
    legendreTransform (convexIndicator (K : Set ℝ)) y = (supportFn K y : EReal) ∧
      legendreTransform (fun v => (supportFn K v : EReal)) x = convexIndicator (K : Set ℝ) x :=
  ⟨legendreTransform_convexIndicator_eq_supportFn K y,
    legendreTransform_supportFn_eq_convexIndicator K x⟩

/-- Fenchel–Moreau biconjugation and functional polarity exponential bridge. -/
example {f : ℝ → EReal} (hf_prop : IsProper f) (hf_conv : Convex ℝ (epigraph f))
    (hf_lsc : LowerSemicontinuous f) (x : ℝ) :
    legendreTransform (legendreTransform f) x = f x :=
  legendreTransform_legendreTransform hf_prop hf_conv hf_lsc x

example (K : ConvexBody ℝ) (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) (y : ℝ) :
    legendreTransform (fun x : ℝ => ((gauge (K : Set ℝ) x ^ 2 / 2 : ℝ) : EReal)) y =
      ((gauge (polarBody (K : Set ℝ)) y ^ 2 / 2 : ℝ) : EReal) :=
  legendreTransform_half_gauge_sq K h0 y

example (y : ℝ) :
    polarFun (fun x : ℝ => erealExpNeg ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2 / 2))) :=
  polarFun_exp_neg (fun _ => EReal.coe_ne_bot _) (legendreTransform_half_norm_sq y)

end ConvexGeomChecks
