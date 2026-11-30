/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Images under affine equivalences

Set-level formulas for dilations and recentering under equivalences.
-/

open scoped Pointwise

namespace ConvexGeom

public section

/-- The image under a scalar linear equivalence is the dilation by that scalar. -/
lemma smulOfNeZero_image {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {c : 𝕜} (hc : c ≠ 0) (S : Set V) :
    (LinearEquiv.smulOfNeZero 𝕜 V c hc) '' S = c • S := rfl

/-- After recentering at corresponding points, an affine equivalence acts by its linear part. -/
lemma image_sub_affineEquiv {𝕜 V W : Type*} [Ring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (A : V ≃ᵃ[𝕜] W) (S : Set V) (z : V) :
    (fun x => x - A z) '' (A '' S) = A.linear '' ((fun x => x - z) '' S) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext x
  exact (A.toAffineMap.linear_apply_vsub x z).symm

end

end ConvexGeom
