/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine-Hull Reduction and Intrinsic Interior of Convex Bodies

Every nonempty convex body `K : ConvexBody E` in a finite-dimensional real inner product space `E`
has nonempty `intrinsicInterior ℝ (K : Set E)` inside its affine hull `affineSpan ℝ (K : Set E)`.
Pulling `K` back to the direction subspace `intrinsicDirection K` about any basepoint
`x₀ ∈ intrinsicInterior ℝ (K : Set E)` yields a full-dimensional convex body `intrinsicBody K hx₀`
with `0 ∈ interior (intrinsicBody K hx₀)`, enabling lower-dimensional / degenerate-body versions of
theorems that require nonempty interior.

## Main definitions

* `ConvexGeom.intrinsicDirection`: the direction subspace `(affineSpan ℝ (K : Set E)).direction`.
* `ConvexGeom.intrinsicBody`: the pullback of `K` to `intrinsicDirection K` centered at `x₀ ∈ K`.

## Main statements

* `ConvexGeom.exists_mem_intrinsicInterior`: every `ConvexBody E` has nonempty intrinsic interior.
* `ConvexGeom.zero_mem_interior_intrinsicBody`: centering at `x₀ ∈ intrinsicInterior ℝ K` puts `0`
  in the topological interior of `intrinsicBody K`.
* `ConvexGeom.nontrivial_intrinsicDirection_iff`: `intrinsicDirection K` is nontrivial iff `K` is
  not a singleton.
-/

open Set Metric
open scoped RealInnerProductSpace Pointwise

namespace ConvexGeom

public section

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction subspace `(affineSpan ℝ (K : Set E)).direction` of the affine hull of `K`. -/
@[expose]
def intrinsicDirection (K : ConvexBody E) : Submodule ℝ E :=
  (affineSpan ℝ (K : Set E)).direction

/-- Every convex body in a finite-dimensional real inner product space has nonempty intrinsic
interior. -/
theorem exists_mem_intrinsicInterior [FiniteDimensional ℝ E] (K : ConvexBody E) :
    (intrinsicInterior ℝ (K : Set E)).Nonempty :=
  (intrinsicInterior_nonempty K.convex).mpr K.nonempty

/-- Pullback of `K : ConvexBody E` to its direction subspace `intrinsicDirection K`, centered at
a basepoint `x₀ ∈ K`. -/
@[expose]
def intrinsicBody [FiniteDimensional ℝ E] (K : ConvexBody E) {x₀ : E} (hx₀ : x₀ ∈ (K : Set E)) :
    ConvexBody (intrinsicDirection K) where
  carrier := {v : intrinsicDirection K | x₀ + v.val ∈ (K : Set E)}
  convex' := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change x₀ + (a • v₁.val + b • v₂.val) ∈ (K : Set E)
    have hcomb : x₀ + (a • v₁.val + b • v₂.val) = a • (x₀ + v₁.val) + b • (x₀ + v₂.val) := by
      have h1 : (a + b) • x₀ = x₀ := by rw [hab, one_smul]
      conv_lhs => rw [← h1]
      rw [add_smul, smul_add, smul_add]
      abel
    rw [hcomb]
    exact K.convex hv₁ hv₂ ha hb hab
  isCompact' := by
    have hclosed : IsClosed {v : intrinsicDirection K | x₀ + v.val ∈ (K : Set E)} :=
      K.isClosed.preimage (continuous_const.add continuous_subtypeVal)
    obtain ⟨R, hKR⟩ := K.isBounded.subset_closedBall x₀
    have hbdd : Bornology.IsBounded {v : intrinsicDirection K | x₀ + v.val ∈ (K : Set E)} := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : intrinsicDirection K)).mpr ⟨R, ?_⟩
      intro v hv
      rw [mem_closedBall_zero_iff]
      have h1 : dist (x₀ + v.val) x₀ ≤ R := mem_closedBall.mp (hKR hv)
      simpa [dist_eq_norm] using h1
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  nonempty' := ⟨0, by simpa using hx₀⟩

@[simp]
lemma mem_intrinsicBody_iff [FiniteDimensional ℝ E] (K : ConvexBody E) {x₀ : E}
    (hx₀ : x₀ ∈ (K : Set E)) (v : intrinsicDirection K) :
    v ∈ intrinsicBody K hx₀ ↔ x₀ + v.val ∈ (K : Set E) :=
  Iff.rfl

/-- Translating `intrinsicBody K hx₀` by `x₀` recovers `K` inside `E`. -/
lemma image_intrinsicBody_eq [FiniteDimensional ℝ E] (K : ConvexBody E) {x₀ : E}
    (hx₀ : x₀ ∈ (K : Set E)) :
    (fun v : intrinsicDirection K => x₀ + v.val) ''
        (intrinsicBody K hx₀ : Set (intrinsicDirection K)) = (K : Set E) := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hy
    have hmem_dir : y - x₀ ∈ intrinsicDirection K :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (K : Set E) hy)
        (subset_affineSpan ℝ (K : Set E) hx₀)
    exact ⟨⟨y - x₀, hmem_dir⟩, by simpa using hy, add_sub_cancel x₀ y⟩

/-- Centering `intrinsicBody K` at any point `x₀ ∈ intrinsicInterior ℝ (K : Set E)` places `0` in
its topological interior inside `intrinsicDirection K`. -/
theorem zero_mem_interior_intrinsicBody [FiniteDimensional ℝ E] (K : ConvexBody E) {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) :
    (0 : intrinsicDirection K) ∈
      interior (intrinsicBody K (intrinsicInterior_subset hx₀) : Set (intrinsicDirection K)) := by
  rw [mem_intrinsicInterior] at hx₀
  rcases hx₀ with ⟨y, hy_int, hy_eq⟩
  have hx₀_span : x₀ ∈ affineSpan ℝ (K : Set E) := hy_eq ▸ y.property
  let e : intrinsicDirection K ≃ₜ affineSpan ℝ (K : Set E) :=
    { toFun := fun v => ⟨x₀ + v.val, by
        have h := AffineSubspace.vadd_mem_of_mem_direction v.property hx₀_span
        simpa [vadd_eq_add, add_comm] using h⟩
      invFun := fun z => ⟨z.val - x₀,
        AffineSubspace.vsub_mem_direction z.property hx₀_span⟩
      left_inv := fun v => Subtype.ext (add_sub_cancel_left x₀ v.val)
      right_inv := fun z => Subtype.ext (add_sub_cancel x₀ z.val)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he0 : e 0 = y := Subtype.ext (by simp [e, hy_eq])
  have hpre : e ⁻¹' ((Subtype.val : affineSpan ℝ (K : Set E) → E) ⁻¹' (K : Set E)) =
      (intrinsicBody K (intrinsicInterior_subset (mem_intrinsicInterior.mpr ⟨y, hy_int, hy_eq⟩)) :
        Set (intrinsicDirection K)) := by
    ext v; rfl
  rw [← hpre, ← e.preimage_interior, mem_preimage, he0]
  exact hy_int

/-- `intrinsicDirection K` is nontrivial iff `K` is not a subsingleton (i.e., has at least two
distinct points). -/
lemma nontrivial_intrinsicDirection_iff (K : ConvexBody E) :
    Nontrivial (intrinsicDirection K) ↔ ¬ (K : Set E).Subsingleton := by
  constructor
  · intro hnt hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : intrinsicDirection K)
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have hK_eq : (K : Set E) = {x₀} := Set.Subset.antisymm (fun x hx => hsub hx hx₀)
      (Set.singleton_subset_iff.mpr hx₀)
    have hdir : intrinsicDirection K = ⊥ := by
      simp [intrinsicDirection, hK_eq]
    have hv0 : v.val = 0 := by
      have : v.val ∈ (⊥ : Submodule ℝ E) := hdir ▸ v.property
      simpa using this
    exact hv (Subtype.ext hv0)
  · intro hnot
    rw [Set.not_subsingleton_iff] at hnot
    rcases hnot with ⟨x, hx, y, hy, hxy⟩
    have hmem : x - y ∈ intrinsicDirection K :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (K : Set E) hx)
        (subset_affineSpan ℝ (K : Set E) hy)
    exact ⟨⟨⟨x - y, hmem⟩, 0, fun h => hxy (sub_eq_zero.mp (congrArg Subtype.val h))⟩⟩

end Intrinsic

end

end ConvexGeom
