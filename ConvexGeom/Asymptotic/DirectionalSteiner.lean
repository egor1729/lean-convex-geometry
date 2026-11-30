/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Volume.Symmetrization
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import ConvexGeom.Volume.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Arbitrary-Direction Steiner Symmetrization and the Second Moment

This module constructs orthogonal hyperplane splitting `orthoSplitProd`, arbitrary-direction
Steiner symmetrization `steinerSymmDir` / `bodySteinerSymmDir` across `u⊥`, and proves Hausdorff
continuity and strict decrease of the second moment functional `∫ x in K, ‖x‖²` under Steiner
symmetrization.

## Main definitions

* `ConvexGeom.orthoHyperplane`: the orthogonal hyperplane `(ℝ ∙ u)ᗮ`.
* `ConvexGeom.orthoSplitProd`: coordinate-splitting linear equivalence `E ≃ₗ[ℝ] ℝ × u⊥`.
* `ConvexGeom.steinerSymmDir`, `ConvexGeom.bodySteinerSymmDir`: arbitrary-direction Steiner
  symmetrization across `u⊥`.
* `ConvexGeom.secondMoment`: second moment `∫ x in (K : Set E), ‖x‖ ^ 2`.

## Main statements

* `ConvexGeom.reflectBody_bodySteinerSymmDir`, `ConvexGeom.volume_bodySteinerSymmDir`,
  `ConvexGeom.bodySteinerSymmDir_mono`: core properties of directional Steiner symmetrization.
* `ConvexGeom.continuous_secondMoment`, `ConvexGeom.secondMoment_bodySteinerSymmDir_lt`:
  Hausdorff continuity and strict decrease of the second moment under Steiner symmetrization.

## References

* [M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*][meyerpajor1990].
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014].
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 1. Arbitrary-Direction Steiner Symmetrization -/

section SteinerDir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal hyperplane `(ℝ ∙ u)ᗮ` associated to a vector `u : E`. -/
noncomputable abbrev orthoHyperplane (u : E) : Submodule ℝ E :=
  (Submodule.span ℝ ({u} : Set E))ᗮ

lemma mem_orthoHyperplane_iff {u x : E} :
    x ∈ orthoHyperplane u ↔ ⟪x, u⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    rw [real_inner_comm]
    exact h u (Submodule.subset_span (mem_singleton u))
  · intro h y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, h, mul_zero]

/-- Explicit linear isometry splitting `E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ)` along a unit vector
`u : E` (`‖u‖ = 1`). -/
private noncomputable def orthoSplit {u : E} (hu : ‖u‖ = 1) :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × orthoHyperplane u) where
  toFun x := WithLp.toLp 2 (⟪x, u⟫, ⟨x - ⟪x, u⟫ • u, by
    rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩)
  invFun p := (WithLp.ofLp p).1 • u + ((WithLp.ofLp p).2 : E)
  left_inv x := by
    change ⟪x, u⟫ • u + (x - ⟪x, u⟫ • u) = x
    abel
  right_inv p := by
    apply WithLp.ofLp_injective 2
    rcases p with ⟨⟨t, ⟨y, hy⟩⟩⟩
    have hyu : ⟪y, u⟫ = 0 := mem_orthoHyperplane_iff.mp hy
    have hinner : ⟪t • u + y, u⟫ = t := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, hyu, add_zero]
    ext
    · exact hinner
    · change t • u + y - ⟪t • u + y, u⟫ • u = y
      rw [hinner]; abel
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext
    · exact inner_add_left x y u
    · change (x + y) - ⟪x + y, u⟫ • u = (x - ⟪x, u⟫ • u) + (y - ⟪y, u⟫ • u)
      rw [inner_add_left, add_smul]; abel
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext
    · simp [inner_smul_left]
    · change c • x - ⟪c • x, u⟫ • u = c • (x - ⟪x, u⟫ • u)
      rw [inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (⟪x, u⟫, (⟨x - ⟪x, u⟫ • u, by
        rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩ : orthoHyperplane u))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖⟪x, u⟫‖ ^ 2 + ‖x - ⟪x, u⟫ • u‖ ^ 2 = ‖x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one,
        sq_abs, inner_smul_right]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate-splitting linear equivalence `E ≃ₗ[ℝ] ℝ × (ℝ ∙ u)ᗮ` (for interfacing with
`steinerSymm` on `ℝ × H`). -/
noncomputable def orthoSplitProd {u : E} (hu : ‖u‖ = 1) :
    E ≃ₗ[ℝ] ℝ × orthoHyperplane u :=
  (orthoSplit hu).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ℝ × orthoHyperplane u))

lemma orthoSplitProd_apply {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitProd hu x = (⟪x, u⟫, ⟨x - ⟪x, u⟫ • u, by
      rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩) := by
  simp [orthoSplitProd, orthoSplit]

lemma orthoSplitProd_symm_apply {u : E} (hu : ‖u‖ = 1) (p : ℝ × orthoHyperplane u) :
    (orthoSplitProd hu).symm p = p.1 • u + (p.2 : E) := by
  simp [orthoSplitProd, orthoSplit]

lemma orthoSplitProd_norm_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x‖ ^ 2 = (orthoSplitProd hu x).1 ^ 2 + ‖(orthoSplitProd hu x).2‖ ^ 2 := by
  have h := congrArg (fun r : ℝ => r ^ 2) ((orthoSplit hu).norm_map x)
  rw [WithLp.prod_norm_sq_eq_of_L2] at h
  simpa [orthoSplitProd_apply, orthoSplit, Real.norm_eq_abs, sq_abs] using h.symm

lemma orthoSplitProd_inner {u : E} (hu : ‖u‖ = 1) (x y : E) :
    ⟪x, y⟫ = (orthoSplitProd hu x).1 * (orthoSplitProd hu y).1 +
      ⟪(orthoSplitProd hu x).2, (orthoSplitProd hu y).2⟫ := by
  have h := (orthoSplit hu).inner_map_map x y
  rw [WithLp.prod_inner_apply] at h
  simpa [orthoSplitProd_apply, orthoSplit, RCLike.inner_apply, mul_comm] using h.symm

lemma orthoSplitProd_reflectHyperplane {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitProd hu (reflectHyperplane hu x) =
      (-(orthoSplitProd hu x).1, (orthoSplitProd hu x).2) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  ext
  · simp only [orthoSplitProd_apply, reflectHyperplane_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, huu, mul_one]
    ring
  · simp only [orthoSplitProd_apply, reflectHyperplane_apply]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, huu, mul_one]
    have hc : ⟪x, u⟫ - 2 * ⟪x, u⟫ = -⟪x, u⟫ := by ring
    rw [hc, neg_smul, sub_neg_eq_add]
    have h2 : (2 * ⟪x, u⟫) • u = ⟪x, u⟫ • u + ⟪x, u⟫ • u := by rw [two_mul, add_smul]
    rw [h2]; abel

/-- `orthoSplitProd hu` as a homeomorphism `E ≃ₜ ℝ × orthoHyperplane u`. -/
noncomputable def orthoSplitHomeomorph {u : E} (hu : ‖u‖ = 1) :
    E ≃ₜ ℝ × orthoHyperplane u where
  toEquiv := (orthoSplitProd hu).toEquiv
  continuous_toFun := by
    change Continuous (fun x : E => orthoSplitProd hu x)
    have heq : (fun x : E => orthoSplitProd hu x) =
        fun x : E => (⟪x, u⟫, (⟨x - ⟪x, u⟫ • u, by
          rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩ : orthoHyperplane u)) :=
      funext (orthoSplitProd_apply hu)
    rw [heq]
    exact (continuous_id.inner continuous_const).prodMk
      (Continuous.subtype_mk
        (continuous_id.sub ((continuous_id.inner continuous_const).smul continuous_const)) _)
  continuous_invFun := by
    change Continuous (fun p : ℝ × orthoHyperplane u => (orthoSplitProd hu).symm p)
    have heq : (fun p : ℝ × orthoHyperplane u => (orthoSplitProd hu).symm p) =
        fun p : ℝ × orthoHyperplane u => p.1 • u + (p.2 : E) :=
      funext (orthoSplitProd_symm_apply hu)
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)

lemma orthoSplitHomeomorph_coe {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitHomeomorph hu x = orthoSplitProd hu x := by
  simp [orthoSplitHomeomorph]

lemma orthoSplitHomeomorph_symm_coe {u : E} (hu : ‖u‖ = 1) (p : ℝ × orthoHyperplane u) :
    (orthoSplitHomeomorph hu).symm p = (orthoSplitProd hu).symm p := by
  simp [orthoSplitHomeomorph]

lemma continuous_orthoSplitProd {u : E} (hu : ‖u‖ = 1) :
    Continuous (orthoSplitProd hu) := by
  have heq : (orthoSplitProd hu : E → ℝ × orthoHyperplane u) = orthoSplitHomeomorph hu :=
    funext fun x => (orthoSplitHomeomorph_coe hu x).symm
  rw [heq]
  exact (orthoSplitHomeomorph hu).continuous

private lemma measurableEmbedding_orthoSplitProd [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (orthoSplitProd hu) := by
  have heq : (orthoSplitProd hu : E → ℝ × orthoHyperplane u) = orthoSplitHomeomorph hu :=
    funext fun x => (orthoSplitHomeomorph_coe hu x).symm
  rw [heq]
  exact (orthoSplitHomeomorph hu).measurableEmbedding

lemma measurePreserving_orthoSplitProd [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (orthoSplitProd hu) (volume : Measure E)
      (volume : Measure (ℝ × orthoHyperplane u)) :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := orthoHyperplane u)).comp
    (orthoSplit hu).measurePreserving

/-- **Arbitrary-direction Steiner symmetrization** of `S ⊆ E` across the hyperplane `u⊥`:
conjugates `steinerSymm` on `ℝ × u⊥` by `orthoSplitProd hu`. -/
noncomputable def steinerSymmDir {u : E} (hu : ‖u‖ = 1) (S : Set E) : Set E :=
  (orthoSplitProd hu) ⁻¹' steinerSymm (orthoSplitProd hu '' S)

private lemma mem_steinerSymmDir_iff {u : E} (hu : ‖u‖ = 1) {S : Set E} {x : E} :
    x ∈ steinerSymmDir hu S ↔ orthoSplitProd hu x ∈ steinerSymm (orthoSplitProd hu '' S) :=
  Iff.rfl

lemma image_steinerSymmDir {u : E} (hu : ‖u‖ = 1) (S : Set E) :
    orthoSplitProd hu '' steinerSymmDir hu S = steinerSymm (orthoSplitProd hu '' S) :=
  Set.image_preimage_eq _ (orthoSplitProd hu).surjective

/-- Coordinate-free membership characterization of `steinerSymmDir hu S`: `x` belongs to the
Steiner symmetrization across `u⊥` iff the line fiber through `x` in direction `u` intersects `S`
and `|⟪x, u⟫|` is at most half the fiber span. -/
lemma mem_steinerSymmDir {u : E} (hu : ‖u‖ = 1) {S : Set E} {x : E} :
    x ∈ steinerSymmDir hu S ↔
      let F : Set ℝ := {t : ℝ | t • u + (x - ⟪x, u⟫ • u) ∈ S}
      F.Nonempty ∧ |⟪x, u⟫| ≤ (sSup F - sInf F) / 2 := by
  have hfib : steinerFiber (orthoSplitProd hu '' S) (orthoSplitProd hu x).2 =
      {t : ℝ | t • u + (x - ⟪x, u⟫ • u) ∈ S} := by
    ext t
    simp only [steinerFiber, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨z, hz, hzp⟩
      have hzs : z = (orthoSplitProd hu).symm (t, (orthoSplitProd hu x).2) := by
        rw [← hzp, (orthoSplitProd hu).symm_apply_apply]
      rw [orthoSplitProd_symm_apply, orthoSplitProd_apply] at hzs
      rwa [← hzs]
    · intro ht
      refine ⟨t • u + (x - ⟪x, u⟫ • u), ht, ?_⟩
      have heq : t • u + (x - ⟪x, u⟫ • u) =
          (orthoSplitProd hu).symm (t, (orthoSplitProd hu x).2) := by
        rw [orthoSplitProd_symm_apply, orthoSplitProd_apply]
      rw [heq, (orthoSplitProd hu).apply_symm_apply]
  change (steinerFiber (orthoSplitProd hu '' S) (orthoSplitProd hu x).2).Nonempty ∧
      |(orthoSplitProd hu x).1| ≤
        (sSup (steinerFiber (orthoSplitProd hu '' S) (orthoSplitProd hu x).2) -
          sInf (steinerFiber (orthoSplitProd hu '' S) (orthoSplitProd hu x).2)) / 2 ↔ _
  rw [hfib, orthoSplitProd_apply]

/-- Bundled arbitrary-direction Steiner symmetrization on `ConvexBody E`. -/
noncomputable def bodySteinerSymmDir {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) : ConvexBody E where
  carrier := steinerSymmDir hu (K : Set E)
  convex' := by
    have hKc : IsCompact (orthoSplitProd hu '' (K : Set E)) :=
      K.isCompact.image (continuous_orthoSplitProd hu)
    have hKconv : Convex ℝ (orthoSplitProd hu '' (K : Set E)) :=
      K.convex.linear_image (orthoSplitProd hu).toLinearMap
    exact (convex_steinerSymm hKconv hKc).linear_preimage (orthoSplitProd hu).toLinearMap
  isCompact' := by
    have hKc : IsCompact (orthoSplitProd hu '' (K : Set E)) :=
      K.isCompact.image (continuous_orthoSplitProd hu)
    have heq : steinerSymmDir hu (K : Set E) =
        (orthoSplitHomeomorph hu).symm '' steinerSymm (orthoSplitProd hu '' (K : Set E)) := by
      ext x
      simp only [steinerSymmDir, mem_preimage, mem_image, orthoSplitHomeomorph_symm_coe]
      exact ⟨fun hx => ⟨orthoSplitProd hu x, hx, (orthoSplitProd hu).symm_apply_apply x⟩,
        fun ⟨p, hp, hpx⟩ => by rw [← hpx, (orthoSplitProd hu).apply_symm_apply]; exact hp⟩
    rw [heq]
    exact (isCompact_steinerSymm hKc).image (orthoSplitHomeomorph hu).symm.continuous
  nonempty' := by
    let hK' : ConvexBody (ℝ × orthoHyperplane u) :=
      { carrier := orthoSplitProd hu '' (K : Set E)
        convex' := K.convex.linear_image (orthoSplitProd hu).toLinearMap
        isCompact' := K.isCompact.image (continuous_orthoSplitProd hu)
        nonempty' := K.nonempty.image _ }
    obtain ⟨p, hp⟩ := (bodySteinerSymm hK').nonempty
    rw [coe_bodySteinerSymm] at hp
    exact ⟨(orthoSplitProd hu).symm p, by
      rw [mem_steinerSymmDir_iff, (orthoSplitProd hu).apply_symm_apply]
      exact hp⟩

@[simp]
lemma coe_bodySteinerSymmDir {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    (bodySteinerSymmDir hu K : Set E) = steinerSymmDir hu (K : Set E) := by
  rw [bodySteinerSymmDir]
  rfl

/-- `bodySteinerSymmDir hu K` is invariant under reflection across `u⊥`. -/
theorem reflectBody_bodySteinerSymmDir {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    reflectBody hu (bodySteinerSymmDir hu K) = bodySteinerSymmDir hu K := by
  apply ConvexBody.ext
  ext x
  rw [coe_reflectBody, coe_bodySteinerSymmDir]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_steinerSymmDir_iff, orthoSplitProd_reflectHyperplane]
    exact (steinerSymm_symm _ _ _).mpr hy
  · intro hx
    refine ⟨reflectHyperplane hu x, ?_, reflectHyperplane_involutive hu x⟩
    rw [mem_steinerSymmDir_iff, orthoSplitProd_reflectHyperplane]
    exact (steinerSymm_symm _ _ _).mpr hx

/-- Monotonicity of arbitrary-direction Steiner symmetrization. -/
theorem bodySteinerSymmDir_mono {u : E} (hu : ‖u‖ = 1) {K L : ConvexBody E}
    (hKL : (K : Set E) ⊆ L) :
    (bodySteinerSymmDir hu K : Set E) ⊆ bodySteinerSymmDir hu L := by
  intro x hx
  have hLc : IsCompact (orthoSplitProd hu '' (L : Set E)) :=
    L.isCompact.image (continuous_orthoSplitProd hu)
  exact steinerSymm_mono hLc (Set.image_mono hKL) hx

/-- If `K` is already symmetric across `u⊥`, Steiner symmetrization across `u⊥` leaves `K` fixed. -/
theorem bodySteinerSymmDir_eq_self_of_reflectBody {u : E} (hu : ‖u‖ = 1) {K : ConvexBody E}
    (hrefl : reflectBody hu K = K) :
    bodySteinerSymmDir hu K = K := by
  let K' : Set (ℝ × orthoHyperplane u) := orthoSplitProd hu '' (K : Set E)
  have hK'c : IsCompact K' := K.isCompact.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := K.convex.linear_image (orthoSplitProd hu).toLinearMap
  have hK'sym : ∀ t y, (-t, y) ∈ K' ↔ (t, y) ∈ K' := fun t y => by
    constructor
    · rintro ⟨x, hx, hxp⟩
      refine ⟨reflectHyperplane hu x, ?_, ?_⟩
      · have : reflectHyperplane hu x ∈ (reflectBody hu K : Set E) := by
          rw [coe_reflectBody]; exact ⟨x, hx, rfl⟩
        rwa [hrefl] at this
      · rw [orthoSplitProd_reflectHyperplane, hxp]; simp
    · rintro ⟨x, hx, hxp⟩
      refine ⟨reflectHyperplane hu x, ?_, ?_⟩
      · have : reflectHyperplane hu x ∈ (reflectBody hu K : Set E) := by
          rw [coe_reflectBody]; exact ⟨x, hx, rfl⟩
        rwa [hrefl] at this
      · rw [orthoSplitProd_reflectHyperplane, hxp]
  apply ConvexBody.ext
  ext x
  rw [coe_bodySteinerSymmDir, mem_steinerSymmDir_iff]
  set p := orthoSplitProd hu x
  have hxK : x ∈ (K : Set E) ↔ p ∈ K' :=
    ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => (orthoSplitProd hu).injective hzx ▸ hz⟩
  rw [hxK]
  by_cases hne : (steinerFiber K' p.2).Nonempty
  · have hfib := steinerFiber_eq_Icc hK'conv hK'c hne
    set a := steinerLower K' p.2
    set b := steinerUpper K' p.2
    have ha_mem : (a, p.2) ∈ K' := (isCompact_steinerFiber hK'c p.2).sInf_mem hne
    have hb_mem : (b, p.2) ∈ K' := (isCompact_steinerFiber hK'c p.2).sSup_mem hne
    have hneg_a : -a ∈ Icc a b := hfib ▸ ((hK'sym a p.2).mpr ha_mem)
    have hneg_b : -b ∈ Icc a b := hfib ▸ ((hK'sym b p.2).mpr hb_mem)
    have hab_eq : a = -b := by linarith [hneg_a.2, hneg_b.1]
    have hhalf : (b - a) / 2 = b := by linarith
    have hp_iff : p ∈ K' ↔ p.1 ∈ Icc a b := by
      have : p ∈ K' ↔ p.1 ∈ steinerFiber K' p.2 := Iff.rfl
      rw [this, hfib]
    rw [hp_iff, hab_eq]
    change (steinerFiber K' p.2).Nonempty ∧ |p.1| ≤ (b - a) / 2 ↔ p.1 ∈ Icc (-b) b
    rw [hhalf, abs_le, mem_Icc]
    simp [hne]
  · constructor
    · intro h; exact absurd h.1 hne
    · intro hp; exact absurd ⟨p.1, hp⟩ hne

/-- Steiner symmetrization leaves every origin-centered closed ball fixed. -/
theorem bodySteinerSymmDir_bodyClosedBall [ProperSpace E] {u : E} (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    bodySteinerSymmDir hu (bodyClosedBall (0 : E) hr) = bodyClosedBall (0 : E) hr := by
  apply bodySteinerSymmDir_eq_self_of_reflectBody
  apply ConvexBody.ext
  ext x
  rw [coe_reflectBody, coe_bodyClosedBall]
  simp only [mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [(reflectHyperplane hu).norm_map]
  · intro hx
    refine ⟨reflectHyperplane hu x, ?_, reflectHyperplane_involutive hu x⟩
    rwa [(reflectHyperplane hu).norm_map]

/-- **Arbitrary-direction Steiner symmetrization preserves Lebesgue volume.** -/
theorem volume_bodySteinerSymmDir [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    volume (bodySteinerSymmDir hu K : Set E) = volume (K : Set E) := by
  have hmp := measurePreserving_orthoSplitProd hu
  let K' : Set (ℝ × orthoHyperplane u) := orthoSplitProd hu '' (K : Set E)
  have hK'c : IsCompact K' := K.isCompact.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := K.convex.linear_image (orthoSplitProd hu).toLinearMap
  have hpreK : (orthoSplitProd hu) ⁻¹' K' = (K : Set E) :=
    Set.preimage_image_eq _ (orthoSplitProd hu).injective
  have hSm : MeasurableSet (steinerSymm K') := (isCompact_steinerSymm hK'c).isClosed.measurableSet
  rw [coe_bodySteinerSymmDir, steinerSymmDir,
    hmp.measure_preimage hSm.nullMeasurableSet,
    volume_steinerSymm hK'conv hK'c,
    ← hmp.measure_preimage hK'c.isClosed.measurableSet.nullMeasurableSet, hpreK]

/-- Translation by a vector orthogonal to `u` commutes with `bodySteinerSymmDir hu`. -/
theorem bodySteinerSymmDir_translate_orth {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E)
    {v : E} (hv : ⟪v, u⟫ = 0) :
    bodySteinerSymmDir hu (K + bodySingleton v) = bodySteinerSymmDir hu K + bodySingleton v := by
  let vH : orthoHyperplane u := ⟨v, mem_orthoHyperplane_iff.mpr hv⟩
  have hsplit_v : orthoSplitProd hu v = (0, vH) := by
    ext
    · rw [orthoSplitProd_apply]; exact hv
    · simp only [orthoSplitProd_apply, vH, hv, zero_smul, sub_zero]
  have hfib_shift : ∀ y : orthoHyperplane u,
      steinerFiber (orthoSplitProd hu '' ((K + bodySingleton v : ConvexBody E) : Set E)) y =
        steinerFiber (orthoSplitProd hu '' (K : Set E)) (y - vH) := fun y => by
    ext t
    simp only [steinerFiber, mem_ofPred_eq, mem_image, ConvexBody.coe_add, coe_bodySingleton,
      Set.mem_add, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, z, hzv, rfl⟩, htx⟩
      rw [hzv] at htx
      refine ⟨x, hx, ?_⟩
      rw [map_add, hsplit_v, Prod.mk_add_mk, add_zero] at htx
      have h1 := congrArg Prod.fst htx
      have h2 := congrArg Prod.snd htx
      dsimp only at h1 h2
      exact Prod.ext h1 (eq_sub_of_add_eq h2)
    · rintro ⟨x, hx, htx⟩
      refine ⟨x + v, ⟨x, hx, v, rfl, rfl⟩, ?_⟩
      rw [map_add, hsplit_v, htx, Prod.mk_add_mk, add_zero, sub_add_cancel]
  apply ConvexBody.ext
  ext x
  rw [ConvexBody.coe_add, coe_bodySingleton, coe_bodySteinerSymmDir, coe_bodySteinerSymmDir]
  simp only [Set.mem_add, mem_singleton_iff]
  constructor
  · intro hx
    refine ⟨x - v, ?_, v, rfl, sub_add_cancel x v⟩
    rw [mem_steinerSymmDir_iff] at hx ⊢
    have hxv : orthoSplitProd hu (x - v) =
      ((orthoSplitProd hu x).1, (orthoSplitProd hu x).2 - vH) := by
      rw [map_sub, hsplit_v, Prod.mk_sub_mk, sub_zero]
    rw [hxv]
    have hfib := hfib_shift (orthoSplitProd hu x).2
    simpa only [steinerSymm, mem_ofPred_eq, steinerUpper, steinerLower, hfib] using hx
  · rintro ⟨w, hw, z, hzv, rfl⟩
    rw [hzv]
    rw [mem_steinerSymmDir_iff] at hw ⊢
    have hwv : orthoSplitProd hu (w + v) =
      ((orthoSplitProd hu w).1, (orthoSplitProd hu w).2 + vH) := by
      rw [map_add, hsplit_v, Prod.mk_add_mk, add_zero]
    rw [hwv]
    have hfib := hfib_shift ((orthoSplitProd hu w).2 + vH)
    rw [add_sub_cancel_right] at hfib
    simpa only [steinerSymm, mem_ofPred_eq, steinerUpper, steinerLower, hfib] using hw

end SteinerDir

/-! ### 2. Second Moment Functional and Strict Decrease under Steiner Symmetrization -/

section SecondMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **second moment** (moment of inertia) of a convex body `K`: `∫ x in K, ‖x‖²`. -/
@[expose]
noncomputable def secondMoment (K : ConvexBody E) : ℝ :=
  ∫ x in (K : Set E), ‖x‖ ^ 2

/-- Hausdorff continuity of `secondMoment` on `ConvexBody E`. -/
theorem continuous_secondMoment : Continuous (secondMoment (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro K
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨R₀, hKR₀⟩ := K.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hR2_pos : 0 < R ^ 2 := by positivity
  have hsymm := Metric.tendsto_nhds.mp (tendsto_symmDiffVolReal_self (volume : Measure E) K)
    (ε / R ^ 2) (div_pos hε hR2_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hsymm
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun L hLK => ?_⟩
  have hLK1 : dist L K < 1 := hLK.trans_le (min_le_right _ _)
  have hLR : (L : Set E) ⊆ closedBall (0 : E) R := fun x hxL => by
    obtain ⟨y, hyK, hxy⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    have hdist_xy : dist x y ≤ dist L K := by
      rw [← hxy]
      exact (Metric.infDist_le_hausdorffDist_of_mem hxL ConvexBody.hausdorffEDist_ne_top).trans
        (by rw [ConvexBody.hausdorffDist_coe])
    have hyR₀ : ‖y‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hKR₀ hyK
    have hxy' : ‖x - y‖ < 1 := by simpa [dist_eq_norm] using hdist_xy.trans_lt hLK1
    rw [mem_closedBall_zero_iff]
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
    have : R₀ ≤ max R₀ 0 := le_max_left _ _
    dsimp only [R]; linarith
  have hKR : (K : Set E) ⊆ closedBall (0 : E) R :=
    hKR₀.trans (closedBall_subset_closedBall (by dsimp only [R]; linarith [le_max_left R₀ 0]))
  have hint_fn : ∀ A : ConvexBody E,
      Integrable ((A : Set E).indicator fun x : E => ‖x‖ ^ 2) volume := fun A =>
    (integrable_indicator_iff A.isClosed.measurableSet).mpr
      ((continuous_norm.pow 2).continuousOn.integrableOn_compact A.isCompact)
  have hdiff_eq : secondMoment L - secondMoment K =
      ∫ x : E, ((L : Set E).indicator (fun y => ‖y‖ ^ 2) x -
        (K : Set E).indicator (fun y => ‖y‖ ^ 2) x) := by
    rw [secondMoment, secondMoment, ← integral_indicator L.isClosed.measurableSet,
      ← integral_indicator K.isClosed.measurableSet, ← integral_sub (hint_fn L) (hint_fn K)]
  have hpt_le : ∀ x : E,
      |(L : Set E).indicator (fun y => ‖y‖ ^ 2) x - (K : Set E).indicator (fun y => ‖y‖ ^ 2) x| ≤
        (symmDiff (K : Set E) (L : Set E)).indicator (fun _ => R ^ 2) x := fun x => by
    by_cases hxL : x ∈ (L : Set E) <;> by_cases hxK : x ∈ (K : Set E)
    · simp [indicator_of_mem hxL, indicator_of_mem hxK,
        indicator_of_notMem (show x ∉ symmDiff (K : Set E) (L : Set E) by simp [symmDiff, hxK,
          hxL])]
    · have hxS : x ∈ symmDiff (K : Set E) (L : Set E) := Or.inr ⟨hxL, hxK⟩
      rw [indicator_of_mem hxL, indicator_of_notMem hxK, indicator_of_mem hxS, sub_zero,
        abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp (hLR hxL)) 2
    · have hxS : x ∈ symmDiff (K : Set E) (L : Set E) := Or.inl ⟨hxK, hxL⟩
      rw [indicator_of_notMem hxL, indicator_of_mem hxK, indicator_of_mem hxS, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp (hKR hxK)) 2
    · simp [indicator_of_notMem hxL, indicator_of_notMem hxK,
        indicator_of_notMem (show x ∉ symmDiff (K : Set E) (L : Set E) by simp [symmDiff, hxK,
          hxL])]
  have hSD_meas : MeasurableSet (symmDiff (K : Set E) (L : Set E)) :=
    (K.isClosed.measurableSet.diff L.isClosed.measurableSet).union
      (L.isClosed.measurableSet.diff K.isClosed.measurableSet)
  have hSD_fin : volume (symmDiff (K : Set E) (L : Set E)) < ⊤ :=
    (measure_mono (symmDiff_subset_union)).trans_lt
      (K.isCompact.union L.isCompact).measure_lt_top
  have hint_rhs : Integrable ((symmDiff (K : Set E) (L : Set E)).indicator fun _ : E =>
    R ^ 2) volume :=
    (integrable_indicator_iff hSD_meas).mpr (integrableOn_const (C := R ^ 2) hSD_fin.ne)
  have hvol_lt : symmDiffVolReal (volume : Measure E) (K : Set E) (L : Set E) < ε / R ^ 2 := by
    have h1 := hδ (hLK.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (symmDiffVolReal_nonneg _ _ _)] at h1
  rw [Real.dist_eq, hdiff_eq]
  calc
    |∫ x : E, ((L : Set E).indicator (fun y => ‖y‖ ^ 2) x -
        (K : Set E).indicator (fun y => ‖y‖ ^ 2) x)|
      ≤ ∫ x : E, |(L : Set E).indicator (fun y => ‖y‖ ^ 2) x -
          (K : Set E).indicator (fun y => ‖y‖ ^ 2) x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : E, (symmDiff (K : Set E) (L : Set E)).indicator (fun _ => R ^ 2) x :=
        integral_mono ((hint_fn L).sub (hint_fn K)).abs hint_rhs hpt_le
    _ = R ^ 2 * symmDiffVolReal (volume : Measure E) (K : Set E) (L : Set E) := by
        rw [integral_indicator hSD_meas, setIntegral_const, smul_eq_mul, mul_comm]
        rfl
    _ < R ^ 2 * (ε / R ^ 2) := mul_lt_mul_of_pos_left hvol_lt hR2_pos
    _ = ε := mul_div_cancel₀ ε hR2_pos.ne'

/-- Exact 1D fiber identity:
`∫ t in Icc a b, t² - ∫ t in Icc (-(b-a)/2) ((b-a)/2), t² = (b - a) * ((a + b) / 2)²` . -/
private lemma integral_sq_Icc_sub_symm {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, t ^ 2) -
        (∫ t in Icc (-((b - a) / 2)) ((b - a) / 2), t ^ 2) =
      (b - a) * ((a + b) / 2) ^ 2 := by
  have hIcc_int : ∀ c d : ℝ, c ≤ d → ∫ t in Icc c d, t ^ 2 = (d ^ 3 - c ^ 3) / 3 :=
    fun c d hcd => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      integral_pow]
    norm_num
  have h1 := hIcc_int a b hab
  have h2 := hIcc_int (-((b - a) / 2)) ((b - a) / 2) (by linarith)
  rw [h1, h2]
  ring

/-- **Strict Decrease of Second Moment under Non-Trivial Steiner Symmetrization:**
if `K : ConvexBody E` has nonempty interior and is not symmetric across `u⊥`, then
`secondMoment (bodySteinerSymmDir hu K) < secondMoment K`. -/
theorem secondMoment_bodySteinerSymmDir_lt {u : E} (hu : ‖u‖ = 1) {K : ConvexBody E}
    (hne : (interior (K : Set E)).Nonempty) (hnsym : reflectBody hu K ≠ K) :
    secondMoment (bodySteinerSymmDir hu K) < secondMoment K := by
  classical
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × H)) :=
    measurePreserving_orthoSplitProd hu
  have hemb : MeasurableEmbedding Φ := measurableEmbedding_orthoSplitProd hu
  let K' : Set (ℝ × H) := Φ '' (K : Set E)
  let S' : Set (ℝ × H) := steinerSymm K'
  have hK'c : IsCompact K' := K.isCompact.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := K.convex.linear_image Φ.toLinearMap
  have hS'c : IsCompact S' := isCompact_steinerSymm hK'c
  -- Rewrite both second moments as integrals on `ℝ × H`.
  have hsec_eq : ∀ (A : ConvexBody E),
      secondMoment A = ∫ p : ℝ × H,
        (Φ '' (A : Set E)).indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) p := by
    intro A
    rw [secondMoment, ← integral_indicator A.isClosed.measurableSet,
      ← hmp.integral_comp hemb]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hmem : x ∈ (A : Set E) ↔ Φ x ∈ Φ '' (A : Set E) :=
      ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => Φ.injective hzx ▸ hz⟩
    dsimp only
    by_cases hx : x ∈ (A : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx)]
      exact orthoSplitProd_norm_sq hu x
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]
  have hK_sec : secondMoment K = ∫ p : ℝ × H, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) p :=
    hsec_eq K
  have hS_sec : secondMoment (bodySteinerSymmDir hu K) =
      ∫ p : ℝ × H, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) p := by
    rw [hsec_eq (bodySteinerSymmDir hu K), coe_bodySteinerSymmDir, image_steinerSymmDir]
  have hint_K' : Integrable (K'.indicator fun q : ℝ × H => q.1 ^ 2 + ‖q.2‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure H)) := by
    have hcont : Continuous (fun q : ℝ × H => q.1 ^ 2 + ‖q.2‖ ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK'c.isClosed.measurableSet).mpr
      (hcont.continuousOn.integrableOn_compact hK'c)
  have hint_S' : Integrable (S'.indicator fun q : ℝ × H => q.1 ^ 2 + ‖q.2‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure H)) := by
    have hcont : Continuous (fun q : ℝ × H => q.1 ^ 2 + ‖q.2‖ ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hS'c.isClosed.measurableSet).mpr
      (hcont.continuousOn.integrableOn_compact hS'c)
  -- Apply Fubini (`integral_prod_symm`) to compute the difference fiber by fiber.
  have hdiff_fib : secondMoment K - secondMoment (bodySteinerSymmDir hu K) =
      ∫ y : H, ((∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
        (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y))) := by
    rw [hK_sec, hS_sec, Measure.volume_eq_prod,
      integral_prod_symm _ hint_K', integral_prod_symm _ hint_S',
      ← integral_sub hint_K'.integral_prod_right hint_S'.integral_prod_right]
  -- Evaluate each fiber difference explicitly: `(b - a) * ((a + b) / 2)²` when nonempty, `0` when
  -- empty.
  have hfib_val : ∀ y : H,
      (∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
        (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) =
      if (steinerFiber K' y).Nonempty then
        (steinerUpper K' y - steinerLower K' y) *
          ((steinerLower K' y + steinerUpper K' y) / 2) ^ 2
      else 0 := fun y => by
    by_cases hne_y : (steinerFiber K' y).Nonempty
    · simp only [hne_y, ite_true]
      set a := steinerLower K' y
      set b := steinerUpper K' y
      have hfc := isCompact_steinerFiber hK'c y
      have hab : a ≤ b := csInf_le hfc.bddBelow (hfc.sSup_mem hne_y)
      have hfibK := steinerFiber_eq_Icc hK'conv hK'c hne_y
      have hfibS : {t : ℝ | (t, y) ∈ S'} = Icc (-((b - a) / 2)) ((b - a) / 2) := by
        ext t; simp [S', steinerSymm, hne_y, a, b, abs_le]
      have h1 : (∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) =
          (∫ t in Icc a b, t ^ 2) + (b - a) * ‖y‖ ^ 2 := by
        have hind : (fun t : ℝ => K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) =
            (Icc a b).indicator (fun t : ℝ => t ^ 2 + ‖y‖ ^ 2) := by
          ext t
          have ht : (t, y) ∈ K' ↔ t ∈ Icc a b := by
            change t ∈ steinerFiber K' y ↔ _; rw [hfibK]
          by_cases h : (t, y) ∈ K'
          · rw [indicator_of_mem h, indicator_of_mem (ht.mp h)]
          · rw [indicator_of_notMem h, indicator_of_notMem (mt ht.mpr h)]
        rw [hind, integral_indicator measurableSet_Icc,
          integral_add ((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (by simp)),
          setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
      have h2 : (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) =
          (∫ t in Icc (-((b - a) / 2)) ((b - a) / 2), t ^ 2) + (b - a) * ‖y‖ ^ 2 := by
        have hind : (fun t : ℝ => S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) =
            (Icc (-((b - a) / 2)) ((b - a) / 2)).indicator (fun t : ℝ => t ^ 2 + ‖y‖ ^ 2) := by
          ext t
          have ht : (t, y) ∈ S' ↔ t ∈ Icc (-((b - a) / 2)) ((b - a) / 2) := by
            have := Set.ext_iff.mp hfibS t; simpa using this
          by_cases h : (t, y) ∈ S'
          · rw [indicator_of_mem h, indicator_of_mem (ht.mp h)]
          · rw [indicator_of_notMem h, indicator_of_notMem (mt ht.mpr h)]
        rw [hind, integral_indicator measurableSet_Icc,
          integral_add ((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (by simp)),
          setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        congr 1; ring
      rw [h1, h2]
      linarith [integral_sq_Icc_sub_symm hab]
    · simp only [hne_y, ite_false]
      have h1 : ∀ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y) = 0 := fun t =>
        indicator_of_notMem (s := K') (fun h => hne_y ⟨t, h⟩) _
      have h2 : ∀ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y) = 0 := fun t =>
        indicator_of_notMem (s := S') (fun h => hne_y h.1) _
      simp only [h1, h2, integral_zero, sub_self]
  have hfib_nn : ∀ y : H,
      0 ≤ (∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
        (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) := fun y => by
    rw [hfib_val y]
    split_ifs with hne_y
    · have hfc := isCompact_steinerFiber hK'c y
      have hab : steinerLower K' y ≤ steinerUpper K' y := csInf_le hfc.bddBelow (hfc.sSup_mem hne_y)
      exact mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
    · exact le_rfl
  -- Find a point `p' ∈ interior K` whose reflection lies outside `K`.
  have hexists_asym : ∃ p : E, p ∈ (K : Set E) ∧ reflectHyperplane hu p ∉ (K : Set E) := by
    by_contra hall
    push Not at hall
    apply hnsym
    apply ConvexBody.ext
    ext x
    rw [coe_reflectBody]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hall z hz
    · intro hx
      exact ⟨reflectHyperplane hu x, hall x hx, reflectHyperplane_involutive hu x⟩
  obtain ⟨p, hpK, hpr⟩ := hexists_asym
  obtain ⟨q, hq_int⟩ := hne
  have htend : Tendsto (fun ε : ℝ => reflectHyperplane hu (p + ε • (q - p))) (𝓝 0)
      (𝓝 (reflectHyperplane hu p)) := by
    have h1 : Tendsto (fun ε : ℝ => p + ε • (q - p)) (𝓝 0) (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).add
        ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (q - p))
    exact (reflectHyperplane hu).continuous.continuousAt.tendsto.comp h1
  have hev_out : ∀ᶠ ε : ℝ in 𝓝 0, reflectHyperplane hu (p + ε • (q - p)) ∈ (K : Set E)ᶜ :=
    htend.eventually (K.isClosed.isOpen_compl.mem_nhds hpr)
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev_out
  set ε₀ : ℝ := min (η / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hη_pos) (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set p' : E := p + ε₀ • (q - p)
  have hp'_int : p' ∈ interior (K : Set E) :=
    K.convex.add_smul_sub_mem_interior hpK hq_int ⟨hε₀_pos, hε₀_lt1.le⟩
  have hp'_out : reflectHyperplane hu p' ∉ (K : Set E) := by
    have hdist : dist ε₀ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη_pos)
    exact hη hdist
  obtain ⟨δ₁, hδ₁_pos, hball_in⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp'_int)
  obtain ⟨δ₂, hδ₂_pos, hball_out⟩ := Metric.mem_nhds_iff.mp
    (K.isClosed.isOpen_compl.mem_nhds hp'_out)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hbin : ball p' δ ⊆ (K : Set E) := (ball_subset_ball (min_le_left _ _)).trans hball_in
  have hbout : ball (reflectHyperplane hu p') δ ⊆ (K : Set E)ᶜ :=
    (ball_subset_ball (min_le_right _ _)).trans hball_out
  set t₀ : ℝ := (Φ p').1
  set y₀ : H := (Φ p').2
  -- Show that on the open ball `ball y₀ (δ / 2)` in `H`, the fiber difference is ≥ `δ³ / 64`.
  have hlower_on_ball : ∀ y ∈ ball y₀ (δ / 2),
      δ ^ 3 / 64 ≤ (∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
        (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) := fun y hy => by
    have hy_lt : ‖y - y₀‖ < δ / 2 := by simpa [dist_eq_norm] using mem_ball.mp hy
    have hmem_in : ∀ t : ℝ, |t - t₀| ≤ δ / 2 → (t, y) ∈ K' := fun t ht => by
      refine ⟨Φ.symm (t, y), hbin ?_, Φ.apply_symm_apply _⟩
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖Φ.symm (t, y) - p'‖ ^ 2 < δ ^ 2 := by
        rw [orthoSplitProd_norm_sq hu (Φ.symm (t, y) - p')]
        have hsub : Φ (Φ.symm (t, y) - p') = (t - t₀, y - y₀) := by
          rw [map_sub, Φ.apply_symm_apply]; rfl
        rw [hsub]
        have h1 : (t - t₀) ^ 2 ≤ (δ / 2) ^ 2 := by
          rw [← sq_abs (t - t₀)]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
        have h2 : ‖y - y₀‖ ^ 2 < (δ / 2) ^ 2 :=
          pow_lt_pow_left₀ hy_lt (norm_nonneg _) two_ne_zero
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
    have hmem_out : (-t₀, y) ∉ K' := by
      rintro ⟨z, hzK, hzp⟩
      have hz_eq : z = Φ.symm (-t₀, y) := by rw [← hzp, Φ.symm_apply_apply]
      have hdist_lt : ‖z - reflectHyperplane hu p'‖ < δ := by
        have hsq : ‖z - reflectHyperplane hu p'‖ ^ 2 < δ ^ 2 := by
          rw [orthoSplitProd_norm_sq hu (z - reflectHyperplane hu p')]
          have hsub : Φ (z - reflectHyperplane hu p') = (0, y - y₀) := by
            rw [map_sub, hzp, orthoSplitProd_reflectHyperplane]
            ext
            · change -t₀ - (-t₀) = 0; ring
            · rfl
          rw [hsub]
          have h2 : ‖y - y₀‖ ^ 2 < (δ / 2) ^ 2 :=
            pow_lt_pow_left₀ hy_lt (norm_nonneg _) two_ne_zero
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
      exact hbout (by simpa [mem_ball, dist_eq_norm] using hdist_lt) hzK
    have ht_lo_mem : t₀ - δ / 2 ∈ steinerFiber K' y := hmem_in (t₀ - δ / 2) (by
      rw [show t₀ - δ / 2 - t₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ_pos)])
    have ht_hi_mem : t₀ + δ / 2 ∈ steinerFiber K' y := hmem_in (t₀ + δ / 2) (by
      rw [show t₀ + δ / 2 - t₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)])
    have hne_y : (steinerFiber K' y).Nonempty := ⟨t₀ - δ / 2, ht_lo_mem⟩
    have hfc := isCompact_steinerFiber hK'c y
    set a := steinerLower K' y
    set b := steinerUpper K' y
    have ha_le : a ≤ t₀ - δ / 2 := csInf_le hfc.bddBelow ht_lo_mem
    have hb_ge : t₀ + δ / 2 ≤ b := le_csSup hfc.bddAbove ht_hi_mem
    have hlen_ge : δ ≤ b - a := by linarith
    have hnot_Icc : -t₀ ∉ Icc a b := by
      rw [← steinerFiber_eq_Icc hK'conv hK'c hne_y]
      exact hmem_out
    have hsum_abs : δ / 2 ≤ |a + b| := by
      rcases le_or_gt 0 t₀ with ht0 | ht0
      · have ha_gt : -t₀ < a := by
          by_contra hle; push Not at hle
          exact hnot_Icc ⟨hle, by linarith⟩
        rw [abs_of_pos (by linarith : 0 < a + b)]; linarith
      · have hb_lt : b < -t₀ := by
          by_contra hle; push Not at hle
          exact hnot_Icc ⟨by linarith, hle⟩
        rw [abs_of_neg (by linarith : a + b < 0)]; linarith
    simp only [hfib_val y, hne_y, ite_true]
    have hsq_ge : (δ / 4) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
      rw [← sq_abs ((a + b) / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      δ ^ 3 / 64 ≤ δ * (δ / 4) ^ 2 := by nlinarith
      _ ≤ (b - a) * ((a + b) / 2) ^ 2 :=
          mul_le_mul hlen_ge hsq_ge (sq_nonneg _) (by linarith)
  -- Integrate the positive lower bound over `ball y₀ (δ / 2)`.
  have hball_pos : 0 < volume.real (ball y₀ (δ / 2)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨isOpen_ball.measure_pos volume ⟨y₀, mem_ball_self (half_pos hδ_pos)⟩,
      (measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall y₀ (δ / 2)).measure_lt_top⟩
  have hint_diff := hint_K'.integral_prod_right.sub hint_S'.integral_prod_right
  have hpos_diff : 0 < secondMoment K - secondMoment (bodySteinerSymmDir hu K) := by
    rw [hdiff_fib]
    calc
      0 < volume.real (ball y₀ (δ / 2)) * (δ ^ 3 / 64) := mul_pos hball_pos (by positivity)
      _ = ∫ _y in ball y₀ (δ / 2), (δ ^ 3 / 64) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in ball y₀ (δ / 2),
            ((∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
              (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y))) :=
          setIntegral_mono_on (integrableOn_const
            ((measure_mono ball_subset_closedBall).trans_lt
              (isCompact_closedBall y₀ (δ / 2)).measure_lt_top).ne)
            hint_diff.integrableOn isOpen_ball.measurableSet hlower_on_ball
      _ ≤ ∫ y : H,
            ((∫ t : ℝ, K'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y)) -
              (∫ t : ℝ, S'.indicator (fun q => q.1 ^ 2 + ‖q.2‖ ^ 2) (t, y))) :=
          setIntegral_le_integral hint_diff (ae_of_all _ hfib_nn)
  linarith

end SecondMoment

end

end ConvexGeom
