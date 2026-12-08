/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.OriginSymmetric
public import ConvexGeom.Util.LinearAlgebra
public import ConvexGeom.Util.Measure
public import ConvexGeom.Volume.BrunnConcavity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Orthogonal Hyperplane-Slice Volume Profile

This module provides a reusable interface for the 1-dimensional slice-volume profile
`sliceProfile hu S t = volume.real (slice (orthoSplitProd hu '' S) t)` of a compact (or compact
convex) set `S ⊆ E` along a unit vector `u : E` (`‖u‖ = 1`).

## Main definitions

* `ConvexGeom.sliceProfile`: `(d - 1)`-dimensional Lebesgue volume of the orthogonal hyperplane
  slice `{y ∈ u⊥ | t • u + y ∈ S}`.

## Main statements

* `ConvexGeom.finrank_orthoHyperplane_add_one`: `finrank ℝ (orthoHyperplane u) + 1 = finrank ℝ E`.
* `ConvexGeom.integrable_continuous_mul_sliceProfile`,
  `ConvexGeom.integral_continuous_mul_sliceProfile`: Fubini integration against continuous weights
  `∫ t, φ t * sliceProfile hu S t = ∫ x in S, φ ⟪x, u⟫`, with corollaries for total volume,
  first moment, and second moment.
* `ConvexGeom.setIntegral_sliceProfile`:
  `∫ t in I, sliceProfile hu S t = volume.real {x ∈ S | ⟪x, u⟫ ∈ I}` for measurable `I : Set ℝ`.
* `ConvexGeom.exists_support_Icc_sliceProfile`, `ConvexGeom.sliceProfile_bounds_of_ball_subset`:
  compact-interval support `[a, b]` and strict positivity at `0` when `ball 0 ρ ⊆ S`.
* `ConvexGeom.sliceProfile_logConcave`, `ConvexGeom.concaveOn_sliceProfile_rpow`: log-concavity
  and Brunn `1 / (d - 1)`-concavity of `sliceProfile hu S`.
* `ConvexGeom.sliceProfile_neg_of_isOriginSymmetric`: evenness for origin-symmetric sets.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a unit vector `u : E`, `finrank ℝ (orthoHyperplane u) + 1 = finrank ℝ E`. -/
lemma finrank_orthoHyperplane_add_one {u : E} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (orthoHyperplane u) + 1 = Module.finrank ℝ E := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E)) = 1 :=
    finrank_span_singleton hu0
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set E))
  change Module.finrank ℝ (Submodule.span ℝ ({u} : Set E))ᗮ + 1 = Module.finrank ℝ E
  omega

/-- The `(d - 1)`-dimensional Lebesgue volume of the parallel slice of `S` at signed height `t`
along the unit vector `u`. -/
@[expose]
noncomputable def sliceProfile {u : E} (hu : ‖u‖ = 1) (S : Set E) (t : ℝ) : ℝ :=
  volume.real (slice (orthoSplitProd hu '' S) t)

lemma sliceProfile_nonneg {u : E} (hu : ‖u‖ = 1) (S : Set E) (t : ℝ) :
    0 ≤ sliceProfile hu S t :=
  measureReal_nonneg

/-- Helper: fiber integral of an indicator weighted by a function of the first coordinate. -/
private lemma fiber_integral_slice_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {K' : Set (ℝ × H)} (hK'c : IsCompact K') (φ : ℝ → ℝ) (t : ℝ) :
    (∫ y : H, K'.indicator (fun q : ℝ × H => φ q.1) (t, y)) =
      φ t * volume.real (slice K' t) := by
  have hind : (fun y : H => K'.indicator (fun q : ℝ × H => φ q.1) (t, y)) =
      (slice K' t).indicator (fun _ => φ t) := by
    ext y; by_cases hy : (t, y) ∈ K' <;> simp [slice, hy]
  rw [hind, integral_indicator (isCompact_slice hK'c t).isClosed.measurableSet,
    setIntegral_const, smul_eq_mul, mul_comm]

/-- For a compact set `S ⊆ E` and any continuous weight `φ : ℝ → ℝ`, `t ↦ φ t * sliceProfile hu S t`
is integrable on `ℝ`. -/
theorem integrable_continuous_mul_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t : ℝ => φ t * sliceProfile hu S t) volume := by
  set K' : Set (ℝ × orthoHyperplane u) := orthoSplitProd hu '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hprod : Integrable (K'.indicator (fun q : ℝ × orthoHyperplane u => φ q.1))
      ((volume : Measure ℝ).prod (volume : Measure (orthoHyperplane u))) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK'c.isClosed.measurableSet).mpr
      ((hφ.comp continuous_fst).continuousOn.integrableOn_compact hK'c)
  simpa only [sliceProfile, K', fiber_integral_slice_mul hK'c φ] using hprod.integral_prod_left

/-- For a compact set `S ⊆ E` and any continuous weight `φ : ℝ → ℝ`,
`∫ t, φ t * sliceProfile hu S t = ∫ x in S, φ ⟪x, u⟫`. -/
theorem integral_continuous_mul_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t : ℝ, φ t * sliceProfile hu S t = ∫ x in S, φ ⟪x, u⟫ := by
  let Φ := orthoSplitProd hu
  set K' : Set (ℝ × orthoHyperplane u) := Φ '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × orthoHyperplane u)) :=
    measurePreserving_orthoSplitProd hu
  have hemb : MeasurableEmbedding Φ := measurableEmbedding_orthoSplitProd hu
  have hprod : Integrable (K'.indicator (fun q : ℝ × orthoHyperplane u => φ q.1))
      ((volume : Measure ℝ).prod (volume : Measure (orthoHyperplane u))) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK'c.isClosed.measurableSet).mpr
      ((hφ.comp continuous_fst).continuousOn.integrableOn_compact hK'c)
  have h1 : ∫ t : ℝ, φ t * sliceProfile hu S t =
      ∫ p : ℝ × orthoHyperplane u, K'.indicator (fun q : ℝ × orthoHyperplane u => φ q.1) p := by
    rw [Measure.volume_eq_prod, integral_prod _ hprod]
    simp_rw [fiber_integral_slice_mul hK'c φ]
    rfl
  rw [h1, ← hmp.integral_comp hemb]
  have hcomp : (fun x : E => K'.indicator (fun q : ℝ × orthoHyperplane u => φ q.1) (Φ x)) =
      S.indicator (fun x => φ ⟪x, u⟫) := by
    ext x
    have hmem : Φ x ∈ K' ↔ x ∈ S :=
      ⟨fun ⟨z, hz, hzx⟩ => Φ.injective hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
    by_cases hx : x ∈ S
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, orthoSplitProd_apply]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  rw [hcomp, integral_indicator hSc.isClosed.measurableSet]

/-- The slice-volume profile of a compact set `S ⊆ E` is integrable on `ℝ`. -/
lemma integrable_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S) :
    Integrable (sliceProfile hu S) volume := by
  simpa using integrable_continuous_mul_sliceProfile hu hSc (φ := fun _ => (1 : ℝ)) continuous_const

/-- Fubini total volume: `∫ t, sliceProfile hu S t = volume.real S` for compact `S`. -/
theorem integral_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S) :
    ∫ t : ℝ, sliceProfile hu S t = volume.real S := by
  have h := integral_continuous_mul_sliceProfile hu hSc (φ := fun _ => (1 : ℝ)) continuous_const
  simpa [setIntegral_const] using h

/-- First moment of the slice-volume profile: `∫ t, t * sliceProfile hu S t = ∫ x in S, ⟪x, u⟫`. -/
theorem integral_id_mul_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S) :
    ∫ t : ℝ, t * sliceProfile hu S t = ∫ x in S, ⟪x, u⟫ :=
  integral_continuous_mul_sliceProfile hu hSc continuous_id

/-- Second moment of the slice-volume profile:
`∫ t, t ^ 2 * sliceProfile hu S t = ∫ x in S, ⟪x, u⟫ ^ 2`. -/
theorem integral_sq_mul_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S) :
    ∫ t : ℝ, t ^ 2 * sliceProfile hu S t = ∫ x in S, ⟪x, u⟫ ^ 2 :=
  integral_continuous_mul_sliceProfile hu hSc (continuous_pow 2)

/-- Set integral of the slice-volume profile over any measurable subset `I ⊆ ℝ`:
`∫ t in I, sliceProfile hu S t = volume.real {x ∈ S | ⟪x, u⟫ ∈ I}`. -/
theorem setIntegral_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E} (hSc : IsCompact S)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ t in I, sliceProfile hu S t = volume.real {x ∈ S | ⟪x, u⟫ ∈ I} := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  set K' : Set (ℝ × H) := Φ '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  set A' : Set (ℝ × H) := K' ∩ {q : ℝ × H | q.1 ∈ I}
  have hA'm : MeasurableSet A' := hK'm.inter (hI.preimage measurable_fst)
  have hprod : Integrable (A'.indicator (fun _ : ℝ × H => (1 : ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure H)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hA'm).mpr
      ((continuous_const.continuousOn.integrableOn_compact hK'c).mono_set inter_subset_left)
  have hfib : ∀ t : ℝ, (∫ y : H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y)) =
      I.indicator (sliceProfile hu S) t := fun t => by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      have heq : (fun y : H => A'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y)) =
          fun y : H => K'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y) := by
        ext y
        have hmem : (t, y) ∈ A' ↔ (t, y) ∈ K' := by simp [A', ht]
        by_cases hy : (t, y) ∈ K'
        · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy]
      rw [heq, fiber_integral_slice_mul hK'c (fun _ => (1 : ℝ)) t, one_mul]
      rfl
    · rw [indicator_of_notMem ht]
      have h0 : ∀ y : H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y) = 0 := fun y =>
        indicator_of_notMem (fun (hm : (t, y) ∈ A') => ht hm.2) _
      simp [h0]
  have h1 : ∫ t in I, sliceProfile hu S t =
      ∫ p : ℝ × H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) p := by
    rw [← integral_indicator hI, Measure.volume_eq_prod, integral_prod _ hprod]
    simp_rw [hfib]
  rw [h1, integral_indicator hA'm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hpre : Φ ⁻¹' A' = {x ∈ S | ⟪x, u⟫ ∈ I} := by
    ext x
    simp only [mem_preimage, A', mem_inter_iff, mem_ofPred_eq, K']
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hxI⟩
      have hxz : z = x := Φ.injective hzx
      refine ⟨hxz ▸ hz, ?_⟩
      change (Φ x).1 ∈ I at hxI
      rwa [orthoSplitProd_apply] at hxI
    · rintro ⟨hxS, hxu⟩
      refine ⟨⟨x, hxS, rfl⟩, ?_⟩
      change (Φ x).1 ∈ I
      rwa [orthoSplitProd_apply]
  rw [← (measurePreserving_orthoSplitProd hu).measure_preimage hA'm.nullMeasurableSet, hpre]
  rfl

/-- For a nonempty compact convex set `S ⊆ E`, the projection of `orthoSplitProd hu '' S` onto `ℝ`
is a compact interval `Icc a b`, `(slice (orthoSplitProd hu '' S) t).Nonempty ↔ t ∈ Icc a b`, and
`sliceProfile hu S` vanishes outside `Icc a b`. -/
theorem exists_support_Icc_sliceProfile {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) (hSconv : Convex ℝ S) (hSne : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧
      Prod.fst '' (orthoSplitProd hu '' S) = Icc a b ∧
      (∀ t : ℝ, (slice (orthoSplitProd hu '' S) t).Nonempty ↔ t ∈ Icc a b) ∧
      (∀ t : ℝ, t ∉ Icc a b → sliceProfile hu S t = 0) := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  set K' : Set (ℝ × H) := Φ '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := hSconv.linear_image Φ.toLinearMap
  have hK'ne : K'.Nonempty := hSne.image Φ
  set P : Set ℝ := Prod.fst '' K'
  have hPc : IsCompact P := hK'c.image continuous_fst
  have hPconv : Convex ℝ P := hK'conv.linear_image (LinearMap.fst ℝ ℝ H)
  have hPne : P.Nonempty := hK'ne.image Prod.fst
  have ha_mem : sInf P ∈ P := hPc.isClosed.csInf_mem hPne hPc.bddBelow
  have hb_mem : sSup P ∈ P := hPc.isClosed.csSup_mem hPne hPc.bddAbove
  have hP_eq : P = Icc (sInf P) (sSup P) :=
    Subset.antisymm
      (fun _ ht => ⟨csInf_le hPc.bddBelow ht, le_csSup hPc.bddAbove ht⟩)
      (hPconv.ordConnected.out ha_mem hb_mem)
  refine ⟨sInf P, sSup P, csInf_le hPc.bddBelow hb_mem, hP_eq, ?_, ?_⟩
  · intro t
    rw [← hP_eq]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨(t, y), hy, rfl⟩
    · rintro ⟨⟨t', y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  · intro t ht
    have hemp : slice K' t = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact ht (hP_eq ▸ ⟨(t, y), hy, rfl⟩)
    change volume.real (slice K' t) = 0
    simp [hemp]

/-- If `ball 0 ρ ⊆ S` (`0 < ρ`) and the projection of `orthoSplitProd hu '' S` is `Icc a b`, then
`a < 0`, `0 < b`, and `0 < sliceProfile hu S 0`. -/
theorem sliceProfile_bounds_of_ball_subset {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) {ρ a b : ℝ} (hρ : 0 < ρ) (hball : ball (0 : E) ρ ⊆ S)
    (hP : Prod.fst '' (orthoSplitProd hu '' S) = Icc a b) :
    a < 0 ∧ 0 < b ∧ 0 < sliceProfile hu S 0 := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  set K' : Set (ℝ × H) := Φ '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hmem_half : ∀ s : ℝ, |s| < ρ → s ∈ Icc a b := fun s hs => by
    have hsu : s • u ∈ S := hball (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu, mul_one]; exact hs)
    rw [← hP]
    refine ⟨Φ (s • u), ⟨s • u, hsu, rfl⟩, ?_⟩
    rw [show (Φ (s • u)).1 = ⟪s • u, u⟫ from by simp only [Φ, orthoSplitProd_apply],
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have ha_neg : a < 0 := by
    have hmem := hmem_half (-(ρ / 2)) (by
      rw [abs_neg, abs_of_pos (half_pos hρ)]; exact half_lt_self hρ)
    linarith [hmem.1]
  have hb_pos : 0 < b := by
    have hmem := hmem_half (ρ / 2) (by
      rw [abs_of_pos (half_pos hρ)]; exact half_lt_self hρ)
    linarith [hmem.2]
  have hf0_pos : 0 < sliceProfile hu S 0 := by
    have hball_H : ball (0 : H) ρ ⊆ slice K' 0 := fun y hy => by
      have hyE : (y : E) ∈ S := hball (by simpa [mem_ball_zero_iff] using hy)
      refine ⟨(y : E), hyE, ?_⟩
      apply Φ.symm.injective
      rw [Φ.symm_apply_apply, orthoSplitProd_symm_apply, zero_smul, zero_add]
    have hpos : 0 < volume (slice K' 0) :=
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hρ⟩).trans_le (measure_mono hball_H)
    exact ENNReal.toReal_pos hpos.ne' (isCompact_slice hK'c 0).measure_lt_top.ne
  exact ⟨ha_neg, hb_pos, hf0_pos⟩

/-- Log-concavity of the slice-volume profile for a compact convex set `S ⊆ E`. -/
theorem sliceProfile_logConcave {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) (hSconv : Convex ℝ S) (x y : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    sliceProfile hu S x ^ (1 - θ) * sliceProfile hu S y ^ θ ≤
      sliceProfile hu S ((1 - θ) * x + θ * y) := by
  let Φ := orthoSplitProd hu
  set K' : Set (ℝ × orthoHyperplane u) := Φ '' S
  have hK'c : IsCompact K' := hSc.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := hSconv.linear_image Φ.toLinearMap
  have hlc := logConcave_sections hK'conv hK'c x y hθ0 hθ1
  have hfin : volume (slice K' ((1 - θ) * x + θ * y)) ≠ ⊤ :=
    (isCompact_slice hK'c _).measure_lt_top.ne
  have hto := ENNReal.toReal_mono hfin hlc
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto

/-- **Brunn `1 / (d - 1)`-Concavity of the Slice-Volume Profile** on its support interval `Icc a b`
when `2 ≤ finrank ℝ E`. -/
theorem concaveOn_sliceProfile_rpow {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hSc : IsCompact S) (hSconv : Convex ℝ S) (hd2 : 2 ≤ Module.finrank ℝ E)
    {a b : ℝ} (hsupp : ∀ t : ℝ, (slice (orthoSplitProd hu '' S) t).Nonempty ↔ t ∈ Icc a b) :
    ConcaveOn ℝ (Icc a b)
      (fun t => sliceProfile hu S t ^ (1 / (Module.finrank ℝ (orthoHyperplane u) : ℝ))) := by
  have hfinH := finrank_orthoHyperplane_add_one hu
  have : Nontrivial (orthoHyperplane u) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (orthoHyperplane u))
  have hK'conv : Convex ℝ (orthoSplitProd hu '' S) :=
    hSconv.linear_image (orthoSplitProd hu).toLinearMap
  have h := concaveOn_volume_slice_rpow hK'conv (hSc.image (continuous_orthoSplitProd hu))
  have hset : {t : ℝ | (slice (orthoSplitProd hu '' S) t).Nonempty} = Icc a b := by
    ext t; exact hsupp t
  simpa only [hset, sliceProfile, Measure.real] using h

/-- For an origin-symmetric set `S ⊆ E`, `sliceProfile hu S` is even. -/
theorem sliceProfile_neg_of_isOriginSymmetric {u : E} (hu : ‖u‖ = 1) {S : Set E}
    (hsym : IsOriginSymmetric S) (t : ℝ) :
    sliceProfile hu S (-t) = sliceProfile hu S t := by
  have hneg_slice : slice (orthoSplitProd hu '' S) (-t) =
      -(slice (orthoSplitProd hu '' S) t) := by
    ext y
    simp only [slice, Set.mem_neg, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxS, hxy⟩
      refine ⟨-x, hsym x hxS, ?_⟩
      rw [map_neg, hxy]; ext <;> simp
    · rintro ⟨x, hxS, hxy⟩
      refine ⟨-x, hsym x hxS, ?_⟩
      rw [map_neg, hxy]; ext <;> simp
  unfold sliceProfile
  rw [hneg_slice, Measure.real, Measure.real, Measure.measure_neg]

end

end ConvexGeom
