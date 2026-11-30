/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.MahlerVolume
public import ConvexGeom.Volume.DirectionalSteiner
public import ConvexGeom.Spherical.Integration
public import ConvexGeom.Volume.Continuity

import ConvexGeom.Metric.Projection
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Santaló Point, Polar Volume Convexity, and Half-Space Polar Volumes

This module establishes convexity of the polar volume functional `z ↦ volume.real ((K - z)°)` on
`interior K`, existence of the Santaló point, origin-symmetric Santaló point characterization,
upper semicontinuity of `santaloMahlerVolume`, and continuity/growth properties of half-space
polar volumes needed for Meyer–Pajor balancing.

## Main definitions

* `ConvexGeom.polarVolAt`: polar volume functional `z ↦ volume.real (polarBody ((· - z) '' K))`.

## Main statements

* `ConvexGeom.convexOn_polarVolAt`: convexity of `polarVolAt K` on `interior K`.
* `ConvexGeom.exists_santaloPoint`: existence of a Santaló point in `interior K`.
* `ConvexGeom.mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric`: the origin is a Santaló
  point of every origin-symmetric convex body.
* `ConvexGeom.upperSemicontinuousOn_santaloMahlerVolume`: upper semicontinuity of the Santaló
  Mahler volume on bodies with nonempty interior.
* `ConvexGeom.polarBody_cone_volumeReal`, `ConvexGeom.continuousOn_polarBody_cone_volumeReal`,
  `ConvexGeom.exists_polar_halfVol_ge_of_dir`: polar-cone and half-space polar volume formulas.

## References

* [M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*][meyerpajor1990].
* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 2 & 5.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014].
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 1. Polar Volume Convexity, Santaló Point, and Upper Semicontinuity -/

section SantaloPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real volume of the polar body of `K` recentered at `z`:
`polarVolAt K z = volume.real (polarBody ((· - z) '' K))`. -/
@[expose]
noncomputable def polarVolAt (K : ConvexBody E) (z : E) : ℝ :=
  volume.real (polarBody ((fun x : E => x - z) '' (K : Set E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: `(K + bodySingleton (-z) : Set E) = (· - z) '' K`. -/
lemma coe_translate_neg (K : ConvexBody E) (z : E) :
    ((K + bodySingleton (-z) : ConvexBody E) : Set E) = (fun x : E => x - z) '' (K : Set E) := by
  ext y
  rw [ConvexBody.coe_add, coe_bodySingleton]
  simp only [Set.mem_add, mem_singleton_iff, mem_image]
  constructor
  · rintro ⟨x, hx, _, rfl, rfl⟩; exact ⟨x, hx, by abel⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, -z, rfl, by abel⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: `z ∈ interior K ↔ 0 ∈ interior ((· - z) '' K)`. -/
lemma zero_mem_interior_translate_neg {S : Set E} {z : E} (hz : z ∈ interior S) :
    (0 : E) ∈ interior ((fun x : E => x - z) '' S) := by
  let e : E ≃ₜ E := Homeomorph.addRight (-z)
  have himg : (fun x : E => x - z) '' S = e '' S := by ext y; simp [e, sub_eq_add_neg]
  rw [himg, ← e.image_interior]
  exact ⟨z, hz, by simp [e]⟩

/-- Polar-coordinate integral formula for `polarVolAt K z` when `z ∈ interior K`. -/
theorem polarVolAt_eq_integral [Nontrivial E] (K : ConvexBody E) {z : E}
    (hz : z ∈ interior (K : Set E)) :
    polarVolAt K z = volume.real (closedBall (0 : E) 1) *
      ∫ u : sphere (0 : E) 1,
        (supportFn K u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E
        ∂(sphereProb (volume : Measure E)) := by
  let Kz : ConvexBody E := K + bodySingleton (-z)
  have hKz_coe : (Kz : Set E) = (fun x : E => x - z) '' (K : Set E) := coe_translate_neg K z
  have h0z : (0 : E) ∈ interior (Kz : Set E) := hKz_coe ▸ zero_mem_interior_translate_neg hz
  have hpol := addHaar_real_polarBody_eq_integral_supportFn_inv_pow (volume : Measure E) Kz h0z
  rw [polarVolAt, ← hKz_coe, hpol]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hsup : supportFn Kz u.1 = supportFn K u.1 - ⟪z, u.1⟫ := by
    rw [show Kz = K + bodySingleton (-z) from rfl, supportFn_minkowski_add, supportFn_bodySingleton,
      inner_neg_left, sub_eq_add_neg]
  dsimp only
  rw [hsup]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `z ∈ interior K` and `u ∈ sphere 0 1`, `supportFn K u - ⟪z, u⟫ > 0`. -/
lemma supportFn_sub_inner_pos (K : ConvexBody E) {z : E} (hz : z ∈ interior (K : Set E))
    {u : E} (hu : ‖u‖ = 1) : 0 < supportFn K u - ⟪z, u⟫ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hmem : z + (r / 2) • u ∈ (K : Set E) := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hu, mul_one]
    exact half_lt_self hr)
  have h1 := inner_le_supportFn hmem u
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
    one_pow, mul_one] at h1
  linarith

/-- **Convexity of Polar Volume:** `z ↦ volume.real ((K - z)°)` is convex on `interior K`. -/
theorem convexOn_polarVolAt [Nontrivial E] (K : ConvexBody E) :
    ConvexOn ℝ (interior (K : Set E)) (polarVolAt K) := by
  refine ⟨K.convex.interior, fun z₁ hz₁ z₂ hz₂ a b ha hb hab => ?_⟩
  have hmid : a • z₁ + b • z₂ ∈ interior (K : Set E) := K.convex.interior hz₁ hz₂ ha hb hab
  rw [polarVolAt_eq_integral K hz₁, polarVolAt_eq_integral K hz₂, polarVolAt_eq_integral K hmid]
  have hint : ∀ z ∈ interior (K : Set E),
      Integrable (fun u : sphere (0 : E) 1 => (supportFn K u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E)
        (sphereProb (volume : Measure E)) := fun z hz => by
    have hcont : Continuous (fun u : sphere (0 : E) 1 =>
        (supportFn K u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E) :=
      ((((continuous_supportFn K).comp continuous_subtype_val).sub
        (continuous_const.inner continuous_subtype_val)).inv₀ fun u =>
          (supportFn_sub_inner_pos K hz (mem_sphere_zero_iff_norm.mp u.2)).ne').pow _
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ u : sphere (0 : E) 1,
      (supportFn K u.1 - ⟪a • z₁ + b • z₂, u.1⟫)⁻¹ ^ Module.finrank ℝ E ≤
        a * ((supportFn K u.1 - ⟪z₁, u.1⟫)⁻¹ ^ Module.finrank ℝ E) +
        b * ((supportFn K u.1 - ⟪z₂, u.1⟫)⁻¹ ^ Module.finrank ℝ E) := fun u => by
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hcomb : supportFn K u.1 - ⟪a • z₁ + b • z₂, u.1⟫ =
        a * (supportFn K u.1 - ⟪z₁, u.1⟫) + b * (supportFn K u.1 - ⟪z₂, u.1⟫) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have h1 : (a + b) * supportFn K u.1 = supportFn K u.1 := by rw [hab, one_mul]
      linarith
    rw [hcomb]
    have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹ ^ Module.finrank ℝ E) := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using
        (convexOn_zpow (𝕜 := ℝ) (-(Module.finrank ℝ E : ℤ)))
    exact hconv.2 (supportFn_sub_inner_pos K hz₁ hu1)
      (supportFn_sub_inner_pos K hz₂ hu1) ha hb hab
  have hI_le := integral_mono (hint _ hmid)
    (((hint z₁ hz₁).const_mul a).add ((hint z₂ hz₂).const_mul b)) hpt
  dsimp only [Pi.add_apply] at hI_le
  rw [integral_add ((hint z₁ hz₁).const_mul a) ((hint z₂ hz₂).const_mul b),
    integral_const_mul, integral_const_mul] at hI_le
  have hB_nn : 0 ≤ volume.real (closedBall (0 : E) 1) := measureReal_nonneg
  calc
    volume.real (closedBall (0 : E) 1) *
        ∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪a • z₁ + b • z₂, u.1⟫)⁻¹ ^ Module.finrank ℝ E
          ∂(sphereProb (volume : Measure E))
      ≤ volume.real (closedBall (0 : E) 1) *
          (a * (∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪z₁, u.1⟫)⁻¹ ^ Module.finrank ℝ E
              ∂(sphereProb (volume : Measure E))) +
            b * (∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪z₂, u.1⟫)⁻¹ ^ Module.finrank ℝ E
              ∂(sphereProb (volume : Measure E)))) := mul_le_mul_of_nonneg_left hI_le hB_nn
    _ = a • (volume.real (closedBall (0 : E) 1) *
          ∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪z₁, u.1⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E))) +
        b • (volume.real (closedBall (0 : E) 1) *
          ∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪z₂, u.1⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E))) := by simp only [smul_eq_mul]; ring

/-- Continuity of `polarVolAt K` on `interior K` (follows immediately from convexity on an open
set). -/
theorem continuousOn_polarVolAt [Nontrivial E] (K : ConvexBody E) :
    ContinuousOn (polarVolAt K) (interior (K : Set E)) :=
  (convexOn_polarVolAt K).continuousOn isOpen_interior

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mem_polarBody_of_orthoSplit_bounds {S : Set E} {M ε : ℝ} (hM : 0 ≤ M)
    {v : E} (hv : ‖v‖ = 1) (hS_bdd : S ⊆ closedBall (0 : E) M)
    (hS_half : ∀ x ∈ S, ⟪x, v⟫ ≤ ε) {y : E} (ht : 0 ≤ (orthoSplitProd hv y).1)
    (hbound : ε * (orthoSplitProd hv y).1 + M * ‖(orthoSplitProd hv y).2‖ ≤ 1) :
    y ∈ polarBody S := by
  intro x hx
  let Φ := orthoSplitProd hv
  have hxv : (Φ x).1 ≤ ε := by dsimp only [Φ]; rw [orthoSplitProd_apply]; exact hS_half x hx
  have hxM : ‖(Φ x).2‖ ≤ M := by
    have hsq := orthoSplitProd_norm_sq hv x
    have hxnorm := mem_closedBall_zero_iff.mp (hS_bdd hx)
    have hnorm_sq := pow_le_pow_left₀ (norm_nonneg _) hxnorm 2
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg (Φ x).1]) hM
  rw [orthoSplitProd_inner hv x y]
  refine (add_le_add (mul_le_mul_of_nonneg_right hxv ht) ?_).trans hbound
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxM (norm_nonneg _))

/-- **Cylinder Lower Bound for Polar Volume (Boundary Blow-Up):**
if `S ⊆ closedBall 0 M` (`M > 0`) and `∀ x ∈ S, ⟪x, v⟫ ≤ ε` for a unit vector `v` and `ε > 0`,
then `(2 * ε)⁻¹ * volume_H (closedBall 0 (2 * M)⁻¹) ≤ volume.real (polarBody S)` where `H = v⊥`. -/
lemma polarBody_cylinder_lower_bound {S : Set E} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {v : E} (hv : ‖v‖ = 1) (hS_bdd : S ⊆ closedBall (0 : E) M)
    (hS_half : ∀ x ∈ S, ⟪x, v⟫ ≤ ε) :
    ENNReal.ofReal (2 * ε)⁻¹ * volume (closedBall (0 : orthoHyperplane v) (2 * M)⁻¹) ≤
      volume (polarBody S) := by
  let H := orthoHyperplane v
  let Φ := orthoSplitProd hv
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × H)) :=
    measurePreserving_orthoSplitProd hv
  let C : Set (ℝ × H) := Icc (0 : ℝ) (2 * ε)⁻¹ ×ˢ closedBall (0 : H) (2 * M)⁻¹
  have hC_sub : Φ ⁻¹' C ⊆ polarBody S := by
    intro y hy
    have hΦy : Φ y ∈ C := hy
    refine mem_polarBody_of_orthoSplit_bounds hM.le hv hS_bdd hS_half hΦy.1.1 ?_
    have ht := mul_le_mul_of_nonneg_left hΦy.1.2 hε.le
    have hw := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hΦy.2) hM.le
    have hεmul : ε * (2 * ε)⁻¹ = 1 / 2 := by field_simp
    have hMmul : M * (2 * M)⁻¹ = 1 / 2 := by field_simp
    linarith
  have hC_meas : MeasurableSet C := measurableSet_Icc.prod measurableSet_closedBall
  calc
    ENNReal.ofReal (2 * ε)⁻¹ * volume (closedBall (0 : H) (2 * M)⁻¹)
      = volume (Icc (0 : ℝ) (2 * ε)⁻¹) * volume (closedBall (0 : H) (2 * M)⁻¹) := by
          rw [Real.volume_Icc, sub_zero]
    _ = volume C := by rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = volume (Φ ⁻¹' C) := (hmp.measure_preimage hC_meas.nullMeasurableSet).symm
    _ ≤ volume (polarBody S) := measure_mono hC_sub

/-- If a set of radius `M` has support at most `ε` in a unit direction, its polar contains the
cone over the orthogonal ball of radius `M⁻¹` up to height `ε⁻¹`. -/
theorem polarBody_cone_lower_bound {S : Set E} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {v : E} (hv : ‖v‖ = 1) (hS_bdd : S ⊆ closedBall (0 : E) M)
    (hS_half : ∀ x ∈ S, ⟪x, v⟫ ≤ ε) :
    ENNReal.ofReal ((ε * Module.finrank ℝ E)⁻¹) *
      volume (closedBall (0 : orthoHyperplane v) M⁻¹) ≤ volume (polarBody S) := by
  let H := orthoHyperplane v
  let n := Module.finrank ℝ H
  let J := Ico (0 : ℝ) ε⁻¹
  let C : Set (ℝ × H) := {q | q.1 ∈ J ∧ ‖q.2‖ ≤ (1 - ε * q.1) / M}
  let Φ := orthoSplitProd hv
  let V := volume (closedBall (0 : H) M⁻¹)
  have hdim : Module.finrank ℝ E = n + 1 := Φ.finrank_eq.trans (by
    simp [Module.finrank_prod, n, H, add_comm])
  have hCm : MeasurableSet C :=
    (measurable_fst measurableSet_Ico).inter
      (isClosed_le (continuous_norm.comp continuous_snd) (by fun_prop)).measurableSet
  have hsub : Φ ⁻¹' C ⊆ polarBody S := by
    intro y hy
    have hΦy : Φ y ∈ C := hy
    refine mem_polarBody_of_orthoSplit_bounds hM.le hv hS_bdd hS_half hΦy.1.1 ?_
    have hw := (le_div_iff₀ hM).mp hΦy.2
    linarith
  have hheight (t : ℝ) (ht : t ∈ J) : 0 < 1 - ε * t := by
    have h := mul_lt_mul_of_pos_left ht.2 hε
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith
  have hfib (t : ℝ) : volume (Prod.mk t ⁻¹' C) =
      J.indicator (fun t => ENNReal.ofReal ((1 - ε * t) ^ n) * V) t := by
    by_cases ht : t ∈ J
    · have hset : Prod.mk t ⁻¹' C = closedBall (0 : H) ((1 - ε * t) * M⁻¹) := by
        ext w
        simp [C, ht, div_eq_mul_inv]
      rw [hset, volume.addHaar_closedBall_mul_of_pos 0 (hheight t ht), indicator_of_mem ht]
    · have hset : Prod.mk t ⁻¹' C = ∅ := by ext w; simp [C, ht]
      rw [hset, measure_empty, indicator_of_notMem ht]
  have hInt : ∫ t : ℝ in J, (1 - ε * t) ^ n = (ε * Module.finrank ℝ E)⁻¹ := by
    rw [show J = Ico (0 : ℝ) ε⁻¹ from rfl, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (inv_nonneg.mpr hε.le),
      intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t ^ n) hε.ne',
      mul_zero, sub_zero, mul_inv_cancel₀ hε.ne', sub_self, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul, hdim, Nat.cast_add, Nat.cast_one,
      mul_inv]
    rw [one_div]
  have hVol : volume C = ENNReal.ofReal ((ε * Module.finrank ℝ E)⁻¹) * V := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hCm, funext hfib,
      lintegral_indicator measurableSet_Ico, lintegral_mul_const _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal _ (by
        filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ico)] with t ht
        exact pow_nonneg (hheight t ht).le n), hInt]
    exact (show IntegrableOn (fun t : ℝ => (1 - ε * t) ^ n) (Icc 0 ε⁻¹) from
      (by fun_prop : Continuous (fun t : ℝ => (1 - ε * t) ^ n)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ico_subset_Icc_self
  rw [← hVol, ← (measurePreserving_orthoSplitProd hv).measure_preimage hCm.nullMeasurableSet]
  exact measure_mono hsub

/-- **Existence of the Santaló Point:**
for every convex body `K : ConvexBody E` with nonempty interior in a nontrivial finite-dimensional
real inner product space `E`, there exists an interior point `z ∈ interior K` minimizing
`mahlerVolumeAt volume K` (equivalently minimizing `polarVolAt K`), so
`mahlerVolumeAt volume K z = santaloMahlerVolume volume K`. -/
theorem exists_santaloPoint [Nontrivial E] (K : ConvexBody E)
    (hne : (interior (K : Set E)).Nonempty) :
    ∃ z ∈ interior (K : Set E),
      mahlerVolumeAt (volume : Measure E) (K : Set E) z =
        santaloMahlerVolume (volume : Measure E) (K : Set E) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨R₀, hKR₀⟩ := K.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : (K : Set E) ⊆ closedBall (0 : E) R :=
    hKR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set M : ℝ := 2 * R
  have hM_pos : 0 < M := by positivity
  -- Compute a universal positive `(d - 1)`-dimensional ball volume constant `c_H`.
  -- Any hyperplane `v⊥` is linearly isometric to `(ℝ ∙ u₀)ᗮ` for a fixed unit vector `u₀`, so all
  -- hyperplanes assign the same volume to `closedBall 0 M⁻¹`!
  obtain ⟨e₀, he₀⟩ : ∃ u : E, ‖u‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  set cH : ℝ := volume.real (closedBall (0 : orthoHyperplane e₀) M⁻¹)
  have hcH_pos : 0 < cH := by
    dsimp only [cH]
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by positivity)⟩).trans_le
        (measure_mono ball_subset_closedBall),
      (isCompact_closedBall _ _).measure_lt_top⟩
  have hvol_H_eq : ∀ {v : E} (hv : ‖v‖ = 1),
      volume (closedBall (0 : orthoHyperplane v) M⁻¹) =
        ENNReal.ofReal cH := fun {v} hv => by
    let Q : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₀ - v))ᗮ.reflection
    have hQv : Q e₀ = v := Submodule.reflection_sub (he₀.trans hv.symm)
    -- `Q` restricts to a linear isometry `orthoHyperplane e₀ ≃ₗᵢ[ℝ] orthoHyperplane v`.
    let Q_H : orthoHyperplane e₀ ≃ₗᵢ[ℝ] orthoHyperplane v :=
      { toFun := fun x => ⟨Q x.1, by
          rw [mem_orthoHyperplane_iff, ← hQv, Q.inner_map_map, mem_orthoHyperplane_iff.mp x.2]⟩
        invFun := fun y => ⟨Q.symm y.1, by
          rw [mem_orthoHyperplane_iff]
          have h1 := Q.inner_map_map (Q.symm y.1) e₀
          rw [Q.apply_symm_apply, hQv, mem_orthoHyperplane_iff.mp y.2] at h1
          exact h1.symm⟩
        left_inv := fun x => Subtype.ext (Q.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (Q.apply_symm_apply y.1)
        map_add' := fun x y => Subtype.ext (map_add Q x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul Q c x.1)
        norm_map' := fun x => Q.norm_map x.1 }
    have hpre : Q_H ⁻¹' closedBall (0 : orthoHyperplane v) M⁻¹ =
        closedBall (0 : orthoHyperplane e₀) M⁻¹ := by
      ext x; simp
    rw [← Q_H.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet, hpre]
    dsimp only [cH]
    rw [Measure.real, ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]
  -- Choose `ε₀ > 0` small enough that any interior point within `ε₀` of `frontier K` has
  -- `polarVolAt K z > polarVolAt K z₀ + 1`.
  set V₀ : ℝ := polarVolAt K z₀ + 1
  have hV₀_pos : 0 < V₀ := by linarith [show 0 ≤ polarVolAt K z₀ from measureReal_nonneg]
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set ε₀ : ℝ := cH / (2 * (Module.finrank ℝ E : ℝ) * V₀)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hblow : ∀ z ∈ interior (K : Set E),
      (∃ y ∈ frontier (K : Set E), dist z y ≤ ε₀) → V₀ < polarVolAt K z :=
        fun z hz ⟨y, hy, hzy⟩ => by
    obtain ⟨v, hv, hsup_v⟩ := exists_unit_supportFn_eq_of_mem_frontier K hy
    let Sz : Set E := (fun x : E => x - z) '' (K : Set E)
    have hSz_bdd : Sz ⊆ closedBall (0 : E) M := by
      rintro _ ⟨x, hxK, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hxK)
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hKR (interior_subset hz))
      calc
        ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
        _ ≤ R + R := add_le_add hxR hzR
        _ = M := by dsimp only [M]; ring
    have hSz_half : ∀ w ∈ Sz, ⟪w, v⟫ ≤ ε₀ := by
      rintro _ ⟨x, hxK, rfl⟩
      rw [inner_sub_left]
      have hx_le : ⟪x, v⟫ ≤ ⟪y, v⟫ := hsup_v ▸ inner_le_supportFn hxK v
      have hyz : ⟪y - z, v⟫ ≤ ε₀ := by
        calc
          ⟪y - z, v⟫ ≤ ‖y - z‖ * ‖v‖ := real_inner_le_norm _ _
          _ = dist z y := by rw [hv, mul_one, dist_eq_norm, norm_sub_rev]
          _ ≤ ε₀ := hzy
      rw [inner_sub_left] at hyz
      linarith
    have hcone := polarBody_cone_lower_bound hM_pos hε₀_pos hv hSz_bdd hSz_half
    rw [hvol_H_eq hv, ← ENNReal.ofReal_mul (by positivity)] at hcone
    have hpol_fin : volume (polarBody Sz) ≠ ⊤ :=
      (isCompact_polarBody_of_zero_mem_interior
        (zero_mem_interior_translate_neg hz)).measure_lt_top.ne
    have hreal : (ε₀ * Module.finrank ℝ E)⁻¹ * cH ≤ polarVolAt K z := by
      rw [polarVolAt, Measure.real]
      have h1 := ENNReal.toReal_mono hpol_fin hcone
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hval : (ε₀ * Module.finrank ℝ E)⁻¹ * cH = 2 * V₀ := by
      dsimp only [ε₀]
      field_simp [hV₀_pos.ne', hcH_pos.ne', hd.ne']
    linarith
  -- Compact subset `S := {z ∈ K | ∀ y ∈ frontier K, ε₀ ≤ dist z y} ⊆ interior K`.
  let S : Set E := (K : Set E) ∩ ⋂ y ∈ frontier (K : Set E), {z : E | ε₀ ≤ dist z y}
  have hS_closed : IsClosed S :=
    K.isClosed.inter (isClosed_biInter fun y _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hS_compact : IsCompact S := K.isCompact.of_isClosed_subset hS_closed inter_subset_left
  have hS_sub_int : S ⊆ interior (K : Set E) := fun z ⟨hzK, hz_dist⟩ => by
    by_contra hz_not_int
    have hz_fr : z ∈ frontier (K : Set E) := ⟨K.isClosed.closure_eq.symm ▸ hzK, hz_not_int⟩
    have h1 : ε₀ ≤ dist z z := by
      have := mem_iInter₂.mp hz_dist z hz_fr
      exact this
    rw [dist_self] at h1
    linarith
  have hz₀_mem_S : z₀ ∈ S := by
    refine ⟨interior_subset hz₀, mem_iInter₂.mpr fun y hy => ?_⟩
    change ε₀ ≤ dist z₀ y
    by_contra hlt; push Not at hlt
    have := hblow z₀ hz₀ ⟨y, hy, hlt.le⟩
    linarith
  -- Minimize the continuous function `polarVolAt K` on the nonempty compact set `S`.
  obtain ⟨z_min, hz_min_S, hz_min⟩ :=
    hS_compact.exists_isMinOn ⟨z₀, hz₀_mem_S⟩ ((continuousOn_polarVolAt K).mono hS_sub_int)
  have hz_min_int : z_min ∈ interior (K : Set E) := hS_sub_int hz_min_S
  have hz_min_all : ∀ w ∈ interior (K : Set E), polarVolAt K z_min ≤ polarVolAt K w :=
    fun w hw => by
    by_cases hwS : w ∈ S
    · exact hz_min hwS
    · have hex : ∃ y ∈ frontier (K : Set E), dist w y ≤ ε₀ := by
        by_contra hno; push Not at hno
        exact hwS ⟨interior_subset hw, mem_iInter₂.mpr fun y hy => (hno y hy).le⟩
      have h1 : polarVolAt K z_min ≤ polarVolAt K z₀ := hz_min hz₀_mem_S
      have h2 : V₀ < polarVolAt K w := hblow w hw hex
      linarith
  -- Conclude `mahlerVolumeAt volume K z_min = santaloMahlerVolume volume K`.
  refine ⟨z_min, hz_min_int,
    le_antisymm ?_ (santaloMahlerVolume_le_mahlerVolumeAt volume hz_min_int)⟩
  refine le_iInf fun ⟨w, hw⟩ => ?_
  have hvol_eq : ∀ z : E, volume ((fun x : E => x - z) '' (K : Set E)) = volume (K : Set E) :=
    fun z => by
    have hpre : (fun x : E => x - z) '' (K : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [hpre, measure_preimage_add]
  unfold mahlerVolumeAt mahlerVolume
  rw [hvol_eq z_min, hvol_eq w]
  refine mul_le_mul' le_rfl ?_
  have hfin_min : volume (polarBody ((fun x : E => x - z_min) '' (K : Set E))) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior
      (zero_mem_interior_translate_neg hz_min_int)).measure_lt_top.ne
  have hfin_w : volume (polarBody ((fun x : E => x - w) '' (K : Set E))) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior
      (zero_mem_interior_translate_neg hw)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin_min, ← ENNReal.ofReal_toReal hfin_w]
  exact ENNReal.ofReal_le_ofReal (hz_min_all w hw)

/-- For an origin-symmetric convex body `K` with `0 ∈ interior K`, the origin is a Santaló point:
`mahlerVolume volume K = santaloMahlerVolume volume K`. -/
theorem mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    mahlerVolume (volume : Measure E) (K : Set E) =
      santaloMahlerVolume (volume : Measure E) (K : Set E) := by
  apply le_antisymm _ (santaloMahlerVolume_le_mahlerVolume volume h0)
  rw [← mahlerVolumeAt_zero]
  refine le_iInf fun ⟨z, hz⟩ => ?_
  have hneg_z : -z ∈ interior (K : Set E) := by
    let e : E ≃ₜ E := Homeomorph.neg E
    have himg : e '' (K : Set E) = (K : Set E) := by
      ext x
      simp only [mem_image, e, Homeomorph.coe_neg]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; exact hsym y hy,
        fun hx => ⟨-x, hsym x hx, neg_neg x⟩⟩
    have hmem : -z ∈ e '' interior (K : Set E) := ⟨z, hz, rfl⟩
    rwa [e.image_interior, himg] at hmem
  have hpol_neg : polarVolAt K (-z) = polarVolAt K z := by
    have hpre : polarBody ((fun x : E => x - (-z)) '' (K : Set E)) =
        (fun y : E => -y) ⁻¹' polarBody ((fun x : E => x - z) '' (K : Set E)) := by
      ext y
      simp only [mem_polarBody, mem_image, mem_preimage, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor
      · intro h x hx
        have h1 := h (-x) (hsym x hx)
        simp only [sub_neg_eq_add, inner_neg_right, inner_sub_left, inner_add_left,
          inner_neg_left] at h1 ⊢
        linarith
      · intro h x hx
        have h1 := h (-x) (hsym x hx)
        simp only [sub_neg_eq_add, inner_neg_right, inner_sub_left, inner_add_left,
          inner_neg_left] at h1 ⊢
        linarith
    rw [polarVolAt, polarVolAt, Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
  have h0_le : polarVolAt K 0 ≤ polarVolAt K z := by
    have hconv := (convexOn_polarVolAt K).2 hz hneg_z
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) = 0 := by simp [smul_neg]
    rw [hmid, smul_eq_mul, smul_eq_mul, hpol_neg] at hconv
    linarith
  have hvol_eq : volume ((fun x : E => x - z) '' (K : Set E)) = volume (K : Set E) := by
    have hpre : (fun x : E => x - z) '' (K : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [hpre, measure_preimage_add]
  unfold mahlerVolumeAt mahlerVolume
  simp only [sub_zero, image_id']
  rw [hvol_eq]
  refine mul_le_mul' le_rfl ?_
  have hfin0 : volume (polarBody (K : Set E)) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior h0).measure_lt_top.ne
  have hfinz : volume (polarBody ((fun x : E => x - z) '' (K : Set E))) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior
      (zero_mem_interior_translate_neg hz)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin0, ← ENNReal.ofReal_toReal hfinz]
  apply ENNReal.ofReal_le_ofReal
  simpa [polarVolAt, Measure.real] using h0_le

/-- **Upper Semicontinuity of the Santaló Mahler Volume** on the family of convex bodies with
nonempty interior. -/
theorem upperSemicontinuousOn_santaloMahlerVolume [Nontrivial E] :
    UpperSemicontinuousOn
      (fun K : ConvexBody E => santaloMahlerVolume (volume : Measure E) (K : Set E))
      {K : ConvexBody E | (interior (K : Set E)).Nonempty} := by
  intro K hK_ne y hy
  -- Find `z ∈ interior K` with `mahlerVolumeAt volume K z < y`.
  obtain ⟨⟨z, hz⟩, hlt⟩ := iInf_lt_iff.mp hy
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  set r : ℝ := r₀ / 3
  have hr_pos : 0 < r := by positivity
  have hcb2r : closedBall z (2 * r) ⊆ (K : Set E) :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball
  -- For any `L` with `dist L K < r`, `closedBall z r ⊆ L` and `supportFn L u - ⟪z, u⟫ ≥ r`.
  have hL_ball : ∀ L : ConvexBody E, dist L K < r →
      closedBall z r ⊆ (L : Set E) ∧
        ∀ u : sphere (0 : E) 1, r ≤ supportFn L u.1 - ⟪z, u.1⟫ := fun L hLK => by
    have hsup_ge : ∀ u : sphere (0 : E) 1, r ≤ supportFn L u.1 - ⟪z, u.1⟫ := fun u => by
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hK_ge : ⟪z, u.1⟫ + 2 * r ≤ supportFn K u.1 := by
        have h1 := supportFn_mono (K := bodyClosedBall z (by positivity : 0 ≤ 2 * r)) (L := K)
          (by rw [coe_bodyClosedBall]; exact hcb2r) u.1
        rw [supportFn_bodyClosedBall, hu1, mul_one] at h1
        exact h1
      have hdiff : |supportFn L u.1 - supportFn K u.1| ≤ dist L K := by
        have hmem : u.1 ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hu1]
        have h1 := BoundedContinuousFunction.dist_coe_le_dist
          (f := supportFnOnBall L) (g := supportFnOnBall K) ⟨u.1, hmem⟩
        rw [← dist_eq_dist_supportFnOnBall] at h1
        simpa [supportFnOnBall_apply, Real.dist_eq] using h1
      linarith [(abs_le.mp hdiff).1]
    refine ⟨?_, hsup_ge⟩
    rw [← coe_bodyClosedBall z hr_pos.le, ← supportFn_le_iff_subset]
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
      have h1 := hsup_ge u
      have hv_eq : v = ‖v‖ • u.1 := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [supportFn_bodyClosedBall, hv_eq, inner_smul_right,
        supportFn_smul L hv_pos.le, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
      nlinarith
  -- Show `mahlerVolumeAt volume L z → mahlerVolumeAt volume K z` as `L → K`.
  have htend_pol : Tendsto (fun L : ConvexBody E => polarVolAt L z) (𝓝 K) (𝓝 (polarVolAt K z)) := by
    have htend_int : Tendsto
        (fun L : ConvexBody E =>
          ∫ u : sphere (0 : E) 1, (supportFn L u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E)))
        (𝓝 K)
        (𝓝 (∫ u : sphere (0 : E) 1, (supportFn K u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : sphere (0 : E) 1 => r⁻¹ ^ Module.finrank ℝ E) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.ball_mem_nhds K hr_pos] with L hL
        have hsup := (hL_ball L (mem_ball.mp hL)).2
        exact (((((continuous_supportFn L).comp continuous_subtype_val).sub
          (continuous_const.inner continuous_subtype_val)).inv₀ fun u =>
            (lt_of_lt_of_le hr_pos (hsup u)).ne').pow _).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds K hr_pos] with L hL
        have hsup := (hL_ball L (mem_ball.mp hL)).2
        exact ae_of_all _ fun u => by
          have hpos := lt_of_lt_of_le hr_pos (hsup u)
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
            ((inv_le_inv₀ hpos hr_pos).mpr (hsup u)) _
      · exact ae_of_all _ fun u => by
          have hsup_tend : Tendsto (fun L : ConvexBody E => supportFn L u.1) (𝓝 K)
              (𝓝 (supportFn K u.1)) := by
            have hlip : LipschitzWith 1 (fun L : ConvexBody E => supportFn L u.1) :=
              LipschitzWith.of_dist_le_mul fun L₁ L₂ => by
                have hmem : u.1 ∈ closedBall (0 : E) 1 := by
                  rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp u.2]
                have h1 := BoundedContinuousFunction.dist_coe_le_dist
                  (f := supportFnOnBall L₁) (g := supportFnOnBall L₂) ⟨u.1, hmem⟩
                rw [← dist_eq_dist_supportFnOnBall] at h1
                simpa [supportFnOnBall_apply] using h1
            exact hlip.continuous.continuousAt.tendsto
          exact ((hsup_tend.sub tendsto_const_nhds).inv₀
            (supportFn_sub_inner_pos K hz (mem_sphere_zero_iff_norm.mp u.2)).ne').pow _
    have hev_eq : (fun L : ConvexBody E => polarVolAt L z) =ᶠ[𝓝 K]
        (fun L : ConvexBody E => volume.real (closedBall (0 : E) 1) *
          ∫ u : sphere (0 : E) 1, (supportFn L u.1 - ⟪z, u.1⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E))) := by
      filter_upwards [Metric.ball_mem_nhds K hr_pos] with L hL
      have hzL : z ∈ interior (L : Set E) :=
        mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (closedBall_mem_nhds z hr_pos) (hL_ball L (mem_ball.mp hL)).1)
      exact polarVolAt_eq_integral L hzL
    rw [polarVolAt_eq_integral K hz]
    exact (htend_int.const_mul _).congr' hev_eq.symm
  have htend_mahler : Tendsto (fun L : ConvexBody E =>
    mahlerVolumeAt (volume : Measure E) (L : Set E) z)
      (𝓝 K) (𝓝 (mahlerVolumeAt (volume : Measure E) (K : Set E) z)) := by
    have hvol_eq : ∀ L : ConvexBody E,
        volume ((fun x : E => x - z) '' (L : Set E)) = volume (L : Set E) := fun L => by
      have hpre : (fun x : E => x - z) '' (L : Set E) = (fun x : E => z + x) ⁻¹' (L : Set E) := by
        ext x; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨w, hw, hwx⟩ => by rw [← hwx]; simpa [add_sub_cancel] using hw,
          fun hx => ⟨z + x, hx, by abel⟩⟩
      rw [hpre, measure_preimage_add]
    have htend_vol : Tendsto (fun L : ConvexBody E =>
      volume (L : Set E)) (𝓝 K) (𝓝 (volume (K : Set E))) :=
      (continuous_addHaar_convexBody (volume : Measure E)).continuousAt.tendsto
    have htend_pol_enn : Tendsto
        (fun L : ConvexBody E => volume (polarBody ((fun x : E => x - z) '' (L : Set E))))
        (𝓝 K) (𝓝 (volume (polarBody ((fun x : E => x - z) '' (K : Set E))))) := by
      have hKfin : volume (polarBody ((fun x : E => x - z) '' (K : Set E))) ≠ ⊤ :=
        (isCompact_polarBody_of_zero_mem_interior
          (zero_mem_interior_translate_neg hz)).measure_lt_top.ne
      have hev : (fun L : ConvexBody E => ENNReal.ofReal (polarVolAt L z)) =ᶠ[𝓝 K]
          (fun L : ConvexBody E => volume (polarBody ((fun x : E => x - z) '' (L : Set E)))) := by
        filter_upwards [Metric.ball_mem_nhds K hr_pos] with L hL
        have hzL : z ∈ interior (L : Set E) :=
          mem_interior_iff_mem_nhds.mpr
            (Filter.mem_of_superset (closedBall_mem_nhds z hr_pos) (hL_ball L (mem_ball.mp hL)).1)
        exact ENNReal.ofReal_toReal
          (isCompact_polarBody_of_zero_mem_interior
            (zero_mem_interior_translate_neg hzL)).measure_lt_top.ne
      rw [← ENNReal.ofReal_toReal hKfin]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_pol).congr' hev
    have hmul : Tendsto
        (fun L : ConvexBody E =>
          volume (L : Set E) * volume (polarBody ((fun x : E => x - z) '' (L : Set E))))
        (𝓝 K)
        (𝓝 (volume (K : Set E) * volume (polarBody ((fun x : E => x - z) '' (K : Set E))))) :=
      ENNReal.Tendsto.mul htend_vol (Or.inr
        (isCompact_polarBody_of_zero_mem_interior
          (zero_mem_interior_translate_neg hz)).measure_lt_top.ne)
        htend_pol_enn (Or.inr K.isCompact.measure_lt_top.ne)
    simpa only [mahlerVolumeAt, mahlerVolume, hvol_eq] using hmul
  have hev_lt : ∀ᶠ L : ConvexBody E in 𝓝 K,
      mahlerVolumeAt (volume : Measure E) (L : Set E) z < y :=
    htend_mahler.eventually (Iio_mem_nhds hlt)
  have hev_nhds : ∀ᶠ L : ConvexBody E in 𝓝 K,
      santaloMahlerVolume (volume : Measure E) (L : Set E) < y := by
    filter_upwards [Metric.ball_mem_nhds K hr_pos, hev_lt] with L hL hLlt
    have hzL : z ∈ interior (L : Set E) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (closedBall_mem_nhds z hr_pos) (hL_ball L (mem_ball.mp hL)).1)
    exact (santaloMahlerVolume_le_mahlerVolumeAt volume hzL).trans_lt hLlt
  exact nhdsWithin_le_nhds hev_nhds

end SantaloPoint

/-! ### 2. Polar Cone Volumes and Half-Space Polar Bounds -/

section PolarHalfVolumes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volumeIoiPow_apply_Iic (n : ℕ) (x : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow n (Iic x) = ENNReal.ofReal ((x : ℝ) ^ (n + 1) / (n + 1)) := by
  have hsingle : Measure.volumeIoiPow n ({x} : Set (Ioi (0 : ℝ))) = 0 := by
    rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton x),
      lintegral_singleton]
    have hzero : Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume ({x} : Set (Ioi (0 : ℝ))) =
      0 := by
      have hemb : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ioi
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs =>
        hemb.measurableSet_image.mpr hs) _
        (measurableSet_singleton x), Set.image_singleton, Real.volume_singleton]
    rw [hzero, mul_zero]
  rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr self_notMem_Iio)
    (measurableSet_singleton x), hsingle, add_zero, Measure.volumeIoiPow_apply_Iio]

/-- Spherical polar volume formula for the intersection of `(K - z)°` with the positive cone over a
measurable subset `s ⊆ S^{d-1}` when `z ∈ interior K`. -/
lemma polarBody_cone_volumeReal [Nontrivial E] (K : ConvexBody E) {z : E}
    (hz : z ∈ interior (K : Set E)) {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s) :
    volume.real (polarBody ((fun x : E => x - z) '' (K : Set E)) ∩
        {y : E | ∃ (r : ℝ) (w : sphere (0 : E) 1), 0 < r ∧ w ∈ s ∧ y = r • w.1}) =
      volume.real (closedBall (0 : E) 1) *
        ∫ w in s, (supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ Module.finrank ℝ E
          ∂(sphereProb (volume : Measure E)) := by
  let Kt : ConvexBody E := K + bodySingleton (-z)
  have hKt_coe : (Kt : Set E) = (fun x : E => x - z) '' (K : Set E) := coe_translate_neg K z
  have h0t : (0 : E) ∈ interior (Kt : Set E) := hKt_coe ▸ zero_mem_interior_translate_neg hz
  let Q : ConvexBody E := bodyPolar (Kt : Set E) h0t
  have hQ_coe : (Q : Set E) = polarBody ((fun x : E => x - z) '' (K : Set E)) := by
    rw [coe_bodyPolar, hKt_coe]
  have h0Q : (0 : E) ∈ interior (Q : Set E) := by
    rw [coe_bodyPolar]; exact zero_mem_interior_polarBody_of_isBounded Kt.isBounded
  let cone_s : Set E := {y : E | ∃ (r : ℝ) (w : sphere (0 : E) 1), 0 < r ∧ w ∈ s ∧ y = r • w.1}
  have hcone_eq : (Q : Set E) ∩ cone_s =
      Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹'
        {p : sphere (0 : E) 1 × Ioi (0 : ℝ) | p.1 ∈ s ∧ (p.2 : ℝ) ≤
          (gauge (Q : Set E) p.1.1)⁻¹}) := by
    ext y
    simp only [mem_inter_iff, cone_s, mem_ofPred_eq, mem_image, mem_preimage]
    constructor
    · rintro ⟨hyQ, r, w, hr, hws, rfl⟩
      have hy0 : r • w.1 ∈ ({0}ᶜ : Set E) :=
        Set.mem_compl_singleton_iff.mpr (smul_ne_zero hr.ne' (ne_of_mem_sphere w.2 one_ne_zero))
      refine ⟨⟨r • w.1, hy0⟩, ?_, rfl⟩
      have hpol_eq : homeomorphUnitSphereProd E ⟨r • w.1, hy0⟩ = (w, ⟨r, hr⟩) := by
        have h : (homeomorphUnitSphereProd E).symm (w, ⟨r, hr⟩) = ⟨r • w.1, hy0⟩ := Subtype.ext rfl
        rw [← h, (homeomorphUnitSphereProd E).apply_symm_apply]
      rw [hpol_eq]
      refine ⟨hws, ?_⟩
      have hg_pos : 0 < gauge (Q : Set E) w.1 := gauge_pos_of_mem_sphere Q h0Q w.2
      have hle1 : gauge (Q : Set E) (r • w.1) ≤ 1 := gauge_le_one_of_mem hyQ
      rw [gauge_smul_of_nonneg hr.le, smul_eq_mul] at hle1
      rw [inv_eq_one_div, le_div_iff₀ hg_pos]
      exact hle1
    · rintro ⟨⟨x, hx0⟩, ⟨hws, hr_le⟩, rfl⟩
      set w : sphere (0 : E) 1 := (homeomorphUnitSphereProd E ⟨x, hx0⟩).1
      set r : ℝ := ((homeomorphUnitSphereProd E ⟨x, hx0⟩).2 : ℝ)
      have hr_pos : 0 < r := (homeomorphUnitSphereProd E ⟨x, hx0⟩).2.2
      have hx_eq : x = r • w.1 := by
        have h := (homeomorphUnitSphereProd E).symm_apply_apply ⟨x, hx0⟩
        exact (congrArg Subtype.val h).symm
      refine ⟨?_, r, w, hr_pos, hws, hx_eq⟩
      have hg_pos : 0 < gauge (Q : Set E) w.1 := gauge_pos_of_mem_sphere Q h0Q w.2
      have hgle1 : gauge (Q : Set E) x ≤ 1 := by
        rw [hx_eq, gauge_smul_of_nonneg hr_pos.le, smul_eq_mul]
        rw [inv_eq_one_div, le_div_iff₀ hg_pos] at hr_le
        exact hr_le
      have hnhds : (Q : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0Q
      have htend : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have heq : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ => 1 - ((n : ℝ) + 1)⁻¹ := by
            ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          rw [heq]; simpa using tendsto_const_nhds.sub hinv
        simpa [one_smul] using h1.smul_const x
      refine Q.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hlt1 : gauge (Q : Set E) (((n : ℝ) / ((n : ℝ) + 1)) • x) < 1 := by
        rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul]
        have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc
          (n : ℝ) / ((n : ℝ) + 1) * gauge (Q : Set E) x
            ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hgle1 (by positivity)
          _ < 1 := by linarith
      exact interior_subset ((gauge_lt_one_iff_mem_interior Q.convex hnhds).mp hlt1)
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  let A : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) :=
    {p | p.1 ∈ s ∧ (p.2 : ℝ) ≤ (gauge (Q : Set E) p.1.1)⁻¹}
  have hgauge_eq : ∀ w : sphere (0 : E) 1, gauge (Q : Set E) w.1 = supportFn K w.1 - ⟪z, w.1⟫ :=
    fun w => by
      rw [hQ_coe, ← hKt_coe, gauge_polarBody_eq_supportFn Kt (interior_subset h0t)]
      change supportFn (K + bodySingleton (-z)) w.1 = _
      rw [supportFn_minkowski_add, supportFn_bodySingleton, inner_neg_left, sub_eq_add_neg]
  have hcont_g : Continuous (fun w : sphere (0 : E) 1 => (gauge (Q : Set E) w.1)⁻¹) := by
    simp_rw [hgauge_eq]
    exact (((continuous_supportFn K).comp continuous_subtype_val).sub
      (continuous_const.inner continuous_subtype_val)).inv₀ fun w =>
        (supportFn_sub_inner_pos K hz (mem_sphere_zero_iff_norm.mp w.2)).ne'
  have hAm : MeasurableSet A :=
    (hs.preimage measurable_fst).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        (hcont_g.comp continuous_fst)).measurableSet
  have hvol_enn : volume (polarBody ((fun x : E => x - z) '' (K : Set E)) ∩ cone_s) =
      volume (closedBall (0 : E) 1) *
        ∫⁻ w in s, ENNReal.ofReal ((supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ d)
          ∂(sphereProb (volume : Measure E)) := by
    rw [← hQ_coe, hcone_eq]
    have hpre_m : MeasurableSet ((homeomorphUnitSphereProd E) ⁻¹' A) :=
      hAm.preimage (homeomorphUnitSphereProd E).continuous.measurable
    rw [← Measure.comap_apply _ Subtype.val_injective
        (fun t ht => hemb.measurableSet_image.mpr ht) _ hpre_m,
      hmp.measure_preimage hAm.nullMeasurableSet, Measure.prod_apply hAm]
    have hfib : ∀ w : sphere (0 : E) 1,
        Measure.volumeIoiPow (Module.finrank ℝ E - 1) (Prod.mk w ⁻¹' A) =
          s.indicator (fun w => ENNReal.ofReal ((d : ℝ)⁻¹ * (gauge (Q : Set E) w.1)⁻¹ ^ d)) w :=
      fun w => by
        by_cases hws : w ∈ s
        · rw [indicator_of_mem hws]
          have hg_inv_pos : 0 < (gauge (Q : Set E) w.1)⁻¹ :=
            inv_pos.mpr (gauge_pos_of_mem_sphere Q h0Q w.2)
          have hpre_w : Prod.mk w ⁻¹' A =
              Iic (⟨(gauge (Q : Set E) w.1)⁻¹, hg_inv_pos⟩ : Ioi (0 : ℝ)) := by
            ext ⟨r, hr⟩; simp [A, hws, Subtype.mk_le_mk]
          have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hd_pos
          rw [hpre_w, volumeIoiPow_apply_Iic (d - 1), Nat.sub_add_cancel hd_pos, hd_cast]
          congr 1; ring
        · rw [indicator_of_notMem hws]
          have hpre_w : Prod.mk w ⁻¹' A = ∅ := by ext ⟨r, hr⟩; simp [A, hws]
          rw [hpre_w, measure_empty]
    simp_rw [hfib]
    have hsph_eq : (volume : Measure E).toSphere =
        ((d : ℝ≥0∞) * volume (closedBall (0 : E) 1)) • sphereProb (volume : Measure E) := by
      rw [sphereProb, Measure.toSphere_apply_univ,
        Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) 1, smul_smul]
      have hpos : (d : ℝ≥0∞) * volume (ball (0 : E) 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')
          (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      have hfin : (d : ℝ≥0∞) * volume (ball (0 : E) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          ((measure_mono ball_subset_closedBall).trans_lt
            (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
      rw [ENNReal.mul_inv_cancel hpos hfin, one_smul]
    rw [hsph_eq, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hs]
    have hfactor : ∀ w : sphere (0 : E) 1,
        ENNReal.ofReal ((d : ℝ)⁻¹ * (gauge (Q : Set E) w.1)⁻¹ ^ d) =
          (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ d) := fun w => by
      rw [hgauge_eq w, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd_pos), ENNReal.ofReal_natCast]
    simp_rw [hfactor]
    rw [lintegral_const_mul' (d : ℝ≥0∞)⁻¹ _
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd_pos.ne')),
      mul_comm (d : ℝ≥0∞) (volume (closedBall (0 : E) 1)),
      mul_assoc (volume (closedBall (0 : E) 1)), ← mul_assoc (d : ℝ≥0∞),
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
  have hint_s : IntegrableOn (fun w : sphere (0 : E) 1 => (supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ d)
      s (sphereProb (volume : Measure E)) := by
    have hcont : Continuous (fun w : sphere (0 : E) 1 => (supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ d) := by
      convert hcont_g.pow d using 1
      ext w; simp [hgauge_eq]
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hnn : 0 ≤ᵐ[(sphereProb (volume : Measure E)).restrict s]
      fun w : sphere (0 : E) 1 => (supportFn K w.1 - ⟪z, w.1⟫)⁻¹ ^ d :=
    ae_of_all _ fun w =>
      pow_nonneg
        (inv_nonneg.mpr (supportFn_sub_inner_pos K hz (mem_sphere_zero_iff_norm.mp w.2)).le) d
  rw [Measure.real, hvol_enn, ← ofReal_integral_eq_lintegral_ofReal hint_s hnn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun w _ =>
      pow_nonneg (inv_nonneg.mpr
        (supportFn_sub_inner_pos K hz (mem_sphere_zero_iff_norm.mp w.2)).le) d)]
  rfl

/-- Continuity of the spherical polar cone-volume integral along an interior line segment
`t ↦ t • u` via Dominated Convergence. -/
lemma continuousOn_polarBody_cone_volumeReal [Nontrivial E]
    {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) {a₀ b₀ : ℝ}
    (hint_t : ∀ t ∈ Ioo a₀ b₀, t • u ∈ interior (K : Set E))
    {s : Set (sphere (0 : E) 1)} :
    ContinuousOn (fun t : ℝ =>
      volume.real (closedBall (0 : E) 1) *
        ∫ w in s, (supportFn K w.1 - t * ⟪u, w.1⟫)⁻¹ ^ Module.finrank ℝ E
          ∂(sphereProb (volume : Measure E))) (Ioo a₀ b₀) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨t, ht⟩
  obtain ⟨r₁, hr₁_pos, hball_t⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hint_t t ht))
  set δ : ℝ := min (r₁ / 4) (min ((t - a₀) / 2) ((b₀ - t) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hsup_lb : ∀ t' : ℝ, |t' - t| < δ → ∀ w : sphere (0 : E) 1,
      r₁ / 4 ≤ supportFn K w.1 - t' * ⟪u, w.1⟫ := fun t' htt' w => by
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hmem : t • u + (r₁ / 2) • w.1 ∈ (K : Set E) := hball_t (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₁_pos), hw1, mul_one]; exact half_lt_self hr₁_pos)
    have h1 := inner_le_supportFn hmem w.1
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hw1, one_pow, mul_one] at h1
    have hdiff : |(t' - t) * ⟪u, w.1⟫| ≤ r₁ / 4 := by
      rw [abs_mul]
      have huw : |⟪u, w.1⟫| ≤ 1 := by
        calc
          |⟪u, w.1⟫| ≤ ‖u‖ * ‖w.1‖ := abs_real_inner_le_norm u w.1
          _ = 1 := by rw [hu, hw1, mul_one]
      calc
        |t' - t| * |⟪u, w.1⟫| ≤ δ * 1 := mul_le_mul htt'.le huw (abs_nonneg _) hδ_pos.le
        _ = δ := mul_one δ
        _ ≤ r₁ / 4 := min_le_left _ _
    linarith [(abs_le.mp hdiff).2]
  have htend_int : Tendsto
      (fun x : Ioo a₀ b₀ =>
        ∫ w in s, (supportFn K w.1 - x.1 * ⟪u, w.1⟫)⁻¹ ^ Module.finrank ℝ E
          ∂(sphereProb (volume : Measure E)))
      (𝓝 ⟨t, ht⟩)
      (𝓝 (∫ w in s, (supportFn K w.1 - t * ⟪u, w.1⟫)⁻¹ ^ Module.finrank ℝ E
          ∂(sphereProb (volume : Measure E)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : sphere (0 : E) 1 => (r₁ / 4)⁻¹ ^ Module.finrank ℝ E) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun ⟨x, hx⟩ => ?_
      have hcont_w : Continuous (fun w : sphere (0 : E) 1 =>
          (supportFn K w.1 - x * ⟪u, w.1⟫)⁻¹ ^ Module.finrank ℝ E) :=
        ((((continuous_supportFn K).comp continuous_subtype_val).sub
          (continuous_const.mul (continuous_const.inner continuous_subtype_val))).inv₀ fun w => by
            have := supportFn_sub_inner_pos K (hint_t x hx) (mem_sphere_zero_iff_norm.mp w.2)
            rw [inner_smul_left, RCLike.conj_to_real] at this
            exact this.ne').pow _
      exact hcont_w.aestronglyMeasurable
    · have hev : ∀ᶠ x : Ioo a₀ b₀ in 𝓝 ⟨t, ht⟩, |x.1 - t| < δ := by
        have h1 : Tendsto (fun x : Ioo a₀ b₀ => |x.1 - t|) (𝓝 ⟨t, ht⟩) (𝓝 0) := by
          simpa using ((continuous_subtype_val.sub (continuous_const (y := t))).abs).continuousAt
            (x := (⟨t, ht⟩ : Ioo a₀ b₀)).tendsto
        exact h1.eventually (Iio_mem_nhds hδ_pos)
      filter_upwards [hev] with x hx
      exact ae_of_all _ fun w => by
        have hlb := hsup_lb x.1 hx w
        have hpos : 0 < supportFn K w.1 - x.1 * ⟪u, w.1⟫ := lt_of_lt_of_le (by positivity) hlb
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
          ((inv_le_inv₀ hpos (by positivity)).mpr hlb) _
    · exact ae_of_all _ fun w => by
        have hpos : 0 < supportFn K w.1 - t * ⟪u, w.1⟫ := by
          have := supportFn_sub_inner_pos K (hint_t t ht) (mem_sphere_zero_iff_norm.mp w.2)
          rw [inner_smul_left, RCLike.conj_to_real] at this
          exact this
        exact (((tendsto_const_nhds.sub
          (continuous_subtype_val.continuousAt.tendsto.mul tendsto_const_nhds)).inv₀
            hpos.ne').pow _)
  exact htend_int.const_mul _

/-- Uniform upper bound on the positive half-volume of `(K - t • v)°` when `t ≤ c` and
`closedBall (c • v) r₁ ⊆ K`. -/
lemma polarBody_half_le_closedBall_of_ball_subset {K : Set E} {v : E} {c t r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hcb : closedBall (c • v) r₁ ⊆ K) (htc : t ≤ c) :
    volume.real (polarBody ((fun x : E => x - t • v) '' K) ∩ {y : E | 0 < ⟪y, v⟫}) ≤
      volume.real (closedBall (0 : E) r₁⁻¹) := by
  have hsub : polarBody ((fun x : E => x - t • v) '' K) ∩ {y : E | 0 < ⟪y, v⟫} ⊆
      closedBall (0 : E) r₁⁻¹ := by
    rintro y ⟨hyP, hy_pos_v⟩
    rw [mem_closedBall_zero_iff]
    by_cases hy0 : y = 0
    · simp [hy0, inv_nonneg.mpr hr₁_pos.le]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let w : E := (r₁ / ‖y‖) • y
      have hw_mem : c • v + w ∈ K := hcb (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr₁_pos hy_pos), div_mul_cancel₀ r₁ hy_pos.ne'])
      have h1 : ⟪(c • v + w) - t • v, y⟫ ≤ 1 := hyP _ ⟨c • v + w, hw_mem, rfl⟩
      have h2 : ⟪(c • v + w) - t • v, y⟫ = (c - t) * ⟪v, y⟫ + r₁ * ‖y‖ := by
        rw [show (c • v + w) - t • v = (c - t) • v + w by rw [sub_smul]; abel,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        congr 1
        dsimp only [w]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hy_pos.ne']
      rw [h2, real_inner_comm y v] at h1
      have hct_nonneg : 0 ≤ (c - t) * ⟪y, v⟫ := mul_nonneg (by linarith) hy_pos_v.le
      have hr1y : r₁ * ‖y‖ ≤ 1 := by linarith
      rw [inv_eq_one_div, le_div_iff₀ hr₁_pos]
      linarith
  exact measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne

/-- **Half-Space Cylinder Blow-Up:** near a boundary endpoint `b • v ∈ frontier K` of an interior
segment `(a, b) • v ⊆ interior K`, the positive half-volume of `(K - t • v)°` exceeds any
prescribed threshold `B + 1`. -/
lemma exists_polar_halfVol_ge_of_dir
    {v : E} (hv : ‖v‖ = 1) (K : ConvexBody E) {a b c r₁ : ℝ}
    (hc : c ∈ Ioo a b) (hr₁_pos : 0 < r₁) (hcb : closedBall (c • v) r₁ ⊆ (K : Set E))
    (hint_t : ∀ t ∈ Ioo a b, t • v ∈ interior (K : Set E))
    (hb_fr : b • v ∈ frontier (K : Set E)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ t ∈ Ioo c b,
      B + 1 ≤ volume.real (polarBody ((fun x : E => x - t • v) '' (K : Set E)) ∩
        {y : E | 0 < ⟪y, v⟫}) := by
  obtain ⟨R₀, hKR₀⟩ := K.isBounded.subset_closedBall (0 : E)
  set M : ℝ := max R₀ 1 + max |a| |b| + 1
  have hM_pos : 0 < M := by positivity
  have hKt_bdd : ∀ t ∈ Icc a b, (fun x : E => x - t • v) '' (K : Set E) ⊆ closedBall (0 : E) M := by
    rintro t ht _ ⟨x, hxK, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hxR : ‖x‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hKR₀ hxK)).trans (le_max_left _ _)
    have ht_bd : |t| ≤ max |a| |b| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]; exact (ht.2.trans (le_abs_self b)).trans (le_max_right _ _)
      · rw [abs_of_nonpos ht0]
        exact ((by linarith [ht.1] : -t ≤ -a).trans (neg_le_abs a)).trans (le_max_left _ _)
    calc
      ‖x - t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_sub_le x (t • v)
      _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
      _ ≤ M := by dsimp only [M]; linarith
  obtain ⟨n, hn, hsup_n⟩ := exists_unit_supportFn_eq_of_mem_frontier K hb_fr
  have hn_v_pos : 0 < ⟪n, v⟫ := by
    have hmem_c : c • v + (r₁ / 2) • n ∈ (K : Set E) := hcb (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₁_pos), hn, mul_one]; exact half_le_self hr₁_pos.le)
    have h1 := inner_le_supportFn hmem_c n
    rw [hsup_n, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm n v] at h1
    have hbc : 0 < b - c := by linarith [hc.2]
    nlinarith
  set cN : ℝ := volume.real (closedBall (0 : orthoHyperplane n) (2 * M)⁻¹)
  have hcN_pos : 0 < cN := by
    dsimp only [cN]
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by positivity)⟩).trans_le
        (measure_mono ball_subset_closedBall),
      (isCompact_closedBall _ _).measure_lt_top⟩
  set δ₀ : ℝ := min ((b - c) / 2) (min (M / 4) (cN / (4 * (B + 1) * ⟪n, v⟫)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by linarith [hc.2]) (lt_min (by positivity) (by positivity))
  set t : ℝ := b - δ₀
  have ht_c : c < t := by
    have : δ₀ ≤ (b - c) / 2 := min_le_left _ _
    dsimp only [t]; linarith [hc.2]
  have ht_b : t < b := by dsimp only [t]; linarith
  have ht_ab : t ∈ Ioo a b := ⟨hc.1.trans ht_c, ht_b⟩
  refine ⟨t, ⟨ht_c, ht_b⟩, ?_⟩
  set ε : ℝ := δ₀ * ⟪n, v⟫
  have hε_pos : 0 < ε := mul_pos hδ₀_pos hn_v_pos
  let Φn := orthoSplitProd hn
  let C : Set (ℝ × orthoHyperplane n) :=
    Icc (1 / (4 * ε)) (1 / (2 * ε)) ×ˢ closedBall (0 : orthoHyperplane n) (2 * M)⁻¹
  have hC_sub : Φn ⁻¹' C ⊆
      polarBody ((fun x : E => x - t • v) '' (K : Set E)) ∩ {y : E | 0 < ⟪y, v⟫} := by
    intro y hy
    have hs_lo : 1 / (4 * ε) ≤ (Φn y).1 := hy.1.1
    have hs_hi : (Φn y).1 ≤ 1 / (2 * ε) := hy.1.2
    have hw : ‖(Φn y).2‖ ≤ (2 * M)⁻¹ := mem_closedBall_zero_iff.mp hy.2
    constructor
    · rintro _ ⟨x, hxK, rfl⟩
      have hx_n : (Φn (x - t • v)).1 ≤ ε := by
        simp only [Φn, orthoSplitProd_apply]
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        have h1 := inner_le_supportFn hxK n
        rw [hsup_n, inner_smul_left, RCLike.conj_to_real] at h1
        rw [real_inner_comm n v] at h1 ⊢
        dsimp only [ε, t]; linarith
      have hx_M : ‖(Φn (x - t • v)).2‖ ≤ M := by
        have hsq : ‖x - t • v‖ ^ 2 = (Φn (x - t • v)).1 ^ 2 + ‖(Φn (x - t • v)).2‖ ^ 2 :=
          orthoSplitProd_norm_sq hn (x - t • v)
        have hnorm : ‖x - t • v‖ ≤ M :=
          mem_closedBall_zero_iff.mp (hKt_bdd t ⟨ht_ab.1.le, ht_ab.2.le⟩ ⟨x, hxK, rfl⟩)
        have hnorm_sq : ‖x - t • v‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have h1 : ‖(Φn (x - t • v)).2‖ ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg (Φn (x - t • v)).1]
        exact le_of_sq_le_sq h1 hM_pos.le
      rw [orthoSplitProd_inner hn (x - t • v) y]
      have h1 : (Φn (x - t • v)).1 * (Φn y).1 ≤ 1 / 2 := by
        have hs_nn : 0 ≤ (Φn y).1 := (by positivity : (0 : ℝ) ≤ 1 / (4 * ε)).trans hs_lo
        calc
          (Φn (x - t • v)).1 * (Φn y).1 ≤ ε * (Φn y).1 := mul_le_mul_of_nonneg_right hx_n hs_nn
          _ ≤ ε * (1 / (2 * ε)) := mul_le_mul_of_nonneg_left hs_hi hε_pos.le
          _ = 1 / 2 := by field_simp [hε_pos.ne']
      have h2 : ⟪(Φn (x - t • v)).2, (Φn y).2⟫ ≤ 1 / 2 := by
        calc
          ⟪(Φn (x - t • v)).2, (Φn y).2⟫ ≤ ‖(Φn (x - t • v)).2‖ * ‖(Φn y).2‖ :=
            real_inner_le_norm _ _
          _ ≤ M * (2 * M)⁻¹ := mul_le_mul hx_M hw (norm_nonneg _) hM_pos.le
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    · have hy_eq : y = (Φn y).1 • n + ((Φn y).2 : E) := by
        have := Φn.symm_apply_apply y
        dsimp only [Φn] at this
        rw [orthoSplitProd_symm_apply] at this
        exact this.symm
      change 0 < ⟪y, v⟫
      rw [hy_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hwu : |⟪((Φn y).2 : E), v⟫| ≤ (2 * M)⁻¹ := by
        calc
          |⟪((Φn y).2 : E), v⟫| ≤ ‖((Φn y).2 : E)‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * M)⁻¹ * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right hw zero_le_one
          _ = (2 * M)⁻¹ := mul_one _
      have hmain : (2 * M)⁻¹ < (Φn y).1 * ⟪n, v⟫ := by
        have h1 : (2 * M)⁻¹ < (1 / (4 * ε)) * ⟪n, v⟫ := by
          have heq : (1 / (4 * ε)) * ⟪n, v⟫ = (4 * δ₀)⁻¹ := by
            dsimp only [ε]; field_simp [hδ₀_pos.ne', hn_v_pos.ne']
          rw [heq]
          have h4δ : 4 * δ₀ < 2 * M := by
            have : δ₀ ≤ M / 4 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr h4δ
        exact h1.trans_le (mul_le_mul_of_nonneg_right hs_lo hn_v_pos.le)
      linarith [(abs_le.mp hwu).1]
  have hC_meas : MeasurableSet C := measurableSet_Icc.prod measurableSet_closedBall
  have hmpn := measurePreserving_orthoSplitProd hn
  have hvol_C : volume (Φn ⁻¹' C) = ENNReal.ofReal (cN / (4 * ε)) := by
    rw [hmpn.measure_preimage hC_meas.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc,
      show 1 / (2 * ε) - 1 / (4 * ε) = 1 / (4 * ε) by field_simp [hε_pos.ne']; ring,
      ← ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change 1 / (4 * ε) * cN = cN / (4 * ε)
    ring
  have hfin_pos :
      volume (polarBody ((fun x : E => x - t • v) '' (K : Set E)) ∩ {y : E | 0 < ⟪y, v⟫}) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt
      (isCompact_polarBody_of_zero_mem_interior
        (zero_mem_interior_translate_neg (hint_t t ht_ab))).measure_lt_top).ne
  have hpos_ge : cN / (4 * ε) ≤
      volume.real (polarBody ((fun x : E => x - t • v) '' (K : Set E)) ∩ {y : E | 0 < ⟪y, v⟫}) := by
    rw [Measure.real]
    have h1 := ENNReal.toReal_mono hfin_pos (hvol_C ▸ measure_mono hC_sub)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hge_B : B + 1 ≤ cN / (4 * ε) := by
    have hδ_le : δ₀ ≤ cN / (4 * (B + 1) * ⟪n, v⟫) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)]
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 1) * ⟪n, v⟫)).mp hδ_le
    dsimp only [ε]; linarith
  exact hge_B.trans hpos_ge

end PolarHalfVolumes

end

end ConvexGeom
