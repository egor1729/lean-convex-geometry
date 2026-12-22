/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General Polar-Coordinate Integration API

Built directly on Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd` and
`Measure.volumeIoiPow` (`Mathlib.MeasureTheory.Constructions.HaarToSphere`), this module provides
reusable polar-coordinate integration, radial-density factorization, star-shaped cone volume, and
Bochner integral formulas for arbitrary (non-radial) integrands on nontrivial finite-dimensional
real normed spaces.

This module depends only on Mathlib so `Spherical.Integration` and downstream spherical,
Gaussian, and convex-body modules share a single polar-coordinate interface built on
`homeomorphUnitSphereProd` and `comap Subtype.val`.

## Main statements

* `ConvexGeom.volumeIoiPow_apply_Iic`, `ConvexGeom.lintegral_volumeIoiPow`: radial measure
  evaluation on `Iic r` and reduction of `volumeIoiPow` lintegrals to `Ioi 0`.
* `ConvexGeom.lintegral_polar_toSphere_volumeIoiPow`, `ConvexGeom.lintegral_polar_toSphere`,
  `ConvexGeom.lintegral_fun_norm_addHaar`: `ℝ≥0∞` polar integration formulas for general and
  radial integrands.
* `ConvexGeom.addHaar_set_eq_lintegral_polar_toSphere`,
  `ConvexGeom.withDensity_radial_apply_polar_toSphere`: polar measure of measurable sets under
  additive Haar measures and radial densities.
* `ConvexGeom.addHaar_starSet_cone_toSphere`: polar volume of a star-shaped cone
  `{r • u | u ∈ s, 0 < r ≤ R u}`.
* `ConvexGeom.measurePreserving_homeomorphUnitSphereProd_withDensity_radial_toSphere`:
  polar product factorization for radial densities `μ.withDensity (ψ ∘ ‖·‖)`.
* `ConvexGeom.integral_polar_toSphere`: Bochner polar-coordinate integral for integrable functions.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Radial Measure `volumeIoiPow` Helpers -/

section VolumeIoiPow

lemma volumeIoiPow_singleton_zero (k : ℕ) (r : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow k ({r} : Set (Ioi (0 : ℝ))) = 0 := by
  have hzero : (Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume) {r} = 0 := by
    rw [comap_subtypeVal_apply measurableSet_Ioi volume, Set.image_singleton,
      Real.volume_singleton]
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton r),
    Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

lemma volumeIoiPow_apply_Iic (k : ℕ) (r : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow k (Iic r) = ENNReal.ofReal ((r : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) := by
  rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr self_notMem_Iio)
    (measurableSet_singleton r), volumeIoiPow_singleton_zero, add_zero,
    Measure.volumeIoiPow_apply_Iio]

/-- Rewrite a `volumeIoiPow k` lintegral on `Ioi 0` as a set lintegral against `volume` on `ℝ`. -/
lemma lintegral_volumeIoiPow (k : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r : Ioi (0 : ℝ), f (r : ℝ) ∂Measure.volumeIoiPow k =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * f r := by
  have hfm : Measurable (fun r : Ioi (0 : ℝ) => f (r : ℝ)) :=
    hf.comp continuous_subtypeVal.measurable
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfm]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ k) * f r)

end VolumeIoiPow

/-! ### 2. General `ℝ≥0∞` Polar-Coordinate Integration -/

section PolarLIntegral

/-- **General Polar-Coordinate Lintegral (`volumeIoiPow` form):**
for any additive Haar measure `μ` on a nontrivial finite-dimensional real normed space `E` and any
measurable `f : E → ℝ≥0∞`,
`∫⁻ x, f x ∂μ = ∫⁻ u ∂μ.toSphere, ∫⁻ r ∂volumeIoiPow (d - 1), f (r • u)`. -/
theorem lintegral_polar_toSphere_volumeIoiPow [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f x ∂μ =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r : Ioi (0 : ℝ), f ((r : ℝ) • u.val)
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) ∂μ.toSphere := by
  have hcompl : ∫⁻ x : E, f x ∂μ =
      ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
    symm
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl, restrict_compl_singleton]
  rw [hcompl]
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • p.1.val))
  have hpt : ∀ x : ({(0 : E)}ᶜ : Set E),
      f (((homeomorphUnitSphereProd E x).2 : ℝ) • ((homeomorphUnitSphereProd E x).1 : E)) =
        f x.val := fun ⟨x, hx⟩ => by
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : x ≠ 0 := hx
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  simp_rw [hpt] at hcomp
  rw [hcomp]
  have hm_prod : Measurable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • p.1.val)) :=
    hf.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  exact lintegral_prod _ hm_prod.aemeasurable

/-- **General Polar-Coordinate Lintegral (`Ioi 0` form):**
for any additive Haar measure `μ` on a nontrivial finite-dimensional real normed space `E` and any
measurable `f : E → ℝ≥0∞`,
$$\int^-_E f(x)\,d\mu(x)
  = \int^-_{S^{d-1}} \int^-_0^\infty r^{d - 1} f(r u)\,dr\,d\mu.\mathrm{toSphere}(u).$$ -/
theorem lintegral_polar_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f x ∂μ =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • u.val))
          ∂μ.toSphere := by
  rw [lintegral_polar_toSphere_volumeIoiPow μ hf]
  refine lintegral_congr fun u => ?_
  have hfm : Measurable (fun r : ℝ => f (r • u.val)) :=
    hf.comp (continuous_id.smul continuous_const).measurable
  exact lintegral_volumeIoiPow (Module.finrank ℝ E - 1) hfm

/-- **Radial Polar-Coordinate Lintegral (`ℝ≥0∞` companion to `integral_fun_norm_addHaar`):**
for any additive Haar measure `μ` and measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ x, f ‖x‖ ∂μ = μ.toSphere univ * ∫⁻ r in Ioi 0, ofReal (r ^ (d - 1)) * f r`. -/
theorem lintegral_fun_norm_addHaar [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f ‖x‖ ∂μ =
      μ.toSphere Set.univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  have hfm : Measurable (fun x : E => f ‖x‖) := hf.comp continuous_norm.measurable
  rw [lintegral_polar_toSphere μ hfm]
  have hinner : ∀ u : sphere (0 : E) 1,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f ‖r • u.val‖ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := fun u =>
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), mem_sphere_zero_iff_norm.mp u.property,
        mul_one]
  simp_rw [hinner, lintegral_const, mul_comm]

/-- **Polar Measure of a Measurable Set under a Radial Density:**
for any additive Haar measure `μ`, measurable radial profile `ψ : ℝ → ℝ≥0∞`, and measurable set
`S ⊆ E`:
`(μ.withDensity (fun x => ψ ‖x‖)) S = ∫⁻ u ∂μ.toSphere, ∫⁻ r in {t > 0 | t • u ∈ S}, r^(d-1) ψ(r)`.
-/
theorem withDensity_radial_apply_polar_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    {S : Set E} (hS : MeasurableSet S) :
    (μ.withDensity (fun x : E => ψ ‖x‖)) S =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r in {t : ℝ | 0 < t ∧ t • u.val ∈ S},
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ψ r) ∂μ.toSphere := by
  have hgm : Measurable (S.indicator (fun x : E => ψ ‖x‖)) :=
    (hψ.comp continuous_norm.measurable).indicator hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_polar_toSphere μ hgm]
  refine lintegral_congr fun u => ?_
  have hSm_u : MeasurableSet {t : ℝ | 0 < t ∧ t • u.val ∈ S} :=
    measurableSet_Ioi.inter (hS.preimage (continuous_id.smul continuous_const).measurable)
  have hsub_u : {t : ℝ | 0 < t ∧ t • u.val ∈ S} ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
  rw [← inter_eq_left.mpr hsub_u, ← Measure.restrict_restrict hSm_u, ← lintegral_indicator hSm_u]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  by_cases hrS : r • u.val ∈ S
  · have hmem : r ∈ {t : ℝ | 0 < t ∧ t • u.val ∈ S} := ⟨hr, hrS⟩
    rw [indicator_of_mem hrS, indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
      mem_sphere_zero_iff_norm.mp u.property, mul_one]
  · have hnot : r ∉ {t : ℝ | 0 < t ∧ t • u.val ∈ S} := fun h => hrS h.2
    rw [indicator_of_notMem hrS, indicator_of_notMem hnot, mul_zero]

/-- **Polar Measure of a Measurable Set under an Additive Haar Measure:**
`μ S = ∫⁻ u ∂μ.toSphere, ∫⁻ r in {t > 0 | t • u ∈ S}, ofReal (r ^ (d - 1))`. -/
theorem addHaar_set_eq_lintegral_polar_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S) :
    μ S =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r in {t : ℝ | 0 < t ∧ t • u.val ∈ S},
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) ∂μ.toSphere := by
  have h := withDensity_radial_apply_polar_toSphere μ (ψ := fun _ => (1 : ℝ≥0∞)) measurable_const hS
  simpa using h

/-- **Star-Shaped Cone Volume Formula (`toSphere` form):**
for any measurable angular set `s ⊆ S^{d-1}` and measurable radius function `R : S^{d-1} → ℝ`
positive on `s`, the star-shaped cone `{r • u | u ∈ s, 0 < r ≤ R u}` has Haar measure
`d⁻¹ * ∫⁻ u in s, ofReal (R u ^ d) ∂μ.toSphere`. -/
theorem addHaar_starSet_cone_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s)
    {R : sphere (0 : E) 1 → ℝ} (hRm : Measurable R) (hR_pos : ∀ u ∈ s, 0 < R u) :
    μ {x : E | ∃ (r : ℝ) (u : sphere (0 : E) 1), 0 < r ∧ u ∈ s ∧ r ≤ R u ∧ x = r • u.val} =
      (Module.finrank ℝ E : ℝ≥0∞)⁻¹ *
        ∫⁻ u in s, ENNReal.ofReal (R u ^ Module.finrank ℝ E) ∂μ.toSphere := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let A : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) := {p | p.1 ∈ s ∧ (p.2 : ℝ) ≤ R p.1}
  have hAm : MeasurableSet A :=
    (hs.preimage measurable_fst).inter
      (measurableSet_le (continuous_subtypeVal.comp continuous_snd).measurable
        (hRm.comp measurable_fst))
  let S : Set E :=
    {x : E | ∃ (r : ℝ) (u : sphere (0 : E) 1), 0 < r ∧ u ∈ s ∧ r ≤ R u ∧ x = r • u.val}
  have hS_eq : S = Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' A) := by
    ext y
    simp only [S, A, mem_ofPred_eq, mem_image, mem_preimage]
    constructor
    · rintro ⟨r, u, hr, hus, hrR, rfl⟩
      have hy0 : r • u.val ∈ ({(0 : E)}ᶜ : Set E) :=
        Set.mem_compl_singleton_iff.mpr (smul_ne_zero hr.ne'
          (ne_of_mem_sphere u.property one_ne_zero))
      refine ⟨⟨r • u.val, hy0⟩, ?_, rfl⟩
      have hpol : homeomorphUnitSphereProd E ⟨r • u.val, hy0⟩ = (u, ⟨r, hr⟩) := by
        have h : (homeomorphUnitSphereProd E).symm (u, ⟨r, hr⟩) = ⟨r • u.val,
          hy0⟩ := Subtype.ext rfl
        rw [← h, (homeomorphUnitSphereProd E).apply_symm_apply]
      rw [hpol]
      exact ⟨hus, hrR⟩
    · rintro ⟨⟨x, hx0⟩, ⟨hus, hrR⟩, rfl⟩
      set u : sphere (0 : E) 1 := (homeomorphUnitSphereProd E ⟨x, hx0⟩).1
      set r : ℝ := ((homeomorphUnitSphereProd E ⟨x, hx0⟩).2 : ℝ)
      have hr_pos : 0 < r := (homeomorphUnitSphereProd E ⟨x, hx0⟩).2.property
      have hx_eq : x = r • u.val :=
        (congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply ⟨x, hx0⟩)).symm
      exact ⟨r, u, hr_pos, hus, hrR, hx_eq⟩
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  change μ S = _
  rw [hS_eq, ← comap_subtypeVal_apply (measurableSet_singleton (0 : E)).compl μ,
    hmp.measure_preimage hAm.nullMeasurableSet, Measure.prod_apply hAm]
  have hfib : ∀ u : sphere (0 : E) 1,
      Measure.volumeIoiPow (Module.finrank ℝ E - 1) (Prod.mk u ⁻¹' A) =
        s.indicator (fun w => (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (R w ^ d)) u := fun u => by
    by_cases hus : u ∈ s
    · rw [indicator_of_mem hus]
      have hpre_u : Prod.mk u ⁻¹' A = Iic (⟨R u, hR_pos u hus⟩ : Ioi (0 : ℝ)) := by
        ext ⟨r, hr⟩
        change (u ∈ s ∧ r ≤ R u) ↔ r ≤ R u
        simp [hus]
      have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hd_pos
      rw [hpre_u, volumeIoiPow_apply_Iic (d - 1), Nat.sub_add_cancel hd_pos, hd_cast,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg d)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd_pos), ENNReal.ofReal_natCast]
    · rw [indicator_of_notMem hus]
      have hpre_u : Prod.mk u ⁻¹' A = ∅ := by
        ext ⟨r, hr⟩; change (u ∈ s ∧ r ≤ R u) ↔ False; simp [hus]
      rw [hpre_u, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator hs,
    lintegral_const_mul' (d : ℝ≥0∞)⁻¹ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd_pos.ne'))]

end PolarLIntegral

/-! ### 3. Polar Factorization of Radial-Density Measures -/

section PolarRadialFactorization

/-- **Polar Product Factorization for Radial-Density Measures (`toSphere` form):**
for any additive Haar measure `μ` and measurable radial profile `ψ : ℝ → ℝ≥0∞` whose radial
measure `volumeIoiPow (d - 1) |>.withDensity (ψ ∘ Subtype.val)` is `SFinite`, the homeomorphism
`homeomorphUnitSphereProd E` pushes `(μ.withDensity (ψ ∘ ‖·‖)).comap Subtype.val` forward to the
product `μ.toSphere × (volumeIoiPow (d - 1)).withDensity (ψ ∘ Subtype.val)`. -/
theorem measurePreserving_homeomorphUnitSphereProd_withDensity_radial_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    [SFinite ((Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity (fun r => ψ (r : ℝ)))] :
    MeasurePreserving (homeomorphUnitSphereProd E)
      ((μ.withDensity (fun x : E => ψ ‖x‖)).comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E))
      (μ.toSphere.prod
        ((Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity (fun r => ψ (r : ℝ)))) := by
  set d := Module.finrank ℝ E
  refine ⟨(homeomorphUnitSphereProd E).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (homeomorphUnitSphereProd E).continuous.measurable hs]
  have hpre_m : MeasurableSet ((homeomorphUnitSphereProd E) ⁻¹' s) :=
    hs.preimage (homeomorphUnitSphereProd E).continuous.measurable
  have hemb : MeasurableEmbedding (Subtype.val : ({(0 : E)}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl
  have himg_m : MeasurableSet (Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s)) :=
    hemb.measurableSet_image.mpr hpre_m
  have hgm : Measurable ((Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s)).indicator
      (fun x : E => ψ ‖x‖)) := (hψ.comp continuous_norm.measurable).indicator himg_m
  rw [comap_subtypeVal_apply (measurableSet_singleton (0 : E)).compl,
    withDensity_apply _ himg_m, ← lintegral_indicator himg_m,
    lintegral_polar_toSphere_volumeIoiPow μ hgm, Measure.prod_apply hs]
  refine lintegral_congr fun u => ?_
  have hm_pre : MeasurableSet (Prod.mk u ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  rw [withDensity_apply _ hm_pre, ← lintegral_indicator hm_pre]
  refine lintegral_congr fun r => ?_
  have hru0 : (r : ℝ) • u.val ∈ ({(0 : E)}ᶜ : Set E) :=
    Set.mem_compl_singleton_iff.mpr (smul_ne_zero r.property.out.ne'
      (ne_of_mem_sphere u.property one_ne_zero))
  have hpol : homeomorphUnitSphereProd E ⟨(r : ℝ) • u.val, hru0⟩ = (u, r) := by
    have h : (homeomorphUnitSphereProd E).symm (u, r) = ⟨(r : ℝ) • u.val, hru0⟩ := Subtype.ext rfl
    rw [← h, (homeomorphUnitSphereProd E).apply_symm_apply]
  have hiff : (r : ℝ) • u.val ∈ Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' s) ↔
      r ∈ Prod.mk u ⁻¹' s := by
    constructor
    · rintro ⟨⟨x, hx0⟩, hxs, hxeq⟩
      have hsub : (⟨x, hx0⟩ : ({(0 : E)}ᶜ : Set E)) = ⟨(r : ℝ) • u.val, hru0⟩ := Subtype.ext hxeq
      rw [hsub] at hxs
      simpa [mem_preimage, hpol] using hxs
    · intro hr
      refine ⟨⟨(r : ℝ) • u.val, hru0⟩, ?_, rfl⟩
      simpa [mem_preimage, hpol] using hr
  by_cases hr : r ∈ Prod.mk u ⁻¹' s
  · rw [indicator_of_mem hr, indicator_of_mem (hiff.mpr hr), norm_smul,
      Real.norm_of_nonneg r.property.out.le, mem_sphere_zero_iff_norm.mp u.property, mul_one]
  · rw [indicator_of_notMem hr, indicator_of_notMem (mt hiff.mp hr)]

end PolarRadialFactorization

/-! ### 4. General Bochner Polar-Coordinate Integration -/

section PolarBochner

/-- **General Polar-Coordinate Bochner Integral (`toSphere` form):**
for any additive Haar measure `μ` on a nontrivial finite-dimensional real normed space `E` and any
integrable `f : E → F`,
$$\int_E f(x)\,d\mu(x)
  = \int_{S^{d-1}} \int_0^\infty r^{d - 1} \cdot f(r u)\,dr\,d\mu.\mathrm{toSphere}(u).$$ -/
theorem integral_polar_toSphere [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Integrable f μ) :
    ∫ x : E, f x ∂μ =
      ∫ u : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r • u.val)) ∂μ.toSphere := by
  set d := Module.finrank ℝ E
  have hcompl : ∫ x : E, f x ∂μ =
      ∫ x : ({(0 : E)}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
    symm
    rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl, restrict_compl_singleton]
  have hf_sub : Integrable (fun x : ({(0 : E)}ᶜ : Set E) => f x.val) (μ.comap Subtype.val) := by
    have hmp_sub := measurePreserving_subtypeVal (μa := μ) (measurableSet_singleton (0 : E)).compl
    have hf_res : Integrable f (μ.restrict ({(0 : E)}ᶜ : Set E)) := by
      rwa [restrict_compl_singleton]
    exact (hmp_sub.integrable_comp_emb
      (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl)).mpr hf_res
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hpt : ∀ x : ({(0 : E)}ᶜ : Set E),
      f (((homeomorphUnitSphereProd E x).2 : ℝ) • ((homeomorphUnitSphereProd E x).1 : E)) =
        f x.val := fun ⟨x, hx⟩ => by
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : x ≠ 0 := hx
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  have hf_prod : Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • p.1.val))
      (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding]
    simpa only [Function.comp_def, hpt] using hf_sub
  rw [hcompl]
  have hcomp := hmp.integral_comp (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • p.1.val))
  simp_rw [hpt] at hcomp
  rw [hcomp, integral_prod _ hf_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      (measurable_subtypeVal.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • f (r • u.val))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

end PolarBochner

end

end ConvexGeom
