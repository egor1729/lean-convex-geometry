/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Polarity
public import ConvexGeom.Spherical.Polar
public import ConvexGeom.Volume.Symmetrization
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import ConvexGeom.Util.Measure
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spherical Probability Measure, Polar Volume Formula, Mean Width, and Dual Urysohn

Built directly on Mathlib's generalized polar coordinate measure `Measure.toSphere`
(`Mathlib.MeasureTheory.Constructions.HaarToSphere`), this file establishes the spherical
integration layer underlying high-dimensional convex geometry.

## Main definitions

* `ConvexGeom.sphereMap`: action of a linear isometry `U : E ≃ₗᵢ[ℝ] E` on `Metric.sphere 0 1`.
* `ConvexGeom.sphereProb`: normalized cone probability measure
  `(μ.toSphere univ)⁻¹ • μ.toSphere` on `Metric.sphere (0 : E) 1` (equals `0` when `finrank = 0`).
* `ConvexGeom.meanWidth`: half mean breadth
  `meanWidth K := ∫ u, supportFn K u ∂(sphereProb volume)` (normalized so
  `meanWidth (bodyClosedBall c r) = r`).

## Main statements

* `ConvexGeom.sphereProb_smul`, `ConvexGeom.sphereProb_eq_of_isAddHaarMeasure`,
  `ConvexGeom.measurePreserving_sphereMap_sphereProb`,
  `ConvexGeom.measurePreserving_sphereNeg_sphereProb`: Haar-normalization independence and
  invariance under antipodal negation and measure-preserving linear isometries.
* `ConvexGeom.addHaar_sphericalSector`: the volume of a sector is the volume of its enclosing
  ball times the spherical probability of its directions.
* `ConvexGeom.addHaar_real_eq_integral_gauge_inv_pow`,
  `ConvexGeom.addHaar_real_polarBody_eq_integral_supportFn_inv_pow`: polar-coordinate volume
  formulas via `gauge` and `supportFn`.
* `ConvexGeom.integral_width_eq_two_mul_meanWidth`, `ConvexGeom.lipschitzWith_meanWidth`,
  `ConvexGeom.meanWidth_linearIsometry`, `ConvexGeom.meanWidth_mapLinearIsometry`:
  algebraic, metric, and invariance properties of `meanWidth`.
* `ConvexGeom.dual_urysohn_inequality`, `ConvexGeom.urysohn_of_santalo`,
  `ConvexGeom.urysohn_of_santalo_at`: dual Urysohn inequality and Santaló–Urysohn bridges.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 1–2
* [S. Artstein-Avidan, A. Giannopoulos, V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 1
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

namespace ConvexGeom

public section

/-! ### 1. Normalized Uniform Spherical Probability Measure -/

section SphereMap

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Action of a linear isometry `U : E ≃ₗᵢ[ℝ] E` on the unit sphere `sphere (0 : E) 1`. -/
def sphereMap (U : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun u := ⟨U u.val, by
    rw [mem_sphere_zero_iff_norm, U.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩
  invFun u := ⟨U.symm u.val, by
    rw [mem_sphere_zero_iff_norm, U.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩
  left_inv u := Subtype.ext (U.symm_apply_apply u.val)
  right_inv u := Subtype.ext (U.apply_symm_apply u.val)
  continuous_toFun := (U.continuous.comp continuous_subtypeVal).subtype_mk fun u => by
    dsimp only [Function.comp_apply]
    rw [mem_sphere_zero_iff_norm, U.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property
  continuous_invFun := (U.symm.continuous.comp continuous_subtypeVal).subtype_mk fun u => by
    dsimp only [Function.comp_apply]
    rw [mem_sphere_zero_iff_norm, U.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property

@[simp]
lemma sphereMap_coe (U : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    ((sphereMap U u : sphere (0 : E) 1) : E) = U u.val := by
  rfl

end SphereMap

section SphereProb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A sector with measurable directions and an open radial interval is measurable. -/
theorem measurableSet_sphericalSector {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s)
    {r : ℝ} (hr : 0 < r) : MeasurableSet (Ioo (0 : ℝ) r • (Subtype.val '' s)) := by
  let r' : Ioi (0 : ℝ) := ⟨r, hr⟩
  have heq : Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (s ×ˢ Iio r')) =
      Ioo (0 : ℝ) r • (Subtype.val '' s) := by
    change _ = Ioo (0 : ℝ) (r' : ℝ) • (Subtype.val '' s)
    rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm, image_image,
      ← image_subtype_val_Ioi_Iio r', image2_image_left, image2_swap, ← image_prod]
    rfl
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl
  rw [← heq]
  exact hemb.measurableSet_image.mpr
    ((hs.prod measurableSet_Iio).preimage (homeomorphUnitSphereProd E).continuous.measurable)

variable [FiniteDimensional ℝ E]

/-- The normalized uniform cone probability measure on `Metric.sphere (0 : E) 1` induced by an
additive Haar measure `μ` on `E` (when `E` is nontrivial; in dimension `0` the sphere is empty
and `sphereProb μ = 0`).

It is independent of the choice of additive Haar measure `μ`
(`sphereProb_eq_of_isAddHaarMeasure`) and invariant under `μ`-preserving linear isometries
(`measurePreserving_sphereMap_sphereProb`). On a Euclidean space it is the unique
`O(E)`-invariant Borel probability measure on `S^{d-1}` and agrees with normalized
`(d - 1)`-dimensional Euclidean Hausdorff surface measure (formalized in
`ConvexGeom.Spherical.HausdorffMeasure` and `ConvexGeom.Volume.SurfaceArea`). -/
@[expose]
noncomputable def sphereProb (μ : Measure E) : Measure (sphere (0 : E) 1) :=
  (μ.toSphere Set.univ)⁻¹ • μ.toSphere

instance instIsProbabilityMeasure_sphereProb [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsProbabilityMeasure (sphereProb μ) where
  measure_univ := by
    have hne0 : μ.toSphere Set.univ ≠ 0 := by
      rw [Measure.toSphere_apply_univ]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
        (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).ne'
    rw [sphereProb, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hne0 (measure_ne_top μ.toSphere Set.univ)]

/-- `μ.toSphere` equals `μ.toSphere univ • sphereProb μ` in any nontrivial space. -/
lemma toSphere_eq_smul_sphereProb [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.toSphere = (μ.toSphere Set.univ) • sphereProb μ := by
  have hne0 : μ.toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).ne'
  rw [sphereProb, smul_smul, ENNReal.mul_inv_cancel hne0 (measure_ne_top μ.toSphere Set.univ),
    one_smul]

/-- **General Polar-Coordinate Lintegral (`sphereProb` form):**
`∫⁻ x, f x ∂μ = (d * μ (ball 0 1)) * ∫⁻ u ∂sphereProb μ, ∫⁻ r in Ioi 0, r^(d-1) * f (r • u)`. -/
theorem lintegral_polar_sphereProb [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f x ∂μ =
      ((Module.finrank ℝ E : ℝ≥0∞) * μ (ball (0 : E) 1)) *
        ∫⁻ u : sphere (0 : E) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • u.val))
            ∂(sphereProb μ) := by
  rw [lintegral_polar_toSphere μ hf, toSphere_eq_smul_sphereProb μ, lintegral_smul_measure,
    smul_eq_mul, Measure.toSphere_apply_univ]

/-- **Star-Shaped Cone Volume Formula (`sphereProb` form):**
for measurable `s ⊆ S^{d-1}` and measurable `R : S^{d-1} → ℝ` positive on `s`:
`μ {r • u | u ∈ s, 0 < r ≤ R u} = μ (closedBall 0 1) * ∫⁻ u in s, ofReal (R u ^ d) ∂sphereProb μ`.
-/
theorem addHaar_starSet_cone_sphereProb [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s)
    {R : sphere (0 : E) 1 → ℝ} (hRm : Measurable R) (hR_pos : ∀ u ∈ s, 0 < R u) :
    μ {x : E | ∃ (r : ℝ) (u : sphere (0 : E) 1), 0 < r ∧ u ∈ s ∧ r ≤ R u ∧ x = r • u.val} =
      μ (closedBall (0 : E) 1) *
        ∫⁻ u in s, ENNReal.ofReal (R u ^ Module.finrank ℝ E) ∂(sphereProb μ) := by
  set d := Module.finrank ℝ E
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [addHaar_starSet_cone_toSphere μ hs hRm hR_pos, toSphere_eq_smul_sphereProb μ,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, Measure.toSphere_apply_univ,
    ← Measure.addHaar_closedBall_eq_addHaar_ball μ 0 1, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel hd0 (ENNReal.natCast_ne_top d), one_mul]

/-- **General Polar-Coordinate Bochner Integral (`sphereProb` form):**
`∫ x, f x ∂μ = d * μ.real (ball 0 1) * ∫ u ∂sphereProb μ, ∫ r in Ioi 0, r^(d-1) • f (r • u)`. -/
theorem integral_polar_sphereProb [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Integrable f μ) :
    ∫ x : E, f x ∂μ =
      ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1)) •
        ∫ u : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r • u.val)) ∂(sphereProb μ) := by
  rw [integral_polar_toSphere μ hf, toSphere_eq_smul_sphereProb μ, integral_smul_measure,
    Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

/-- The volume of a spherical sector of radius `r` is the volume of the ball times the
spherical probability of its directions. -/
theorem addHaar_sphericalSector [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s) {r : ℝ} (hr : 0 < r) :
    μ (Ioo (0 : ℝ) r • (Subtype.val '' s)) = μ (ball (0 : E) r) * sphereProb μ s := by
  have hd : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hB : μ (ball (0 : E) 1) ≠ 0 :=
    (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).ne'
  have hunit : μ (ball (0 : E) 1) * sphereProb μ s =
      μ (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [sphereProb, smul_apply, smul_eq_mul, Measure.toSphere_apply_univ, μ.toSphere_apply' hs,
      ENNReal.mul_inv (Or.inl hd) (Or.inl (ENNReal.natCast_ne_top _))]
    calc
      _ = ((μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1)) *
          ((Module.finrank ℝ E : ℝ≥0∞)⁻¹ * Module.finrank ℝ E) *
          μ (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hB measure_ball_lt_top.ne,
        ENNReal.inv_mul_cancel hd (ENNReal.natCast_ne_top _), one_mul, one_mul]
  have hI : Ioo (0 : ℝ) r = r • Ioo (0 : ℝ) 1 := by
    rw [LinearOrderedField.smul_Ioo hr, mul_zero, mul_one]
  rw [hI, smul_assoc, μ.addHaar_smul_of_nonneg hr.le, ← hunit, μ.addHaar_ball_of_pos 0 hr,
    mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Scaling the ambient measure scales `Measure.toSphere` by the same factor. -/
lemma toSphere_smul (μ : Measure E) (c : ℝ≥0∞) :
    (c • μ).toSphere = c • μ.toSphere := by
  ext s hs
  rw [Measure.toSphere_apply' (c • μ) hs, smul_apply, smul_apply,
    Measure.toSphere_apply' μ hs, smul_eq_mul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- `sphereProb` is invariant under rescaling the ambient measure by any `0 < c < ∞`. -/
theorem sphereProb_smul (μ : Measure E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    sphereProb (c • μ) = sphereProb μ := by
  rw [sphereProb, sphereProb, toSphere_smul, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, mul_one]

/-- **Haar-normalization independence of `sphereProb`:**
any two additive Haar measures on `E` induce the exact same normalized spherical probability
measure on `Metric.sphere (0 : E) 1`. -/
theorem sphereProb_eq_of_isAddHaarMeasure
    (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    sphereProb μ = sphereProb ν := by
  obtain ⟨c, hc0, hctop, hμ⟩ := addHaar_eq_smul_addHaar μ ν
  rw [hμ]
  exact sphereProb_smul ν hc0 hctop

omit [FiniteDimensional ℝ E] in
/-- Any linear isometry preserving `μ` preserves `μ.toSphere`. -/
theorem measurePreserving_sphereMap_toSphere
    (μ : Measure E) (U : E ≃ₗᵢ[ℝ] E)
    (hU : MeasurePreserving U μ μ) :
    MeasurePreserving (sphereMap U) μ.toSphere μ.toSphere := by
  refine ⟨(sphereMap U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereMap U).continuous.measurable hs,
    μ.toSphere_apply' ((sphereMap U).continuous.measurable hs), μ.toSphere_apply' hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap U ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, hUs, rfl⟩, rfl⟩
      exact ⟨t, ht, U u, ⟨U u, by simpa [mem_sphere_zero_iff_norm] using hu, hUs, rfl⟩,
        by rw [map_smul]⟩
    · rintro ⟨t, ht, _, ⟨v, hv, hvs, rfl⟩, hUx⟩
      refine ⟨t, ht, U.symm v, ⟨U.symm v, by simpa [mem_sphere_zero_iff_norm] using hv, ?_, rfl⟩,
        ?_⟩
      · show sphereMap U ⟨U.symm v, _⟩ ∈ s
        have heq : sphereMap U ⟨U.symm v, by simpa [mem_sphere_zero_iff_norm] using hv⟩ =
            ⟨v, hv⟩ := by ext; simp
        rwa [heq]
      · apply U.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hUx]
  rw [hpre, hU.measure_preimage (measurableSet_sphericalSector hs one_pos).nullMeasurableSet]

omit [FiniteDimensional ℝ E] in
/-- Any linear isometry preserving `μ` preserves the uniform spherical probability measure. -/
theorem measurePreserving_sphereMap_sphereProb
    (μ : Measure E) (U : E ≃ₗᵢ[ℝ] E)
    (hU : MeasurePreserving U μ μ) :
    MeasurePreserving (sphereMap U) (sphereProb μ) (sphereProb μ) := by
  have hmp := measurePreserving_sphereMap_toSphere μ U hU
  refine ⟨hmp.measurable, ?_⟩
  rw [sphereProb, Measure.map_smul, hmp.map_eq]
  exact hmp.measurable.aemeasurable

/-- Antipodal negation `u ↦ -u` preserves `sphereProb μ` for every add-Haar measure `μ`. -/
theorem measurePreserving_sphereNeg_sphereProb
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)))
      (sphereProb μ) (sphereProb μ) := by
  refine measurePreserving_sphereMap_sphereProb μ (LinearIsometryEquiv.neg ℝ) ?_
  refine ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (LinearIsometryEquiv.neg ℝ).continuous.measurable hs]
  have hpre : (LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' s = (-1 : ℝ) • s := by
    ext x; simp
  rw [hpre, Measure.addHaar_smul]
  simp

end SphereProb

/-! ### 2. Polar-Coordinate Volume Formula for Convex Bodies -/

section PolarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: `gauge K` is continuous on `E` whenever `0 ∈ interior K`. -/
lemma continuous_gauge_of_zero_mem_interior (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    Continuous (gauge (K : Set E)) :=
  K.convex.uniformContinuous_gauge (mem_interior_iff_mem_nhds.mp h0) |>.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: `0 < gauge K u` on `sphere 0 1` when `0 ∈ interior K`. -/
lemma gauge_pos_of_mem_sphere (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    0 < gauge (K : Set E) u :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    (NormedSpace.isVonNBounded_of_isBounded ℝ K.isBounded)).mpr
      (by intro h; simpa [h] using mem_sphere_zero_iff_norm.mp hu)

/-- **Polar-Coordinate Volume Formula (`ℝ≥0∞` form):**
for any `ConvexBody E` with `0 ∈ interior K` and any additive Haar measure `μ` in dimension
`d = finrank ℝ E ≥ 1`:
`μ K = μ (closedBall 0 1) * ∫⁻ u, ENNReal.ofReal ((gauge K u)⁻¹ ^ d) ∂(sphereProb μ)`. -/
theorem addHaar_eq_lintegral_gauge_inv_pow [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    μ (K : Set E) = μ (closedBall (0 : E) 1) *
      ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) ∂(sphereProb μ) := by
  have hnhds : (K : Set E) ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.mp h0
  let R : sphere (0 : E) 1 → ℝ := fun u => (gauge (K : Set E) u.val)⁻¹
  have hR_pos : ∀ u : sphere (0 : E) 1, 0 < R u := fun u =>
    inv_pos.mpr (gauge_pos_of_mem_sphere K h0 u.property)
  have hR_cont : Continuous R :=
    ((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne'
  have hK_eq : (K : Set E) \ {0} =
      {x : E | ∃ (r : ℝ) (u : sphere (0 : E) 1),
        0 < r ∧ u ∈ Set.univ ∧ r ≤ R u ∧ x = r • u.val} := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨hxK, hx0⟩
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_inv_smul_eq_one hx0]⟩
      refine ⟨‖x‖, u, hxn, ?_, eq_norm_smul_normalize hx0⟩
      have hgle : gauge (K : Set E) (‖x‖ • u.val) ≤ 1 := by
        rw [← eq_norm_smul_normalize hx0]; exact gauge_le_one_of_mem hxK
      rw [gauge_smul_of_nonneg hxn.le, smul_eq_mul] at hgle
      rw [show R u = (gauge (K : Set E) u.val)⁻¹ from rfl, inv_eq_one_div,
        le_div_iff₀ (gauge_pos_of_mem_sphere K h0 u.property)]
      exact hgle
    · rintro ⟨r, u, hr, hrR, rfl⟩
      refine ⟨?_, smul_ne_zero hr.ne' (ne_of_mem_sphere u.property one_ne_zero)⟩
      have hgle : gauge (K : Set E) (r • u.val) ≤ 1 := by
        rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
        rw [show R u = (gauge (K : Set E) u.val)⁻¹ from rfl, inv_eq_one_div,
          le_div_iff₀ (gauge_pos_of_mem_sphere K h0 u.property)] at hrR
        exact hrR
      exact K.isClosed.closure_eq ▸ (gauge_le_one_iff_mem_closure K.convex hnhds).mp hgle
  rw [← measure_sdiff_null (measure_singleton (0 : E)), hK_eq]
  simpa only [Measure.restrict_univ] using
    addHaar_starSet_cone_sphereProb μ MeasurableSet.univ hR_cont.measurable fun u _ => hR_pos u

/-- **Polar-Coordinate Volume Formula (real-valued Bochner integral form):**
`μ.real K = μ.real (closedBall 0 1) * ∫ u, (gauge K u)⁻¹ ^ d ∂(sphereProb μ)`. -/
theorem addHaar_real_eq_integral_gauge_inv_pow [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    μ.real (K : Set E) = μ.real (closedBall (0 : E) 1) *
      ∫ u : sphere (0 : E) 1,
        (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E ∂(sphereProb μ) := by
  have hcont : Continuous (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) :=
    (((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow _
  have hint : Integrable (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (sphereProb μ) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[sphereProb μ] fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E :=
    Filter.Eventually.of_forall fun u =>
      pow_nonneg (inv_nonneg.mpr (gauge_pos_of_mem_sphere K h0 u.property).le) _
  have hlin := addHaar_eq_lintegral_gauge_inv_pow μ K h0
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hlin
  have htoReal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (integral_nonneg fun u =>
      pow_nonneg (inv_nonneg.mpr (gauge_pos_of_mem_sphere K h0 u.property).le) _)]
    at htoReal
  exact htoReal

/-- **Polar Volume Formula for Polar Bodies:**
for any `K : ConvexBody E` with `0 ∈ interior K` and any add-Haar measure `μ`:
`μ.real (polarBody K) = μ.real (closedBall 0 1) * ∫ u, (supportFn K u)⁻¹ ^ d ∂(sphereProb μ)`. -/
theorem addHaar_real_polarBody_eq_integral_supportFn_inv_pow [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    μ.real (polarBody (K : Set E)) = μ.real (closedBall (0 : E) 1) *
      ∫ u : sphere (0 : E) 1,
        (supportFn K u.val)⁻¹ ^ Module.finrank ℝ E ∂(sphereProb μ) := by
  have h0pol : (0 : E) ∈ interior ((bodyPolar (K : Set E) h0 : ConvexBody E) : Set E) := by
    rw [coe_bodyPolar]
    exact zero_mem_interior_polarBody_of_isBounded K.isBounded
  have h := addHaar_real_eq_integral_gauge_inv_pow μ (bodyPolar (K : Set E) h0) h0pol
  rw [coe_bodyPolar] at h
  simp_rw [gauge_polarBody_eq_supportFn K (interior_subset h0)] at h
  exact h

end PolarVolume

/-! ### 3. Mean Width and Its Calculus -/

section MeanWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Mean width** (half mean breadth) of a convex body `K : ConvexBody E`:
`meanWidth K = ∫ u ∈ S^{d-1}, supportFn K u dσ(u)`, normalized so `meanWidth B(c, r) = r`. -/
@[expose]
noncomputable def meanWidth (K : ConvexBody E) : ℝ :=
  ∫ u : sphere (0 : E) 1, supportFn K u.val ∂(sphereProb (volume : Measure E))

lemma integrable_supportFn_sphereProb [Nontrivial E] (K : ConvexBody E) :
    Integrable (fun u : sphere (0 : E) 1 => supportFn K u.val) (sphereProb (volume : Measure E)) :=
  ((continuous_supportFn K).comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Minkowski additivity of mean width: `meanWidth (K + L) = meanWidth K + meanWidth L`. -/
theorem meanWidth_add [Nontrivial E] (K L : ConvexBody E) :
    meanWidth (K + L) = meanWidth K + meanWidth L := by
  simp only [meanWidth, supportFn_minkowski_add]
  exact integral_add (integrable_supportFn_sphereProb K) (integrable_supportFn_sphereProb L)

/-- Positive homogeneity of mean width: `meanWidth (c • K) = c * meanWidth K` for `c ≥ 0`. -/
theorem meanWidth_smul (K : ConvexBody E) {c : ℝ} (hc : 0 ≤ c) :
    meanWidth (c • K) = c * meanWidth K := by
  simp only [meanWidth, supportFn_body_smul K hc]
  exact integral_const_mul c _

/-- Negation invariance: `meanWidth ((-1) • K) = meanWidth K`. -/
theorem meanWidth_neg_one_smul (K : ConvexBody E) :
    meanWidth ((-1 : ℝ) • K) = meanWidth K := by
  simp only [meanWidth, supportFn_neg_one_smul]
  have hmp := measurePreserving_sphereNeg_sphereProb (E := E) (volume : Measure E)
  simpa [sphereMap_coe] using
    hmp.integral_comp (sphereMap (LinearIsometryEquiv.neg ℝ (E := E))).measurableEmbedding
      (fun u : sphere (0 : E) 1 => supportFn K u.val)

/-- **Mean breadth vs. mean width convention:**
integrating directional width `width K u = supportFn K u + supportFn K (-u)` over the unit
sphere gives `2 * meanWidth K` (so `meanWidth K` is the half mean breadth, normalized to `r` on
balls of radius `r`). -/
theorem integral_width_eq_two_mul_meanWidth [Nontrivial E] (K : ConvexBody E) :
    ∫ u : sphere (0 : E) 1, width K u.val ∂(sphereProb (volume : Measure E)) =
      2 * meanWidth K := by
  have hpoint : ∀ u : sphere (0 : E) 1,
      width K u.val = supportFn K u.val + supportFn ((-1 : ℝ) • K) u.val := fun u => by
    rw [width_eq_supportFn_diff, supportFn_minkowski_add]
  simp_rw [hpoint]
  rw [integral_add (integrable_supportFn_sphereProb K)
    (integrable_supportFn_sphereProb ((-1 : ℝ) • K))]
  change meanWidth K + meanWidth ((-1 : ℝ) • K) = 2 * meanWidth K
  rw [meanWidth_neg_one_smul]
  ring

/-- Singletons have zero mean width (by antipodal symmetry of the sphere). -/
theorem meanWidth_bodySingleton (a : E) :
    meanWidth (bodySingleton a) = 0 := by
  have h1 : meanWidth (bodySingleton a) = meanWidth ((-1 : ℝ) • bodySingleton a) :=
    (meanWidth_neg_one_smul (bodySingleton a)).symm
  have h2 : meanWidth ((-1 : ℝ) • bodySingleton a) = -meanWidth (bodySingleton a) := by
    simp only [meanWidth, supportFn_neg_one_smul, supportFn_bodySingleton, inner_neg_right]
    exact integral_neg _
  linarith

/-- Translation invariance of mean width: `meanWidth (K + {a}) = meanWidth K`. -/
theorem meanWidth_translate [Nontrivial E] (K : ConvexBody E) (a : E) :
    meanWidth (K + bodySingleton a) = meanWidth K := by
  rw [meanWidth_add, meanWidth_bodySingleton, add_zero]

/-- Monotonicity of mean width: `K ⊆ L → meanWidth K ≤ meanWidth L`. -/
theorem meanWidth_mono [Nontrivial E] {K L : ConvexBody E} (hKL : (K : Set E) ⊆ L) :
    meanWidth K ≤ meanWidth L :=
  integral_mono (integrable_supportFn_sphereProb K) (integrable_supportFn_sphereProb L)
    fun u => supportFn_mono hKL u.val

/-- Mean width is always nonnegative. -/
theorem meanWidth_nonneg [Nontrivial E] (K : ConvexBody E) :
    0 ≤ meanWidth K := by
  have hsum : meanWidth K + meanWidth K = meanWidth (K + (-1 : ℝ) • K) := by
    rw [meanWidth_add, meanWidth_neg_one_smul]
  have hnn : 0 ≤ meanWidth (K + (-1 : ℝ) • K) := by
    rw [meanWidth]
    refine integral_nonneg fun u => ?_
    rw [← width_eq_supportFn_diff]
    exact width_nonneg K u.val
  linarith

/-- The closed ball of radius `r ≥ 0` has mean width exactly `r`. -/
theorem meanWidth_bodyClosedBall [Nontrivial E] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    meanWidth (bodyClosedBall c hr) = r := by
  have hsplit : bodyClosedBall c hr = bodySingleton c + bodyClosedBall 0 hr := by
    apply supportFn_injective
    ext u
    rw [supportFn_minkowski_add, supportFn_bodySingleton, supportFn_bodyClosedBall,
      supportFn_bodyClosedBall, inner_zero_left, zero_add]
  rw [hsplit, add_comm, meanWidth_translate]
  simp only [meanWidth, supportFn_bodyClosedBall, inner_zero_left, zero_add]
  have hconst : ∀ u : sphere (0 : E) 1, r * ‖u.val‖ = r := fun u => by
    rw [mem_sphere_zero_iff_norm.mp u.property, mul_one]
  simp_rw [hconst]
  simp [integral_const]

/-- **Mean width is 1-Lipschitz in the Hausdorff metric:**
`|meanWidth K - meanWidth L| ≤ dist K L`. -/
theorem dist_meanWidth_le [Nontrivial E] (K L : ConvexBody E) :
    dist (meanWidth K) (meanWidth L) ≤ dist K L := by
  rw [Real.dist_eq, meanWidth, meanWidth,
    ← integral_sub (integrable_supportFn_sphereProb K) (integrable_supportFn_sphereProb L)]
  have hle : ∀ u : sphere (0 : E) 1,
    |supportFn K u.val - supportFn L u.val| ≤ dist K L := fun u => by
    have hmem : u.val ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp u.property]
    have h1 := BoundedContinuousFunction.dist_coe_le_dist
      (f := supportFnOnBall K) (g := supportFnOnBall L) (⟨u.val, hmem⟩ : closedBall (0 : E) 1)
    rw [← dist_eq_dist_supportFnOnBall] at h1
    simpa [supportFnOnBall_apply, Real.dist_eq] using h1
  calc
    |∫ u : sphere (0 : E) 1, (supportFn K u.val - supportFn L u.val) ∂(sphereProb volume)|
      ≤ ∫ u : sphere (0 : E) 1, |supportFn K u.val - supportFn L u.val| ∂(sphereProb volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _u : sphere (0 : E) 1, dist K L ∂(sphereProb volume) :=
        integral_mono (((integrable_supportFn_sphereProb K).sub
          (integrable_supportFn_sphereProb L)).abs) (integrable_const _) hle
    _ = dist K L := by simp [integral_const]

theorem lipschitzWith_meanWidth [Nontrivial E] :
    LipschitzWith 1 (meanWidth (E := E)) :=
  LipschitzWith.of_dist_le_mul fun K L => by simpa using dist_meanWidth_le K L

/-- Rotation / reflection invariance of mean width: any linear isometry `U : E ≃ₗᵢ[ℝ] E`
preserves `meanWidth`. -/
theorem meanWidth_linearIsometry (U : E ≃ₗᵢ[ℝ] E) (K L : ConvexBody E)
    (hL : ∀ v : E, supportFn L v = supportFn K (U.symm v)) :
    meanWidth L = meanWidth K := by
  simp only [meanWidth, hL]
  have hmp := measurePreserving_sphereMap_sphereProb (volume : Measure E) U.symm
    U.symm.measurePreserving
  simpa [sphereMap_coe] using
    hmp.integral_comp (sphereMap U.symm).measurableEmbedding
      (fun u : sphere (0 : E) 1 => supportFn K u.val)

/-- Direct `mapLinear` form of orthogonal invariance of `meanWidth`. -/
theorem meanWidth_mapLinearIsometry (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    meanWidth (mapLinear U.toLinearIsometry.toContinuousLinearMap K) = meanWidth K :=
  meanWidth_linearIsometry U K _ (supportFn_mapLinearIsometry U K)

/-- Mean width is invariant under Minkowski symmetrization. -/
theorem meanWidth_minkowskiSymm [Nontrivial E] {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    meanWidth (minkowskiSymm hu K) = meanWidth K := by
  have hrefl : meanWidth (reflectBody hu K) = meanWidth K :=
    meanWidth_linearIsometry (reflectHyperplane hu) K (reflectBody hu K) fun v => by
      rw [supportFn_reflectBody, reflectHyperplane_symm]
  have h1 : ∀ v : sphere (0 : E) 1,
      supportFn (minkowskiSymm hu K) v.val =
        (1 / 2 : ℝ) * (supportFn K v.val + supportFn (reflectBody hu K) v.val) := fun v => by
    rw [supportFn_minkowskiSymm, supportFn_reflectBody]; ring
  rw [meanWidth]
  simp_rw [h1]
  rw [integral_const_mul, integral_add (integrable_supportFn_sphereProb K)
    (integrable_supportFn_sphereProb (reflectBody hu K))]
  change (1 / 2 : ℝ) * (meanWidth K + meanWidth (reflectBody hu K)) = meanWidth K
  rw [hrefl]; ring

/-- Mean width is invariant under central symmetrization. -/
theorem meanWidth_centralSymm [Nontrivial E] (K : ConvexBody E) :
    meanWidth (centralSymm K) = meanWidth K := by
  have h1 : ∀ v : sphere (0 : E) 1,
      supportFn (centralSymm K) v.val =
        (1 / 2 : ℝ) * (supportFn K v.val + supportFn ((-1 : ℝ) • K) v.val) := fun v => by
    rw [supportFn_centralSymm, width_eq_supportFn_diff, supportFn_minkowski_add]; ring
  rw [meanWidth]
  simp_rw [h1]
  rw [integral_const_mul, integral_add (integrable_supportFn_sphereProb K)
    (integrable_supportFn_sphereProb ((-1 : ℝ) • K))]
  change (1 / 2 : ℝ) * (meanWidth K + meanWidth ((-1 : ℝ) • K)) = meanWidth K
  rw [meanWidth_neg_one_smul]; ring

/-! ### 4. Dual Urysohn Inequality and the Santaló–Urysohn Bridge -/

/-- **Dual Urysohn Inequality:**
for any `ConvexBody E` with `0 ∈ interior K` in dimension `d = finrank ℝ E ≥ 1`:
$$(w(K))^{-d} \le \frac{\mathrm{vol}(K^\circ)}{\mathrm{vol}(\overline{B}(0, 1))},$$
or equivalently `(vol(B₁) / vol(K°)) ^ (1 / d) ≤ meanWidth K`. -/
theorem dual_urysohn_inequality [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    ((volume.real (closedBall (0 : E) 1)) / (volume.real (polarBody (K : Set E)))) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨r, hr, hball⟩ := h0
  have h0' : (0 : E) ∈ interior (K : Set E) :=
    mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, hball⟩)
  have hcb_sub : closedBall (0 : E) (r / 2) ⊆ (K : Set E) := fun x hx =>
    hball (by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hx])
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hsup_ge : ∀ u : sphere (0 : E) 1, r / 2 ≤ supportFn K u.val := fun u => by
    have hmem : (r / 2) • u.val ∈ K := hcb_sub (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr2_pos,
        mem_sphere_zero_iff_norm.mp u.property, mul_one])
    calc
      r / 2 = ⟪(r / 2) • u.val, u.val⟫ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp u.property, one_pow, mul_one]
      _ ≤ supportFn K u.val := inner_le_supportFn hmem u.val
  have hconv : ConvexOn ℝ (Ici (r / 2)) (fun x : ℝ => (x ^ d)⁻¹) := by
    have h : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => (x ^ d)⁻¹) := by
      simpa [zpow_neg, zpow_natCast] using (convexOn_zpow (𝕜 := ℝ) (-(d : ℤ)))
    exact h.subset (fun _ hx => lt_of_lt_of_le hr2_pos hx) (convex_Ici (r / 2))
  have hcont_g : ContinuousOn (fun x : ℝ => (x ^ d)⁻¹) (Ici (r / 2)) :=
    (continuousOn_pow d).inv₀ fun x hx => pow_ne_zero d (lt_of_lt_of_le hr2_pos hx).ne'
  have hint_comp : Integrable (fun u : sphere (0 : E) 1 => (supportFn K u.val ^ d)⁻¹)
      (sphereProb (volume : Measure E)) := by
    have hcont : Continuous (fun u : sphere (0 : E) 1 => (supportFn K u.val ^ d)⁻¹) :=
      (((continuous_supportFn K).comp continuous_subtypeVal).pow d).inv₀ fun u =>
        pow_ne_zero d (lt_of_lt_of_le hr2_pos (hsup_ge u)).ne'
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen : (meanWidth K ^ d)⁻¹ ≤
      ∫ u : sphere (0 : E) 1, (supportFn K u.val ^ d)⁻¹ ∂(sphereProb (volume : Measure E)) := by
    simpa [meanWidth, Function.comp_def] using
      hconv.map_integral_le hcont_g isClosed_Ici (Filter.Eventually.of_forall hsup_ge)
        (integrable_supportFn_sphereProb K) hint_comp
  have hpol := addHaar_real_polarBody_eq_integral_supportFn_inv_pow (volume : Measure E) K h0'
  simp_rw [inv_pow] at hpol
  have hvB_pos : 0 < volume.real (closedBall (0 : E) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨by rw [Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1]
              exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩,
           (isCompact_closedBall (0 : E) 1).measure_lt_top⟩
  have hmw_pos : 0 < meanWidth K := by
    calc
      0 < r / 2 := hr2_pos
      _ = ∫ _u : sphere (0 : E) 1, r / 2 ∂(sphereProb (volume : Measure E)) := by
          simp [integral_const]
      _ ≤ meanWidth K :=
        integral_mono (integrable_const _) (integrable_supportFn_sphereProb K) hsup_ge
  have hpol_ratio : (meanWidth K ^ d)⁻¹ ≤
      volume.real (polarBody (K : Set E)) / volume.real (closedBall (0 : E) 1) := by
    rw [hpol, mul_div_cancel_left₀ _ hvB_pos.ne']
    exact hjensen
  have hvpol_pos : 0 < volume.real (polarBody (K : Set E)) := by
    have hpos_inv : 0 < (meanWidth K ^ d)⁻¹ := inv_pos.mpr (pow_pos hmw_pos d)
    have hdiv_pos : 0 < volume.real (polarBody (K : Set E)) / volume.real (closedBall (0 : E) 1) :=
      lt_of_lt_of_le hpos_inv hpol_ratio
    exact (div_pos_iff_of_pos_right hvB_pos).mp hdiv_pos
  have hle_pow : volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K : Set E)) ≤
      meanWidth K ^ d := by
    have := inv_anti₀ (inv_pos.mpr (pow_pos hmw_pos d)) hpol_ratio
    simpa [inv_div] using this
  calc
    (volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K : Set E))) ^ (1 / (d : ℝ))
      ≤ (meanWidth K ^ d) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg hvB_pos.le hvpol_pos.le)
          hle_pow (one_div_nonneg.mpr hd_rpos.le)
    _ = meanWidth K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le,
          mul_one_div_cancel hd_rpos.ne', Real.rpow_one]

/-- **Santaló–Urysohn Bridge:**
if `K` satisfies the Blaschke–Santaló inequality `vol(K) * vol(K°) ≤ vol(B₁)²`, then `K`
satisfies **Urysohn's Inequality**: `(vol(K) / vol(B₁)) ^ (1 / d) ≤ meanWidth K`. -/
theorem urysohn_of_santalo [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (hsantalo : volume.real (K : Set E) * volume.real (polarBody (K : Set E)) ≤
      volume.real (closedBall (0 : E) 1) ^ 2) :
    (volume.real (K : Set E) / volume.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  set d := Module.finrank ℝ E
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hvB_pos : 0 < volume.real (closedBall (0 : E) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨by rw [Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1]
              exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩,
           (isCompact_closedBall (0 : E) 1).measure_lt_top⟩
  have h0pol : (0 : E) ∈ interior (polarBody (K : Set E)) :=
    zero_mem_interior_polarBody_of_isBounded K.isBounded
  have hvpol_pos : 0 < volume.real (polarBody (K : Set E)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, (isCompact_polarBody_of_zero_mem_interior h0).measure_lt_top⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0pol
    obtain ⟨r, hr, hball⟩ := h0pol
    exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).trans_le (measure_mono hball)
  have hratio : volume.real (K : Set E) / volume.real (closedBall (0 : E) 1) ≤
      volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K : Set E)) := by
    rw [div_le_div_iff₀ hvB_pos hvpol_pos]
    simpa [sq] using hsantalo
  exact (Real.rpow_le_rpow (div_nonneg measureReal_nonneg hvB_pos.le) hratio
    (one_div_nonneg.mpr hd_rpos.le)).trans (dual_urysohn_inequality K h0)

/-- **Santaló–Urysohn Bridge (arbitrary interior center `z ∈ interior K`):**
if `K` satisfies the Blaschke–Santaló inequality about some interior point `z ∈ interior K`
(such as its Santaló point), then `K` satisfies Urysohn's inequality
`(vol(K) / vol(B₁)) ^ (1 / d) ≤ meanWidth K`. -/
theorem urysohn_of_santalo_at [Nontrivial E]
    (K : ConvexBody E) {z : E} (hz : z ∈ interior (K : Set E))
    (hsantalo : volume.real (K : Set E) *
        volume.real (polarBody ((fun x : E => x - z) '' (K : Set E))) ≤
      volume.real (closedBall (0 : E) 1) ^ 2) :
    (volume.real (K : Set E) / volume.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  let K' : ConvexBody E := K + bodySingleton (-z)
  have hK'_coe : (K' : Set E) = (fun x : E => x - z) '' (K : Set E) := by
    ext y
    rw [ConvexBody.coe_add, coe_bodySingleton]
    simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨x, hx, _, rfl, rfl⟩; exact ⟨x, hx, by abel⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, -z, rfl, by abel⟩
  have h0' : (0 : E) ∈ interior (K' : Set E) := by
    let e : E ≃ₜ E := Homeomorph.addRight (-z)
    have himg : (K' : Set E) = e '' (K : Set E) := by
      rw [hK'_coe]; ext y; simp [e, sub_eq_add_neg]
    rw [himg, ← e.image_interior]
    exact ⟨z, hz, by simp [e]⟩
  have hvol' : volume.real (K' : Set E) = volume.real (K : Set E) := by
    have hpre : (K' : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
      rw [hK'_coe]
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [Measure.real, Measure.real, hpre, measure_preimage_add]
  have hsantalo' : volume.real (K' : Set E) * volume.real (polarBody (K' : Set E)) ≤
      volume.real (closedBall (0 : E) 1) ^ 2 := by
    rwa [hvol', hK'_coe]
  have hmw : meanWidth K' = meanWidth K := meanWidth_translate K (-z)
  simpa [hvol', hmw] using urysohn_of_santalo K' h0' hsantalo'

end MeanWidth

end

end ConvexGeom
