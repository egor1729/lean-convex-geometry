/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.OriginSymmetric
public import ConvexGeom.Volume.BrunnConcavity
public import ConvexGeom.Volume.DirectionalSteiner
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Integral

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Centroids of Convex Bodies and Grünbaum's Halfspace Inequality

This module develops the centroid (barycenter) of a convex body `K : ConvexBody E` with respect to
an additive Haar measure, establishes change-of-variables formulas for set integrals and set
averages under linear and affine equivalences, proves affine equivariance and interior membership
of the centroid, and proves **Grünbaum's Halfspace Inequality (1960)**.

## Main definitions

* `ConvexGeom.centroid`: the centroid `⨍ x in (K : Set E), x ∂μ`.

## Main statements

* `ConvexGeom.setIntegral_image_linearEquiv`, `ConvexGeom.setAverage_image_linearEquiv`,
  `ConvexGeom.setAverage_image_affineEquiv`: add-Haar change of variables for Bochner set
  integrals and set averages under invertible linear and affine maps.
* `ConvexGeom.centroid_vadd_eq`, `ConvexGeom.centroid_linearEquiv_eq`,
  `ConvexGeom.centroid_affineEquiv_eq`, `ConvexGeom.centroid_eq_zero_of_isOriginSymmetric`,
  `ConvexGeom.centroid_bodyClosedBall`, `ConvexGeom.centroid_mem_interior`: affine equivariance,
  symmetry, and interiority of the centroid.
* `ConvexGeom.grunbaum_one_dim`: sharp 1D Grünbaum inequality for compactly supported
  `1 / m`-concave densities with zero first moment.
* `ConvexGeom.grunbaum_inequality_strict`, `ConvexGeom.grunbaum_inequality`,
  `ConvexGeom.grunbaum_inequality_addHaar`, `ConvexGeom.grunbaum_inequality_exp`:
  **Grünbaum's Halfspace Inequality** — every closed (or open) halfspace through the centroid of a
  convex body `K` in dimension `d` contains at least `(d / (d + 1)) ^ d ≥ e⁻¹` of its volume.

## References

* [B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific J.
  Math. 10 (1960), 1257–1261][grunbaum1960].
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], §1.2.1.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Basic Definition and Measure-Scaling / Jensen Properties -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]

/-- The centroid of `K` with respect to `μ`, using Mathlib's set average. -/
noncomputable def centroid (μ : Measure E) (K : ConvexBody E) : E :=
  ⨍ x in (K : Set E), x ∂μ

/-- Scaling the measure by a positive finite constant preserves the centroid. -/
theorem centroid_smul_measure (μ : Measure E) (K : ConvexBody E)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    centroid (c • μ) K = centroid μ K := by
  unfold centroid
  rw [setAverage_eq', setAverage_eq', smul_apply, smul_eq_mul, Measure.restrict_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hct), smul_smul, mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc hct, mul_one]

variable [CompleteSpace E] [BorelSpace E]

/-- The centroid lies in a convex body of positive measure. -/
theorem centroid_mem (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (K : ConvexBody E)
    (hK : μ (K : Set E) ≠ 0) : centroid μ K ∈ (K : Set E) :=
  K.convex.set_average_mem K.isClosed hK K.isCompact.measure_lt_top.ne
    (ae_restrict_mem K.isClosed.measurableSet)
    (continuous_id.continuousOn.integrableOn_compact K.isCompact)

/-- Continuous linear maps commute with averaging over a convex body. -/
theorem map_centroid (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (K : ConvexBody E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) :
    L (centroid μ K) = ⨍ x in (K : Set E), L x ∂μ := by
  have hi : IntegrableOn (fun x : E => x) (K : Set E) μ :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  rw [centroid, setAverage_eq, setAverage_eq, map_smul, L.integral_comp_comm hi]

/-- The centered integral `∫ x in K, (x - centroid μ K) ∂μ` vanishes whenever `μ K ≠ 0`. -/
theorem integral_sub_centroid_eq_zero (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) :
    ∫ x in (K : Set E), (x - centroid μ K) ∂μ = 0 := by
  have hi : IntegrableOn (fun x : E => x) (K : Set E) μ :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  have hfin : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hreal_ne : μ.real (K : Set E) ≠ 0 := (ENNReal.toReal_pos hK hfin).ne'
  rw [integral_sub hi (integrableOn_const hfin), setIntegral_const, centroid, setAverage_eq,
    smul_smul, mul_inv_cancel₀ hreal_ne, one_smul, sub_self]

end Basic

/-! ### 2. Add-Haar Change of Variables for Set Integrals and Set Averages -/

section ChangeOfVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pushforward of an additive Haar measure by a linear equivalence `L : E ≃ₗ[ℝ] E`. -/
theorem map_linearEquiv_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃ₗ[ℝ] E) :
    Measure.map L μ = ENNReal.ofReal |LinearMap.det (L.symm : E →ₗ[ℝ] E)| • μ := by
  ext s hs
  have hLm : Measurable (L : E → E) := L.toContinuousLinearEquiv.continuous.measurable
  rw [Measure.map_apply hLm hs, smul_apply, smul_eq_mul]
  have hpre : L ⁻¹' s = (L.symm : E →ₗ[ℝ] E) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨L x, hx, L.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hpre, Measure.addHaar_image_linearMap]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation invariance of set integrals for a left-invariant measure. -/
theorem setIntegral_vadd (μ : Measure E) [μ.IsAddLeftInvariant]
    {s : Set E} (hs : MeasurableSet s) (v : E) (g : E → F) :
    ∫ y in v +ᵥ s, g y ∂μ = ∫ x in s, g (v + x) ∂μ := by
  have hsv : MeasurableSet (v +ᵥ s) := hs.const_vadd v
  rw [← integral_indicator hsv, ← integral_indicator hs,
    ← integral_add_left_eq_self ((v +ᵥ s).indicator g) v]
  congr 1
  ext x
  by_cases hx : x ∈ s
  · have hmem : v + x ∈ v +ᵥ s := ⟨x, hx, rfl⟩
    rw [indicator_of_mem hmem, indicator_of_mem hx]
  · have hnmem : v + x ∉ v +ᵥ s := by
      rintro ⟨y, hy, hxy⟩
      have : y = x := add_left_cancel hxy
      exact hx (this ▸ hy)
    rw [indicator_of_notMem hnmem, indicator_of_notMem hx]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation invariance of set averages for a left-invariant measure. -/
theorem setAverage_vadd (μ : Measure E) [μ.IsAddLeftInvariant]
    {s : Set E} (hs : MeasurableSet s) (v : E) (g : E → F) :
    ⨍ y in v +ᵥ s, g y ∂μ = ⨍ x in s, g (v + x) ∂μ := by
  rw [setAverage_eq, setAverage_eq, Measure.real, measure_vadd, ← Measure.real,
    setIntegral_vadd μ hs v g]

/-- Linear change of variables for Bochner set integrals under `L : E ≃ₗ[ℝ] E`. -/
theorem setIntegral_image_linearEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) {s : Set E} (hs : MeasurableSet s) (g : E → F) :
    ∫ y in L '' s, g y ∂μ =
      |LinearMap.det (L : E →ₗ[ℝ] E)| • ∫ x in s, g (L x) ∂μ := by
  have hdet_mul : LinearMap.det (L.symm : E →ₗ[ℝ] E) * LinearMap.det (L : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (L.symm : E →ₗ[ℝ] E) ∘ₗ (L : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  have habs_mul : |LinearMap.det (L.symm : E →ₗ[ℝ] E)| * |LinearMap.det (L : E →ₗ[ℝ] E)| = 1 := by
    rw [← abs_mul, hdet_mul, abs_one]
  have hemb : MeasurableEmbedding L := L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hLs : MeasurableSet (L '' s) := hemb.measurableSet_image.mpr hs
  have hmap : ∫ y, (L '' s).indicator g y ∂(Measure.map L μ) =
      ∫ x, (L '' s).indicator g (L x) ∂μ :=
    hemb.integral_map ((L '' s).indicator g)
  have hind : (fun x => (L '' s).indicator g (L x)) = s.indicator (fun x => g (L x)) := by
    ext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem (mem_image_of_mem L hx), indicator_of_mem hx]
    · have hnmem : L x ∉ L '' s := by
        rintro ⟨z, hz, hzx⟩
        exact hx (L.injective hzx ▸ hz)
      rw [indicator_of_notMem hnmem, indicator_of_notMem hx]
  rw [map_linearEquiv_addHaar μ L, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hind, integral_indicator hLs,
    integral_indicator hs] at hmap
  have hmul := congrArg (fun v : F => |LinearMap.det (L : E →ₗ[ℝ] E)| • v) hmap
  rw [smul_smul, mul_comm |LinearMap.det (L : E →ₗ[ℝ] E)|, habs_mul, one_smul] at hmul
  exact hmul

/-- Linear change of variables for set averages under `L : E ≃ₗ[ℝ] E`. -/
theorem setAverage_image_linearEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) {s : Set E} (hs : MeasurableSet s) (g : E → F) :
    ⨍ y in L '' s, g y ∂μ = ⨍ x in s, g (L x) ∂μ := by
  have hdet_ne : |LinearMap.det (L : E →ₗ[ℝ] E)| ≠ 0 := by
    have hdet_mul : LinearMap.det (L.symm : E →ₗ[ℝ] E) * LinearMap.det (L : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (L.symm : E →ₗ[ℝ] E) ∘ₗ (L : E →ₗ[ℝ] E) = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    exact abs_ne_zero.mpr fun h0 => by simp [h0] at hdet_mul
  rw [setAverage_eq, setAverage_eq, setIntegral_image_linearEquiv μ L hs g]
  have hvol : μ.real (L '' s) = |LinearMap.det (L : E →ₗ[ℝ] E)| * μ.real s := by
    rw [Measure.real, show L '' s = (L : E →ₗ[ℝ] E) '' s from rfl,
      Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← Measure.real]
  rw [hvol, mul_inv, smul_smul,
    show |LinearMap.det (L : E →ₗ[ℝ] E)|⁻¹ * (μ.real s)⁻¹ * |LinearMap.det (L : E →ₗ[ℝ] E)| =
      (μ.real s)⁻¹ by field_simp [hdet_ne]]

/-- Affine change of variables for Bochner set integrals under `A : E ≃ᵃ[ℝ] E`. -/
theorem setIntegral_image_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {s : Set E} (hs : MeasurableSet s) (g : E → F) :
    ∫ y in A '' s, g y ∂μ =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| • ∫ x in s, g (A x) ∂μ := by
  have hAimg : A '' s = A 0 +ᵥ (A.linear '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
      simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
  have hLs : MeasurableSet (A.linear '' s) :=
    A.linear.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  rw [hAimg, setIntegral_vadd μ hLs (A 0) g, setIntegral_image_linearEquiv μ A.linear hs]
  congr 1
  refine setIntegral_congr_fun hs fun x _ => ?_
  have h := A.map_vadd (0 : E) x
  simpa [vadd_eq_add, add_comm] using congrArg g h.symm

/-- Affine change of variables for set averages under `A : E ≃ᵃ[ℝ] E`. -/
theorem setAverage_image_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {s : Set E} (hs : MeasurableSet s) (g : E → F) :
    ⨍ y in A '' s, g y ∂μ = ⨍ x in s, g (A x) ∂μ := by
  have hAimg : A '' s = A 0 +ᵥ (A.linear '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
      simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
  have hLs : MeasurableSet (A.linear '' s) :=
    A.linear.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  rw [hAimg, setAverage_vadd μ hLs (A 0) g, setAverage_image_linearEquiv μ A.linear hs]
  refine setAverage_congr_fun hs (ae_of_all _ fun x _ => ?_)
  have h := A.map_vadd (0 : E) x
  simpa [vadd_eq_add, add_comm] using congrArg g h.symm

end ChangeOfVariables

/-! ### 3. Affine Equivariance, Symmetry, and Interiority of the Centroid -/

section AffineTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- All additive Haar measures on `E` yield the same centroid. -/
theorem centroid_addHaar_eq_volume (μ : Measure E) [μ.IsAddHaarMeasure] (K : ConvexBody E) :
    centroid μ K = centroid volume K := by
  obtain ⟨c, hc0, hct, hμ⟩ := addHaar_eq_smul_volume μ
  rw [hμ]
  exact centroid_smul_measure volume K hc0 hct

/-- The centered inner product `x ↦ ⟪x - centroid μ K, u⟫` integrates to zero over `K`. -/
theorem integral_inner_sub_centroid_eq_zero (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) (u : E) :
    ∫ x in (K : Set E), ⟪x - centroid μ K, u⟫ ∂μ = 0 := by
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) u
  have hi : IntegrableOn (fun x : E => x - centroid μ K) (K : Set E) μ :=
    (continuous_id.sub continuous_const).continuousOn.integrableOn_compact K.isCompact
  have hL : ∀ x : E, ⟪x - centroid μ K, u⟫ = L (x - centroid μ K) := fun x => by
    simp [L, real_inner_comm]
  simp_rw [hL]
  rw [L.integral_comp_comm hi, integral_sub_centroid_eq_zero μ K hK, map_zero]

/-- Translation equivariance of the centroid for bodies of positive add-Haar measure. -/
theorem centroid_vadd_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {K K' : ConvexBody E} {v : E} (hK : μ (K : Set E) ≠ 0)
    (hK' : (K' : Set E) = v +ᵥ (K : Set E)) :
    centroid μ K' = v + centroid μ K := by
  have hfin : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hreal_ne : μ.real (K : Set E) ≠ 0 := (ENNReal.toReal_pos hK hfin).ne'
  have hi : IntegrableOn (fun x : E => x) (K : Set E) μ :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  rw [centroid, hK', setAverage_vadd μ K.isClosed.measurableSet v (fun x => x), setAverage_eq,
    integral_add (integrableOn_const hfin) hi, setIntegral_const, smul_add, smul_smul,
    inv_mul_cancel₀ hreal_ne, one_smul, centroid, setAverage_eq]

/-- Linear equivariance of the centroid under any invertible linear map `L : E ≃ₗ[ℝ] E`. -/
theorem centroid_linearEquiv_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {K K' : ConvexBody E} (L : E ≃ₗ[ℝ] E) (hK' : (K' : Set E) = L '' (K : Set E)) :
    centroid μ K' = L (centroid μ K) := by
  rw [centroid, hK', setAverage_image_linearEquiv μ L K.isClosed.measurableSet (fun x => x)]
  exact (map_centroid μ K L.toContinuousLinearEquiv.toContinuousLinearMap).symm

/-- Linear equivariance of the centroid in terms of `ConvexGeom.mapLinear`. -/
theorem centroid_mapLinear_equiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) (K : ConvexBody E) :
    centroid μ (mapLinear L.toContinuousLinearEquiv.toContinuousLinearMap K) = L (centroid μ K) :=
  centroid_linearEquiv_eq μ L (coe_mapLinear L.toContinuousLinearEquiv.toContinuousLinearMap K)

/-- Affine equivariance of the centroid for bodies of positive add-Haar measure. -/
theorem centroid_affineEquiv_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {K K' : ConvexBody E} (A : E ≃ᵃ[ℝ] E) (hK : μ (K : Set E) ≠ 0)
    (hK' : (K' : Set E) = A '' (K : Set E)) :
    centroid μ K' = A (centroid μ K) := by
  let KL : ConvexBody E := mapLinear A.linear.toContinuousLinearEquiv.toContinuousLinearMap K
  have hKL_pos : μ (KL : Set E) ≠ 0 := by
    rw [coe_mapLinear]
    change μ ((A.linear : E →ₗ[ℝ] E) '' (K : Set E)) ≠ 0
    rw [Measure.addHaar_image_linearMap]
    have hdet_ne : |LinearMap.det (A.linear : E →ₗ[ℝ] E)| ≠ 0 := by
      have hdet_mul : LinearMap.det (A.linear.symm : E →ₗ[ℝ] E) *
          LinearMap.det (A.linear : E →ₗ[ℝ] E) = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : (A.linear.symm : E →ₗ[ℝ] E) ∘ₗ (A.linear : E →ₗ[ℝ] E) = LinearMap.id := by
          ext x; simp
        rw [hcomp, LinearMap.det_id]
      exact abs_ne_zero.mpr fun h0 => by simp [h0] at hdet_mul
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (abs_nonneg _) hdet_ne.symm)).ne' hK
  have hK'_vadd : (K' : Set E) = A 0 +ᵥ (KL : Set E) := by
    rw [hK', coe_mapLinear]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
      simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
  rw [centroid_vadd_eq μ hKL_pos hK'_vadd, centroid_mapLinear_equiv μ A.linear K]
  simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) (centroid μ K)).symm

/-- Every origin-symmetric convex body has centroid `0`. -/
theorem centroid_eq_zero_of_isOriginSymmetric (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) :
    centroid μ K = 0 := by
  have hneg : (K : Set E) = (LinearEquiv.neg ℝ (M := E)) '' (K : Set E) := by
    ext x
    constructor
    · intro hx
      exact ⟨-x, hsym x hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩
      exact hsym y hy
  have heq : centroid μ K = -centroid μ K :=
    centroid_linearEquiv_eq μ (LinearEquiv.neg ℝ (M := E)) hneg
  have h2 : (2 : ℝ) • centroid μ K = 0 := by
    rw [two_smul]
    calc
      centroid μ K + centroid μ K = centroid μ K + -centroid μ K := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The centroid of a Euclidean closed ball of positive radius is its center. -/
theorem centroid_bodyClosedBall (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : E) {r : ℝ} (hr : 0 < r) :
    centroid μ (bodyClosedBall c hr.le) = c := by
  have h0_pos : μ (bodyClosedBall (0 : E) hr.le : Set E) ≠ 0 := by
    rw [coe_bodyClosedBall]
    exact (measure_closedBall_pos μ 0 hr).ne'
  have hvadd : (bodyClosedBall c hr.le : Set E) = c +ᵥ (bodyClosedBall (0 : E) hr.le : Set E) := by
    simp
  have hsym0 : IsOriginSymmetric (bodyClosedBall (0 : E) hr.le : Set E) := by
    rw [coe_bodyClosedBall]
    exact isOriginSymmetric_closedBall r
  rw [centroid_vadd_eq μ h0_pos hvadd, centroid_eq_zero_of_isOriginSymmetric μ _ hsym0, add_zero]

/-- For a convex body of positive add-Haar measure, the centroid lies in the interior of `K`. -/
theorem centroid_mem_interior (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) :
    centroid μ K ∈ interior (K : Set E) := by
  have hnull : μ ((K : Set E) \ interior (K : Set E)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) (K.convex.addHaar_frontier μ)
  have hint_eq : μ (interior (K : Set E)) = μ (K : Set E) := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc
      μ (K : Set E) = μ (interior (K : Set E) ∪ ((K : Set E) \ interior (K : Set E))) := by
        rw [union_sdiff_cancel interior_subset]
      _ ≤ μ (interior (K : Set E)) + μ ((K : Set E) \ interior (K : Set E)) :=
        measure_union_le _ _
      _ = μ (interior (K : Set E)) := by rw [hnull, add_zero]
  have hint_pos : 0 < μ (interior (K : Set E)) := by
    rw [hint_eq]; exact pos_iff_ne_zero.mpr hK
  by_contra hc_not
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hc_not
  set u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu : ∀ x : E, f x = ⟪x, u⟫ := fun x => by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := f)).symm
  have hneg_int : ∀ x ∈ interior (K : Set E), ⟪x - centroid μ K, u⟫ < 0 := fun x hx => by
    rw [inner_sub_left, ← hfu x, ← hfu (centroid μ K)]
    exact sub_neg.mpr (hf x hx)
  have hae_eq : (interior (K : Set E) : Set E) =ᵐ[μ] (K : Set E) := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (sdiff_eq_empty.mpr interior_subset).subset measure_empty, hnull⟩
  have hint_zero : ∫ x in interior (K : Set E), ⟪x - centroid μ K, u⟫ ∂μ = 0 := by
    rw [setIntegral_congr_set hae_eq]
    exact integral_inner_sub_centroid_eq_zero μ K hK u
  have hnonneg_int : ∫ x in interior (K : Set E), -⟪x - centroid μ K, u⟫ ∂μ = 0 := by
    rw [integral_neg, hint_zero, neg_zero]
  have hint_neg : IntegrableOn (fun x => -⟪x - centroid μ K, u⟫) (interior (K : Set E)) μ := by
    have hcont : Continuous (fun x : E => -⟪x - centroid μ K, u⟫) :=
      ((continuous_id.sub continuous_const).inner continuous_const).neg
    exact (hcont.continuousOn.integrableOn_compact K.isCompact).mono_set interior_subset
  have hae_zero : (fun x => -⟪x - centroid μ K, u⟫) =ᵐ[μ.restrict (interior (K : Set E))] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint_neg).mp hnonneg_int
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact neg_nonneg.mpr (hneg_int x hx).le
  have hzero_meas : μ (interior (K : Set E)) = 0 := by
    have hsub : interior (K : Set E) ⊆ {x | -⟪x - centroid μ K, u⟫ ≠ 0} := fun x hx =>
      neg_ne_zero.mpr (hneg_int x hx).ne
    have h1 : μ.restrict (interior (K : Set E)) {x | -⟪x - centroid μ K, u⟫ ≠ 0} = 0 :=
      ae_iff.mp hae_zero
    have h2 : μ (interior (K : Set E)) ≤
        μ.restrict (interior (K : Set E)) {x | -⟪x - centroid μ K, u⟫ ≠ 0} := by
      rw [Measure.restrict_apply' isOpen_interior.measurableSet]
      exact measure_mono (subset_inter hsub Subset.rfl)
    exact le_antisymm (h2.trans_eq h1) bot_le
  exact hint_pos.ne' hzero_meas

end AffineTransport

/-! ### 4. Grünbaum's Halfspace Inequality -/

section Grunbaum

/-- **One-Dimensional Grünbaum Inequality for `1 / m`-Concave Densities:**
if `m ≥ 1` and `f : ℝ → ℝ` is nonnegative, vanishes outside `[a, b]` (`a < 0 < b`), has
`t ↦ f t ^ (1 / m)` concave on `[a, b]`, is integrable with `∫ f > 0` and zero first moment
`∫ t * f t = 0`, then
$$\int_0^\infty f(t)\,dt \ge \left(\frac{m + 1}{m + 2}\right)^{m + 1}
  \int_{-\infty}^\infty f(t)\,dt.$$ -/
theorem grunbaum_one_dim {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_conc : ConcaveOn ℝ (Icc a b) (fun t => f t ^ (1 / (m : ℝ))))
    (hf_int : Integrable f volume) (hf_pos : 0 < ∫ t, f t) (hf_cent : ∫ t, t * f t = 0) :
    (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 1) * (∫ t, f t) ≤
      ∫ t in Ioi (0 : ℝ), f t := by
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have htf_int : Integrable (fun t : ℝ => t * f t) volume := by
    refine (hf_int.const_mul (max |a| |b|)).mono'
      (continuous_id.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Icc a b
    · have habs : |t| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t)]
      exact mul_le_mul_of_nonneg_right habs (hf_nn t)
    · simp [hf_zero t ht]
  -- Split integrals into `Iio 0` and `Ioi 0`.
  set I_pos : ℝ := ∫ t in Ioi (0 : ℝ), f t
  set I_neg : ℝ := ∫ t in Iio (0 : ℝ), f t
  have hsplit : ∀ {ϕ : ℝ → ℝ}, Integrable ϕ volume →
      ∫ t, ϕ t = (∫ t in Iio (0 : ℝ), ϕ t) + ∫ t in Ioi (0 : ℝ), ϕ t := fun {ϕ} hϕ => by
    have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext t
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact lt_or_lt_iff_ne
    have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
      rw [hunion, ae_eq_set]
      refine ⟨measure_mono_null (by simp) measure_empty, ?_⟩
      have hdiff : (univ : Set ℝ) \ ({0} : Set ℝ)ᶜ = {0} := by ext t; simp
      rw [hdiff, Real.volume_singleton]
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_gt ht2 ht1
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union hdisj measurableSet_Ioi hϕ.integrableOn hϕ.integrableOn]
  have hI_sum : ∫ t, f t = I_neg + I_pos := hsplit hf_int
  have hI_pos_nn : 0 ≤ I_pos := setIntegral_nonneg measurableSet_Ioi fun t _ => hf_nn t
  have hI_neg_nn : 0 ≤ I_neg := setIntegral_nonneg measurableSet_Iio fun t _ => hf_nn t
  have hI_pos : 0 < I_pos := by
    by_contra hle
    have h0 : I_pos = 0 := le_antisymm (not_lt.mp hle) hI_pos_nn
    have hae0 : f =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => hf_nn t) hf_int.integrableOn).mp h0
    have htf_pos0 : ∫ t in Ioi (0 : ℝ), t * f t = 0 := by
      have hae_tf : (fun t => t * f t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
        filter_upwards [hae0] with t ht
        simp [ht]
      exact integral_eq_zero_of_ae hae_tf
    have htf_neg0 : ∫ t in Iio (0 : ℝ), -(t * f t) = 0 := by
      have hsp := hsplit htf_int
      rw [hf_cent, htf_pos0, add_zero] at hsp
      rw [integral_neg, ← hsp, neg_zero]
    have hae_neg0 : (fun t => -(t * f t)) =ᵐ[volume.restrict (Iio 0)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ htf_int.neg.integrableOn).mp htf_neg0
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      have ht' : t < 0 := ht
      change (0 : ℝ) ≤ -(t * f t)
      nlinarith [hf_nn t]
    have hf_neg0 : f =ᵐ[volume.restrict (Iio 0)] 0 := by
      filter_upwards [hae_neg0, ae_restrict_mem measurableSet_Iio] with t ht hlt
      have ht' : t < 0 := hlt
      have hmul : t * f t = 0 := by linarith [show -(t * f t) = 0 from ht]
      exact (mul_eq_zero.mp hmul).resolve_left ht'.ne
    have hI_neg0 : I_neg = 0 := integral_eq_zero_of_ae hf_neg0
    linarith [hI_sum]
  have hI_neg : 0 < I_neg := by
    by_contra hle
    have h0 : I_neg = 0 := le_antisymm (not_lt.mp hle) hI_neg_nn
    have hae0 : f =ᵐ[volume.restrict (Iio 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => hf_nn t) hf_int.integrableOn).mp h0
    have htf_neg0 : ∫ t in Iio (0 : ℝ), t * f t = 0 := by
      have hae_tf : (fun t => t * f t) =ᵐ[volume.restrict (Iio 0)] 0 := by
        filter_upwards [hae0] with t ht
        simp [ht]
      exact integral_eq_zero_of_ae hae_tf
    have htf_pos0 : ∫ t in Ioi (0 : ℝ), t * f t = 0 := by
      have hsp := hsplit htf_int
      rw [hf_cent, htf_neg0, zero_add] at hsp
      exact hsp.symm
    have hae_pos0 : (fun t => t * f t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ htf_int.integrableOn).mp htf_pos0
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      exact mul_nonneg ht'.le (hf_nn t)
    have hf_pos0 : f =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hae_pos0, ae_restrict_mem measurableSet_Ioi] with t ht hgt
      have ht' : 0 < t := hgt
      exact (mul_eq_zero.mp ht).resolve_left ht'.ne'
    have hI_pos0 : I_pos = 0 := integral_eq_zero_of_ae hf_pos0
    linarith [hI_sum]
  -- Deduce `f 0 > 0` from concavity and positivity of both half-integrals.
  set r : ℝ → ℝ := fun t => f t ^ (1 / (m : ℝ))
  have hr_nn : ∀ t, 0 ≤ r t := fun t => Real.rpow_nonneg (hf_nn t) _
  have hr_pow : ∀ t, r t ^ m = f t := fun t => by
    dsimp only [r]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (hf_nn t) hm_ne
  have hf0_pos : 0 < f 0 := by
    have hex_neg : ∃ t₁ ∈ Icc a b, t₁ < 0 ∧ 0 < f t₁ := by
      by_contra hall
      push Not at hall
      have hf_le : ∀ t ∈ Iio (0 : ℝ), f t = 0 := fun t ht => by
        by_cases hmem : t ∈ Icc a b
        · exact le_antisymm (hall t hmem ht) (hf_nn t)
        · exact hf_zero t hmem
      have h0 : I_neg = 0 := setIntegral_eq_zero_of_forall_eq_zero hf_le
      linarith
    have hex_pos : ∃ t₂ ∈ Icc a b, 0 < t₂ ∧ 0 < f t₂ := by
      by_contra hall
      push Not at hall
      have hf_le : ∀ t ∈ Ioi (0 : ℝ), f t = 0 := fun t ht => by
        by_cases hmem : t ∈ Icc a b
        · exact le_antisymm (hall t hmem ht) (hf_nn t)
        · exact hf_zero t hmem
      have h0 : I_pos = 0 := setIntegral_eq_zero_of_forall_eq_zero hf_le
      linarith
    rcases hex_neg with ⟨t₁, ht₁_mem, ht₁_lt, hf_t1⟩
    rcases hex_pos with ⟨t₂, ht₂_mem, ht₂_gt, hf_t2⟩
    have hden : 0 < t₂ - t₁ := by linarith
    set w₁ : ℝ := t₂ / (t₂ - t₁)
    set w₂ : ℝ := (-t₁) / (t₂ - t₁)
    have hw₁ : 0 < w₁ := div_pos ht₂_gt hden
    have hw₂ : 0 < w₂ := div_pos (neg_pos.mpr ht₁_lt) hden
    have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hden.ne']; ring
    have hcomb := hf_conc.2 ht₁_mem ht₂_mem hw₁.le hw₂.le hwsum
    have harg : w₁ • t₁ + w₂ • t₂ = 0 := by
      simp only [smul_eq_mul, w₁, w₂]; field_simp [hden.ne']; ring
    rw [harg] at hcomb
    have hr1 : 0 < r t₁ := Real.rpow_pos_of_pos hf_t1 _
    have hr2 : 0 < r t₂ := Real.rpow_pos_of_pos hf_t2 _
    have hr0_pos : 0 < r 0 := by
      have : 0 < w₁ * r t₁ + w₂ * r t₂ := by positivity
      simpa [smul_eq_mul] using this.trans_le hcomb
    rw [← hr_pow 0]
    exact pow_pos hr0_pos m
  have hr0_pos : 0 < r 0 := Real.rpow_pos_of_pos hf0_pos _
  -- Construct the matching cone density `h = 1_{[a₀, s]} * g`.
  set I_tot : ℝ := ∫ t, f t
  set M : ℕ := m + 1
  have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1_rpos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  set s : ℝ := (M : ℝ) * I_pos / f 0
  have hs_pos : 0 < s := by positivity
  set R : ℝ := (I_tot / I_pos) ^ (1 / (M : ℝ))
  have hratio_gt : 1 < I_tot / I_pos := by
    rw [one_lt_div hI_pos, hI_sum]; linarith
  have hR_gt : 1 < R := Real.one_lt_rpow hratio_gt (one_div_pos.mpr hM_rpos)
  have hR_pow : R ^ M = I_tot / I_pos := by
    dsimp only [R]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (div_nonneg hf_pos.le hI_pos.le) (by omega)
  set a₀ : ℝ := s * (1 - R)
  have ha₀_neg : a₀ < 0 := mul_neg_of_pos_of_neg hs_pos (sub_neg.mpr hR_gt)
  have h1_sub_a0 : 1 - a₀ / s = R := by
    dsimp only [a₀]
    rw [mul_div_cancel_left₀ _ hs_pos.ne']
    ring
  set g : ℝ → ℝ := fun t => f 0 * (1 - t / s) ^ m
  set h : ℝ → ℝ := (Icc a₀ s).indicator g
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_const.sub (continuous_id.div_const s)).pow m)
  have hh_int : Integrable h volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
  have hth_int : Integrable (fun t : ℝ => t * h t) volume := by
    have heq : (fun t : ℝ => t * h t) = (Icc a₀ s).indicator (fun t => t * g t) := by
      ext t; by_cases ht : t ∈ Icc a₀ s <;> simp [h, ht]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_id.mul hg_cont).continuousOn.integrableOn_compact isCompact_Icc
  -- Evaluate the integrals of `h` on `Ioi 0`, `Iio 0`, and the first moment `∫ t * h t` via FTC.
  set G : ℝ → ℝ := fun t => -(s / (M : ℝ)) * f 0 * (1 - t / s) ^ M
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x / s) (-(1 / s)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const s)
      simpa only [id_eq, zero_sub] using this
    have h2 := (h1.fun_pow M).const_mul (-(s / (M : ℝ)) * f 0)
    convert h2 using 1
    simp only [g, M, Nat.add_sub_cancel]
    field_simp [hs_pos.ne', hM_rpos.ne']
  have hI_pos_h : ∫ t in Ioi (0 : ℝ), h t = I_pos := by
    have hset : ∫ t in Ioi (0 : ℝ), h t = ∫ t in Ioc (0 : ℝ) s, g t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      have hae : (Ioi (0 : ℝ)).indicator h =ᵐ[volume] (Ioc (0 : ℝ) s).indicator g := by
        have hdiff : Ioi (0 : ℝ) ∩ Icc a₀ s = Ioc (0 : ℝ) s := by
          ext t; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, ha₀_neg.le.trans h1.le, h2⟩
        refine ae_of_all _ fun t => ?_
        simp only [h, indicator_indicator, hdiff]
      exact integral_congr_ae hae
    rw [hset, ← intervalIntegral.integral_of_le hs_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
        (hg_cont.intervalIntegrable 0 s)]
    simp only [G, div_self hs_pos.ne', sub_self, zero_div, sub_zero, one_pow, mul_one,
      zero_pow (by omega : M ≠ 0), mul_zero, neg_mul]
    dsimp only [s]
    field_simp [hM_rpos.ne', hf0_pos.ne']
    ring
  have hI_neg_h : ∫ t in Iio (0 : ℝ), h t = I_neg := by
    have hset : ∫ t in Iio (0 : ℝ), h t = ∫ t in Ioc a₀ 0, g t := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioc]
      have hdiff : Iio (0 : ℝ) ∩ Icc a₀ s = Ico a₀ 0 := by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hs_pos.le⟩
      have h1 : (Iio (0 : ℝ)).indicator h = (Ico a₀ 0).indicator g := by
        ext t; simp only [h, indicator_indicator, hdiff]
      rw [h1, integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ioc]
      exact integral_Ico_eq_integral_Ioc
    rw [hset, ← intervalIntegral.integral_of_le ha₀_neg.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
        (hg_cont.intervalIntegrable a₀ 0)]
    simp only [G, zero_div, sub_zero, one_pow, mul_one, h1_sub_a0, hR_pow]
    have hsM : s / (M : ℝ) * f 0 = I_pos := by
      dsimp only [s]; field_simp [hM_rpos.ne', hf0_pos.ne']
    calc
      -(s / (M : ℝ)) * f 0 - -(s / (M : ℝ)) * f 0 * (I_tot / I_pos)
        = (s / (M : ℝ) * f 0) * (I_tot / I_pos - 1) := by ring
      _ = I_pos * (I_tot / I_pos - 1) := by rw [hsM]
      _ = I_tot - I_pos := by field_simp [hI_pos.ne']
      _ = I_neg := by linarith [hI_sum]
  set H : ℝ → ℝ := fun t =>
    -(s / (M : ℝ)) * t * (1 - t / s) ^ M -
      (s ^ 2 / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) * (1 - t / s) ^ (m + 2)
  have hH_deriv : ∀ t : ℝ, HasDerivAt (fun x => f 0 * H x) (t * g t) t := fun t => by
    have hu : HasDerivAt (fun x : ℝ => 1 - x / s) (-(1 / s)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const s)
      simpa only [id_eq, zero_sub] using this
    have ht1 : HasDerivAt (fun x : ℝ => -(s / (M : ℝ)) * x * (1 - x / s) ^ M)
        (-(s / (M : ℝ)) * 1 * (1 - t / s) ^ M +
          (-(s / (M : ℝ)) * t) * ((M : ℝ) * (1 - t / s) ^ (M - 1) * -(1 / s))) t :=
      ((hasDerivAt_id t).const_mul (-(s / (M : ℝ)))).fun_mul (hu.fun_pow M)
    have ht2 : HasDerivAt (fun x : ℝ =>
        (s ^ 2 / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) * (1 - x / s) ^ (m + 2))
        ((s ^ 2 / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) *
          (((m + 2 : ℕ) : ℝ) * (1 - t / s) ^ (m + 2 - 1) * -(1 / s))) t :=
      (hu.fun_pow (m + 2)).const_mul _
    have hH := (ht1.fun_sub ht2).const_mul (f 0)
    convert hH using 1
    set u : ℝ := 1 - t / s
    simp only [g, M, Nat.add_sub_cancel]
    have h1 : (-(s / ((m + 1 : ℕ) : ℝ)) * 1 * u ^ (m + 1) +
        (-(s / ((m + 1 : ℕ) : ℝ)) * t) * (((m + 1 : ℕ) : ℝ) * u ^ m * -(1 / s)) -
        s ^ 2 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
          (((m + 2 : ℕ) : ℝ) * u ^ (m + 1) * -(1 / s))) = t * u ^ m := by
      field_simp [hs_pos.ne', hM_rpos.ne', hM1_rpos.ne']
      ring
    rw [show m + 2 - 1 = m + 1 by omega, h1]
    ring
  have hth_val : ∫ t, t * h t =
      f 0 * (s ^ 2 * R ^ M / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) *
        (((m + 2 : ℕ) : ℝ) - (M : ℝ) * R) := by
    have hset : ∫ t, t * h t = ∫ t in Ioc a₀ s, t * g t := by
      have heq : (fun t : ℝ => t * h t) = (Icc a₀ s).indicator (fun t => t * g t) := by
        ext t; by_cases ht : t ∈ Icc a₀ s <;> simp [h, ht]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
    rw [hset, ← intervalIntegral.integral_of_le (ha₀_neg.le.trans hs_pos.le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t)
        ((continuous_id.mul hg_cont).intervalIntegrable a₀ s)]
    have hHs : H s = 0 := by
      simp [H, div_self hs_pos.ne', zero_pow (by omega : M ≠ 0),
        zero_pow (by omega : m + 2 ≠ 0)]
    have hHa0 : H a₀ = -(s ^ 2 * R ^ M / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) *
        (((m + 2 : ℕ) : ℝ) - (M : ℝ) * R) := by
      simp only [H, h1_sub_a0]
      have hpow2 : R ^ (m + 2) = R ^ M * R := by rw [show m + 2 = M + 1 by omega, pow_succ]
      rw [hpow2]
      dsimp only [a₀, M]
      push_cast
      field_simp [hM_rpos.ne', hM1_rpos.ne']
      ring
    rw [hHs, hHa0]
    ring
  -- Single-crossing comparison between `f` and `h` via concavity of `q = r - ℓ`.
  set ℓ : ℝ → ℝ := fun t => r 0 * (1 - t / s)
  set q : ℝ → ℝ := fun t => r t - ℓ t
  have hℓ_pow : ∀ t : ℝ, ℓ t ^ m = g t := fun t => by
    dsimp only [ℓ, g]
    rw [mul_pow, hr_pow 0]
  have hq_conc : ConcaveOn ℝ (Icc a b) q := by
    refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv => ?_⟩
    have hr_c := hf_conc.2 hx hy hu hv huv
    have hℓ_aff : u * ℓ x + v * ℓ y = ℓ (u * x + v * y) := by
      dsimp only [ℓ]
      have : u + v = 1 := huv
      calc
        u * (r 0 * (1 - x / s)) + v * (r 0 * (1 - y / s))
          = r 0 * ((u + v) - (u * x + v * y) / s) := by ring
        _ = r 0 * (1 - (u * x + v * y) / s) := by rw [this]
    simp only [q, smul_eq_mul] at hr_c ⊢
    linarith
  have hq0 : q 0 = 0 := by simp [q, ℓ]
  set S : Set ℝ := {t ∈ Ioc 0 b | 0 ≤ q t}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hq_neg : ∀ t ∈ Ioc 0 b, q t < 0 := fun t ht => by
      by_contra hge
      have hmem : t ∈ S := ⟨ht, not_lt.mp hge⟩
      rw [hS_empty] at hmem
      exact hmem
    have hlt_Ioc : ∀ t ∈ Ioc 0 b, f t < h t := fun t ht => by
      have hqt : r t < ℓ t := sub_neg.mp (hq_neg t ht)
      have hℓ_pos : 0 < ℓ t := (hr_nn t).trans_lt hqt
      have hts : t < s := by
        have h1 : 0 < 1 - t / s := by
          dsimp only [ℓ] at hℓ_pos
          exact pos_of_mul_pos_right hℓ_pos hr0_pos.le
        have h2 : t / s < 1 := by linarith
        exact (div_lt_one hs_pos).mp h2
      have hmem_Icc : t ∈ Icc a₀ s := ⟨ha₀_neg.le.trans ht.1.le, hts.le⟩
      have hht : h t = g t := indicator_of_mem hmem_Icc g
      rw [hht, ← hr_pow t, ← hℓ_pow t]
      exact pow_lt_pow_left₀ hqt (hr_nn t) hm_ne
    have hle_Ioi : ∀ t ∈ Ioi (0 : ℝ), f t ≤ h t := fun t ht => by
      by_cases htb : t ≤ b
      · exact (hlt_Ioc t ⟨ht, htb⟩).le
      · have hf0 : f t = 0 := hf_zero t (fun hmem => htb hmem.2)
        rw [hf0]
        dsimp only [h]
        by_cases hm' : t ∈ Icc a₀ s
        · rw [indicator_of_mem hm']
          have h1 : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hm'.2)
          exact mul_nonneg hf0_pos.le (pow_nonneg h1 m)
        · rw [indicator_of_notMem hm']
    have hdiff_int0 : ∫ t in Ioi (0 : ℝ), (h t - f t) = 0 := by
      rw [integral_sub hh_int.integrableOn hf_int.integrableOn, hI_pos_h, sub_self]
    have hae0 : (fun t => h t - f t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_
        (hh_int.sub hf_int).integrableOn).mp hdiff_int0
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonneg.mpr (hle_Ioi t ht)
    have hsub : Ioc (0 : ℝ) b ⊆ {t | h t - f t ≠ 0} := fun t ht =>
      sub_ne_zero.mpr (hlt_Ioc t ht).ne'
    have hsub2 : Ioc (0 : ℝ) b ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
    have hmeas0 : volume (Ioc (0 : ℝ) b) = 0 := by
      have h1 : volume.restrict (Ioi (0 : ℝ)) {t | h t - f t ≠ 0} = 0 := ae_iff.mp hae0
      have h2 : volume (Ioc (0 : ℝ) b) ≤
          volume.restrict (Ioi (0 : ℝ)) {t | h t - f t ≠ 0} := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact measure_mono (subset_inter hsub hsub2)
      exact le_antisymm (h2.trans_eq h1) bot_le
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at hmeas0
    linarith
  have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  set t₁ : ℝ := sSup S
  have ⟨u₀, hu₀S⟩ := hS_ne
  have ht₁_pos : 0 < t₁ := hu₀S.1.1.trans_le (le_csSup hS_bdd hu₀S)
  -- Negative half: `(t - a₀) * (f t - h t) ≤ 0` for all `t < 0`.
  have hneg_point : ∀ t ∈ Iio (0 : ℝ), (t - a₀) * (f t - h t) ≤ 0 := fun t ht => by
    have ht_neg : t < 0 := ht
    by_cases hta0 : a₀ ≤ t
    · have hts : t ≤ s := ht_neg.le.trans hs_pos.le
      have hmem_Icc : t ∈ Icc a₀ s := ⟨hta0, hts⟩
      have hht : h t = g t := indicator_of_mem hmem_Icc g
      have hfle : f t ≤ g t := by
        by_cases hta : a ≤ t
        · have ht_Icc : t ∈ Icc a b := ⟨hta, ht_neg.le.trans hb.le⟩
          have hu_Icc : u₀ ∈ Icc a b := ⟨ha.le.trans hu₀S.1.1.le, hu₀S.1.2⟩
          have hden : 0 < u₀ - t := by linarith [hu₀S.1.1]
          set w₁ : ℝ := u₀ / (u₀ - t)
          set w₂ : ℝ := (-t) / (u₀ - t)
          have hw₁ : 0 < w₁ := div_pos hu₀S.1.1 hden
          have hw₂ : 0 < w₂ := div_pos (neg_pos.mpr ht_neg) hden
          have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hden.ne']; ring
          have hcomb := hq_conc.2 ht_Icc hu_Icc hw₁.le hw₂.le hwsum
          have harg : w₁ • t + w₂ • u₀ = 0 := by
            simp only [smul_eq_mul, w₁, w₂]; field_simp [hden.ne']; ring
          rw [harg, hq0] at hcomb
          simp only [smul_eq_mul] at hcomb
          have hqt_le : q t ≤ 0 := by nlinarith [hu₀S.2]
          have hrt_le : r t ≤ ℓ t := sub_nonpos.mp hqt_le
          rw [← hr_pow t, ← hℓ_pow t]
          exact pow_le_pow_left₀ (hr_nn t) hrt_le m
        · rw [hf_zero t (fun hmem => hta hmem.1)]
          have h1 : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hts)
          exact mul_nonneg hf0_pos.le (pow_nonneg h1 m)
      rw [hht]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hta0) (sub_nonpos.mpr hfle)
    · have hht : h t = 0 := indicator_of_notMem (fun (hmem : t ∈ Icc a₀ s) => hta0 hmem.1) g
      rw [hht, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hta0).le) (hf_nn t)
  -- Positive half: `(t - t₁) * (f t - h t) ≤ 0` for all `t > 0`.
  have hpos_point : ∀ t ∈ Ioi (0 : ℝ), (t - t₁) * (f t - h t) ≤ 0 := fun t ht => by
    have ht_pos : 0 < t := ht
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · -- `0 < t < t₁`: `f t ≥ h t`
      obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hu_pos : 0 < u := huS.1.1
      have h0_Icc : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
      have hu_Icc : u ∈ Icc a b := ⟨ha.le.trans hu_pos.le, huS.1.2⟩
      set θ : ℝ := t / u
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := (div_le_one hu_pos).mpr htu.le
      have hcomb := hq_conc.2 h0_Icc hu_Icc (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
      have harg : (1 - θ) • (0 : ℝ) + θ • u = t := by
        simp only [smul_eq_mul, mul_zero, zero_add, θ]
        exact div_mul_cancel₀ t hu_pos.ne'
      rw [harg, hq0] at hcomb
      simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
      have hqt_ge : 0 ≤ q t := (mul_nonneg hθ0 huS.2).trans hcomb
      have hrt_ge : ℓ t ≤ r t := sub_nonneg.mp hqt_ge
      have hh_le : h t ≤ f t := by
        dsimp only [h]
        by_cases hmem : t ∈ Icc a₀ s
        · rw [indicator_of_mem hmem, ← hr_pow t, ← hℓ_pow t]
          have hℓ_nn : 0 ≤ ℓ t :=
            mul_nonneg hr0_pos.le (sub_nonneg.mpr ((div_le_one hs_pos).mpr hmem.2))
          exact pow_le_pow_left₀ hℓ_nn hrt_ge m
        · rw [indicator_of_notMem hmem]
          exact hf_nn t
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr hh_le)
    · simp
    · -- `t₁ < t`: `f t ≤ h t`
      have hfle : f t ≤ h t := by
        by_cases htb : t ≤ b
        · have hnotS : t ∉ S := fun hmem => not_lt_of_ge (le_csSup hS_bdd hmem) hgt
          have hqt_neg : q t < 0 := by
            by_contra hge
            exact hnotS ⟨⟨ht_pos, htb⟩, not_lt.mp hge⟩
          have hrt_lt : r t < ℓ t := sub_neg.mp hqt_neg
          have hℓ_pos : 0 < ℓ t := (hr_nn t).trans_lt hrt_lt
          have hts : t < s := by
            have h1 : 0 < 1 - t / s := pos_of_mul_pos_right hℓ_pos hr0_pos.le
            exact (div_lt_one hs_pos).mp (by linarith)
          have hmem_Icc : t ∈ Icc a₀ s := ⟨ha₀_neg.le.trans ht_pos.le, hts.le⟩
          dsimp only [h]
          rw [indicator_of_mem hmem_Icc, ← hr_pow t, ← hℓ_pow t]
          exact pow_le_pow_left₀ (hr_nn t) hrt_lt.le m
        · rw [hf_zero t (fun hmem => htb hmem.2)]
          dsimp only [h]
          by_cases hmem : t ∈ Icc a₀ s
          · rw [indicator_of_mem hmem]
            have h1 : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hmem.2)
            exact mul_nonneg hf0_pos.le (pow_nonneg h1 m)
          · rw [indicator_of_notMem hmem]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) (sub_nonpos.mpr hfle)
  -- Integrate both halves and combine to get `0 ≤ ∫ t * h t`.
  have hneg_int_le : ∫ t in Iio (0 : ℝ), t * (f t - h t) ≤ 0 := by
    have h1 : ∫ t in Iio (0 : ℝ), (t - a₀) * (f t - h t) ≤ 0 :=
      setIntegral_nonpos measurableSet_Iio hneg_point
    have hsplit_fun : (fun t : ℝ => (t - a₀) * (f t - h t)) =
        fun t => t * (f t - h t) - a₀ * (f t - h t) := by ext t; ring
    have hint1 : IntegrableOn (fun t : ℝ => t * (f t - h t)) (Iio 0) volume := by
      have heq : (fun t : ℝ => t * (f t - h t)) = fun t => t * f t - t * h t := by ext t; ring
      rw [heq]; exact (htf_int.sub hth_int).integrableOn
    have hint2 : IntegrableOn (fun t : ℝ => a₀ * (f t - h t)) (Iio 0) volume :=
      ((hf_int.sub hh_int).const_mul a₀).integrableOn
    rw [hsplit_fun, integral_sub hint1 hint2, integral_const_mul,
      integral_sub hf_int.integrableOn hh_int.integrableOn, hI_neg_h, sub_self, mul_zero,
      sub_zero] at h1
    exact h1
  have hpos_int_le : ∫ t in Ioi (0 : ℝ), t * (f t - h t) ≤ 0 := by
    have h1 : ∫ t in Ioi (0 : ℝ), (t - t₁) * (f t - h t) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioi hpos_point
    have hsplit_fun : (fun t : ℝ => (t - t₁) * (f t - h t)) =
        fun t => t * (f t - h t) - t₁ * (f t - h t) := by ext t; ring
    have hint1 : IntegrableOn (fun t : ℝ => t * (f t - h t)) (Ioi 0) volume := by
      have heq : (fun t : ℝ => t * (f t - h t)) = fun t => t * f t - t * h t := by ext t; ring
      rw [heq]; exact (htf_int.sub hth_int).integrableOn
    have hint2 : IntegrableOn (fun t : ℝ => t₁ * (f t - h t)) (Ioi 0) volume :=
      ((hf_int.sub hh_int).const_mul t₁).integrableOn
    rw [hsplit_fun, integral_sub hint1 hint2, integral_const_mul,
      integral_sub hf_int.integrableOn hh_int.integrableOn, hI_pos_h, sub_self, mul_zero,
      sub_zero] at h1
    exact h1
  have hth_nonneg : 0 ≤ ∫ t, t * h t := by
    have hdiff_int : Integrable (fun t : ℝ => t * (f t - h t)) volume := by
      have heq : (fun t : ℝ => t * (f t - h t)) = fun t => t * f t - t * h t := by ext t; ring
      rw [heq]; exact htf_int.sub hth_int
    have htot_le : ∫ t, t * (f t - h t) ≤ 0 := by
      rw [hsplit hdiff_int]
      linarith
    have htot_eq : ∫ t, t * (f t - h t) = (∫ t, t * f t) - ∫ t, t * h t := by
      have heq : (fun t : ℝ => t * (f t - h t)) = fun t => t * f t - t * h t := by ext t; ring
      rw [heq, integral_sub htf_int hth_int]
    rw [htot_eq, hf_cent, zero_sub] at htot_le
    linarith
  -- Deduce `(m + 1) * R ≤ m + 2` and raise to power `m + 1`.
  rw [hth_val] at hth_nonneg
  have hfac_pos : 0 < f 0 * (s ^ 2 * R ^ M / ((M : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
    have hR0 : 0 < R := zero_lt_one.trans hR_gt
    positivity
  have hR_le : (M : ℝ) * R ≤ ((m + 2 : ℕ) : ℝ) := by
    have h := nonneg_of_mul_nonneg_right hth_nonneg hfac_pos
    linarith
  have hR_div : R ≤ ((m + 2 : ℕ) : ℝ) / (M : ℝ) :=
    (le_div_iff₀ hM_rpos).mpr (by linarith)
  have hpow_le : I_tot / I_pos ≤ (((m + 2 : ℕ) : ℝ) / (M : ℝ)) ^ M := by
    rw [← hR_pow]
    exact pow_le_pow_left₀ (zero_lt_one.trans hR_gt).le hR_div M
  have hfinal : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 1) * I_tot ≤ I_pos := by
    have h1 : I_tot ≤ (((m + 2 : ℕ) : ℝ) / (M : ℝ)) ^ M * I_pos :=
      (div_le_iff₀ hI_pos).mp hpow_le
    have hinv : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ M *
        (((m + 2 : ℕ) : ℝ) / (M : ℝ)) ^ M = 1 := by
      rw [← mul_pow]
      have : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) / (M : ℝ)) = 1 := by
        dsimp only [M]; field_simp [hM_rpos.ne', hM1_rpos.ne']
      rw [this, one_pow]
    calc
      (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 1) * I_tot
        ≤ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ M *
            ((((m + 2 : ℕ) : ℝ) / (M : ℝ)) ^ M * I_pos) := by
          gcongr
      _ = ((((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ M *
            (((m + 2 : ℕ) : ℝ) / (M : ℝ)) ^ M) * I_pos := by ring
      _ = I_pos := by rw [hinv, one_mul]
  exact hfinal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Grünbaum's Halfspace Inequality (strict halfspace, Lebesgue volume):**
for any convex body `K : ConvexBody E` in dimension `d = finrank ℝ E ≥ 1` and any nonzero
direction `u : E`, the open halfspace `{x | 0 < ⟪x - centroid volume K, u⟫}` contains at least
`(d / (d + 1)) ^ d` of the volume of `K`. -/
theorem grunbaum_inequality_strict [Nontrivial E] (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        volume.real (K : Set E) ≤
      volume.real {x ∈ (K : Set E) | 0 < ⟪x - centroid volume K, u⟫} := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  -- Reduce to `volume K ≠ 0` (the zero-volume case is trivial).
  by_cases hK0 : volume (K : Set E) = 0
  · simp [Measure.real, hK0]
  -- Normalize `u` to a unit vector `e`.
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hset_eq : {x ∈ (K : Set E) | 0 < ⟪x - centroid volume K, u⟫} =
      {x ∈ (K : Set E) | 0 < ⟪x - centroid volume K, e⟫} := by
    ext x
    simp only [mem_ofPred_eq, e, inner_smul_right]
    exact and_congr_right fun _ =>
      (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hu))).symm
  rw [hset_eq]
  -- Center `K` at its centroid and split orthogonally along `e`.
  set c : E := centroid volume K
  set Kc : Set E := (-c) +ᵥ (K : Set E)
  let H := orthoHyperplane e
  let Φ := orthoSplitProd he
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × H)) :=
    measurePreserving_orthoSplitProd he
  have hemb : MeasurableEmbedding Φ := Φ.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  set K' : Set (ℝ × H) := Φ '' Kc
  have hKc_comp : IsCompact Kc := K.isCompact.vadd (-c)
  have hKc_conv : Convex ℝ Kc := K.convex.vadd (-c)
  have hK'_comp : IsCompact K' := hKc_comp.image (continuous_orthoSplitProd he)
  have hK'_conv : Convex ℝ K' := hKc_conv.linear_image Φ.toLinearMap
  have hK'_ne : K'.Nonempty := by
    obtain ⟨x0, hx0⟩ := K.nonempty
    exact ⟨Φ (-c + x0), ⟨-c + x0, ⟨x0, hx0, rfl⟩, rfl⟩⟩
  have hK'_meas : MeasurableSet K' := hK'_comp.isClosed.measurableSet
  -- Define the slice-volume profile `f t = volume.real (slice K' t)`.
  set f : ℝ → ℝ := fun t => volume.real (slice K' t)
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => measureReal_nonneg
  have hhint_one : Integrable (K'.indicator (fun _ : ℝ × H => (1 : ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure H)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK'_meas).mpr
      (continuous_const.continuousOn.integrableOn_compact hK'_comp)
  have hhint_fst : Integrable (K'.indicator (fun q : ℝ × H => q.1))
      ((volume : Measure ℝ).prod (volume : Measure H)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK'_meas).mpr
      (continuous_fst.continuousOn.integrableOn_compact hK'_comp)
  have hfib_one : ∀ t : ℝ, (∫ y : H, K'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y)) = f t :=
    fun t => by
      have hind : (fun y : H => K'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y)) =
          (slice K' t).indicator (fun _ => (1 : ℝ)) := by
        ext y; by_cases hy : (t, y) ∈ K' <;> simp [slice, hy]
      rw [hind, integral_indicator (isCompact_slice hK'_comp t).isClosed.measurableSet,
        setIntegral_const, smul_eq_mul, mul_one]
  have hfib_fst : ∀ t : ℝ, (∫ y : H, K'.indicator (fun q : ℝ × H => q.1) (t, y)) = t * f t :=
    fun t => by
      have hind : (fun y : H => K'.indicator (fun q : ℝ × H => q.1) (t, y)) =
          (slice K' t).indicator (fun _ => t) := by
        ext y; by_cases hy : (t, y) ∈ K' <;> simp [slice, hy]
      rw [hind, integral_indicator (isCompact_slice hK'_comp t).isClosed.measurableSet,
        setIntegral_const, smul_eq_mul, mul_comm]
  have hf_int : Integrable f volume := by
    simpa only [hfib_one] using hhint_one.integral_prod_left
  have hf_tot : ∫ t, f t = volume.real (K : Set E) := by
    have h1 : ∫ t, f t = ∫ p : ℝ × H, K'.indicator (fun _ : ℝ × H => (1 : ℝ)) p := by
      rw [Measure.volume_eq_prod, integral_prod _ hhint_one]
      simp_rw [hfib_one]
    rw [h1, integral_indicator hK'_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hvol_eq : volume K' = volume (K : Set E) := by
      have hpre : Φ ⁻¹' K' = Kc := Φ.preimage_image Kc
      rw [← hmp.measure_preimage hK'_meas.nullMeasurableSet, hpre]
      exact measure_vadd volume (-c) (K : Set E)
    rw [hvol_eq]
    rfl
  have hf_pos : 0 < ∫ t, f t := by
    rw [hf_tot]
    exact ENNReal.toReal_pos hK0 K.isCompact.measure_lt_top.ne
  have hf_cent : ∫ t, t * f t = 0 := by
    have h1 : ∫ t, t * f t = ∫ p : ℝ × H, K'.indicator (fun q : ℝ × H => q.1) p := by
      rw [Measure.volume_eq_prod, integral_prod _ hhint_fst]
      simp_rw [hfib_fst]
    rw [h1, ← hmp.integral_comp hemb]
    have hcomp : (fun x : E => K'.indicator (fun q : ℝ × H => q.1) (Φ x)) =
        Kc.indicator (fun x => ⟪x, e⟫) := by
      ext x
      have hmem : Φ x ∈ K' ↔ x ∈ Kc :=
        ⟨fun ⟨z, hz, hzx⟩ => Φ.injective hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
      by_cases hx : x ∈ Kc
      · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, orthoSplitProd_apply]
      · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    rw [hcomp, integral_indicator hKc_comp.isClosed.measurableSet,
      setIntegral_vadd volume K.isClosed.measurableSet (-c)]
    have hsub : (fun x : E => ⟪-c + x, e⟫) = fun x => ⟪x - c, e⟫ := by
      ext x; rw [neg_add_eq_sub]
    rw [hsub]
    exact integral_inner_sub_centroid_eq_zero volume K hK0 e
  have hf_Ioi : ∫ t in Ioi (0 : ℝ), f t =
      volume.real {x ∈ (K : Set E) | 0 < ⟪x - c, e⟫} := by
    set A' : Set (ℝ × H) := K' ∩ {q : ℝ × H | 0 < q.1}
    have hA'_meas : MeasurableSet A' :=
      hK'_meas.inter (measurableSet_lt measurable_const measurable_fst)
    have hhint_A' : Integrable (A'.indicator (fun _ : ℝ × H => (1 : ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure H)) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hA'_meas).mpr
        ((continuous_const.continuousOn.integrableOn_compact hK'_comp).mono_set inter_subset_left)
    have hfib_A' : ∀ t : ℝ, (∫ y : H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y)) =
        (Ioi (0 : ℝ)).indicator f t := fun t => by
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht, ← hfib_one t]
        congr 1; ext y
        have hmem : (t, y) ∈ A' ↔ (t, y) ∈ K' := by simp [A', ht]
        by_cases hy : (t, y) ∈ K'
        · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy]
      · rw [indicator_of_notMem ht]
        have h0 : ∀ y : H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) (t, y) = 0 := fun y =>
          indicator_of_notMem (fun (hm : (t, y) ∈ A') => ht hm.2) _
        simp [h0]
    have h1 : ∫ t in Ioi (0 : ℝ), f t =
        ∫ p : ℝ × H, A'.indicator (fun _ : ℝ × H => (1 : ℝ)) p := by
      rw [← integral_indicator measurableSet_Ioi, Measure.volume_eq_prod, integral_prod _ hhint_A']
      simp_rw [hfib_A']
    rw [h1, integral_indicator hA'_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hpreA : Φ ⁻¹' A' = (-c) +ᵥ {x ∈ (K : Set E) | 0 < ⟪x - c, e⟫} := by
      ext x
      simp only [mem_preimage, A', mem_inter_iff]
      constructor
      · rintro ⟨⟨z, ⟨y, hyK, rfl⟩, hzx⟩, hxpos⟩
        have hxe : x = -c + y := (Φ.injective hzx).symm
        have hxinner : 0 < ⟪x, e⟫ := by
          have h' : 0 < (Φ x).1 := hxpos
          rwa [show (Φ x).1 = ⟪x, e⟫ from by simp [Φ, orthoSplitProd_apply]] at h'
        refine ⟨y, ⟨hyK, ?_⟩, hxe.symm⟩
        rwa [← neg_add_eq_sub, ← hxe]
      · rintro ⟨y, ⟨hyK, hypos⟩, rfl⟩
        refine ⟨⟨-c + y, ⟨y, hyK, rfl⟩, rfl⟩, ?_⟩
        change 0 < (Φ (-c + y)).1
        rw [show (Φ (-c + y)).1 = ⟪-c + y, e⟫ from by simp [Φ, orthoSplitProd_apply],
          neg_add_eq_sub]
        exact hypos
    rw [← hmp.measure_preimage hA'_meas.nullMeasurableSet, hpreA, measure_vadd]
    rfl
  -- Identify the projection `P = Prod.fst '' K'` as a compact interval `Icc a b`.
  set P : Set ℝ := Prod.fst '' K'
  have hP_comp : IsCompact P := hK'_comp.image continuous_fst
  have hP_conv : Convex ℝ P := hK'_conv.linear_image (LinearMap.fst ℝ ℝ H)
  have hP_ne : P.Nonempty := hK'_ne.image Prod.fst
  set a : ℝ := sInf P
  set b : ℝ := sSup P
  have ha_mem : a ∈ P := hP_comp.isClosed.csInf_mem hP_ne hP_comp.bddBelow
  have hb_mem : b ∈ P := hP_comp.isClosed.csSup_mem hP_ne hP_comp.bddAbove
  have hP_eq : P = Icc a b :=
    Subset.antisymm
      (fun _ ht => ⟨csInf_le hP_comp.bddBelow ht, le_csSup hP_comp.bddAbove ht⟩)
      (hP_conv.ordConnected.out ha_mem hb_mem)
  have hslice_ne_iff : ∀ t : ℝ, (slice K' t).Nonempty ↔ t ∈ Icc a b := fun t => by
    rw [← hP_eq]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨(t, y), hy, rfl⟩
    · rintro ⟨⟨t', y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  have hf_zero : ∀ t, t ∉ Icc a b → f t = 0 := fun t ht => by
    have hemp : slice K' t = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (hslice_ne_iff t).mp ht)
    simp [f, hemp]
  -- Split into `d = 1` (`finrank H = 0`) and `d ≥ 2` (`finrank H = d - 1 ≥ 1`).
  have hfinH : Module.finrank ℝ H + 1 = d := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({e} : Set E)) = 1 :=
      finrank_span_singleton (by intro h0; rw [h0, norm_zero] at he; norm_num at he)
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e} : Set E))
    change Module.finrank ℝ (Submodule.span ℝ ({e} : Set E))ᗮ + 1 = d
    omega
  rw [← hf_tot, ← hf_Ioi]
  by_cases hd1 : d = 1
  · -- Dimension 1: `H` is subsingleton, so `f` is constant on `[a, b]` with `a = -b`.
    have hH0 : Module.finrank ℝ H = 0 := by omega
    have : Subsingleton H := Module.finrank_zero_iff.mp hH0
    set v0 : ℝ := volume.real (univ : Set H)
    have hf_ind : f = (Icc a b).indicator (fun _ => v0) := by
      ext t
      by_cases ht : t ∈ Icc a b
      · rw [indicator_of_mem ht]
        have hne : (slice K' t).Nonempty := (hslice_ne_iff t).mpr ht
        simp [f, hne.eq_univ, v0]
      · rw [indicator_of_notMem ht, hf_zero t ht]
    have hab : a ≤ b := csInf_le hP_comp.bddBelow hb_mem
    have htot_val : ∫ t, f t = v0 * (b - a) := by
      rw [hf_ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
    have hv0_pos : 0 < v0 := by
      have : 0 < v0 * (b - a) := htot_val ▸ hf_pos
      exact pos_of_mul_pos_left this (sub_nonneg.mpr hab)
    have hab_lt : a < b := by
      have : 0 < v0 * (b - a) := htot_val ▸ hf_pos
      linarith [pos_of_mul_pos_right this hv0_pos.le]
    have hcent_val : ∫ t, t * f t = v0 * ((b ^ 2 - a ^ 2) / 2) := by
      have heq : (fun t : ℝ => t * f t) = (Icc a b).indicator (fun t => v0 * t) := by
        ext t; by_cases ht : t ∈ Icc a b <;> simp [hf_ind, ht, mul_comm]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul, integral_id]
    have hab_neg : a = -b := by
      rw [hcent_val] at hf_cent
      have hsq : b ^ 2 - a ^ 2 = 0 := by nlinarith [mul_eq_zero.mp hf_cent]
      have hfac : (b - a) * (b + a) = 0 := by linarith
      have hsum0 : b + a = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab_lt.ne')
      linarith
    have hb_pos : 0 < b := by linarith
    have hIoi_val : ∫ t in Ioi (0 : ℝ), f t = v0 * b := by
      have heq : (Ioi (0 : ℝ)).indicator f = (Ioc 0 b).indicator (fun _ => v0) := by
        ext t
        have hdiff : Ioi (0 : ℝ) ∩ Icc a b = Ioc 0 b := by
          ext s; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
        simp only [hf_ind, indicator_indicator, hdiff]
      rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioc,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hb_pos.le, mul_comm]
    rw [htot_val, hIoi_val, hab_neg, hd1]
    norm_num
    ring_nf
    exact le_rfl
  · -- Dimension `d ≥ 2`: apply `grunbaum_one_dim` with `m = finrank H = d - 1 ≥ 1`.
    set m : ℕ := Module.finrank ℝ H
    have hm : 1 ≤ m := by omega
    have : Nontrivial H := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ H)
    have hconc : ConcaveOn ℝ (Icc a b) (fun t => f t ^ (1 / (m : ℝ))) := by
      have h := concaveOn_volume_slice_rpow hK'_conv hK'_comp
      have hset : {t : ℝ | (slice K' t).Nonempty} = Icc a b := by
        ext t; exact hslice_ne_iff t
      simpa only [hset, f, Measure.real] using h
    have ha_neg : a < 0 := by
      by_contra hge
      have hge' : 0 ≤ a := not_lt.mp hge
      have htf_nn : ∀ t : ℝ, 0 ≤ t * f t := fun t => by
        by_cases ht : t ∈ Icc a b
        · exact mul_nonneg (hge'.trans ht.1) (hf_nn t)
        · simp [hf_zero t ht]
      have htf_int : Integrable (fun t : ℝ => t * f t) volume := by
        refine (hf_int.const_mul (max |a| |b|)).mono'
          (continuous_id.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
          (ae_of_all _ fun t => ?_)
        by_cases ht : t ∈ Icc a b
        · have habs : |t| ≤ max |a| |b| := by
            rw [abs_le]
            exact ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
              by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t)]
          exact mul_le_mul_of_nonneg_right habs (hf_nn t)
        · simp [hf_zero t ht]
      have hae0 : (fun t : ℝ => t * f t) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ htf_nn) htf_int).mp hf_cent
      have hf_ae0 : f =ᵐ[volume] 0 := by
        filter_upwards [hae0, show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by
          rw [ae_iff]; simp] with t ht ht0
        exact (mul_eq_zero.mp ht).resolve_left ht0
      linarith [integral_eq_zero_of_ae hf_ae0]
    have hb_pos : 0 < b := by
      by_contra hle
      have hle' : b ≤ 0 := not_lt.mp hle
      have htf_nn : ∀ t : ℝ, 0 ≤ -(t * f t) := fun t => by
        by_cases ht : t ∈ Icc a b
        · have ht0 : t ≤ 0 := ht.2.trans hle'
          nlinarith [hf_nn t]
        · simp [hf_zero t ht]
      have htf_int : Integrable (fun t : ℝ => t * f t) volume := by
        refine (hf_int.const_mul (max |a| |b|)).mono'
          (continuous_id.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
          (ae_of_all _ fun t => ?_)
        by_cases ht : t ∈ Icc a b
        · have habs : |t| ≤ max |a| |b| := by
            rw [abs_le]
            exact ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
              by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t)]
          exact mul_le_mul_of_nonneg_right habs (hf_nn t)
        · simp [hf_zero t ht]
      have hae0 : (fun t : ℝ => -(t * f t)) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ htf_nn) htf_int.neg).mp
          (by rw [integral_neg, hf_cent, neg_zero])
      have hf_ae0 : f =ᵐ[volume] 0 := by
        filter_upwards [hae0, show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by
          rw [ae_iff]; simp] with t ht ht0
        have hmul : t * f t = 0 := by linarith [show -(t * f t) = 0 from ht]
        exact (mul_eq_zero.mp hmul).resolve_left ht0
      linarith [integral_eq_zero_of_ae hf_ae0]
    have hgr := grunbaum_one_dim hm ha_neg hb_pos hf_nn hf_zero hconc hf_int hf_pos hf_cent
    have hm1 : m + 1 = d := hfinH
    have hm2 : m + 2 = d + 1 := by omega
    simpa only [hm1, hm2] using hgr

/-- **Grünbaum's Halfspace Inequality (closed halfspace, Lebesgue volume):**
for any convex body `K : ConvexBody E` in dimension `d = finrank ℝ E ≥ 1` and any vector `u : E`,
$$\mathrm{vol}\bigl(\{x \in K : \langle x - \mathrm{centroid}(K), u\rangle \ge 0\}\bigr) \ge
  \left(\frac{d}{d + 1}\right)^d \mathrm{vol}(K).$$ -/
theorem grunbaum_inequality [Nontrivial E] (K : ConvexBody E) (u : E) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        volume.real (K : Set E) ≤
      volume.real {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid volume K, u⟫} := by
  by_cases hu : u = 0
  · subst hu
    have hset : {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid volume K, (0 : E)⟫} = (K : Set E) := by
      ext x; simp
    rw [hset]
    have hle1 : ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^
        Module.finrank ℝ E ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]
      push_cast; linarith
    nlinarith [measureReal_nonneg (μ := (volume : Measure E)) (s := (K : Set E))]
  · refine (grunbaum_inequality_strict K hu).trans ?_
    have hfin_sub : volume {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid volume K, u⟫} ≠ ⊤ :=
      ((measure_mono (show {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid volume K, u⟫} ⊆ (K : Set E)
        from fun _ hx => hx.1)).trans_lt K.isCompact.measure_lt_top).ne
    exact measureReal_mono (fun x hx => ⟨hx.1, hx.2.le⟩) hfin_sub

/-- **Grünbaum's Halfspace Inequality (arbitrary additive Haar measure, `ℝ` form).** -/
theorem grunbaum_inequality_addHaar [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (u : E) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        μ.real (K : Set E) ≤
      μ.real {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} := by
  obtain ⟨c, hc0, hct, hμ⟩ := addHaar_eq_smul_volume μ
  rw [centroid_addHaar_eq_volume μ K, hμ]
  simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hc_nn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have h := mul_le_mul_of_nonneg_left (grunbaum_inequality K u) hc_nn
  simpa only [Measure.real, mul_left_comm] using h

/-- **Grünbaum's Halfspace Inequality (arbitrary additive Haar measure, `ℝ≥0∞` form).** -/
theorem grunbaum_inequality_ennreal [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (u : E) :
    ENNReal.ofReal
        (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E) *
        μ (K : Set E) ≤
      μ {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} := by
  have hfin : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hfin_sub : μ {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} ≠ ⊤ :=
    ((measure_mono (show {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} ⊆ (K : Set E)
      from fun _ hx => hx.1)).trans_lt K.isCompact.measure_lt_top).ne
  rw [← ofReal_measureReal hfin, ← ofReal_measureReal hfin_sub,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (grunbaum_inequality_addHaar μ K u)

/-- **Dimension-Free Grünbaum Bound (`e⁻¹`):**
every closed halfspace through the centroid of a convex body `K` contains at least `e⁻¹` of its
volume, independent of dimension. -/
theorem grunbaum_inequality_exp [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (u : E) :
    ENNReal.ofReal (Real.exp (-1)) * μ (K : Set E) ≤
      μ {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hexp_le : Real.exp (-1) ≤ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ d := by
    have h1 : (1 + (d : ℝ)⁻¹) ^ d ≤ Real.exp 1 := by
      calc
        (1 + (d : ℝ)⁻¹) ^ d ≤ (Real.exp (d : ℝ)⁻¹) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)⁻¹]) d
        _ = Real.exp ((d : ℝ) * (d : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hd_pos.ne']
    have hinv : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ d = ((1 + (d : ℝ)⁻¹) ^ d)⁻¹ := by
      rw [← inv_pow]
      congr 1
      push_cast
      field_simp [hd_pos.ne']
    rw [Real.exp_neg, hinv]
    exact inv_anti₀ (by positivity) h1
  calc
    ENNReal.ofReal (Real.exp (-1)) * μ (K : Set E)
      ≤ ENNReal.ofReal (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ d) * μ (K : Set E) := by
        gcongr
    _ ≤ μ {x ∈ (K : Set E) | 0 ≤ ⟪x - centroid μ K, u⟫} :=
        grunbaum_inequality_ennreal μ K u

end Grunbaum

end

end ConvexGeom
