/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.Faces
public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Spherical.Integration

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polar Symmetric-Difference Formulas, Radial Measure Comparison, and Hyperplane Cone Integration

This module provides four reusable geometric-measure tools relating Euclidean balls, radial
measures, hyperplane slices, and polytope facet cones:

1. **Polar symmetric-difference volume formulas** for a convex body `K` with `0 ∈ interior K`
   against a ball `closedBall 0 R`:
   $$\mathrm{vol}(K \triangle B_R)
     = \mathrm{vol}(B_1) \int_{S^{d-1}} \bigl|g_K(u)^{-d} - R^d\bigr|\,d\sigma_d(u).$$
2. **Radial measure comparison** for any radially nonincreasing density `ψ ‖x‖`:
   $$\mu(K \triangle B_R) \le \frac{\mu(B_R)}{\mathrm{vol}(B_R)}\,\mathrm{vol}(K \triangle B_R),$$
   together with its standard Gaussian specialization.
3. **Hyperplane-slice cone radial integration** via orthogonal splitting and two linear scalings:
   $$\int_{\mathrm{cone}(\xi, p, F_0, I)} f(x)\,dx
     = p \int_{F_0} \int_I t^{d-1}\,f\bigl(t(p\xi + y)\bigr)\,dt\,dy,$$
   yielding pyramid volume `(p / d) * vol_{d-1}(F₀)`, the exact cone–ball symmetric-difference
   integral, and the spherical radial-projection Jacobian from a hyperplane base to `S^{d-1}`
   for every measurable integrand `g ≥ 0`:
   $$\mathrm{vol}(B_1) \int_{S(F_0)} g\,d\sigma_d
     = \frac{p}{d} \int_{F_0} (p^2 + \|y\|^2)^{-d/2}\,
       g\Bigl(\frac{p\xi + y}{\|p\xi + y\|}\Bigr)\,dy.$$
4. **Polytope facet-cone symmetric-difference decomposition** over `facetNormals S`.

## Main definitions

* `ConvexGeom.hyperplaneRayCone`, `ConvexGeom.hyperplaneCone`, `ConvexGeom.hyperplaneFullCone`:
  ray cones from the origin over a base `F₀ ⊆ (ℝ ∙ ξ)ᗮ` translated to height `p` along `ξ`.
* `ConvexGeom.hyperplaneRadialProj`: radial projection of `p • ξ + F₀` onto `sphere 0 1`.
* `ConvexGeom.hyperplaneRadialPoint`: the pointwise radial projection `y ↦ (pξ + y)/‖pξ + y‖`.
* `ConvexGeom.fullFacetCone`: unbounded positive ray cone over `polytopeFacet S u`.

## Main statements

* `ConvexGeom.volume_real_sdiff_closedBall_eq_integral`,
  `ConvexGeom.volume_real_closedBall_sdiff_eq_integral`,
  `ConvexGeom.volume_real_symmDiff_closedBall_eq_integral`: polar symmetric-difference formulas.
* `ConvexGeom.radialMeasure_symmDiff_closedBall_le`,
  `ConvexGeom.stdGaussian_symmDiff_closedBall_le`: radial and Gaussian comparison inequalities.
* `ConvexGeom.lintegral_hyperplaneRayCone`, `ConvexGeom.volume_hyperplaneCone`,
  `ConvexGeom.volume_symmDiff_hyperplaneCone_closedBall`,
  `ConvexGeom.volume_closedBall_mul_sphereProb_hyperplaneRadialProj`: exact cone integration,
  pyramid volume, cone–ball symmetric difference, and radial-projection Jacobian.
* `ConvexGeom.lintegral_sphereProb_hyperplaneRadialProj`: the radial-projection Jacobian for
  measurable integrands on the sphere, in hyperplane coordinates.
* `ConvexGeom.volume_symmDiff_convexHull_closedBall_eq_sum`: polytope facet-cone symmetric
  difference decomposition.

## References

* [P. M. Gruber, *Convex and Discrete Geometry*][gruber2007], Ch. 15.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7.
-/

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Polar Symmetric-Difference Volume Formulas -/

section PolarSymmDiff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gauge of `K ∩ closedBall 0 R` on the unit sphere equals `max (gauge K u) R⁻¹`. -/
lemma gauge_inter_closedBall_of_mem_sphere (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    gauge ((K : Set E) ∩ closedBall (0 : E) R) u = max (gauge (K : Set E) u) R⁻¹ := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hnhds : (K : Set E) ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have h0B : (0 : E) ∈ interior ((K : Set E) ∩ closedBall (0 : E) R) := by
    rw [interior_inter]; exact ⟨h0, ball_subset_interior_closedBall (mem_ball_self hR)⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := max (gauge (K : Set E) u) R⁻¹ + ε
    have ht_pos : 0 < t :=
      add_pos_of_nonneg_of_pos ((inv_nonneg.mpr hR.le).trans (le_max_right _ _)) hε
    have hgt : gauge (K : Set E) u < t :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hε)
    have hRt : R⁻¹ < t := lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hε)
    have hmemK : t⁻¹ • u ∈ (K : Set E) := by
      refine interior_subset ((gauge_lt_one_iff_mem_interior K.convex hnhds).mp ?_)
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), smul_eq_mul, ← div_eq_inv_mul,
        div_lt_one ht_pos]
      exact hgt
    have hmemB : t⁻¹ • u ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos), hu_norm, mul_one]
      exact (inv_le_comm₀ hR ht_pos).mp hRt.le
    have hmem : u ∈ t • ((K : Set E) ∩ closedBall (0 : E) R) :=
      ⟨t⁻¹ • u, ⟨hmemK, hmemB⟩, by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩
    exact csInf_le ⟨0, fun r hr => hr.1.le⟩ ⟨ht_pos, hmem⟩
  · refine max_le
      (gauge_mono (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0B)) inter_subset_left u) ?_
    have hne : {r : ℝ | 0 < r ∧ u ∈ r • ((K : Set E) ∩ closedBall (0 : E) R)}.Nonempty := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0B
      refine ⟨(δ / 2)⁻¹, inv_pos.mpr (half_pos hδ), (δ / 2) • u,
        interior_subset (hball (by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ), hu_norm,
            mul_one]; linarith)),
        by dsimp only; rw [smul_smul, inv_mul_cancel₀ (half_pos hδ).ne', one_smul]⟩
    refine le_csInf hne ?_
    rintro r ⟨hr_pos, y, ⟨_, hyB⟩, rfl⟩
    have hy : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hyB
    have h1 : 1 ≤ r * R := by
      calc (1 : ℝ) = ‖r • y‖ := hu_norm.symm
        _ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ r * R := mul_le_mul_of_nonneg_left hy hr_pos.le
    exact (inv_le_iff_one_le_mul₀' hR).mpr (by linarith)

/-- Helper packaging `K ∩ closedBall 0 R` as a `ConvexBody E` with `0` in its interior. -/
private def bodyInterClosedBall (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {R : ℝ} (hR : 0 < R) : ConvexBody E where
  carrier := (K : Set E) ∩ closedBall (0 : E) R
  convex' := K.convex.inter (convex_closedBall (0 : E) R)
  isCompact' := K.isCompact.inter_right isClosed_closedBall
  nonempty' := ⟨0, interior_subset h0, mem_closedBall_self hR.le⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma zero_mem_interior_bodyInterClosedBall (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    (0 : E) ∈ interior ((bodyInterClosedBall K h0 hR : ConvexBody E) : Set E) := by
  change (0 : E) ∈ interior ((K : Set E) ∩ closedBall (0 : E) R)
  rw [interior_inter]
  exact ⟨h0, ball_subset_interior_closedBall (mem_ball_self hR)⟩

private lemma volume_real_inter_closedBall_eq_integral [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    volume.real ((K : Set E) ∩ closedBall (0 : E) R) =
      volume.real (closedBall (0 : E) 1) *
        ∫ u : sphere (0 : E) 1,
          min ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E)
          ∂(sphereProb (volume : Measure E)) := by
  have h := addHaar_real_eq_integral_gauge_inv_pow (volume : Measure E)
    (bodyInterClosedBall K h0 hR) (zero_mem_interior_bodyInterClosedBall K h0 hR)
  change volume.real ((K : Set E) ∩ closedBall (0 : E) R) =
    volume.real (closedBall (0 : E) 1) *
      ∫ u : sphere (0 : E) 1,
        (gauge ((K : Set E) ∩ closedBall (0 : E) R) u.val)⁻¹ ^ Module.finrank ℝ E
        ∂(sphereProb (volume : Measure E)) at h
  rw [h]; congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [gauge_inter_closedBall_of_mem_sphere K h0 hR u.property]
  have hgu : 0 < gauge (K : Set E) u.val := gauge_pos_of_mem_sphere K h0 u.property
  rcases le_total (gauge (K : Set E) u.val) R⁻¹ with hle | hle
  · rw [max_eq_right hle, inv_inv, min_eq_right]
    exact pow_le_pow_left₀ hR.le ((le_inv_comm₀ hgu hR).mp hle) _
  · rw [max_eq_left hle, min_eq_left]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hgu.le) ((inv_le_comm₀ hR hgu).mp hle) _

/-- **Polar Outer Symmetric-Difference Volume Formula:**
for any `K : ConvexBody E` with `0 ∈ interior K` and `R > 0`:
$$\mathrm{vol}(K \setminus B_R)
  = \mathrm{vol}(B_1) \int_{S^{d-1}} \max\bigl(g_K(u)^{-d} - R^d, 0\bigr)\,d\sigma_d(u).$$ -/
theorem volume_real_sdiff_closedBall_eq_integral [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    volume.real ((K : Set E) \ closedBall (0 : E) R) =
      volume.real (closedBall (0 : E) 1) *
        ∫ u : sphere (0 : E) 1,
          max ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) 0
          ∂(sphereProb (volume : Measure E)) := by
  have hvol_sdiff : volume.real ((K : Set E) \ closedBall (0 : E) R) =
      volume.real (K : Set E) - volume.real ((K : Set E) ∩ closedBall (0 : E) R) := by
    have heq : (K : Set E) \ closedBall (0 : E) R =
        (K : Set E) \ ((K : Set E) ∩ closedBall (0 : E) R) := by ext x; simp
    rw [heq, measureReal_sdiff (μ := volume) inter_subset_left
      (K.isClosed.inter isClosed_closedBall).measurableSet K.isCompact.measure_lt_top.ne]
  have hcont_g : Continuous (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) :=
    (((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow _
  have hint_g : Integrable (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (sphereProb (volume : Measure E)) :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_min : Integrable (fun u : sphere (0 : E) 1 =>
      min ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E))
      (sphereProb (volume : Measure E)) :=
    (hcont_g.min continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hvol_sdiff, addHaar_real_eq_integral_gauge_inv_pow volume K h0,
    volume_real_inter_closedBall_eq_integral K h0 hR, ← mul_sub, ← integral_sub hint_g hint_min]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rcases le_total ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E) with
    hle | hle
  · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
  · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]

/-- **Polar Inner Symmetric-Difference Volume Formula:**
for any `K : ConvexBody E` with `0 ∈ interior K` and `R > 0`:
$$\mathrm{vol}(B_R \setminus K)
  = \mathrm{vol}(B_1) \int_{S^{d-1}} \max\bigl(R^d - g_K(u)^{-d}, 0\bigr)\,d\sigma_d(u).$$ -/
theorem volume_real_closedBall_sdiff_eq_integral [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    volume.real (closedBall (0 : E) R \ (K : Set E)) =
      volume.real (closedBall (0 : E) 1) *
        ∫ u : sphere (0 : E) 1,
          max (R ^ Module.finrank ℝ E - (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) 0
          ∂(sphereProb (volume : Measure E)) := by
  have hvol_sdiff : volume.real (closedBall (0 : E) R \ (K : Set E)) =
      volume.real (closedBall (0 : E) R) - volume.real ((K : Set E) ∩ closedBall (0 : E) R) := by
    have heq : closedBall (0 : E) R \ (K : Set E) =
        closedBall (0 : E) R \ (closedBall (0 : E) R ∩ (K : Set E)) := by ext x; simp
    rw [heq, inter_comm (K : Set E),
      measureReal_sdiff (μ := volume) inter_subset_left
        (isClosed_closedBall.inter K.isClosed).measurableSet
        (isCompact_closedBall (0 : E) R).measure_lt_top.ne]
  have hvol_B : volume.real (closedBall (0 : E) R) =
      volume.real (closedBall (0 : E) 1) *
        ∫ _u : sphere (0 : E) 1, R ^ Module.finrank ℝ E ∂(sphereProb (volume : Measure E)) := by
    rw [integral_const, probReal_univ, one_smul, Measure.real, Measure.real,
      Measure.addHaar_closedBall volume (0 : E) hR.le,
      Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) 1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), mul_comm]
  have hcont_g : Continuous (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) :=
    (((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow _
  have hint_min : Integrable (fun u : sphere (0 : E) 1 =>
      min ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E))
      (sphereProb (volume : Measure E)) :=
    (hcont_g.min continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hvol_sdiff, hvol_B, volume_real_inter_closedBall_eq_integral K h0 hR, ← mul_sub,
    ← integral_sub (integrable_const _) hint_min]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rcases le_total ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E) with
    hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
  · rw [min_eq_right hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]

/-- **Polar Symmetric-Difference Volume Formula:**
for any `K : ConvexBody E` with `0 ∈ interior K` and `R > 0`:
$$\mathrm{vol}(K \triangle B_R)
  = \mathrm{vol}(B_1) \int_{S^{d-1}} \bigl|g_K(u)^{-d} - R^d\bigr|\,d\sigma_d(u).$$ -/
theorem volume_real_symmDiff_closedBall_eq_integral [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) =
      volume.real (closedBall (0 : E) 1) *
        ∫ u : sphere (0 : E) 1,
          |(gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E|
          ∂(sphereProb (volume : Measure E)) := by
  have hdisj : Disjoint ((K : Set E) \ closedBall (0 : E) R)
      (closedBall (0 : E) R \ (K : Set E)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hfin1 : volume ((K : Set E) \ closedBall (0 : E) R) ≠ ⊤ :=
    ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne (measure_mono sdiff_subset)
  have hfin2 : volume (closedBall (0 : E) R \ (K : Set E)) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne
      (measure_mono sdiff_subset)
  rw [symmDiff_def,
    measureReal_union' hdisj (K.isClosed.measurableSet.diff isClosed_closedBall.measurableSet)
      hfin1 hfin2,
    volume_real_sdiff_closedBall_eq_integral K h0 hR,
    volume_real_closedBall_sdiff_eq_integral K h0 hR, ← mul_add]
  have hcont_g : Continuous (fun u : sphere (0 : E) 1 =>
      (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) :=
    (((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow _
  have hint1 : Integrable (fun u : sphere (0 : E) 1 =>
      max ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) 0)
      (sphereProb (volume : Measure E)) :=
    ((hcont_g.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : sphere (0 : E) 1 =>
      max (R ^ Module.finrank ℝ E - (gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) 0)
      (sphereProb (volume : Measure E)) :=
    ((continuous_const.sub hcont_g).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rcases le_total ((gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E) (R ^ Module.finrank ℝ E) with
    hle | hle
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), zero_add,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), add_zero,
      abs_of_nonneg (sub_nonneg.mpr hle)]

end PolarSymmDiff

/-! ### 2. Radial Measure Comparison -/

section RadialComparison

private lemma lintegral_Ioo_split (f : ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioo (0 : ℝ) b, f t =
      (∫⁻ t in Ioo (0 : ℝ) a, f t) + ∫⁻ t in Ioo a b, f t := by
  have hsub : Ioo (0 : ℝ) a ∪ Ioo a b ⊆ Ioo 0 b := by
    rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdiff : Ioo (0 : ℝ) b \ (Ioo 0 a ∪ Ioo a b) ⊆ {a} := by
    rintro t ⟨⟨h1, h2⟩, hnot⟩
    simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · exact absurd hlt (not_lt.mpr (hnot.1 h1))
    · exact mem_singleton t
    · exact absurd h2 (not_lt.mpr (hnot.2 hgt))
  have hae : (Ioo (0 : ℝ) b : Set ℝ) =ᵐ[volume] Ioo 0 a ∪ Ioo a b :=
    (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
        measure_mono_null hdiff (measure_singleton a)⟩).symm
  rw [setLIntegral_congr hae,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1])]

private lemma volume_real_closedBall_one_pos :
    0 < volume.real (closedBall (0 : E) 1) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩)
      (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne

private lemma lintegral_Ioo_pow_pred {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1)) = ENNReal.ofReal ((b ^ d - a ^ d) / (d : ℝ)) := by
  have h1 : ∀ t ∈ Ioo a b, 0 ≤ t ^ (d - 1) := fun t ht => pow_nonneg (ha.trans ht.1.le) _
  have hint : IntegrableOn (fun t : ℝ => t ^ (d - 1)) (Ioo a b) volume :=
    (continuous_pow (d - 1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo h1)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_pow]
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  rw [Nat.sub_add_cancel hd, hd_cast]

/-- Monotonicity of the radial average `r ↦ F(r) / r^d` for an antitone nonnegative density `ψ`. -/
private lemma radialCum_mul_pow_le {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ_nn : ∀ t, 0 ≤ t → 0 ≤ ψ t) (hψ_anti : AntitoneOn ψ (Ici 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (a ^ d) *
        (∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (d - 1) * ψ t)) ≤
      ENNReal.ofReal (b ^ d) *
        (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (d - 1) * ψ t)) := by
  set F : ℝ → ℝ≥0∞ := fun r => ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1) * ψ t)
  have hsplit : F b = F a + ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1) * ψ t) :=
    lintegral_Ioo_split _ ha.le hab
  have hlo : ENNReal.ofReal (ψ a * (a ^ d / (d : ℝ))) ≤ F a := by
    rw [ENNReal.ofReal_mul (hψ_nn a ha.le), ← show (a ^ d - 0 ^ d) / (d : ℝ) = a ^ d / (d : ℝ) by
      rw [zero_pow (by omega : d ≠ 0), sub_zero],
      ← lintegral_Ioo_pow_pred hd le_rfl ha.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    rw [← ENNReal.ofReal_mul (hψ_nn a ha.le)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hψ_anti ht.1.le ha.le ht.2.le) (pow_nonneg ht.1.le _))
  have hhi : ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1) * ψ t) ≤
      ENNReal.ofReal (ψ a * ((b ^ d - a ^ d) / (d : ℝ))) := by
    rw [ENNReal.ofReal_mul (hψ_nn a ha.le), ← lintegral_Ioo_pow_pred hd ha.le hab,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    rw [← ENNReal.ofReal_mul (hψ_nn a ha.le)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_anti ha.le (ha.le.trans ht.1.le) ht.1.le)
        (pow_nonneg (ha.le.trans ht.1.le) _))
  have hba : 0 ≤ b ^ d - a ^ d := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab d)
  have hcross : ENNReal.ofReal (a ^ d) *
      (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1) * ψ t)) ≤
      ENNReal.ofReal (b ^ d - a ^ d) * F a := by
    calc
      ENNReal.ofReal (a ^ d) * (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1) * ψ t))
        ≤ ENNReal.ofReal (a ^ d) * ENNReal.ofReal (ψ a * ((b ^ d - a ^ d) / (d : ℝ))) :=
          mul_le_mul_right hhi _
      _ = ENNReal.ofReal (b ^ d - a ^ d) * ENNReal.ofReal (ψ a * (a ^ d / (d : ℝ))) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul hba]
          congr 1; ring
      _ ≤ ENNReal.ofReal (b ^ d - a ^ d) * F a := mul_le_mul_right hlo _
  calc
    ENNReal.ofReal (a ^ d) * F b
      = ENNReal.ofReal (a ^ d) * F a +
          ENNReal.ofReal (a ^ d) * (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (d - 1) * ψ t)) := by
        rw [hsplit, mul_add]
    _ ≤ ENNReal.ofReal (a ^ d) * F a + ENNReal.ofReal (b ^ d - a ^ d) * F a :=
        add_le_add_right hcross _
    _ = ENNReal.ofReal (b ^ d) * F a := by
        rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg ha.le _) hba, add_sub_cancel]

/-- Helper: polar evaluation of a radial-density measure on a measurable star-shaped set. -/
private lemma withDensity_radial_eq_polar [Nontrivial E] {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) {S : Set E} (hS : MeasurableSet S) :
    (volume.withDensity (fun x : E => ENNReal.ofReal (ψ ‖x‖))) S =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ t in {t : ℝ | 0 < t ∧ t • u.val ∈ S},
          ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1) * ψ t))
        ∂((volume : Measure E).toSphere) := by
  rw [withDensity_radial_apply_polar_toSphere (volume : Measure E)
      (ψ := fun r => ENNReal.ofReal (ψ r)) (ENNReal.measurable_ofReal.comp hψ_meas) hS]
  refine lintegral_congr fun u => setLIntegral_congr_fun
    (measurableSet_Ioi.inter (hS.preimage (continuous_id.smul continuous_const).measurable))
    fun t ht => (ENNReal.ofReal_mul (pow_nonneg ht.1.le _)).symm

/-- Polar fiber formula for a radial-density measure on `symmDiff K (closedBall 0 R)`. -/
private lemma withDensity_radial_symmDiff_closedBall_eq_polar [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) :
    (volume.withDensity (fun x : E => ENNReal.ofReal (ψ ‖x‖)))
        (symmDiff (K : Set E) (closedBall (0 : E) R)) =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ t in Ioo (min (gauge (K : Set E) u.val)⁻¹ R) (max (gauge (K : Set E) u.val)⁻¹ R),
          ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1) * ψ t))
        ∂((volume : Measure E).toSphere) := by
  have hSm : MeasurableSet (symmDiff (K : Set E) (closedBall (0 : E) R)) :=
    (K.isClosed.measurableSet.diff isClosed_closedBall.measurableSet).union
      (isClosed_closedBall.measurableSet.diff K.isClosed.measurableSet)
  rw [withDensity_radial_eq_polar hψ_meas hSm]
  refine lintegral_congr fun u => ?_
  have hgu : 0 < gauge (K : Set E) u.val := gauge_pos_of_mem_sphere K h0 u.property
  set ρ : ℝ := (gauge (K : Set E) u.val)⁻¹
  have hnhds : (K : Set E) ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hmem_K_lt : ∀ {t : ℝ}, 0 < t → t < ρ → t • u.val ∈ (K : Set E) := fun {t} ht0 hlt => by
    refine interior_subset ((gauge_lt_one_iff_mem_interior K.convex hnhds).mp ?_)
    rw [gauge_smul_of_nonneg ht0.le, smul_eq_mul]
    dsimp only [ρ] at hlt
    rw [← one_div] at hlt
    exact (lt_div_iff₀ hgu).mp hlt
  have hmem_K_gt : ∀ {t : ℝ}, ρ < t → t • u.val ∉ (K : Set E) := fun {t} hgt hmem => by
    have ht0 : 0 < t := lt_trans (inv_pos.mpr hgu) hgt
    have hgle := gauge_le_one_of_mem hmem
    rw [gauge_smul_of_nonneg ht0.le, smul_eq_mul] at hgle
    have : t ≤ ρ := by
      dsimp only [ρ]; rw [← one_div]
      exact (le_div_iff₀ hgu).mpr (by simpa [mul_comm] using hgle)
    linarith
  have hae : ({t : ℝ | 0 < t ∧ t • u.val ∈ symmDiff (K : Set E) (closedBall (0 : E) R)} : Set ℝ)
      =ᵐ[volume] Ioo (min ρ R) (max ρ R) := by
    have hsub : Ioo (min ρ R) (max ρ R) ⊆
        {t : ℝ | 0 < t ∧ t • u.val ∈ symmDiff (K : Set E) (closedBall (0 : E) R)} := by
      intro t ⟨h1, h2⟩
      have ht0 : 0 < t := lt_of_le_of_lt (le_min (inv_pos.mpr hgu).le hR.le) h1
      refine ⟨ht0, ?_⟩
      rcases le_total ρ R with hle | hle
      · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
        exact Or.inr ⟨by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
            mem_sphere_zero_iff_norm.mp u.property, mul_one]; exact h2.le, hmem_K_gt h1⟩
      · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
        exact Or.inl ⟨hmem_K_lt ht0 h2, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
            mem_sphere_zero_iff_norm.mp u.property, mul_one]; linarith⟩
    have hdiff : {t : ℝ | 0 < t ∧ t • u.val ∈ symmDiff (K : Set E) (closedBall (0 : E) R)} \
        Ioo (min ρ R) (max ρ R) ⊆ {ρ, R} := by
      rintro t ⟨⟨ht0, hsym⟩, hnot⟩
      simp only [mem_Ioo, not_and, not_lt] at hnot
      simp only [mem_insert_iff, mem_singleton_iff]
      by_contra hne
      push Not at hne
      have hnorm : ‖t • u.val‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          mem_sphere_zero_iff_norm.mp u.property, mul_one]
      rcases hsym with ⟨hK, hB⟩ | ⟨hB, hK⟩
      · rw [mem_closedBall_zero_iff, hnorm, not_le] at hB
        have htρ : t < ρ := lt_of_le_of_ne (not_lt.mp fun h => hmem_K_gt h hK) hne.1
        exact not_le_of_gt (lt_max_of_lt_left htρ) (hnot (lt_of_le_of_lt (min_le_right _ _) hB))
      · rw [mem_closedBall_zero_iff, hnorm] at hB
        have htR : t < R := lt_of_le_of_ne hB hne.2
        have hρt : ρ < t := lt_of_le_of_ne (not_lt.mp fun h => hK (hmem_K_lt ht0 h))
          (Ne.symm hne.1)
        exact not_le_of_gt (lt_max_of_lt_right htR) (hnot (lt_of_le_of_lt (min_le_left _ _) hρt))
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null hdiff (Set.Finite.measure_zero (Set.toFinite _) volume),
        by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  exact setLIntegral_congr hae

/-- **Radial Measure Comparison:**
For any `K : ConvexBody E` with `0 ∈ interior K`, radius `R > 0`, and any radial measure
`μ = volume.withDensity (fun x => ENNReal.ofReal (ψ ‖x‖))` with measurable, nonnegative,
antitone radial profile `ψ : ℝ → ℝ` on `[0, ∞)`:
$$\mu(K \triangle B_R) \le \frac{\mu(B_R)}{\mathrm{vol}(B_R)}\,\mathrm{vol}(K \triangle B_R).$$ -/
theorem radialMeasure_symmDiff_closedBall_le [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψ_anti : AntitoneOn ψ (Ici 0)) :
    let μ := volume.withDensity (fun x : E => ENNReal.ofReal (ψ ‖x‖))
    μ.real (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤
      (μ.real (closedBall (0 : E) R) / volume.real (closedBall (0 : E) R)) *
        volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) := by
  intro μ
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  set F : ℝ → ℝ≥0∞ := fun r => ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1) * ψ t)
  have hF_fin : ∀ {r : ℝ}, 0 ≤ r → F r < ⊤ := fun {r} hr => by
    have hle : F r ≤ ENNReal.ofReal (ψ 0) * ENNReal.ofReal (r ^ d / (d : ℝ)) := by
      rw [← show (r ^ d - 0 ^ d) / (d : ℝ) = r ^ d / (d : ℝ) by
          rw [zero_pow (by omega : d ≠ 0), sub_zero],
        ← lintegral_Ioo_pow_pred hd le_rfl hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      rw [← ENNReal.ofReal_mul (hψ_nn 0 le_rfl)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_anti le_rfl ht.1.le ht.1.le) (pow_nonneg ht.1.le _))
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  -- Express `μ (closedBall 0 R)` via `F R`.
  have hμ_B : μ (closedBall (0 : E) R) = (volume : Measure E).toSphere Set.univ * F R := by
    rw [withDensity_radial_eq_polar hψ_meas isClosed_closedBall.measurableSet]
    have hfib : ∀ u : sphere (0 : E) 1,
        ∫⁻ t in {t : ℝ | 0 < t ∧ t • u.val ∈ closedBall (0 : E) R},
            ENNReal.ofReal (t ^ (d - 1) * ψ t) = F R := fun u => by
      have hae :
          ({t : ℝ | 0 < t ∧ t • u.val ∈ closedBall (0 : E) R} : Set ℝ) =ᵐ[volume] Ioo 0 R := by
        have hset : {t : ℝ | 0 < t ∧ t • u.val ∈ closedBall (0 : E) R} = Ioc 0 R := by
          ext t
          simp only [mem_ofPred_eq, mem_closedBall_zero_iff, mem_Ioc]
          constructor
          · rintro ⟨ht0, hle⟩
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mem_sphere_zero_iff_norm.mp u.property,
              mul_one] at hle
            exact ⟨ht0, hle⟩
          · rintro ⟨ht0, hle⟩
            exact ⟨ht0, by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
                mem_sphere_zero_iff_norm.mp u.property,
                mul_one]; exact hle⟩
        rw [hset]; exact Ioo_ae_eq_Ioc.symm
      exact setLIntegral_congr hae
    rw [lintegral_congr hfib, lintegral_const, mul_comm]
  -- Express `μ (symmDiff K (closedBall 0 R))` via polar fibers `|ρ(u) - R|`.
  have hμ_symm : μ (symmDiff (K : Set E) (closedBall (0 : E) R)) =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ t in Ioo (min (gauge (K : Set E) u.val)⁻¹ R) (max (gauge (K : Set E) u.val)⁻¹ R),
          ENNReal.ofReal (t ^ (d - 1) * ψ t))
        ∂((volume : Measure E).toSphere) :=
    withDensity_radial_symmDiff_closedBall_eq_polar K h0 hR hψ_meas
  -- Pointwise ray bound: `∫_{min ρ R}^{max ρ R} t^{d-1} ψ(t) ≤ (F R / R^d) * |ρ^d - R^d|`.
  have hray : ∀ u : sphere (0 : E) 1,
      ENNReal.ofReal (R ^ d) *
          (∫⁻ t in Ioo (min (gauge (K : Set E) u.val)⁻¹ R) (max (gauge (K : Set E) u.val)⁻¹ R),
            ENNReal.ofReal (t ^ (d - 1) * ψ t)) ≤
        F R * ENNReal.ofReal |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d| := by
    intro u
    have hgu : 0 < gauge (K : Set E) u.val := gauge_pos_of_mem_sphere K h0 u.property
    set ρ : ℝ := (gauge (K : Set E) u.val)⁻¹
    have hρ : 0 < ρ := inv_pos.mpr hgu
    rcases le_total ρ R with hle | hle
    · rw [min_eq_left hle, max_eq_right hle,
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hρ.le hle d)), neg_sub]
      have hcmp := radialCum_mul_pow_le hd hψ_nn hψ_anti hρ hle
      have hba : 0 ≤ R ^ d - ρ ^ d := sub_nonneg.mpr (pow_le_pow_left₀ hρ.le hle d)
      have hadd : ENNReal.ofReal (R ^ d) * F ρ +
          ENNReal.ofReal (R ^ d) * (∫⁻ t in Ioo ρ R, ENNReal.ofReal (t ^ (d - 1) * ψ t)) =
          ENNReal.ofReal (R ^ d) * F R := by
        rw [← mul_add, ← lintegral_Ioo_split _ hρ.le hle]
      have hfin : ENNReal.ofReal (R ^ d) * F ρ ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF_fin hρ.le)).ne
      have hle2 : ENNReal.ofReal (R ^ d) * F ρ +
          ENNReal.ofReal (R ^ d) * (∫⁻ t in Ioo ρ R, ENNReal.ofReal (t ^ (d - 1) * ψ t)) ≤
          ENNReal.ofReal (R ^ d) * F ρ + F R * ENNReal.ofReal (R ^ d - ρ ^ d) := by
        rw [hadd]
        calc
          ENNReal.ofReal (R ^ d) * F R
            = ENNReal.ofReal (ρ ^ d) * F R + ENNReal.ofReal (R ^ d - ρ ^ d) * F R := by
              rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg hρ.le _) hba, add_sub_cancel]
          _ ≤ ENNReal.ofReal (R ^ d) * F ρ + F R * ENNReal.ofReal (R ^ d - ρ ^ d) := by
              rw [mul_comm (F R)]; exact add_le_add_left hcmp _
      exact (ENNReal.add_le_add_iff_left hfin).mp hle2
    · rw [min_eq_right hle, max_eq_left hle,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hR.le hle d))]
      have hcmp := radialCum_mul_pow_le hd hψ_nn hψ_anti hR hle
      have hba : 0 ≤ ρ ^ d - R ^ d := sub_nonneg.mpr (pow_le_pow_left₀ hR.le hle d)
      have hadd : ENNReal.ofReal (R ^ d) * F R +
          ENNReal.ofReal (R ^ d) * (∫⁻ t in Ioo R ρ, ENNReal.ofReal (t ^ (d - 1) * ψ t)) =
          ENNReal.ofReal (R ^ d) * F ρ := by
        rw [← mul_add, ← lintegral_Ioo_split _ hR.le hle]
      have hfin : ENNReal.ofReal (R ^ d) * F R ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF_fin hR.le)).ne
      have hle2 : ENNReal.ofReal (R ^ d) * F R +
          ENNReal.ofReal (R ^ d) * (∫⁻ t in Ioo R ρ, ENNReal.ofReal (t ^ (d - 1) * ψ t)) ≤
          ENNReal.ofReal (R ^ d) * F R + F R * ENNReal.ofReal (ρ ^ d - R ^ d) := by
        rw [hadd]
        calc
          ENNReal.ofReal (R ^ d) * F ρ ≤ ENNReal.ofReal (ρ ^ d) * F R := hcmp
          _ = ENNReal.ofReal (R ^ d) * F R + F R * ENNReal.ofReal (ρ ^ d - R ^ d) := by
              rw [mul_comm (F R), ← add_mul, ← ENNReal.ofReal_add (pow_nonneg hR.le _) hba,
                add_sub_cancel]
      exact (ENNReal.add_le_add_iff_left hfin).mp hle2
  -- Integrate the ray bound over `volume.toSphere` and convert to `ℝ`.
  have hmain_enn : ENNReal.ofReal (R ^ d) * μ (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤
      F R * ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d|
        ∂((volume : Measure E).toSphere) := by
    rw [hμ_symm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (hF_fin hR.le).ne]
    exact lintegral_mono hray
  -- Identify the RHS integral with `vol(K Δ B_R) / vol(B_1)` times `volume.toSphere univ`.
  have hvol1_pos : 0 < volume.real (closedBall (0 : E) 1) := volume_real_closedBall_one_pos
  have htoS_eq : ∫⁻ u : sphere (0 : E) 1,
      ENNReal.ofReal |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d|
      ∂((volume : Measure E).toSphere) =
      (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal (volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) /
          volume.real (closedBall (0 : E) 1)) := by
    have hcont_g : Continuous (fun u : sphere (0 : E) 1 =>
        (gauge (K : Set E) u.val)⁻¹ ^ d) :=
      (((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
        fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow _
    have hint : Integrable (fun u : sphere (0 : E) 1 =>
        |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d|) (sphereProb (volume : Measure E)) :=
      (hcont_g.sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsp := volume_real_symmDiff_closedBall_eq_integral K h0 hR
    have hint_val : ∫ u : sphere (0 : E) 1, |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d|
        ∂(sphereProb (volume : Measure E)) =
        volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) /
          volume.real (closedBall (0 : E) 1) := by
      rw [hsp, mul_div_cancel_left₀ _ hvol1_pos.ne']
    have hlin_sp : ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal |(gauge (K : Set E) u.val)⁻¹ ^ d - R ^ d|
        ∂(sphereProb (volume : Measure E)) =
        ENNReal.ofReal (volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) /
          volume.real (closedBall (0 : E) 1)) := by
      rw [← hint_val, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
    have htoS0 : (volume : Measure E).toSphere Set.univ ≠ 0 := by
      rw [Measure.toSphere_apply_univ]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
        (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    rw [← hlin_sp, sphereProb, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel htoS0 (measure_ne_top _ _), one_mul]
  rw [htoS_eq, ← mul_assoc, mul_comm (F R), ← hμ_B] at hmain_enn
  have hμ_B_fin : μ (closedBall (0 : E) R) ≠ ⊤ := by
    rw [hμ_B]; exact (ENNReal.mul_lt_top (measure_lt_top _ _) (hF_fin hR.le)).ne
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top hμ_B_fin.lt_top ENNReal.ofReal_lt_top).ne hmain_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg measureReal_nonneg)] at hreal
  have hvol_B :
      volume.real (closedBall (0 : E) R) = R ^ d * volume.real (closedBall (0 : E) 1) := by
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall volume (0 : E) hR.le,
      Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) 1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  have hR_pow_pos : 0 < R ^ d := pow_pos hR d
  rw [hvol_B]
  change μ.real (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤ _
  have hdiv : μ.real (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤
      (μ.real (closedBall (0 : E) R) *
        (volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) /
          volume.real (closedBall (0 : E) 1))) / R ^ d :=
    (le_div_iff₀' hR_pow_pos).mpr hreal
  exact hdiv.trans_eq (by field_simp [hR_pow_pos.ne', hvol1_pos.ne'])

/-- **Gaussian Radial Comparison Inequality:**
for any `K : ConvexBody E` with `0 ∈ interior K` and `R > 0`:
$$\gamma_d(K \triangle B_R)
  \le \frac{\gamma_d(B_R)}{\mathrm{vol}(B_R)}\,\mathrm{vol}(K \triangle B_R)
  \le \frac{\mathrm{vol}(K \triangle B_R)}{\mathrm{vol}(B_R)}.$$ -/
theorem stdGaussian_symmDiff_closedBall_le [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    (stdGaussian E).real (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤
      ((stdGaussian E).real (closedBall (0 : E) R) / volume.real (closedBall (0 : E) R)) *
        volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) := by
  let ψ : ℝ → ℝ :=
    fun t => (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(t ^ 2) / 2)
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_nn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t _ => by dsimp only [ψ]; positivity
  have hψ_anti : AntitoneOn ψ (Ici 0) := fun a ha b _ hab => by
    dsimp only [ψ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    linarith
  have hμ_eq : stdGaussian E = volume.withDensity (fun x : E => ENNReal.ofReal (ψ ‖x‖)) := by
    rw [stdGaussian_eq_withDensity]
    rfl
  rw [hμ_eq]
  exact radialMeasure_symmDiff_closedBall_le K h0 hR hψ_meas hψ_nn hψ_anti

end RadialComparison

/-! ### 3. Hyperplane-Slice Cone Radial Integration -/

section HyperplaneCone

/-- The ray cone from the origin over a base `F₀ ⊆ (ℝ ∙ ξ)ᗮ` translated to height `p` along `ξ`,
with radial scaling restricted to `I ⊆ (0, ∞)`. -/
@[expose]
def hyperplaneRayCone (ξ : E) (p : ℝ) (F₀ : Set (ℝ ∙ ξ)ᗮ) (I : Set ℝ) : Set E :=
  {x : E | ∃ t ∈ I, ∃ y ∈ F₀, x = t • (p • ξ + (y : E))}

/-- The finite pyramid `hyperplaneRayCone ξ p F₀ (Ioc 0 1)` over `p • ξ + F₀`. -/
@[expose]
def hyperplaneCone (ξ : E) (p : ℝ) (F₀ : Set (ℝ ∙ ξ)ᗮ) : Set E :=
  hyperplaneRayCone ξ p F₀ (Ioc (0 : ℝ) 1)

/-- The unbounded positive ray cone `hyperplaneRayCone ξ p F₀ (Ioi 0)` over `p • ξ + F₀`. -/
@[expose]
def hyperplaneFullCone (ξ : E) (p : ℝ) (F₀ : Set (ℝ ∙ ξ)ᗮ) : Set E :=
  hyperplaneRayCone ξ p F₀ (Ioi (0 : ℝ))

/-- Radial projection of the hyperplane base `p • ξ + F₀` onto the unit sphere `sphere 0 1`. -/
@[expose]
def hyperplaneRadialProj (ξ : E) (p : ℝ) (F₀ : Set (ℝ ∙ ξ)ᗮ) : Set (sphere (0 : E) 1) :=
  {u | ∃ t : ℝ, 0 < t ∧ ∃ y ∈ F₀, u.val = t • (p • ξ + (y : E))}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hyperplane_add_ne_zero {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    (y : (ℝ ∙ ξ)ᗮ) : p • ξ + (y : E) ≠ 0 := by
  intro h
  have h1 : ⟪p • ξ + (y : E), ξ⟫ = p := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property]
    ring
  rw [h, inner_zero_left] at h1
  exact hp.ne' h1.symm

/-- The radial projection `y ↦ (pξ + y)/|pξ + y|` of the hyperplane `p • ξ + (ℝ ∙ ξ)ᗮ` onto the
unit sphere (for `‖ξ‖ = 1`, `p > 0`). -/
@[expose]
noncomputable def hyperplaneRadialPoint {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    (y : (ℝ ∙ ξ)ᗮ) : sphere (0 : E) 1 :=
  ⟨‖p • ξ + (y : E)‖⁻¹ • (p • ξ + (y : E)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y))]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_hyperplaneRadialPoint {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) :
    Continuous (hyperplaneRadialPoint hξ hp) := by
  have hc : Continuous fun y : (ℝ ∙ ξ)ᗮ => p • ξ + (y : E) :=
    continuous_const.add continuous_subtypeVal
  exact (((hc.norm).inv₀ fun y => norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y)).smul
    hc).subtype_mk _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point of `S(F₀)` is the radial projection of its base point. -/
private lemma mem_hyperplaneRadialProj_iff {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    {F₀ : Set (ℝ ∙ ξ)ᗮ} (u : sphere (0 : E) 1) :
    u ∈ hyperplaneRadialProj ξ p F₀ ↔ ∃ y ∈ F₀, hyperplaneRadialPoint hξ hp y = u := by
  constructor
  · rintro ⟨t, ht, y, hy, hu⟩
    refine ⟨y, hy, Subtype.ext ?_⟩
    have hn : ‖p • ξ + (y : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y)
    have h1 : t * ‖p • ξ + (y : E)‖ = 1 := by
      have := congrArg norm hu
      rw [mem_sphere_zero_iff_norm.mp u.property, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht] at this
      exact this.symm
    have ht' : t = ‖p • ξ + (y : E)‖⁻¹ := eq_inv_of_mul_eq_one_left h1
    simp only [hyperplaneRadialPoint, hu, ht']
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, inv_pos.mpr (norm_pos_iff.mpr (hyperplane_add_ne_zero hξ hp y)), y, hy, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma orthSplit_preimage_hyperplaneRayCone {ξ : E} (hξ : ‖ξ‖ = 1)
    {p : ℝ} (hp : 0 < p) (F₀ : Set (ℝ ∙ ξ)ᗮ) {I : Set ℝ} (hI : I ⊆ Ioi (0 : ℝ)) :
    (orthoSplitMeasurableEquiv hξ).symm ⁻¹' hyperplaneRayCone ξ p F₀ I =
      {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀} := by
  ext ⟨s, w⟩
  simp only [mem_preimage, orthoSplitMeasurableEquiv_symm_apply, hyperplaneRayCone, mem_ofPred_eq]
  have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  constructor
  · rintro ⟨t, htI, y, hyF, hEq⟩
    have ht0 : 0 < t := hI htI
    have hs_eq : s = t * p := by
      have h := congrArg (fun z => ⟪z, ξ⟫) hEq
      have hw : ⟪(w : E), ξ⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
      have hy : ⟪(y : E), ξ⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hξ_sq, mul_one, hw, hy,
        add_zero] at h
      exact h
    have ht_eq : s / p = t := by rw [hs_eq, mul_div_cancel_right₀ t hp.ne']
    rw [ht_eq]
    refine ⟨htI, ?_⟩
    have hw_eq : (w : E) = t • (y : E) := by
      rw [hs_eq, smul_add, smul_smul] at hEq
      exact add_left_cancel hEq
    have hwy : t⁻¹ • w = y := by
      ext; change t⁻¹ • (w : E) = (y : E)
      rw [hw_eq, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rwa [hwy]
  · rintro ⟨htI, hyF⟩
    set t := s / p
    have ht0 : 0 < t := hI htI
    refine ⟨t, htI, t⁻¹ • w, hyF, ?_⟩
    change s • ξ + (w : E) = t • (p • ξ + t⁻¹ • (w : E))
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul,
      div_mul_cancel₀ s hp.ne']

lemma measurableSet_hyperplaneRayCone {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Ioi (0 : ℝ)) :
    MeasurableSet (hyperplaneRayCone ξ p F₀ I) := by
  have hpre := orthSplit_preimage_hyperplaneRayCone hξ hp F₀ hI_pos
  have hset : MeasurableSet {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀} :=
    (hI.preimage (measurable_fst.div_const p)).inter
      (hF₀.preimage ((measurable_fst.div_const p).inv.smul measurable_snd))
  rw [← hpre] at hset
  exact (orthoSplitMeasurableEquiv hξ).symm.measurableSet_preimage.mp hset

/-- **Hyperplane-Slice Cone Radial Integration Formula (`ℝ≥0∞` form):**
for `‖ξ‖ = 1`, `p > 0`, measurable `F₀ ⊆ (ℝ ∙ ξ)ᗮ`, measurable `I ⊆ (0, ∞)`, and measurable
`f : E → ℝ≥0∞`:
$$\int_{\mathrm{cone}(\xi, p, F_0, I)} f(x)\,dx
  = p \int_{F_0} \int_I t^{d - 1}\,f\bigl(t(p\xi + y)\bigr)\,dt\,dy.$$ -/
theorem lintegral_hyperplaneRayCone {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Ioi (0 : ℝ)) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in hyperplaneRayCone ξ p F₀ I, f x =
      ENNReal.ofReal p *
        ∫⁻ y in F₀, ∫⁻ t in I,
          ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * f (t • (p • ξ + (y : E))) := by
  set d := Module.finrank ℝ E
  have hdim_H : Module.finrank ℝ (ℝ ∙ ξ)ᗮ = d - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
    have h2 : Module.finrank ℝ (ℝ ∙ ξ) = 1 :=
      finrank_span_singleton (fun h => by rw [h, norm_zero] at hξ; norm_num at hξ)
    omega
  have hCm := measurableSet_hyperplaneRayCone hξ hp hF₀ hI hI_pos
  have hmp := measurePreserving_orthoSplitMeasurableEquiv_symm hξ
  rw [← lintegral_indicator hCm,
    ← hmp.lintegral_comp_emb (orthoSplitMeasurableEquiv hξ).symm.measurableEmbedding
      ((hyperplaneRayCone ξ p F₀ I).indicator f)]
  have hpre := orthSplit_preimage_hyperplaneRayCone hξ hp F₀ hI_pos
  have hind : ∀ q : ℝ × (ℝ ∙ ξ)ᗮ,
      (hyperplaneRayCone ξ p F₀ I).indicator f ((orthoSplitMeasurableEquiv hξ).symm q) =
        {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
          (fun q => f (q.1 • ξ + (q.2 : E))) q := fun q => by
    have hiff : (orthoSplitMeasurableEquiv hξ).symm q ∈ hyperplaneRayCone ξ p F₀ I ↔
        q ∈ {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀} := by
      rw [← hpre]; rfl
    by_cases hq : q ∈ {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hiff.mpr hq),
        orthoSplitMeasurableEquiv_symm_apply]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hiff.mp hq)]
  simp_rw [hind]
  have hm_prod : Measurable ({q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
      (fun q => f (q.1 • ξ + (q.2 : E)))) :=
    (hf.comp ((continuous_fst.smul continuous_const).add
      (continuous_subtypeVal.comp continuous_snd)).measurable).indicator
      ((hI.preimage (measurable_fst.div_const p)).inter
        (hF₀.preimage ((measurable_fst.div_const p).inv.smul measurable_snd)))
  rw [lintegral_prod _ hm_prod.aemeasurable]
  -- Outer linear scaling `s = p * t` on `ℝ`.
  have himg_s : (fun t : ℝ => p * t) '' (univ : Set ℝ) = univ := by
    ext s; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨s / p, mul_div_cancel₀ s hp.ne'⟩
  have hchg_s := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ => by simpa [mul_one] using (hasDerivAt_id t).const_mul p)
    ((mul_right_injective₀ hp.ne').injOn)
    (fun s : ℝ => ∫⁻ w : (ℝ ∙ ξ)ᗮ,
      {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
        (fun q => f (q.1 • ξ + (q.2 : E))) (s, w))
  rw [himg_s, Measure.restrict_univ] at hchg_s
  rw [hchg_s]
  simp_rw [abs_of_pos hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  -- Inner linear scaling `w = t • y` on `(ℝ ∙ ξ)ᗮ` for each `t ∈ I`.
  have hinner : ∀ t : ℝ,
      ∫⁻ w : (ℝ ∙ ξ)ᗮ,
          {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
            (fun q => f (q.1 • ξ + (q.2 : E))) (p * t, w) =
        I.indicator (fun t => ENNReal.ofReal (t ^ (d - 1)) *
          ∫⁻ y in F₀, f (t • (p • ξ + (y : E)))) t := by
    intro t
    by_cases htI : t ∈ I
    · have ht0 : 0 < t := hI_pos htI
      rw [Set.indicator_of_mem htI]
      have hpt : ∀ w : (ℝ ∙ ξ)ᗮ,
          {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
            (fun q => f (q.1 • ξ + (q.2 : E))) (p * t, w) =
          (t • F₀).indicator (fun w : (ℝ ∙ ξ)ᗮ => f ((p * t) • ξ + (w : E))) w := fun w => by
        have hmem : (p * t, w) ∈ {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀} ↔
            w ∈ t • F₀ := by
          simp only [mem_ofPred_eq, mul_div_cancel_left₀ t hp.ne', htI, true_and, Set.mem_smul_set]
          exact ⟨fun h => ⟨t⁻¹ • w, h, by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]⟩,
            fun ⟨y, hy, hyw⟩ => by rwa [← hyw, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]⟩
        by_cases hw : w ∈ t • F₀
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mpr hw)]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mp hw)]
      simp_rw [hpt]
      -- Pull back along `y ↦ t • y` on `(ℝ ∙ ξ)ᗮ` via `Measure.addHaar_smul`.
      let S_map : (ℝ ∙ ξ)ᗮ ≃ᵐ (ℝ ∙ ξ)ᗮ :=
        (Homeomorph.smulOfNeZero t ht0.ne').toMeasurableEquiv
      have hmap : Measure.map S_map (volume : Measure (ℝ ∙ ξ)ᗮ) =
          ENNReal.ofReal ((t ^ (d - 1))⁻¹) • (volume : Measure (ℝ ∙ ξ)ᗮ) := by
        ext A hA
        rw [Measure.map_apply S_map.measurable hA, smul_apply, smul_eq_mul]
        have hpreA : S_map ⁻¹' A = t⁻¹ • A := by
          ext y; simp only [mem_preimage, Set.mem_smul_set]
          exact ⟨fun hy => ⟨t • y, hy, by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]⟩,
            fun ⟨z, hz, hzy⟩ => by
              change t • y ∈ A; rwa [← hzy, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]⟩
        rw [hpreA, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht0.le), hdim_H, inv_pow]
      have hcomp := lintegral_map (μ := (volume : Measure (ℝ ∙ ξ)ᗮ))
        (f := (t • F₀).indicator (fun w : (ℝ ∙ ξ)ᗮ => f ((p * t) • ξ + (w : E))))
        (g := S_map)
        ((hf.comp (continuous_const.add continuous_subtypeVal).measurable).indicator
          (by
            have : t • F₀ = S_map '' F₀ := by ext x; simp [S_map, Set.mem_smul_set]
            rw [this]; exact S_map.measurableEmbedding.measurableSet_image.mpr hF₀))
        S_map.measurable
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at hcomp
      have hmul := congrArg (ENNReal.ofReal (t ^ (d - 1)) * ·) hcomp
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _),
        mul_inv_cancel₀ (pow_pos ht0 _).ne', ENNReal.ofReal_one, one_mul] at hmul
      rw [hmul]; congr 1
      rw [← lintegral_indicator hF₀]
      refine lintegral_congr fun y => ?_
      have hiff : S_map y ∈ t • F₀ ↔ y ∈ F₀ := by
        simp only [Set.mem_smul_set]
        exact ⟨fun ⟨z, hz, hzy⟩ => by
            have : z = y := smul_right_injective _ ht0.ne' hzy
            rwa [← this],
          fun hy => ⟨y, hy, rfl⟩⟩
      by_cases hy : y ∈ F₀
      · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mpr hy)]
        congr 1; change (p * t) • ξ + (t • y : E) = t • (p • ξ + (y : E))
        rw [smul_add, smul_smul, mul_comm p t]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mp hy)]
    · rw [Set.indicator_of_notMem htI]
      have hzero : ∀ w : (ℝ ∙ ξ)ᗮ,
          {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀}.indicator
            (fun q => f (q.1 • ξ + (q.2 : E))) (p * t, w) = 0 := fun w =>
        Set.indicator_of_notMem
          (s := {q : ℝ × (ℝ ∙ ξ)ᗮ | q.1 / p ∈ I ∧ (q.1 / p)⁻¹ • q.2 ∈ F₀})
          (f := fun q : ℝ × (ℝ ∙ ξ)ᗮ => f (q.1 • ξ + (q.2 : E)))
          (fun h => htI (by simpa [mul_div_cancel_left₀ t hp.ne'] using h.1))
      simp_rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator hI]
  have hm_swap : Measurable (Function.uncurry fun (t : ℝ) (y : (ℝ ∙ ξ)ᗮ) =>
      ENNReal.ofReal (t ^ (d - 1)) * f (t • (p • ξ + (y : E)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (hf.comp (measurable_fst.smul (continuous_const.add
        (continuous_subtypeVal.comp continuous_snd)).measurable))
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_lintegral_swap hm_swap.aemeasurable

/-- **Pyramid Volume Formula:**
for `‖ξ‖ = 1`, `p > 0`, and measurable `F₀ ⊆ (ℝ ∙ ξ)ᗮ`:
$$\mathrm{vol}_d(\mathrm{hyperplaneCone}\,\xi\,p\,F_0) = \frac{p}{d}\,\mathrm{vol}_{d-1}(F_0).$$ -/
theorem volume_hyperplaneCone [Nontrivial E] {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) :
    volume (hyperplaneCone ξ p F₀) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) * volume F₀ := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hlin := lintegral_hyperplaneRayCone hξ hp hF₀ (I := Ioc (0 : ℝ) 1) measurableSet_Ioc
    (fun _ ht => ht.1) (f := fun _ => (1 : ℝ≥0∞)) measurable_const
  rw [setLIntegral_one] at hlin
  simp_rw [mul_one] at hlin
  have hIoc : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) =
      ENNReal.ofReal (1 / (d : ℝ)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_Ioo_pow_pred hd le_rfl zero_le_one,
      one_pow, zero_pow (by omega : d ≠ 0), sub_zero]
  unfold hyperplaneCone
  rw [hlin, setLIntegral_congr_fun hF₀ (fun _ _ => hIoc), setLIntegral_const, ← mul_assoc,
    ← ENNReal.ofReal_mul hp.le, mul_one_div]

/-- **Exact Cone–Ball Symmetric-Difference Integral:**
for `‖ξ‖ = 1`, `p > 0`, `R > 0`, and measurable `F₀ ⊆ (ℝ ∙ ξ)ᗮ`:
$$\mathrm{vol}_d\bigl(\mathrm{cone} \triangle (B_R \cap \mathrm{fullCone})\bigr)
  = \frac{p}{d} \int_{F_0} \left|1 - \frac{R^d}{(p^2 + \|y\|^2)^{d/2}}\right|\,dy.$$ -/
theorem volume_symmDiff_hyperplaneCone_closedBall [Nontrivial E] {ξ : E} (hξ : ‖ξ‖ = 1)
    {p R : ℝ} (hp : 0 < p) (hR : 0 < R) {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) :
    volume (symmDiff (hyperplaneCone ξ p F₀)
        (closedBall (0 : E) R ∩ hyperplaneFullCone ξ p F₀)) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) *
        ∫⁻ y in F₀,
          ENNReal.ofReal |1 - R ^ Module.finrank ℝ E /
            (p ^ 2 + ‖(y : E)‖ ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)| := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set C := hyperplaneCone ξ p F₀
  set Cinf := hyperplaneFullCone ξ p F₀
  have hCm := measurableSet_hyperplaneRayCone hξ hp hF₀ (I := Ioc (0 : ℝ) 1) measurableSet_Ioc
    (fun _ ht => ht.1)
  have hCinfm := measurableSet_hyperplaneRayCone hξ hp hF₀ (I := Ioi (0 : ℝ)) measurableSet_Ioi
    Subset.rfl
  have hSm : MeasurableSet (symmDiff C (closedBall (0 : E) R ∩ Cinf)) :=
    (hCm.diff (isClosed_closedBall.measurableSet.inter hCinfm)).union
      ((isClosed_closedBall.measurableSet.inter hCinfm).diff hCm)
  have hsub : symmDiff C (closedBall (0 : E) R ∩ Cinf) ⊆ hyperplaneRayCone ξ p F₀ (Ioi 0) := by
    rintro x (⟨⟨t, ht, y, hy, rfl⟩, _⟩ | ⟨⟨_, hx⟩, _⟩)
    · exact ⟨t, ht.1, y, hy, rfl⟩
    · exact hx
  have hvol : volume (symmDiff C (closedBall (0 : E) R ∩ Cinf)) =
      ∫⁻ x in hyperplaneRayCone ξ p F₀ (Ioi 0),
        (symmDiff C (closedBall (0 : E) R ∩ Cinf)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, inter_eq_left.mpr hsub,
      setLIntegral_one]
  rw [hvol, lintegral_hyperplaneRayCone hξ hp hF₀ (I := Ioi (0 : ℝ)) measurableSet_Ioi Subset.rfl
    (measurable_const.indicator hSm)]
  have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  have hinner : ∀ y ∈ F₀,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          (symmDiff C (closedBall (0 : E) R ∩ Cinf)).indicator (fun _ => (1 : ℝ≥0∞))
            (t • (p • ξ + (y : E))) =
        ENNReal.ofReal ((d : ℝ)⁻¹) *
          ENNReal.ofReal |1 - R ^ d / (p ^ 2 + ‖(y : E)‖ ^ 2) ^ ((d : ℝ) / 2)| := by
    intro y hyF
    have hy_orth : ⟪(y : E),
      ξ⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hnorm_sq : ‖p • ξ + (y : E)‖ ^ 2 = p ^ 2 + ‖(y : E)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hξ, mul_one,
        inner_smul_left, RCLike.conj_to_real, ← real_inner_comm ξ, hy_orth, mul_zero, mul_zero,
        add_zero]
    have hrad_pos : 0 < p ^ 2 + ‖(y : E)‖ ^ 2 := by positivity
    set r : ℝ := R / Real.sqrt (p ^ 2 + ‖(y : E)‖ ^ 2)
    have hr_pos : 0 < r := div_pos hR (Real.sqrt_pos.mpr hrad_pos)
    have hr_pow : r ^ d = R ^ d / (p ^ 2 + ‖(y : E)‖ ^ 2) ^ ((d : ℝ) / 2) := by
      dsimp only [r]
      rw [div_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (1 / 2 : ℝ)) d,
        ← Real.rpow_mul hrad_pos.le]
      congr 2; ring
    have hmemC : ∀ {t : ℝ}, 0 < t → (t • (p • ξ + (y : E)) ∈ C ↔ t ≤ 1) := fun {t} ht0 => by
      constructor
      · rintro ⟨t', ht', y', _, hEq⟩
        have h := congrArg (fun z => ⟪z, ξ⟫) hEq
        have hy' : ⟪(y' : E),
          ξ⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y'.property
        simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, hξ_sq, mul_one,
          hy_orth, hy', add_zero] at h
        have htt' : t = t' := mul_right_cancel₀ hp.ne' h
        rw [htt']; exact ht'.2
      · intro ht1; exact ⟨t, ⟨ht0, ht1⟩, y, hyF, rfl⟩
    have hmemB : ∀ {t : ℝ}, 0 < t →
        (t • (p • ξ + (y : E)) ∈ closedBall (0 : E) R ∩ Cinf ↔ t ≤ r) := fun {t} ht0 => by
      have hCinf_mem : t • (p • ξ + (y : E)) ∈ Cinf := ⟨t, ht0, y, hyF, rfl⟩
      rw [mem_inter_iff, and_iff_left hCinf_mem, mem_closedBall_zero_iff,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        show ‖p • ξ + (y : E)‖ = Real.sqrt (p ^ 2 + ‖(y : E)‖ ^ 2) by
          rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq],
        le_div_iff₀ (Real.sqrt_pos.mpr hrad_pos)]
    have hset_eq : {t : ℝ | 0 < t ∧
        t • (p • ξ + (y : E)) ∈ symmDiff C (closedBall (0 : E) R ∩ Cinf)} =
        Ioc (min 1 r) (max 1 r) := by
      ext t; simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht0, hsym⟩
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ht1 : t ≤ 1 := (hmemC ht0).mp h1
          have htr : r < t := not_le.mp (mt (hmemB ht0).mpr h2)
          exact ⟨lt_of_le_of_lt (min_le_right _ _) htr, ht1.trans (le_max_left _ _)⟩
        · have htr : t ≤ r := (hmemB ht0).mp h1
          have ht1 : 1 < t := not_le.mp (mt (hmemC ht0).mpr h2)
          exact ⟨lt_of_le_of_lt (min_le_left _ _) ht1, htr.trans (le_max_right _ _)⟩
      · rintro ⟨h1, h2⟩
        have ht0 : 0 < t := lt_of_le_of_lt (le_min zero_le_one hr_pos.le) h1
        refine ⟨ht0, ?_⟩
        rcases le_total 1 r with hle | hle
        · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
          exact Or.inr ⟨(hmemB ht0).mpr h2, fun h => not_le_of_gt h1 ((hmemC ht0).mp h)⟩
        · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
          exact Or.inl ⟨(hmemC ht0).mpr h2, fun h => not_le_of_gt h1 ((hmemB ht0).mp h)⟩
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (d - 1)) *
            (symmDiff C (closedBall (0 : E) R ∩ Cinf)).indicator (fun _ => (1 : ℝ≥0∞))
              (t • (p • ξ + (y : E))) =
          (Ioc (min 1 r) (max 1 r)).indicator (fun t => ENNReal.ofReal (t ^ (d - 1))) t := by
      intro t ht0
      have hiff : t • (p • ξ + (y : E)) ∈ symmDiff C (closedBall (0 : E) R ∩ Cinf) ↔
          t ∈ Ioc (min 1 r) (max 1 r) := by
        rw [← hset_eq]; exact ⟨fun h => ⟨ht0, h⟩, fun h => h.2⟩
      by_cases ht : t ∈ Ioc (min 1 r) (max 1 r)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mpr ht), mul_one]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mp ht), mul_zero]
    have hsub_t : Ioc (min 1 r) (max 1 r) ⊆ Ioi (0 : ℝ) := fun _ ht =>
      lt_of_le_of_lt (le_min zero_le_one hr_pos.le) ht.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_t,
      setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      lintegral_Ioo_pow_pred hd (le_min zero_le_one hr_pos.le) (min_le_max),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd_pos.le)]
    congr 1
    rw [← hr_pow, inv_mul_eq_div]
    rcases le_total 1 r with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, one_pow,
        abs_of_nonpos (sub_nonpos.mpr (by simpa using pow_le_pow_left₀ zero_le_one hle d)),
        neg_sub]
    · rw [min_eq_right hle, max_eq_left hle, one_pow,
        abs_of_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr_pos.le hle d))]
  rw [setLIntegral_congr_fun hF₀ hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul hp.le, ← div_eq_mul_inv]

/-- **Spherical Radial-Projection Jacobian from a Hyperplane Base:**
for `‖ξ‖ = 1`, `p > 0`, and measurable `F₀ ⊆ (ℝ ∙ ξ)ᗮ`, the radial projection
`S(F₀) = hyperplaneRadialProj ξ p F₀ ⊆ S^{d-1}` satisfies:
$$\mathrm{vol}(B_1)\,\sigma_d(S(F_0))
  = \frac{p}{d} \int_{F_0} (p^2 + \|y\|^2)^{-d/2}\,dy.$$ -/
theorem volume_closedBall_mul_sphereProb_hyperplaneRadialProj [Nontrivial E]
    {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) :
    volume (closedBall (0 : E) 1) *
        sphereProb (volume : Measure E) (hyperplaneRadialProj ξ p F₀) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) *
        ∫⁻ y in F₀, ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set S := hyperplaneRadialProj ξ p F₀
  set Cinf := hyperplaneFullCone ξ p F₀
  have hCinfm := measurableSet_hyperplaneRayCone hξ hp hF₀ (I := Ioi (0 : ℝ)) measurableSet_Ioi
    Subset.rfl
  have hSm : MeasurableSet S := by
    have heq : S = Subtype.val ⁻¹' Cinf := by
      ext u; simp [S, hyperplaneRadialProj, Cinf, hyperplaneFullCone, hyperplaneRayCone]
    rw [heq]; exact hCinfm.preimage continuous_subtypeVal.measurable
  -- Identify `ball 0 1 ∩ Cinf = Ioo 0 1 • (Subtype.val '' S)`.
  have hsector : Ioo (0 : ℝ) 1 • (Subtype.val '' S) = ball (0 : E) 1 ∩ Cinf := by
    ext x; simp only [Set.mem_smul, mem_image, mem_inter_iff, mem_ball_zero_iff, Subtype.exists]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hu, ⟨t, ht0, y, hyF, hu_eq⟩, rfl⟩, rfl⟩
      refine ⟨?_, r * t, mul_pos hr0 ht0, y, hyF, by dsimp only at hu_eq; rw [hu_eq, smul_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp hu, mul_one]
      exact hr1
    · rintro ⟨hx1, t, ht0, y, hyF, rfl⟩
      have hne : t • (p • ξ + (y : E)) ≠ 0 :=
        smul_ne_zero ht0.ne' (hyperplane_add_ne_zero hξ hp y)
      have hnpos : 0 < ‖t • (p • ξ + (y : E))‖ := norm_pos_iff.mpr hne
      let u : E := ‖t • (p • ξ + (y : E))‖⁻¹ • (t • (p • ξ + (y : E)))
      refine ⟨‖t • (p • ξ + (y : E))‖, ⟨hnpos, hx1⟩, u,
        ⟨u, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnpos), inv_mul_cancel₀ hnpos.ne'],
          ⟨‖t • (p • ξ + (y : E))‖⁻¹ * t, mul_pos (inv_pos.mpr hnpos) ht0, y, hyF,
            by dsimp only [u]; rw [smul_smul]⟩, rfl⟩,
        by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]⟩
  rw [Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) 1,
    ← addHaar_sphericalSector volume hSm one_pos, hsector]
  have hvol : volume (ball (0 : E) 1 ∩ Cinf) =
      ∫⁻ x in hyperplaneRayCone ξ p F₀ (Ioi 0),
        (ball (0 : E) 1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet, setLIntegral_one]
    rfl
  rw [hvol, lintegral_hyperplaneRayCone hξ hp hF₀ (I := Ioi (0 : ℝ)) measurableSet_Ioi Subset.rfl
    (measurable_const.indicator isOpen_ball.measurableSet)]
  have hinner : ∀ y ∈ F₀,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          (ball (0 : E) 1).indicator (fun _ => (1 : ℝ≥0∞)) (t • (p • ξ + (y : E))) =
        ENNReal.ofReal ((d : ℝ)⁻¹) *
          ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(d : ℝ) / 2)) := by
    intro y _
    have hy_orth : ⟪(y : E),
      ξ⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hnorm_sq : ‖p • ξ + (y : E)‖ ^ 2 = p ^ 2 + ‖(y : E)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hξ, mul_one,
        inner_smul_left, RCLike.conj_to_real, ← real_inner_comm ξ, hy_orth, mul_zero, mul_zero,
        add_zero]
    have hrad_pos : 0 < p ^ 2 + ‖(y : E)‖ ^ 2 := by positivity
    set r : ℝ := (Real.sqrt (p ^ 2 + ‖(y : E)‖ ^ 2))⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hrad_pos)
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (d - 1)) *
            (ball (0 : E) 1).indicator (fun _ => (1 : ℝ≥0∞)) (t • (p • ξ + (y : E))) =
          (Ioo 0 r).indicator (fun t => ENNReal.ofReal (t ^ (d - 1))) t := by
      intro t ht0
      have hiff : t • (p • ξ + (y : E)) ∈ ball (0 : E) 1 ↔ t ∈ Ioo 0 r := by
        rw [mem_ball_zero_iff, mem_Ioo, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          show ‖p • ξ + (y : E)‖ = Real.sqrt (p ^ 2 + ‖(y : E)‖ ^ 2) by
            rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq],
          show r = 1 / Real.sqrt (p ^ 2 + ‖(y : E)‖ ^ 2) by rw [one_div],
          lt_div_iff₀ (Real.sqrt_pos.mpr hrad_pos)]
        exact ⟨fun h => ⟨ht0, h⟩, fun h => h.2⟩
      by_cases ht : t ∈ Ioo 0 r
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mpr ht), mul_one]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mp ht), mul_zero]
    have hsub_t : Ioo (0 : ℝ) r ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub_t,
      lintegral_Ioo_pow_pred hd le_rfl hr_pos.le, zero_pow (by omega : d ≠ 0), sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd_pos.le)]
    congr 1
    rw [inv_mul_eq_div]
    congr 1
    dsimp only [r]
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hrad_pos.le,
      ← Real.rpow_neg hrad_pos.le]
    congr 1; ring
  rw [setLIntegral_congr_fun hF₀ hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul hp.le, ← div_eq_mul_inv]

/-- **Radial-projection Jacobian for general integrands**: for `‖ξ‖ = 1`, `p > 0`, measurable
`F₀ ⊆ (ℝ ∙ ξ)ᗮ` and measurable `g ≥ 0` on the sphere,
`vol(B₁) ∫_{S(F₀)} g dσ = (p/d) ∫_{F₀} (p² + |y|²)^{−d/2} g((pξ + y)/|pξ + y|) dy`. -/
theorem lintegral_sphereProb_hyperplaneRadialProj [Nontrivial E]
    {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀)
    {g : sphere (0 : E) 1 → ℝ≥0∞} (hg : Measurable g) :
    volume (closedBall (0 : E) 1) *
        ∫⁻ u in hyperplaneRadialProj ξ p F₀, g u ∂sphereProb (volume : Measure E) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) *
        ∫⁻ y in F₀, ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          g (hyperplaneRadialPoint hξ hp y) := by
  set d := Module.finrank ℝ E
  set π := hyperplaneRadialPoint hξ hp
  have hπ : Measurable π := (continuous_hyperplaneRadialPoint hξ hp).measurable
  set ρ : (ℝ ∙ ξ)ᗮ → ℝ≥0∞ := fun y => ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(d : ℝ) / 2))
  have hρ : Measurable ρ := by fun_prop
  -- the two sides are integrals of `g` against two measures, which agree on measurable sets
  have hmeas : volume (closedBall (0 : E) 1) •
      (sphereProb (volume : Measure E)).restrict (hyperplaneRadialProj ξ p F₀) =
      Measure.map π (ENNReal.ofReal (p / d) • ((volume.restrict F₀).withDensity ρ)) := by
    ext A hA
    rw [Measure.map_apply hπ hA, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.restrict_apply hA, withDensity_apply _ (hπ hA),
      Measure.restrict_restrict (hπ hA)]
    have hset : A ∩ hyperplaneRadialProj ξ p F₀ = hyperplaneRadialProj ξ p (π ⁻¹' A ∩ F₀) := by
      ext u
      simp only [mem_inter_iff, mem_hyperplaneRadialProj_iff hξ hp, mem_preimage]
      constructor
      · rintro ⟨huA, y, hy, rfl⟩; exact ⟨y, ⟨huA, hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyA, hy⟩, rfl⟩; exact ⟨hyA, y, hy, rfl⟩
    rw [hset, volume_closedBall_mul_sphereProb_hyperplaneRadialProj hξ hp ((hπ hA).inter hF₀)]
  have hL := congrArg (fun μ => ∫⁻ u, g u ∂μ) hmeas
  simp only [lintegral_smul_measure, smul_eq_mul] at hL
  rw [hL, lintegral_map hg hπ, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ hρ (hg.comp hπ)

end HyperplaneCone

/-! ### 4. Polytope Facet-Cone Symmetric-Difference Decomposition -/

section PolytopeFacetCones

/-- The unbounded positive ray cone over the facet `polytopeFacet S u`. -/
@[expose]
def fullFacetCone (S : Finset E) (u : E) : Set E :=
  Ioi (0 : ℝ) • polytopeFacet S u

omit [MeasurableSpace E] [BorelSpace E] in
/-- When `0 ∈ interior (convexHull ℝ S)`, the unbounded facet ray cones cover `{0}ᶜ`. -/
theorem iUnion_fullFacetCone_eq {S : Finset E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) :
    (⋃ u ∈ facetNormals S, fullFacetCone S u) = ({0}ᶜ : Set E) := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun u hu x hx => ?_
    rcases Set.mem_smul.mp hx with ⟨t, ht0, y, hyF, rfl⟩
    intro h0eq
    have h := congrArg (fun z => ⟪z, u⟫) h0eq
    rw [inner_smul_left, RCLike.conj_to_real, hyF.2, mul_one, inner_zero_left] at h
    exact ht0.ne' h
  · intro x hx0
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
    set r : ℝ := (ρ / 2) / ‖x‖
    have hr_pos : 0 < r := div_pos (half_pos hρ_pos) (norm_pos_iff.mpr hx0)
    have hrx_mem : r • x ∈ convexHull ℝ (S : Set E) := interior_subset (hρ_ball (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
      exact half_lt_self hρ_pos))
    rw [← iUnion_facetCone_eq h0] at hrx_mem
    rcases Set.mem_iUnion₂.mp hrx_mem with ⟨u, hu, hrx_cone⟩
    have hrx_ne : r • x ≠ 0 := smul_ne_zero hr_pos.ne' hx0
    have hF_ne : (polytopeFacet S u).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0cone : facetCone S u = {0} := by
        simp [facetCone, hemp, convexHull_singleton]
      rw [h0cone, mem_singleton_iff] at hrx_cone
      exact hrx_ne hrx_cone
    rcases (mem_facetCone_iff (facetNormals_subset_polarBody S hu) hF_ne).mp hrx_cone with
      ⟨t, ⟨ht0, _⟩, y, hyF, hty⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h => hrx_ne (by rw [hty, ← h, zero_smul])
    refine mem_biUnion hu ⟨r⁻¹ * t, mul_pos (inv_pos.mpr hr_pos) ht_pos, y, hyF, ?_⟩
    dsimp only
    rw [mul_smul, ← hty, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]

/-- Distinct unbounded facet ray cones overlap only on the hyperplane `(u₁ - u₂)⊥`, hence are
pairwise `AEDisjoint`. -/
theorem pairwise_aedisjoint_fullFacetCone (μ : Measure E) [μ.IsAddHaarMeasure] {S : Finset E} :
    (facetNormals S : Set E).Pairwise (Function.onFun (AEDisjoint μ) (fullFacetCone S)) := by
  intro u₁ hu₁ u₂ hu₂ hne
  change μ (fullFacetCone S u₁ ∩ fullFacetCone S u₂) = 0
  have hsub : fullFacetCone S u₁ ∩ fullFacetCone S u₂ ⊆ ((ℝ ∙ (u₁ - u₂))ᗮ : Set E) := by
    rintro x ⟨⟨t₁, ht₁, y₁, hy₁, hxy₁⟩, ⟨t₂, ht₂, y₂, hy₂, hxy₂⟩⟩
    have hu₁_pol := facetNormals_subset_polarBody S hu₁
    have hu₂_pol := facetNormals_subset_polarBody S hu₂
    have hy₁_u₂ : ⟪y₁, u₂⟫ ≤ 1 := (polarBody_convexHull (S : Set E) ▸ hu₂_pol) y₁ hy₁.1
    have hy₂_u₁ : ⟪y₂, u₁⟫ ≤ 1 := (polarBody_convexHull (S : Set E) ▸ hu₁_pol) y₂ hy₂.1
    have hle1 : ⟪x, u₂⟫ ≤ ⟪x, u₁⟫ := by
      rw [← hxy₁, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, hy₁.2, mul_one]
      exact (mul_le_mul_of_nonneg_left hy₁_u₂ ht₁.le).trans_eq (mul_one t₁)
    have hle2 : ⟪x, u₁⟫ ≤ ⟪x, u₂⟫ := by
      rw [← hxy₂, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, hy₂.2, mul_one]
      exact (mul_le_mul_of_nonneg_left hy₂_u₁ ht₂.le).trans_eq (mul_one t₂)
    change x ∈ (ℝ ∙ (u₁ - u₂))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]; linarith
  have hne_top : (ℝ ∙ (u₁ - u₂))ᗮ ≠ ⊤ := fun htop => by
    have hmem : u₁ - u₂ ∈ (ℝ ∙ (u₁ - u₂))ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hmem
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem)))
  exact measure_mono_null hsub (Measure.addHaar_submodule μ _ hne_top)

/-- **Polytope Facet-Cone Symmetric-Difference Sum:**
When `0 ∈ interior (convexHull ℝ S)`, the volume of `conv(S) △ closedBall 0 R` decomposes as the
sum over `u ∈ facetNormals S` of the symmetric differences inside each facet ray cone. -/
theorem volume_symmDiff_convexHull_closedBall_eq_sum [Nontrivial E] {S : Finset E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) (R : ℝ) :
    volume (symmDiff (convexHull ℝ (S : Set E)) (closedBall (0 : E) R)) =
      ∑ u ∈ facetNormals S,
        volume (symmDiff (facetCone S u) (closedBall (0 : E) R ∩ fullFacetCone S u)) := by
  classical
  set P := convexHull ℝ (S : Set E)
  set B := closedBall (0 : E) R
  have hfull_meas : ∀ u ∈ facetNormals S, MeasurableSet (fullFacetCone S u) := by
    intro u hu
    have hF_comp : IsCompact (polytopeFacet S u) := by
      rw [polytopeFacet_eq_convexHull_tightVertices (facetNormals_subset_polarBody S hu)]
      exact (tightVertices S u).finite_toSet.isCompact_convexHull ℝ
    have hU : fullFacetCone S u =
        ⋃ n : ℕ, Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) • polytopeFacet S u := by
      ext x; simp only [fullFacetCone, Set.mem_smul, mem_iUnion, mem_Ioi, mem_Icc]
      constructor
      · rintro ⟨t, ht0, y, hyF, rfl⟩
        obtain ⟨n, hn1⟩ := exists_nat_gt (max t t⁻¹)
        refine ⟨n, t, ⟨?_, ?_⟩, y, hyF, rfl⟩
        · have h1 : t⁻¹ < (n : ℝ) + 1 := (le_max_right _ _).trans_lt (hn1.trans (by linarith))
          exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) ht0).mpr h1.le
        · exact ((le_max_left _ _).trans_lt (hn1.trans (by linarith))).le
      · rintro ⟨n, t, ⟨ht1, _⟩, y, hyF, rfl⟩
        exact ⟨t, lt_of_lt_of_le (inv_pos.mpr (by positivity)) ht1, y, hyF, rfl⟩
    rw [hU]
    refine MeasurableSet.iUnion fun n => ?_
    have hcomp : IsCompact (Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) • polytopeFacet S u) := by
      rw [← Set.image2_smul, ← Set.image_prod]
      exact (isCompact_Icc.prod hF_comp).image (continuous_fst.smul continuous_snd)
    exact hcomp.isClosed.measurableSet
  -- For each `u ∈ facetNormals S`, `facetCone S u \ {0} = P ∩ fullFacetCone S u`.
  have hcone_inter : ∀ u ∈ facetNormals S,
      facetCone S u \ {0} = P ∩ fullFacetCone S u := by
    intro u hu
    ext x; simp only [mem_sdiff, mem_singleton_iff, mem_inter_iff]
    have hu_pol := facetNormals_subset_polarBody S hu
    constructor
    · rintro ⟨hxC, hx0⟩
      have hFne : (polytopeFacet S u).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hx0 (by simpa [facetCone, hemp] using hxC)
      rw [mem_facetCone_iff hu_pol hFne] at hxC
      obtain ⟨t, ⟨ht0, ht1⟩, y, hyF, rfl⟩ := hxC
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h => hx0 (by simp [← h])
      exact ⟨facetCone_subset_convexHull (interior_subset h0) u
          ((mem_facetCone_iff hu_pol hFne).mpr ⟨t, ⟨ht0, ht1⟩, y, hyF, rfl⟩),
        ⟨t, ht_pos, y, hyF, rfl⟩⟩
    · rintro ⟨hxP, t, ht0, y, hyF, rfl⟩
      have hxu : ⟪t • y, u⟫ ≤ 1 := by
        dsimp only [P] at hxP; rw [weyl_minkowski_halfspaces h0] at hxP; exact hxP u hu
      rw [inner_smul_left, RCLike.conj_to_real, hyF.2, mul_one] at hxu
      refine ⟨(mem_facetCone_iff hu_pol ⟨y, hyF⟩).mpr ⟨t, ⟨ht0.le, hxu⟩, y, hyF, rfl⟩, ?_⟩
      intro h0eq
      have h := congrArg (fun z => ⟪z, u⟫) h0eq
      rw [inner_smul_left, RCLike.conj_to_real, hyF.2, mul_one, inner_zero_left] at h
      exact ht0.ne' h
  -- Rewrite the LHS via partition `{0}ᶜ = ⋃ u, fullFacetCone S u`.
  have hlhs : volume (symmDiff P B) =
      volume (⋃ u : facetNormals S, symmDiff P B ∩ fullFacetCone S u.val) := by
    have hcov : (⋃ u : facetNormals S, symmDiff P B ∩ fullFacetCone S u.val) =
        symmDiff P B \ {0} := by
      rw [← inter_iUnion]
      have hu : (⋃ u : facetNormals S, fullFacetCone S u.val) = {0}ᶜ := by
        rw [← iUnion_fullFacetCone_eq h0]; ext x; simp
      rw [hu, Set.sdiff_eq]
    rw [hcov, measure_sdiff_null (measure_singleton (0 : E))]
  rw [hlhs]
  have hpw : Pairwise (Function.onFun (AEDisjoint volume)
      (fun u : facetNormals S => symmDiff P B ∩ fullFacetCone S u.val)) := fun u₁ u₂ hne =>
    measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
      (pairwise_aedisjoint_fullFacetCone volume u₁.property u₂.property (fun h =>
        hne (Subtype.ext h)))
  have hP_meas : MeasurableSet P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
  have hS_meas : MeasurableSet (symmDiff P B) :=
    (hP_meas.diff isClosed_closedBall.measurableSet).union
      (isClosed_closedBall.measurableSet.diff hP_meas)
  rw [measure_iUnion₀ hpw (fun u =>
    (hS_meas.inter (hfull_meas u.val u.property)).nullMeasurableSet),
    tsum_fintype, Finset.univ_eq_attach,
    Finset.sum_attach (facetNormals S) (fun u => volume (symmDiff P B ∩ fullFacetCone S u))]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hae : (symmDiff P B ∩ fullFacetCone S u : Set E) =ᵐ[volume]
      symmDiff (facetCone S u) (B ∩ fullFacetCone S u) := by
    have hdiff0 : symmDiff (facetCone S u) (B ∩ fullFacetCone S u) \ {0} =
        symmDiff P B ∩ fullFacetCone S u := by
      ext x
      have hx0_not : x ∈ fullFacetCone S u → x ≠ 0 := fun ⟨t, ht0, y, hyF, hEq⟩ h0eq => by
        have h := congrArg (fun z => ⟪z, u⟫) (hEq.trans h0eq)
        rw [inner_smul_left, RCLike.conj_to_real, hyF.2, mul_one, inner_zero_left] at h
        exact ht0.ne' h
      have hC_iff : x ≠ 0 → (x ∈ facetCone S u ↔ x ∈ P ∧ x ∈ fullFacetCone S u) := fun hx0 => by
        have h := Set.ext_iff.mp (hcone_inter u hu) x
        simpa [hx0] using h
      simp only [mem_sdiff, mem_singleton_iff, mem_inter_iff, Set.mem_symmDiff]
      constructor
      · rintro ⟨(⟨hC, hnotB⟩ | ⟨⟨hxB, hxF⟩, hnotC⟩), hx0⟩
        · obtain ⟨hxP, hxF⟩ := (hC_iff hx0).mp hC
          exact ⟨Or.inl ⟨hxP, fun hxB => hnotB ⟨hxB, hxF⟩⟩, hxF⟩
        · exact ⟨Or.inr ⟨hxB, fun hxP => hnotC ((hC_iff hx0).mpr ⟨hxP, hxF⟩)⟩, hxF⟩
      · rintro ⟨(⟨hxP, hnotB⟩ | ⟨hxB, hnotP⟩), hxF⟩
        · have hx0 := hx0_not hxF
          exact ⟨Or.inl ⟨(hC_iff hx0).mpr ⟨hxP, hxF⟩, fun h => hnotB h.1⟩, hx0⟩
        · have hx0 := hx0_not hxF
          exact ⟨Or.inr ⟨⟨hxB, hxF⟩, fun h => hnotP ((hC_iff hx0).mp h).1⟩, hx0⟩
    rw [← hdiff0]
    exact sdiff_null_ae_eq_self (measure_singleton (0 : E))
  exact measure_congr hae

end PolytopeFacetCones

end

end ConvexGeom
