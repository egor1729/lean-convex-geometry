/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.ConformingTriangulation
public import ConvexGeom.Polytope.LowerEnvelope
public import ConvexGeom.Polytope.ParaboloidStability
public import ConvexGeom.Spherical.FacetCone
public import ConvexGeom.Volume.Continuity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gnomonic Linearization, Convex Lifting Transfers, and Projective Duality

This module provides the geometric bridge between Euclidean ball approximation by polytopes
in a finite-dimensional inner product space `E` and local Laguerre–Delone paraboloid
approximation on the tangent hyperplane `H = (ℝ ∙ u₀)ᗮ`:

1. **Gnomonic coordinates and symmetric-difference linearization:**
   for `‖u₀‖ = 1` and `H = (ℝ ∙ u₀)ᗮ`, the radial-projection Jacobian gives
   $$\mathrm{vol}_d(B_1) \int_{S(F_0)} |g_K(u)^{-d} - 1|\,d\sigma_d(u)
     = \frac{1}{d} \int_{F_0} |g_K(u_0 + y)^{-d} - \phi(y)^{-d}|\,dy,$$
   where `φ(y) = √(1 + ‖y‖²)`, together with two-sided `(1 ± α)^{-(d+1)}` linearization bounds.
2. **Convex lifting transfers and projective duality:**
   using the convexity of `ψ(y) = ‖y‖²/2 - φ(y)` on `H` and
   `ψ̃_r(y) = φ(y) - (1 + (λ_r/2) ‖y‖²)` on `closedBall 0 r` (`λ_r = (1 + r²)^{-3/2}`) and
   `four_div_mul_setIntegral_interpGap_le`, we prove both-way `L¹` transfers between the spherical
   gauge `g_P(u₀ + ·)` and `lowerEnvelope S_par`, projective convexity duality, gnomonic
   subgradient stability, and the Bernoulli projective bound on axis-aligned boxes.
-/

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Gnomonic Coordinates and Symmetric-Difference Linearization -/

section GnomonicLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gnomonic norm `φ(y) = √(1 + ‖y‖²)` on the tangent hyperplane `(ℝ ∙ u₀)ᗮ`. -/
@[expose]
noncomputable def gnomonicNorm {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) : ℝ :=
  Real.sqrt (1 + ‖(y : E)‖ ^ 2)

lemma gnomonicNorm_pos {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) : 0 < gnomonicNorm y :=
  Real.sqrt_pos.mpr (by positivity)

lemma one_le_gnomonicNorm {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) : 1 ≤ gnomonicNorm y :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖(y : E)‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(y : E)‖])

lemma gnomonicNorm_sq {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) :
    (gnomonicNorm y) ^ 2 = 1 + ‖(y : E)‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma gnomonicNorm_le_one_add_half_sq {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) :
    gnomonicNorm y ≤ 1 + ‖(y : E)‖ ^ 2 / 2 := by
  rw [gnomonicNorm, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg ‖(y : E)‖]⟩

lemma continuous_gnomonicNorm {u₀ : E} : Continuous (gnomonicNorm (u₀ := u₀)) :=
  (continuous_const.add (continuous_subtypeVal.norm.pow 2)).sqrt

/-- For `‖u₀‖ = 1` and `y ∈ (ℝ ∙ u₀)ᗮ`, `‖u₀ + y‖ = √(1 + ‖y‖²)`. -/
lemma norm_add_orthogonal_eq_gnomonicNorm {u₀ : E} (hu₀ : ‖u₀‖ = 1) (y : (ℝ ∙ u₀)ᗮ) :
    ‖u₀ + (y : E)‖ = gnomonicNorm y := by
  have hy : ⟪(y : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  have hsq : ‖u₀ + (y : E)‖ ^ 2 = 1 + ‖(y : E)‖ ^ 2 := by
    rw [norm_add_sq_real, hu₀, one_pow, real_inner_comm, hy, mul_zero, add_zero]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]; rfl

/-- Gnomonic projection `x ↦ proj_{(ℝ ∙ u₀)ᗮ}(⟪x, u₀⟫⁻¹ • x)` onto the tangent hyperplane
at `u₀`. -/
@[expose]
noncomputable def gnomonicProj (u₀ x : E) : (ℝ ∙ u₀)ᗮ :=
  (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (⟪x, u₀⟫⁻¹ • x)

lemma gnomonicProj_val {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {x : E} (hx : ⟪x, u₀⟫ ≠ 0) :
    u₀ + (gnomonicProj u₀ x : E) = ⟪x, u₀⟫⁻¹ • x := by
  have hmem : ⟪x, u₀⟫⁻¹ • x - u₀ ∈ (ℝ ∙ u₀)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, inv_mul_cancel₀ hx, real_inner_self_eq_norm_sq, hu₀, one_pow, sub_self]
  have hsplit : ⟪x, u₀⟫⁻¹ • x = (⟨⟪x, u₀⟫⁻¹ • x - u₀, hmem⟩ : (ℝ ∙ u₀)ᗮ) + u₀ := by simp
  have hu₀_orth : (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto u₀ = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self u₀
  have hspan : gnomonicProj u₀ x = ⟨⟪x, u₀⟫⁻¹ • x - u₀, hmem⟩ := by
    dsimp only [gnomonicProj]
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hu₀_orth, add_zero]
  rw [hspan]; simp

lemma gnomonicProj_smul_add {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {t : ℝ} (ht : t ≠ 0) (y : (ℝ ∙ u₀)ᗮ) :
    gnomonicProj u₀ (t • (u₀ + (y : E))) = y := by
  have hy : ⟪(y : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  have hin : ⟪t • (u₀ + (y : E)), u₀⟫ = t := by
    rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀,
      one_pow, hy, add_zero, mul_one]
  apply Subtype.ext
  have hval := gnomonicProj_val hu₀ (x := t • (u₀ + (y : E))) (by rwa [hin])
  rw [hin, smul_smul, inv_mul_cancel₀ ht, one_smul] at hval
  exact add_left_cancel hval

lemma gnomonicProj_hyperplaneRadialPoint {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    (y : (ℝ ∙ u₀)ᗮ) :
    gnomonicProj u₀ (hyperplaneRadialPoint hu₀ one_pos y).val = y := by
  have hne : ‖(1 : ℝ) • u₀ + (y : E)‖⁻¹ ≠ 0 := by
    rw [one_smul, norm_add_orthogonal_eq_gnomonicNorm hu₀]
    exact (inv_pos.mpr (gnomonicNorm_pos y)).ne'
  simpa [hyperplaneRadialPoint] using gnomonicProj_smul_add hu₀ hne y

/-- Projective convexity preservation: if `∀ s ∈ S, 0 < ⟪s, u₀⟫`, then `gnomonicProj u₀` commutes
with `convexHull ℝ`. -/
theorem gnomonicProj_image_convexHull {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {S : Set E} (hS : ∀ s ∈ S, 0 < ⟪s, u₀⟫) :
    gnomonicProj u₀ '' convexHull ℝ S = convexHull ℝ (gnomonicProj u₀ '' S) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw_nn, hw_sum, hzS, rfl⟩
    let α : ι → ℝ := fun i => ⟪z i, u₀⟫
    have hα_pos : ∀ i ∈ t, 0 < α i := fun i hi => hS (z i) (hzS i hi)
    have hA_eq : ⟪t.centerMass w z, u₀⟫ = ∑ i ∈ t, w i * α i := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    have hA_pos : 0 < ∑ i ∈ t, w i * α i := by
      obtain ⟨i₀, hi₀, hw₀⟩ : ∃ i₀ ∈ t, 0 < w i₀ := by
        by_contra hall; push Not at hall
        have hzero : ∑ i ∈ t, w i = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw_nn i hi)
        linarith
      calc (0 : ℝ) < w i₀ * α i₀ := mul_pos hw₀ (hα_pos i₀ hi₀)
        _ ≤ ∑ i ∈ t, w i * α i := Finset.single_le_sum
            (fun i hi => mul_nonneg (hw_nn i hi) (hα_pos i hi).le) hi₀
    set A := ∑ i ∈ t, w i * α i
    let w' : ι → ℝ := fun i => w i * α i / A
    have hw'_nn : ∀ i ∈ t, 0 ≤ w' i := fun i hi =>
      div_nonneg (mul_nonneg (hw_nn i hi) (hα_pos i hi).le) hA_pos.le
    have hw'_sum : ∑ i ∈ t, w' i = 1 := by
      dsimp only [w']; rw [← Finset.sum_div, div_self hA_pos.ne']
    have hcm : gnomonicProj u₀ (t.centerMass w z) =
        t.centerMass w' (fun i => gnomonicProj u₀ (z i)) := by
      apply Subtype.ext
      apply add_left_cancel (a := u₀)
      rw [gnomonicProj_val hu₀ (by rw [hA_eq]; exact hA_pos.ne'), hA_eq,
        Finset.centerMass_eq_of_sum_1 _ _ hw_sum,
        Finset.centerMass_eq_of_sum_1 _ _ hw'_sum, Submodule.coe_sum]
      have h1 : u₀ + ∑ i ∈ t, ((w' i • gnomonicProj u₀ (z i) : (ℝ ∙ u₀)ᗮ) : E) =
          ∑ i ∈ t, w' i • (u₀ + (gnomonicProj u₀ (z i) : E)) := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw'_sum, one_smul]; rfl
      rw [h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [gnomonicProj_val hu₀ (hα_pos i hi).ne', smul_smul, smul_smul]
      congr 1; dsimp only [w', α]
      have hαn : ⟪z i, u₀⟫ ≠ 0 := (hα_pos i hi).ne'
      field_simp [hαn, hA_pos.ne']
    rw [hcm]
    exact Finset.centerMass_mem_convexHull t hw'_nn (by linarith) fun i hi => ⟨z i, hzS i hi, rfl⟩
  · intro y hy
    rw [convexHull_eq] at hy
    rcases hy with ⟨ι, t, μ, q, hμ_nn, hμ_sum, hqS, rfl⟩
    have hex : ∀ i : ι, ∃ s : E, (i ∈ t → s ∈ S ∧ gnomonicProj u₀ s = q i) := fun i => by
      by_cases hi : i ∈ t
      · rcases hqS i hi with ⟨s, hs, hsq⟩; exact ⟨s, fun _ => ⟨hs, hsq⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose z hz using hex
    let α : ι → ℝ := fun i => ⟪z i, u₀⟫
    have hα_pos : ∀ i ∈ t, 0 < α i := fun i hi => hS (z i) (hz i hi).1
    have hB_pos : 0 < ∑ i ∈ t, μ i / α i := by
      obtain ⟨i₀, hi₀, hμ₀⟩ : ∃ i₀ ∈ t, 0 < μ i₀ := by
        by_contra hall; push Not at hall
        have hzero : ∑ i ∈ t, μ i = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hμ_nn i hi)
        linarith
      calc (0 : ℝ) < μ i₀ / α i₀ := div_pos hμ₀ (hα_pos i₀ hi₀)
        _ ≤ ∑ i ∈ t, μ i / α i := Finset.single_le_sum
            (fun i hi => div_nonneg (hμ_nn i hi) (hα_pos i hi).le) hi₀
    set B := ∑ i ∈ t, μ i / α i
    let w : ι → ℝ := fun i => (μ i / α i) / B
    have hw_nn : ∀ i ∈ t, 0 ≤ w i := fun i hi =>
      div_nonneg (div_nonneg (hμ_nn i hi) (hα_pos i hi).le) hB_pos.le
    have hw_sum : ∑ i ∈ t, w i = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, div_self hB_pos.ne']
    refine ⟨t.centerMass w z,
      Finset.centerMass_mem_convexHull t hw_nn (by linarith) fun i hi => (hz i hi).1, ?_⟩
    have hinner : ⟪t.centerMass w z, u₀⟫ = B⁻¹ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, sum_inner]
      calc ∑ i ∈ t, ⟪w i • z i, u₀⟫
          = ∑ i ∈ t, μ i / B := Finset.sum_congr rfl fun i hi => by
              rw [real_inner_smul_left]; dsimp only [w, α]
              have hαn : ⟪z i, u₀⟫ ≠ 0 := (hα_pos i hi).ne'
              field_simp [hαn, hB_pos.ne']
        _ = (∑ i ∈ t, μ i) / B := (Finset.sum_div _ _ _).symm
        _ = B⁻¹ := by rw [hμ_sum, one_div]
    apply Subtype.ext
    apply add_left_cancel (a := u₀)
    rw [gnomonicProj_val hu₀ (by rw [hinner]; exact (inv_pos.mpr hB_pos).ne'), hinner, inv_inv,
      Finset.centerMass_eq_of_sum_1 _ _ hw_sum,
      Finset.centerMass_eq_of_sum_1 _ _ hμ_sum, Submodule.coe_sum]
    have h1 : u₀ + ∑ i ∈ t, ((μ i • q i : (ℝ ∙ u₀)ᗮ) : E) =
        ∑ i ∈ t, μ i • (u₀ + (q i : E)) := by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hμ_sum, one_smul]; rfl
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (hz i hi).2, gnomonicProj_val hu₀ (hα_pos i hi).ne', smul_smul, smul_smul]
    congr 1; dsimp only [w, α]
    field_simp [(hα_pos i hi).ne', hB_pos.ne']

/-- **Exact Gnomonic Symmetric-Difference Formula:**
for `K : ConvexBody E` with `0 ∈ interior K`, `‖u₀‖ = 1`, and measurable `F₀ ⊆ (ℝ ∙ u₀)ᗮ`:
$$\mathrm{vol}_d(B_1) \int_{S(F_0)} \bigl|g_K(u)^{-d} - 1\bigr|\,d\sigma_d(u)
  = \frac{1}{d} \int_{F_0} \bigl|g_K(u_0 + y)^{-d} - \phi(y)^{-d}\bigr|\,dy.$$ -/
theorem volume_closedBall_mul_setIntegral_sphere_eq_gnomonic
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {F₀ : Set (ℝ ∙ u₀)ᗮ} (hF₀ : MeasurableSet F₀) :
    volume.real (closedBall (0 : E) 1) *
        ∫ u in hyperplaneRadialProj u₀ 1 F₀,
          |(gauge (K : Set E) u.val)⁻¹ ^ Module.finrank ℝ E - 1|
          ∂sphereProb (volume : Measure E) =
      (1 / (Module.finrank ℝ E : ℝ)) *
        ∫ y in F₀,
          |(gauge (K : Set E) (u₀ + (y : E)))⁻¹ ^ Module.finrank ℝ E -
            (gnomonicNorm y)⁻¹ ^ Module.finrank ℝ E| := by
  set d := Module.finrank ℝ E
  let g_sph : sphere (0 : E) 1 → ℝ := fun u => |(gauge (K : Set E) u.val)⁻¹ ^ d - 1|
  let g_hyp : (ℝ ∙ u₀)ᗮ → ℝ := fun y =>
    |(gauge (K : Set E) (u₀ + (y : E)))⁻¹ ^ d - (gnomonicNorm y)⁻¹ ^ d|
  have hg_sph_cont : Continuous g_sph :=
    ((((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.property).ne').pow d |>.sub continuous_const).abs
  have hg_hyp_cont : Continuous g_hyp := by
    have hadd : Continuous fun y : (ℝ ∙ u₀)ᗮ => u₀ + (y : E) :=
      continuous_const.add continuous_subtypeVal
    have hpos : ∀ y : (ℝ ∙ u₀)ᗮ, gauge (K : Set E) (u₀ + (y : E)) ≠ 0 := fun y => by
      have hn : 0 < ‖u₀ + (y : E)‖ := by
        rw [norm_add_orthogonal_eq_gnomonicNorm hu₀]; exact gnomonicNorm_pos y
      have hu_mem : ‖u₀ + (y : E)‖⁻¹ • (u₀ + (y : E)) ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
          inv_mul_cancel₀ hn.ne']
      have h1 := gauge_pos_of_mem_sphere K h0 hu_mem
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hn.le), smul_eq_mul] at h1
      exact (pos_of_mul_pos_right h1 (inv_nonneg.mpr hn.le)).ne'
    exact ((((continuous_gauge_of_zero_mem_interior K h0).comp hadd).inv₀ hpos).pow d |>.sub
      ((continuous_gnomonicNorm.inv₀ fun y => (gnomonicNorm_pos y).ne').pow d)).abs
  have hlin := lintegral_sphereProb_hyperplaneRadialProj hu₀ one_pos hF₀
    (g := fun u => ENNReal.ofReal (g_sph u)) (ENNReal.measurable_ofReal.comp hg_sph_cont.measurable)
  have hpt : ∀ y : (ℝ ∙ u₀)ᗮ,
      ENNReal.ofReal (((1 : ℝ) ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ENNReal.ofReal (g_sph (hyperplaneRadialPoint hu₀ one_pos y)) =
      ENNReal.ofReal (g_hyp y) := fun y => by
    have hrad_pos : 0 < 1 + ‖(y : E)‖ ^ 2 := by positivity
    have hφ_pos : 0 < gnomonicNorm y := gnomonicNorm_pos y
    have hpow_eq : ((1 : ℝ) ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(d : ℝ) / 2) = (gnomonicNorm y)⁻¹ ^ d := by
      rw [one_pow, gnomonicNorm, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul hrad_pos.le, ← Real.rpow_neg hrad_pos.le]
      congr 1; ring
    change ENNReal.ofReal (((1 : ℝ) ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(d : ℝ) / 2)) * _ = _
    rw [hpow_eq, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hφ_pos.le) d)]
    congr 1
    have hpt_val : (hyperplaneRadialPoint hu₀ one_pos y).val =
        (gnomonicNorm y)⁻¹ • (u₀ + (y : E)) := by
      simp only [hyperplaneRadialPoint, one_smul, norm_add_orthogonal_eq_gnomonicNorm hu₀]
    dsimp only [g_sph, g_hyp]
    have hφ_pow_pos : 0 < (gnomonicNorm y)⁻¹ ^ d := pow_pos (inv_pos.mpr hφ_pos) d
    calc (gnomonicNorm y)⁻¹ ^ d *
          |(gauge (K : Set E) (hyperplaneRadialPoint hu₀ one_pos y).val)⁻¹ ^ d - 1|
        = |(gnomonicNorm y)⁻¹ ^ d| *
            |(gauge (K : Set E) ((gnomonicNorm y)⁻¹ • (u₀ + (y : E))))⁻¹ ^ d - 1| := by
            rw [abs_of_pos hφ_pow_pos, hpt_val]
      _ = |(gnomonicNorm y)⁻¹ ^ d *
            ((gauge (K : Set E) ((gnomonicNorm y)⁻¹ • (u₀ + (y : E))))⁻¹ ^ d - 1)| :=
            (abs_mul _ _).symm
      _ = |(gauge (K : Set E) (u₀ + (y : E)))⁻¹ ^ d - (gnomonicNorm y)⁻¹ ^ d| := by
            rw [gauge_smul_of_nonneg (inv_nonneg.mpr hφ_pos.le), smul_eq_mul,
              mul_inv, inv_inv, mul_pow, mul_sub, mul_one, ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ hφ_pos.ne', one_pow, one_mul]
  simp_rw [hpt] at hlin
  have htoReal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      hg_sph_cont.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      hg_hyp_cont.aestronglyMeasurable]
  exact htoReal

/-- **Power Linearization Bounds:**
for `d ≥ 1`, `0 ≤ α < 1`, and `a, b ∈ [1 - α, 1 + α]`:
$$(1 + \alpha)^{-(d+1)} |a - b|
  \le \frac{1}{d} |a^{-d} - b^{-d}|
  \le (1 - \alpha)^{-(d+1)} |a - b|.$$ -/
theorem inv_pow_sub_inv_pow_bounds {d : ℕ} (hd : 1 ≤ d) {α a b : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : a ∈ Icc (1 - α) (1 + α)) (hb : b ∈ Icc (1 - α) (1 + α)) :
    (1 + α)⁻¹ ^ (d + 1) * |a - b| ≤ (1 / (d : ℝ)) * |a⁻¹ ^ d - b⁻¹ ^ d| ∧
    (1 / (d : ℝ)) * |a⁻¹ ^ d - b⁻¹ ^ d| ≤ (1 - α)⁻¹ ^ (d + 1) * |a - b| := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1p_pos : 0 < 1 + α := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le h1m_pos ha.1
  have hb_pos : 0 < b := lt_of_lt_of_le h1m_pos hb.1
  have hfactor : a⁻¹ ^ d - b⁻¹ ^ d =
      (b - a) * ((a * b)⁻¹ * ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j)) := by
    have hgeom := geom_sum₂_mul a⁻¹ b⁻¹ d
    have hdiff : a⁻¹ - b⁻¹ = (b - a) * (a * b)⁻¹ := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [← hgeom, hdiff]; ring
  set S : ℝ := (a * b)⁻¹ * ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j)
  have hS_nn : 0 ≤ S := mul_nonneg (inv_nonneg.mpr (mul_nonneg ha_pos.le hb_pos.le))
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
        (pow_nonneg (inv_nonneg.mpr hb_pos.le) _))
  have habs : |a⁻¹ ^ d - b⁻¹ ^ d| = S * |a - b| := by
    rw [hfactor, abs_mul, abs_sub_comm, abs_of_nonneg hS_nn, mul_comm]
  have ha_inv_lo : (1 + α)⁻¹ ≤ a⁻¹ := (inv_le_inv₀ h1p_pos ha_pos).mpr ha.2
  have ha_inv_hi : a⁻¹ ≤ (1 - α)⁻¹ := (inv_le_inv₀ ha_pos h1m_pos).mpr ha.1
  have hb_inv_lo : (1 + α)⁻¹ ≤ b⁻¹ := (inv_le_inv₀ h1p_pos hb_pos).mpr hb.2
  have hb_inv_hi : b⁻¹ ≤ (1 - α)⁻¹ := (inv_le_inv₀ hb_pos h1m_pos).mpr hb.1
  have hS_lo : (d : ℝ) * (1 + α)⁻¹ ^ (d + 1) ≤ S := by
    have hsum_lo : (d : ℝ) * (1 + α)⁻¹ ^ (d - 1) ≤
        ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j) := by
      calc (d : ℝ) * (1 + α)⁻¹ ^ (d - 1)
          = ∑ _j ∈ Finset.range d, (1 + α)⁻¹ ^ (d - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < d := Finset.mem_range.mp hj
            calc (1 + α)⁻¹ ^ (d - 1)
                = (1 + α)⁻¹ ^ j * (1 + α)⁻¹ ^ (d - 1 - j) := by
                    rw [← pow_add]; congr 1; omega
              _ ≤ a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j) :=
                    mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h1p_pos.le) ha_inv_lo j)
                      (pow_le_pow_left₀ (inv_nonneg.mpr h1p_pos.le) hb_inv_lo _)
                      (pow_nonneg (inv_nonneg.mpr h1p_pos.le) _)
                      (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
    have hab_lo : (1 + α)⁻¹ ^ 2 ≤ (a * b)⁻¹ := by
      rw [sq, mul_inv]
      exact mul_le_mul ha_inv_lo hb_inv_lo (inv_nonneg.mpr h1p_pos.le) (inv_nonneg.mpr ha_pos.le)
    calc (d : ℝ) * (1 + α)⁻¹ ^ (d + 1)
        = (1 + α)⁻¹ ^ 2 * ((d : ℝ) * (1 + α)⁻¹ ^ (d - 1)) := by
            rw [mul_left_comm, ← pow_add]; congr 2; omega
      _ ≤ (a * b)⁻¹ * ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j) :=
            mul_le_mul hab_lo hsum_lo (by positivity)
              (inv_nonneg.mpr (mul_nonneg ha_pos.le hb_pos.le))
  have hS_hi : S ≤ (d : ℝ) * (1 - α)⁻¹ ^ (d + 1) := by
    have hsum_hi : ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j) ≤
        (d : ℝ) * (1 - α)⁻¹ ^ (d - 1) := by
      calc ∑ j ∈ Finset.range d, a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j)
          ≤ ∑ _j ∈ Finset.range d, (1 - α)⁻¹ ^ (d - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < d := Finset.mem_range.mp hj
            calc a⁻¹ ^ j * b⁻¹ ^ (d - 1 - j)
                ≤ (1 - α)⁻¹ ^ j * (1 - α)⁻¹ ^ (d - 1 - j) :=
                  mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_hi j)
                    (pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) hb_inv_hi _)
                    (pow_nonneg (inv_nonneg.mpr hb_pos.le) _)
                    (pow_nonneg (inv_nonneg.mpr h1m_pos.le) _)
              _ = (1 - α)⁻¹ ^ (d - 1) := by rw [← pow_add]; congr 1; omega
        _ = (d : ℝ) * (1 - α)⁻¹ ^ (d - 1) := by simp
    have hab_hi : (a * b)⁻¹ ≤ (1 - α)⁻¹ ^ 2 := by
      rw [sq, mul_inv]
      exact mul_le_mul ha_inv_hi hb_inv_hi (inv_nonneg.mpr hb_pos.le) (inv_nonneg.mpr h1m_pos.le)
    calc S ≤ (1 - α)⁻¹ ^ 2 * ((d : ℝ) * (1 - α)⁻¹ ^ (d - 1)) :=
          mul_le_mul hab_hi hsum_hi
            (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
              (pow_nonneg (inv_nonneg.mpr hb_pos.le) _))
            (pow_nonneg (inv_nonneg.mpr h1m_pos.le) 2)
      _ = (d : ℝ) * (1 - α)⁻¹ ^ (d + 1) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
  rw [habs, ← mul_assoc]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc (1 + α)⁻¹ ^ (d + 1)
        = (1 / (d : ℝ)) * ((d : ℝ) * (1 + α)⁻¹ ^ (d + 1)) := by field_simp [hd_pos.ne']
      _ ≤ (1 / (d : ℝ)) * S := mul_le_mul_of_nonneg_left hS_lo (by positivity)
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc (1 / (d : ℝ)) * S
        ≤ (1 / (d : ℝ)) * ((d : ℝ) * (1 - α)⁻¹ ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hS_hi (by positivity)
      _ = (1 - α)⁻¹ ^ (d + 1) := by field_simp [hd_pos.ne']

/-- If `closedBall 0 (1 - ε) ⊆ K ⊆ closedBall 0 (1 + ε)` (`0 ≤ ε ≤ 1/4`) and `‖y‖ ≤ r`
(`0 ≤ r`), then both `gauge K (u₀ + y)` and `gnomonicNorm y` lie in `[1 - α, 1 + α]`
with `α = 2 ε + r²`. -/
lemma gnomonicGauge_mem_Icc_of_sandwiched {K : Set E}
    {ε r : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hr0 : 0 ≤ r)
    (hin : closedBall (0 : E) (1 - ε) ⊆ K) (hout : K ⊆ closedBall (0 : E) (1 + ε))
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {y : (ℝ ∙ u₀)ᗮ} (hy : ‖(y : E)‖ ≤ r) :
    gauge K (u₀ + (y : E)) ∈ Icc (1 - (2 * ε + r ^ 2)) (1 + (2 * ε + r ^ 2)) ∧
    gnomonicNorm y ∈ Icc (1 - (2 * ε + r ^ 2)) (1 + (2 * ε + r ^ 2)) := by
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hφ_lo : 1 ≤ gnomonicNorm y := one_le_gnomonicNorm y
  have hφ_hi : gnomonicNorm y ≤ 1 + r ^ 2 / 2 :=
    (gnomonicNorm_le_one_add_half_sq y).trans (by nlinarith [norm_nonneg (y : E)])
  have hnorm : ‖u₀ + (y : E)‖ = gnomonicNorm y := norm_add_orthogonal_eq_gnomonicNorm hu₀ y
  have hgauge_lo : (1 + ε)⁻¹ * gnomonicNorm y ≤ gauge K (u₀ + (y : E)) := by
    have h1 := gauge_mono (absorbent_nhds_zero
      (Filter.mem_of_superset (closedBall_mem_nhds (0 : E) h1m) hin)) hout (u₀ + (y : E))
    rw [gauge_closedBall h1p.le, hnorm, div_eq_inv_mul] at h1
    exact h1
  have hgauge_hi : gauge K (u₀ + (y : E)) ≤ (1 - ε)⁻¹ * gnomonicNorm y := by
    have h1 := gauge_mono (absorbent_nhds_zero (closedBall_mem_nhds (0 : E) h1m)) hin (u₀ + (y : E))
    rw [gauge_closedBall h1m.le, hnorm, div_eq_inv_mul] at h1
    exact h1
  have hinv_p : 1 - ε ≤ (1 + ε)⁻¹ := by rw [← one_div, le_div_iff₀ h1p]; nlinarith
  have hinv_m : (1 - ε)⁻¹ ≤ 1 + 2 * ε := (inv_le_iff_one_le_mul₀' h1m).mpr (by nlinarith)
  refine ⟨⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · calc 1 - (2 * ε + r ^ 2) ≤ 1 - ε := by nlinarith
      _ ≤ (1 + ε)⁻¹ := hinv_p
      _ ≤ (1 + ε)⁻¹ * gnomonicNorm y := le_mul_of_one_le_right (inv_nonneg.mpr h1p.le) hφ_lo
      _ ≤ gauge K (u₀ + (y : E)) := hgauge_lo
  · calc gauge K (u₀ + (y : E))
        ≤ (1 - ε)⁻¹ * gnomonicNorm y := hgauge_hi
      _ ≤ (1 + 2 * ε) * (1 + r ^ 2 / 2) :=
          mul_le_mul hinv_m hφ_hi (gnomonicNorm_pos y).le (by linarith)
      _ ≤ 1 + (2 * ε + r ^ 2) := by nlinarith

end GnomonicLinearization

/-! ### 2. Convexity of `ψ` and `ψ̃`, Both-Way Lifting Transfers, and Projective Duality -/

section ConvexLiftingTransfers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ψ(y) = ‖y‖² / 2 - √(1 + ‖y‖²)` on `(ℝ ∙ u₀)ᗮ`, globally convex. -/
@[expose]
noncomputable def gnomonicPsi {u₀ : E} (y : (ℝ ∙ u₀)ᗮ) : ℝ :=
  ‖(y : E)‖ ^ 2 / 2 - gnomonicNorm y

/-- Strong-convexity lower curvature `λ(r) = (1 + r²)^{-3/2}` of `φ` on `closedBall 0 r`. -/
@[expose]
noncomputable def gnomonicLambda (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(3 : ℝ) / 2)

/-- `ψ̃_r(y) = √(1 + ‖y‖²) - (1 + (λ(r) / 2) ‖y‖²)` on `(ℝ ∙ u₀)ᗮ`, convex on `closedBall 0 r`. -/
@[expose]
noncomputable def gnomonicPsiTilde {u₀ : E} (r : ℝ) (y : (ℝ ∙ u₀)ᗮ) : ℝ :=
  gnomonicNorm y - (1 + (gnomonicLambda r / 2) * ‖(y : E)‖ ^ 2)

lemma gnomonicLambda_pos (r : ℝ) : 0 < gnomonicLambda r :=
  Real.rpow_pos_of_pos (by positivity) _

lemma gnomonicLambda_le_one (r : ℝ) : gnomonicLambda r ≤ 1 := by
  unfold gnomonicLambda
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg r]) (by norm_num)

lemma one_sub_gnomonicLambda_le (r : ℝ) : 1 - gnomonicLambda r ≤ (3 / 2) * r ^ 2 := by
  by_cases hr : (3 / 2) * r ^ 2 ≤ 1
  · have hnn : 0 ≤ 1 - (3 / 2) * r ^ 2 := by linarith
    have hpow : (1 - (3 / 2) * r ^ 2) ^ 2 * (1 + r ^ 2) ^ 3 ≤ 1 := by
      set x := r ^ 2
      have hx : 0 ≤ x := sq_nonneg r
      have hx_le : x ≤ 2 / 3 := by linarith
      have hexp : 1 - (1 - (3 / 2) * x) ^ 2 * (1 + x) ^ 3 =
          (x ^ 2 / 4) * (15 + 5 * x - 15 * x ^ 2 - 9 * x ^ 3) := by ring
      have hpoly : 0 ≤ 15 + 5 * x - 15 * x ^ 2 - 9 * x ^ 3 := by nlinarith
      nlinarith
    have hlam_sq : (gnomonicLambda r) ^ 2 = ((1 + r ^ 2) ^ 3)⁻¹ := by
      unfold gnomonicLambda
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)]
      have he : (-(3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hpos3 : 0 < (1 + r ^ 2) ^ 3 := by positivity
    have hsq_le : (1 - (3 / 2) * r ^ 2) ^ 2 ≤ (gnomonicLambda r) ^ 2 := by
      rw [hlam_sq, ← one_div, le_div_iff₀ hpos3]; exact hpow
    nlinarith [gnomonicLambda_pos r]
  · linarith [gnomonicLambda_pos r]

private lemma hasDerivAt_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp t h1).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_div_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + s ^ 2)) ((1 + t ^ 2) ^ (-(3 : ℝ) / 2)) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
  have hdiv : HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + s ^ 2))
      ((1 * Real.sqrt (1 + t ^ 2) - t * (t / Real.sqrt (1 + t ^ 2))) /
        Real.sqrt (1 + t ^ 2) ^ 2) t :=
    (hasDerivAt_id t).div (hasDerivAt_sqrt_one_add_sq t) hsq_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hrpow : (1 + t ^ 2) ^ (-(3 : ℝ) / 2) = (1 + t ^ 2)⁻¹ * (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    congr 1; ring
  rw [hrpow]; field_simp [hpos.ne', hsq_pos.ne']; rw [hsq]; ring

private lemma convexOn_comp_norm {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set ℝ} {S : Set F} {f : ℝ → ℝ}
    (hS : Convex ℝ S) (hD : ∀ x ∈ S, ‖x‖ ∈ D)
    (hmono : MonotoneOn f D) (hconv : ConvexOn ℝ D f) :
    ConvexOn ℝ S (fun x => f ‖x‖) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
  exact (hmono (hD _ (hS hx hy ha hb hab)) (hconv.1 (hD x hx) (hD y hy) ha hb hab) htri).trans
    (hconv.2 (hD x hx) (hD y hy) ha hb hab)

/-- `ψ(y) = ‖y‖² / 2 - √(1 + ‖y‖²)` is globally convex on `(ℝ ∙ u₀)ᗮ`. -/
theorem convexOn_gnomonicPsi {u₀ : E} : ConvexOn ℝ Set.univ (gnomonicPsi (u₀ := u₀)) := by
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.sqrt (1 + t ^ 2)
  let g' : ℝ → ℝ := fun t => t - t / Real.sqrt (1 + t ^ 2)
  let g'' : ℝ → ℝ := fun t => 1 - (1 + t ^ 2) ^ (-(3 : ℝ) / 2)
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    exact h1.sub (hasDerivAt_sqrt_one_add_sq t)
  have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t =>
    (hasDerivAt_id t).sub (hasDerivAt_div_sqrt_one_add_sq t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuous_pow 2).div_const 2 |>.sub
      ((continuous_const.add (continuous_pow 2)).sqrt)).continuousOn
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun t _ => (hg' t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hg' t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hle : t / Real.sqrt (1 + t ^ 2) ≤ t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hg_conv : ConvexOn ℝ (Ici 0) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hg_cont
      (fun t _ => (hg' t).hasDerivWithinAt)
      (fun t _ => (hg'' t).hasDerivWithinAt) fun t _ => by
        dsimp only [g'']
        have := gnomonicLambda_le_one t
        unfold gnomonicLambda at this; linarith
  exact convexOn_comp_norm (D := Ici 0) convex_univ (fun x _ => norm_nonneg x) hg_mono hg_conv

/-- `ψ̃_r(y) = √(1 + ‖y‖²) - (1 + (λ(r) / 2) ‖y‖²)` is convex on `closedBall 0 r`. -/
theorem convexOn_gnomonicPsiTilde {u₀ : E} {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ (closedBall (0 : (ℝ ∙ u₀)ᗮ) r) (gnomonicPsiTilde r) := by
  set lam := gnomonicLambda r
  let f : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2) - (1 + (lam / 2) * t ^ 2)
  let f' : ℝ → ℝ := fun t => t / Real.sqrt (1 + t ^ 2) - lam * t
  let f'' : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(3 : ℝ) / 2) - lam
  have hf' : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + (lam / 2) * s ^ 2) (lam * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (lam / 2)).const_add (1 : ℝ)
      refine this.congr_deriv ?_; ring
    exact (hasDerivAt_sqrt_one_add_sq t).sub h1
  have hf'' : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    exact (hasDerivAt_div_sqrt_one_add_sq t).sub h1
  have hf_cont : ContinuousOn f (Icc 0 r) :=
    (((continuous_const.add (continuous_pow 2)).sqrt).sub
      (continuous_const.add (continuous_const.mul (continuous_pow 2)))).continuousOn
  have hcurv : ∀ t ∈ Icc (0 : ℝ) r, lam ≤ (1 + t ^ 2) ^ (-(3 : ℝ) / 2) := fun t ht => by
    dsimp only [lam, gnomonicLambda]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht.1, ht.2]) (by norm_num)
  have hf_mono : MonotoneOn f (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hf_cont
      (fun t _ => (hf' t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hf' t).deriv]
    have htI : t ∈ Icc (0 : ℝ) r := interior_subset ht
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h1 : lam ≤ (Real.sqrt (1 + t ^ 2))⁻¹ :=
      calc lam ≤ (1 + t ^ 2) ^ (-(3 : ℝ) / 2) := hcurv t htI
        _ ≤ (1 + t ^ 2) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by norm_num)
        _ = (Real.sqrt (1 + t ^ 2))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; ring
    have h2 : lam * t ≤ t / Real.sqrt (1 + t ^ 2) := by
      rw [div_eq_mul_inv, mul_comm lam t]
      exact mul_le_mul_of_nonneg_left h1 htI.1
    linarith
  have hf_conv : ConvexOn ℝ (Icc 0 r) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 r) hf_cont
      (fun t _ => (hf' t).hasDerivWithinAt)
      (fun t _ => (hf'' t).hasDerivWithinAt) fun t ht => by
        dsimp only [f'']; linarith [hcurv t (interior_subset ht)]
  exact convexOn_comp_norm (D := Icc 0 r) (convex_closedBall 0 r)
    (fun x hx => ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩) hf_mono hf_conv

/-- Duality identity: `((1 - λ(r)) / 2) ‖y‖² - ψ(y) = 1 + ψ̃_r(y)`. -/
lemma gnomonic_duality_psi {u₀ : E} (r : ℝ) (y : (ℝ ∙ u₀)ᗮ) :
    ((1 - gnomonicLambda r) / 2) * ‖(y : E)‖ ^ 2 - gnomonicPsi y = 1 + gnomonicPsiTilde r y := by
  unfold gnomonicPsi gnomonicPsiTilde; ring

/-- Duality identity: `((1 - λ(r)) / 2) ‖y‖² - ψ̃_r(y) = 1 + ψ(y)`. -/
lemma gnomonic_duality_psiTilde {u₀ : E} (r : ℝ) (y : (ℝ ∙ u₀)ᗮ) :
    ((1 - gnomonicLambda r) / 2) * ‖(y : E)‖ ^ 2 - gnomonicPsiTilde r y = 1 + gnomonicPsi y := by
  unfold gnomonicPsi gnomonicPsiTilde; ring

/-- Affine interpolant of `f` on a nondegenerate simplex `σ` satisfies `0 ≤ I_σ f - f ≤ c W_σ`
whenever both `f` and `c ‖·‖² - f` are convex on `conv σ`. -/
lemma exists_affine_interp_gap_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : Finset F} (hcard : σ.card = Module.finrank ℝ F + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → F))
    {f : F → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ (convexHull ℝ (σ : Set F)) f)
    (hfc : ConvexOn ℝ (convexHull ℝ (σ : Set F)) (fun y => c * ‖y‖ ^ 2 - f y)) :
    ∃ (a : F) (b : ℝ),
      (∀ v ∈ σ, ⟪a, v⟫ + b = f v) ∧
      (∀ y ∈ convexHull ℝ (σ : Set F),
        0 ≤ (⟪a, y⟫ + b) - f y ∧ (⟪a, y⟫ + b) - f y ≤ c * interpGap σ y) := by
  classical
  set m := Module.finrank ℝ F
  have hnd : IsNondegSimplex σ := isNondegSimplex_of_card hcard hσ
  set B := hnd.basis
  let L : F → ℝ := fun y => ∑ v : σ, f v.val * B.coord v y
  let a : F := ∑ v : σ, f v.val •
    (InnerProductSpace.toDual ℝ F).symm ((B.coord v).linear.toContinuousLinearMap)
  let b : ℝ := L 0
  have hLab : ∀ y : F, ⟪a, y⟫ + b = L y := fun y => by
    dsimp only [a, b, L]
    rw [sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    change f v.val * (B.coord v).linear y + f v.val * B.coord v 0 = f v.val * B.coord v y
    have hmap := (B.coord v).map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hmap
    rw [hmap]; ring
  have hL_val : ∀ v : σ, L v.val = f v.val := fun v => by
    dsimp only [L]
    have hterm : ∀ w : σ, f w.val * B.coord w v.val = if w = v then f v.val else 0 := fun w => by
      by_cases hwv : w = v
      · subst hwv; simp [show w.val = B w from rfl, B.coord_apply_eq]
      · simp [hwv, show v.val = B v from rfl, B.coord_apply_ne hwv]
    simp_rw [hterm]; simp
  refine ⟨a, b, fun v hv => by rw [hLab, hL_val ⟨v, hv⟩], fun y hy => ?_⟩
  set e := simplexEnum σ hcard
  set v : Fin (m + 1) → F := fun i => (e i : F)
  have hy' : y ∈ simplexBaryMap v '' solidSimplex m := by
    rw [image_solidSimplex_simplexBaryMap, range_simplexEnum]; exact hy
  rcases hy' with ⟨z, hz, rfl⟩
  let w : Fin (m + 1) → ℝ := baryCoords m z
  have hw_nn : ∀ i, 0 ≤ w i := baryCoords_nonneg_of_mem hz
  have hw_sum : ∑ i, w i = 1 := sum_baryCoords m z
  have hv_mem : ∀ i, v i ∈ convexHull ℝ (σ : Set F) := fun i => subset_convexHull ℝ _ (e i).property
  have hLy : L (simplexBaryMap v z) = ∑ i, w i * f (v i) := by
    let ws : σ → ℝ := fun s => w (e.symm s)
    have hws_sum : ∑ s : σ, ws s = 1 := by
      rw [← hw_sum]
      exact (e.sum_comp (fun s => w (e.symm s))).symm.trans (by simp)
    have hx : simplexBaryMap v z = Finset.univ.affineCombination ℝ B ws := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hws_sum, simplexBaryMap,
        ← e.sum_comp (fun s => ws s • B s)]
      refine Finset.sum_congr rfl fun i _ => ?_
      change baryCoords m z i • (e i : F) = w (e.symm (e i)) • (e i : F)
      simp [w]
    dsimp only [L]
    rw [← e.sum_comp (fun s => f s.val * B.coord s (simplexBaryMap v z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, B.coord_apply_combination_of_mem (Finset.mem_univ (e i)) hws_sum]
    simp [ws, v, mul_comm]
  have hgap : interpGap σ (simplexBaryMap v z) =
      ∑ i, w i * ‖v i‖ ^ 2 - ‖simplexBaryMap v z‖ ^ 2 := by
    rw [interpGap_simplexBaryMap rfl hcard hσ z, simplexQuadGap]; rfl
  have hlo : f (simplexBaryMap v z) ≤ ∑ i, w i * f (v i) := by
    simpa [simplexBaryMap, smul_eq_mul] using
      hf.map_sum_le (fun i _ => hw_nn i) hw_sum (fun i _ => hv_mem i)
  have hhi : c * ‖simplexBaryMap v z‖ ^ 2 - f (simplexBaryMap v z) ≤
      ∑ i, w i * (c * ‖v i‖ ^ 2 - f (v i)) := by
    simpa [simplexBaryMap, smul_eq_mul] using
      hfc.map_sum_le (fun i _ => hw_nn i) hw_sum (fun i _ => hv_mem i)
  have hsum_split : ∑ i, w i * (c * ‖v i‖ ^ 2 - f (v i)) =
      c * (∑ i, w i * ‖v i‖ ^ 2) - ∑ i, w i * f (v i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hLab, hLy, hgap]
  rw [hsum_split] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Helper: if `(v, ⟪a, v⟫ + b) ∈ S` for every vertex `v ∈ σ`, then `lowerEnvelope S ≤ ⟪a, ·⟫ + b`
on `conv σ`. -/
private lemma lowerEnvelope_le_affine_on_simplex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Finset (F × ℝ)} {σ : Finset F} {a : F} {b : ℝ}
    (hvert : ∀ v ∈ σ, (v, ⟪a, v⟫ + b) ∈ S) {y : F} (hy : y ∈ convexHull ℝ (σ : Set F)) :
    lowerEnvelope S y ≤ ⟪a, y⟫ + b := by
  let φ : F →ᵃ[ℝ] F × ℝ :=
    { toFun := fun z => (z, ⟪a, z⟫ + b)
      linear := LinearMap.prod LinearMap.id (innerₗ F a)
      map_vadd' := fun p v => by
        ext
        · simp [vadd_eq_add, add_comm]
        · simp [vadd_eq_add, inner_add_right]; ring }
  have himg : φ '' (σ : Set F) ⊆ (S : Set (F × ℝ)) := by
    rintro _ ⟨v, hv, rfl⟩; exact Finset.mem_coe.mpr (hvert v hv)
  have hy_img : φ y ∈ convexHull ℝ (φ '' (σ : Set F)) := by
    rw [← AffineMap.image_convexHull]; exact ⟨y, hy, rfl⟩
  exact lowerEnvelope_le_of_mem_convexHull (convexHull_mono himg hy_img)

/-- Helper: `y ↦ |lowerEnvelope S y - f y|` is integrable on any nondegenerate simplex `conv σ`
whose vertices lie in `Prod.fst '' S`, for any continuous `f`. -/
private lemma integrableOn_lowerEnvelope_sub_simplex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {S : Finset (F × ℝ)} {σ : Finset F}
    (hcard : σ.card = Module.finrank ℝ F + 1) (hσ : AffineIndependent ℝ ((↑) : σ → F))
    (hsub : (σ : Set F) ⊆ Prod.fst '' (S : Set (F × ℝ)))
    {f : F → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y : F => |lowerEnvelope S y - f y|) (convexHull ℝ (σ : Set F)) := by
  have hσ_int : (interior (convexHull ℝ (σ : Set F))).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top (convex_convexHull ℝ (σ : Set F))).mpr
      (by
        rw [affineSpan_convexHull]
        simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using
          (isNondegSimplex_of_card hcard hσ).2)
  have hP_int : (interior (convexHull ℝ (Prod.fst '' (S : Set (F × ℝ))))).Nonempty :=
    hσ_int.mono (interior_mono (convexHull_mono hsub))
  obtain ⟨n₀, p₀, b₀, hrepr₀, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope hP_int
  have hcont : ContinuousOn (fun y : F => |lowerEnvelope S y - f y|) (convexHull ℝ (σ : Set F)) :=
    (((continuous_piecewiseAffineMax p₀ b₀).sub hf).abs).continuousOn.congr fun y hy => by
      change |lowerEnvelope S y - f y| = |piecewiseAffineMax p₀ b₀ y - f y|
      rw [hrepr₀ y (convexHull_mono hsub hy)]
  exact hcont.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ)

/-- **Transfer 1 (Ball → Paraboloid, for Lower Bound):**
Given a convex function `g` on `C ⊆ closedBall 0 r ⊆ (ℝ ∙ u₀)ᗮ`, a finite family `T` of pairwise
`AEDisjoint` nondegenerate simplices covering `Q` inside `C` on each of which `g` is affine, and
`1 - λ(r) < c_m := 4 / ((m + 2)(m + 3)(m + 4))`, lifting the vertices of `T` by
`v ↦ (v, 2 (g v + ψ v))` produces `S_par` with `S_par.card ≤ (triangVertices T).card`,
`Q ⊆ conv(π(S_par))`, and
$$\int_Q |h_{\mathrm{par}}(y) - \|y\|^2|\,dy
  \le \frac{2 c_m}{c_m - (1 - \lambda(r))} \int_C |g(y) - \phi(y)|\,dy.$$ -/
theorem transfer_gnomonic_to_paraboloid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u₀ : E} (hm : 1 ≤ Module.finrank ℝ (ℝ ∙ u₀)ᗮ)
    {r : ℝ} (hr : 0 ≤ r)
    (hcurv : 1 - gnomonicLambda r <
      4 / (((Module.finrank ℝ (ℝ ∙ u₀)ᗮ : ℝ) + 2) *
        ((Module.finrank ℝ (ℝ ∙ u₀)ᗮ : ℝ) + 3) *
        ((Module.finrank ℝ (ℝ ∙ u₀)ᗮ : ℝ) + 4)))
    {Q C : Set (ℝ ∙ u₀)ᗮ} (hC_ball : C ⊆ closedBall 0 r) (hC_conv : Convex ℝ C)
    {g : (ℝ ∙ u₀)ᗮ → ℝ} (hg_conv : ConvexOn ℝ C g)
    (hg_int : IntegrableOn (fun y => |g y - gnomonicNorm y|) C)
    {T : Finset (Finset (ℝ ∙ u₀)ᗮ)}
    (hT_card : ∀ σ ∈ T, σ.card = Module.finrank ℝ (ℝ ∙ u₀)ᗮ + 1)
    (hT_ind : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → (ℝ ∙ u₀)ᗮ))
    (hT_cov : Q ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ))
    (hT_sub : ∀ σ ∈ T, convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ) ⊆ C)
    (hT_disj : (T : Set (Finset (ℝ ∙ u₀)ᗮ)).Pairwise
      (Function.onFun (AEDisjoint volume) fun σ => convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)))
    (hT_aff : ∀ σ ∈ T, ∃ (a : (ℝ ∙ u₀)ᗮ) (b : ℝ),
      ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), g y = ⟪a, y⟫ + b) :
    let m := Module.finrank ℝ (ℝ ∙ u₀)ᗮ
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let S_par : Finset ((ℝ ∙ u₀)ᗮ × ℝ) := by
      classical exact (triangVertices T).image fun v => (v, 2 * (g v + gnomonicPsi v))
    S_par.card ≤ (triangVertices T).card ∧
    Q ⊆ convexHull ℝ (Prod.fst '' (S_par : Set ((ℝ ∙ u₀)ᗮ × ℝ))) ∧
    ∫ y in Q, |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2| ≤
      (2 * c_m / (c_m - (1 - gnomonicLambda r))) * ∫ y in C, |g y - gnomonicNorm y| := by
  classical
  set m := Module.finrank ℝ (ℝ ∙ u₀)ᗮ
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set lam : ℝ := gnomonicLambda r
  set S_par : Finset ((ℝ ∙ u₀)ᗮ × ℝ) :=
    (triangVertices T).image fun v => (v, 2 * (g v + gnomonicPsi v))
  have hc_pos : 0 < c_m := by positivity
  have hdenom_pos : 0 < c_m - (1 - lam) := sub_pos.mpr hcurv
  have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr (gnomonicLambda_le_one r)
  have hfst : Prod.fst '' (S_par : Set ((ℝ ∙ u₀)ᗮ × ℝ)) = (triangVertices T : Set (ℝ ∙ u₀)ᗮ) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, S_par, Finset.mem_image, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨w, hw, hwv⟩, heq⟩ => by cases hwv; cases heq; exact hw,
      fun hv => ⟨v, 2 * (g v + gnomonicPsi v), ⟨v, hv, rfl⟩, rfl⟩⟩
  have hQ_hull : Q ⊆ convexHull ℝ (Prod.fst '' (S_par : Set ((ℝ ∙ u₀)ᗮ × ℝ))) := by
    rw [hfst]
    exact hT_cov.trans (iUnion₂_subset fun σ hσ =>
      convexHull_mono (by exact_mod_cast subset_triangVertices hσ))
  refine ⟨Finset.card_image_le, hQ_hull, ?_⟩
  have hD_sub : (⋃ σ ∈ T, convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) ⊆ C := iUnion₂_subset hT_sub
  have hF_conv : ConvexOn ℝ C (fun y : (ℝ ∙ u₀)ᗮ => 2 * (g y + gnomonicPsi y)) :=
    (hg_conv.add (convexOn_gnomonicPsi.subset (subset_univ C) hC_conv)).smul (by norm_num)
  have hint_h_T : ∀ σ ∈ T,
      IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2|)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) := fun σ hσ =>
    integrableOn_lowerEnvelope_sub_simplex (hT_card σ hσ) (hT_ind σ hσ)
      (by rw [hfst]; exact_mod_cast subset_triangVertices hσ) (continuous_subtypeVal.norm.pow 2)
  have hper : ∀ σ ∈ T,
      ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2| ≤
        (2 * c_m / (c_m - (1 - lam))) *
          ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y| := by
    intro σ hσ
    have hσ_sub_C : convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ) ⊆ C := hT_sub σ hσ
    have hσ_comp : IsCompact (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      σ.finite_toSet.isCompact_convexHull ℝ
    have hσ_meas : MeasurableSet (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      hσ_comp.isClosed.measurableSet
    obtain ⟨ag, bg, hg_aff⟩ := hT_aff σ hσ
    have hpsi_conv : ConvexOn ℝ (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) (gnomonicPsi (u₀ := u₀)) :=
      convexOn_gnomonicPsi.subset (subset_univ _) (convex_convexHull ℝ _)
    have hpsi_dual : ConvexOn ℝ (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ))
        (fun y : (ℝ ∙ u₀)ᗮ => ((1 - lam) / 2) * ‖y‖ ^ 2 - gnomonicPsi y) := by
      rw [show (fun y : (ℝ ∙ u₀)ᗮ => ((1 - lam) / 2) * ‖y‖ ^ 2 - gnomonicPsi y) =
          fun y : (ℝ ∙ u₀)ᗮ => (1 : ℝ) + gnomonicPsiTilde r y from funext (gnomonic_duality_psi r)]
      exact (convexOn_const 1 (convex_convexHull ℝ _)).add
        ((convexOn_gnomonicPsiTilde hr).subset (hσ_sub_C.trans hC_ball) (convex_convexHull ℝ _))
    obtain ⟨ap, bp, hp_val, hp_gap⟩ :=
      exists_affine_interp_gap_bound (hT_card σ hσ) (hT_ind σ hσ) hpsi_conv hpsi_dual
    let aL : (ℝ ∙ u₀)ᗮ := (2 : ℝ) • (ag + ap)
    let bL : ℝ := 2 * (bg + bp)
    have hL_eq : ∀ y : (ℝ ∙ u₀)ᗮ, ⟪aL, y⟫ + bL = 2 * ((⟪ag, y⟫ + bg) + (⟪ap, y⟫ + bp)) :=
      fun y => by dsimp only [aL, bL]; rw [inner_smul_left, inner_add_left]; simp; ring
    have hlow : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
        2 * (g y + gnomonicPsi y) ≤ lowerEnvelope S_par y := fun y hy => by
      have hsub_C : Prod.fst '' (S_par : Set ((ℝ ∙ u₀)ᗮ × ℝ)) ⊆ C := by
        rw [hfst]; intro v hv
        rcases mem_triangVertices.mp hv with ⟨τ, hτ, hvτ⟩
        exact hT_sub τ hτ (subset_convexHull ℝ _ hvτ)
      exact le_lowerEnvelope_of_convexOn_le
        (hF_conv.subset (convexHull_min hsub_C hC_conv) (convex_convexHull ℝ _))
        (subset_convexHull ℝ _)
        (fun q hq => by rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩; exact le_rfl)
        (convexHull_mono (by rw [hfst]; exact_mod_cast subset_triangVertices hσ) hy)
    have hup : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), lowerEnvelope S_par y ≤ ⟪aL, y⟫ + bL :=
      fun y hy => lowerEnvelope_le_affine_on_simplex (fun v hv => by
        rw [show ⟪aL, v⟫ + bL = 2 * (g v + gnomonicPsi v) by
          rw [hL_eq, ← hg_aff v (subset_convexHull ℝ _ hv), hp_val v hv]]
        exact Finset.mem_image.mpr ⟨v, mem_triangVertices.mpr ⟨σ, hσ, hv⟩, rfl⟩) hy
    have hpt_both : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
        |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2| ≤
          2 * |g y - gnomonicNorm y| + (1 - lam) * interpGap σ y ∧
        |(⟪aL, y⟫ + bL) - ‖(y : E)‖ ^ 2| ≤
          2 * |g y - gnomonicNorm y| + (1 - lam) * interpGap σ y := fun y hy => by
      have h1 := hlow y hy; have h2 := hup y hy; have h3 := hp_gap y hy
      have h4 : 2 * (g y + gnomonicPsi y) - ‖(y : E)‖ ^ 2 = 2 * (g y - gnomonicNorm y) := by
        unfold gnomonicPsi; ring
      have h5 : (⟪aL, y⟫ + bL) - 2 * (g y + gnomonicPsi y) =
          2 * ((⟪ap, y⟫ + bp) - gnomonicPsi y) := by rw [hL_eq, ← hg_aff y hy]; ring
      have hna := neg_abs_le (g y - gnomonicNorm y); have hla := le_abs_self (g y - gnomonicNorm y)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hint_g := hg_int.mono_set hσ_sub_C
    have hint_gap : IntegrableOn (interpGap σ) (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      (continuous_interpGap σ).continuousOn.integrableOn_compact hσ_comp
    have hint_L : IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |(⟪aL, y⟫ + bL) - ‖(y : E)‖ ^ 2|)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      (((continuous_const.inner continuous_id).add continuous_const |>.sub
        (continuous_subtypeVal.norm.pow 2)).abs).continuousOn.integrableOn_compact hσ_comp
    have hint_rhs := (hint_g.const_mul 2).add (hint_gap.const_mul (1 - lam))
    have hrhs_eq : ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
          (2 * |g y - gnomonicNorm y| + (1 - lam) * interpGap σ y) =
        2 * (∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y|) +
          (1 - lam) * (∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), interpGap σ y) := by
      rw [integral_add (hint_g.const_mul 2) (hint_gap.const_mul (1 - lam)),
        integral_const_mul, integral_const_mul]
    have hL_le := (setIntegral_mono_on hint_L hint_rhs hσ_meas
      fun y hy => (hpt_both y hy).2).trans_eq hrhs_eq
    have hh_le := (setIntegral_mono_on (hint_h_T σ hσ) hint_rhs hσ_meas
      fun y hy => (hpt_both y hy).1).trans_eq hrhs_eq
    have hcert := four_div_mul_setIntegral_interpGap_le hm (hT_card σ hσ) (hT_ind σ hσ)
      (h := fun y : (ℝ ∙ u₀)ᗮ => ⟪aL, y⟫ + bL) (a := aL) (c := bL) (fun _ _ => rfl)
    have hcert' : c_m * ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), interpGap σ y ≤
        ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |(⟪aL, y⟫ + bL) - ‖(y : E)‖ ^ 2| := hcert
    have hgap_div : ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), interpGap σ y ≤
        (2 / (c_m - (1 - lam))) *
          ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]; linarith
    calc ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2|
        ≤ 2 * (∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y|) +
            (1 - lam) * ((2 / (c_m - (1 - lam))) *
              ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y|) :=
            hh_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap_div h1lam_nn))
      _ = (2 * c_m / (c_m - (1 - lam))) *
            ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y| := by
            field_simp [hdenom_pos.ne']; ring
  have hcov_eq : (⋃ σ ∈ T, convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) =
      ⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ) := by ext y; simp
  have hsum_eq : ∀ {f : (ℝ ∙ u₀)ᗮ → ℝ},
      IntegrableOn f (⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ)) →
      ∫ y in ⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ), f y =
        ∑ σ ∈ T, ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), f y := fun {f} hf => by
    rw [integral_iUnion_ae
      (fun σ : T =>
        (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet)
      (fun (σ₁ σ₂ : T) hne => hT_disj σ₁.property σ₂.property (fun h => hne (Subtype.ext h))) hf,
      tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach T fun σ => ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), f y
  have hint_h_U : IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2|)
      (⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ)) :=
    integrableOn_finite_iUnion.mpr fun σ => hint_h_T σ.val σ.property
  have hint_g_U : IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |g y - gnomonicNorm y|)
      (⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ)) :=
    integrableOn_finite_iUnion.mpr fun σ => hg_int.mono_set (hT_sub σ.val σ.property)
  calc ∫ y in Q, |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2|
      ≤ ∫ y in ⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ),
          |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2| :=
        setIntegral_mono_set hint_h_U (ae_of_all _ fun _ => abs_nonneg _)
          (ae_of_all _ (hcov_eq ▸ hT_cov))
    _ = ∑ σ ∈ T, ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
          |lowerEnvelope S_par y - ‖(y : E)‖ ^ 2| := hsum_eq hint_h_U
    _ ≤ ∑ σ ∈ T, (2 * c_m / (c_m - (1 - lam))) *
          ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y| :=
        Finset.sum_le_sum hper
    _ = (2 * c_m / (c_m - (1 - lam))) *
          ∫ y in ⋃ σ : T, convexHull ℝ (σ.val : Set (ℝ ∙ u₀)ᗮ), |g y - gnomonicNorm y| := by
        rw [← Finset.mul_sum, ← hsum_eq hint_g_U]
    _ ≤ (2 * c_m / (c_m - (1 - lam))) * ∫ y in C, |g y - gnomonicNorm y| :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hg_int (ae_of_all _ fun _ => abs_nonneg _)
            (ae_of_all _ (hcov_eq ▸ hD_sub)))
          (by positivity)

/-- **Transfer 2 (Paraboloid → Ball, for Upper Bound):**
Given a conforming triangulation `T` of a convex polytope `Q ⊆ closedBall 0 r ⊆ (ℝ ∙ u₀)ᗮ` and a
convex function `h` on `Q` that is affine on each `conv σ` (`σ ∈ T`), lifting `triangVertices T`
by `v ↦ (v, 1 + (λ(r)/2) h v + ψ̃_r v)` gives `S_ball` with `S_ball.card ≤ (triangVertices T).card`,
`conv(π(S_ball)) = Q`, and
$$\int_Q |g_{\mathrm{ball}}(y) - \phi(y)|\,dy
  \le \Bigl(\frac{\lambda(r)}{2} + \frac{1 - \lambda(r)}{2 c_m}\Bigr)
      \int_Q |h(y) - \|y\|^2|\,dy.$$ -/
theorem transfer_paraboloid_to_gnomonic [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u₀ : E} (hm : 1 ≤ Module.finrank ℝ (ℝ ∙ u₀)ᗮ)
    {r : ℝ} (hr : 0 ≤ r)
    {Q : Set (ℝ ∙ u₀)ᗮ} (hQ_conv : Convex ℝ Q) (hQ_ball : Q ⊆ closedBall 0 r)
    {T : Finset (Finset (ℝ ∙ u₀)ᗮ)} (hT : IsConformingTriangulation Q T)
    {h : (ℝ ∙ u₀)ᗮ → ℝ} (hh_conv : ConvexOn ℝ Q h)
    (hh_aff : ∀ σ ∈ T, ∃ (a : (ℝ ∙ u₀)ᗮ) (b : ℝ),
      ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), h y = ⟪a, y⟫ + b) :
    let m := Module.finrank ℝ (ℝ ∙ u₀)ᗮ
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let lam : ℝ := gnomonicLambda r
    let S_ball : Finset ((ℝ ∙ u₀)ᗮ × ℝ) := by
      classical exact (triangVertices T).image fun v =>
        (v, 1 + (lam / 2) * h v + gnomonicPsiTilde r v)
    S_ball.card ≤ (triangVertices T).card ∧
    convexHull ℝ (Prod.fst '' (S_ball : Set ((ℝ ∙ u₀)ᗮ × ℝ))) = Q ∧
    (∀ v ∈ triangVertices T,
      1 + (lam / 2) * h v + gnomonicPsiTilde r v =
        gnomonicNorm v + (lam / 2) * (h v - ‖(v : E)‖ ^ 2)) ∧
    ∫ y in Q, |lowerEnvelope S_ball y - gnomonicNorm y| ≤
      (lam / 2 + (1 - lam) / (2 * c_m)) * ∫ y in Q, |h y - ‖(y : E)‖ ^ 2| := by
  classical
  set m := Module.finrank ℝ (ℝ ∙ u₀)ᗮ
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set lam : ℝ := gnomonicLambda r
  set S_ball : Finset ((ℝ ∙ u₀)ᗮ × ℝ) :=
    (triangVertices T).image fun v => (v, 1 + (lam / 2) * h v + gnomonicPsiTilde r v)
  have hc_pos : 0 < c_m := by positivity
  have hlam_pos : 0 < lam := gnomonicLambda_pos r
  have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr (gnomonicLambda_le_one r)
  have hfst : Prod.fst '' (S_ball : Set ((ℝ ∙ u₀)ᗮ × ℝ)) = (triangVertices T : Set (ℝ ∙ u₀)ᗮ) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, S_ball, Finset.mem_image, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨w, hw, hwv⟩, heq⟩ => by cases hwv; cases heq; exact hw,
      fun hv => ⟨v, 1 + (lam / 2) * h v + gnomonicPsiTilde r v, ⟨v, hv, rfl⟩, rfl⟩⟩
  have hQ_hull : convexHull ℝ (Prod.fst '' (S_ball : Set ((ℝ ∙ u₀)ᗮ × ℝ))) = Q := by
    rw [hfst]
    apply Subset.antisymm
    · refine convexHull_min (fun v hv => ?_) hQ_conv
      rcases mem_triangVertices.mp hv with ⟨σ, hσ, hvσ⟩
      exact hT.convexHull_subset hσ (subset_convexHull ℝ _ hvσ)
    · rw [← hT.iUnion_eq]
      exact iUnion₂_subset fun σ hσ =>
        convexHull_mono (by exact_mod_cast subset_triangVertices hσ)
  have hid : ∀ v : (ℝ ∙ u₀)ᗮ,
      1 + (lam / 2) * h v + gnomonicPsiTilde r v =
        gnomonicNorm v + (lam / 2) * (h v - ‖(v : E)‖ ^ 2) := fun v => by
    unfold gnomonicPsiTilde; ring
  refine ⟨Finset.card_image_le, hQ_hull, fun v _ => hid v, ?_⟩
  have hG_conv : ConvexOn ℝ Q (fun y : (ℝ ∙ u₀)ᗮ => 1 + (lam / 2) * h y + gnomonicPsiTilde r y) :=
    ((convexOn_const 1 hQ_conv).add (hh_conv.smul (by positivity))).add
      ((convexOn_gnomonicPsiTilde hr).subset hQ_ball hQ_conv)
  have hint_gb_T : ∀ σ ∈ T,
      IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |lowerEnvelope S_ball y - gnomonicNorm y|)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) := fun σ hσ =>
    integrableOn_lowerEnvelope_sub_simplex (hT.card_eq σ hσ) (hT.affineIndependent σ hσ)
      (by rw [hfst]; exact_mod_cast subset_triangVertices hσ) continuous_gnomonicNorm
  have hint_h_T : ∀ σ ∈ T,
      IntegrableOn (fun y : (ℝ ∙ u₀)ᗮ => |h y - ‖(y : E)‖ ^ 2|)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) := fun σ hσ => by
    obtain ⟨a, b, haff⟩ := hh_aff σ hσ
    have hcont : ContinuousOn (fun y : (ℝ ∙ u₀)ᗮ => |h y - ‖(y : E)‖ ^ 2|)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      (((continuous_const.inner continuous_id).add continuous_const |>.sub
        (continuous_subtypeVal.norm.pow 2)).abs).continuousOn.congr fun y hy => by
          change |h y - ‖(y : E)‖ ^ 2| = |(⟪a, y⟫ + b) - ‖(y : E)‖ ^ 2|
          rw [haff y hy]
    exact hcont.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ)
  have hper : ∀ σ ∈ T,
      ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |lowerEnvelope S_ball y - gnomonicNorm y| ≤
        (lam / 2 + (1 - lam) / (2 * c_m)) *
          ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |h y - ‖(y : E)‖ ^ 2| := by
    intro σ hσ
    have hσ_sub_Q : convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ) ⊆ Q := hT.convexHull_subset hσ
    have hσ_meas : MeasurableSet (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
    have hσ_comp : IsCompact (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      σ.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨ah, bh, haff⟩ := hh_aff σ hσ
    have hpt_conv : ConvexOn ℝ (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) (gnomonicPsiTilde r) :=
      (convexOn_gnomonicPsiTilde hr).subset (hσ_sub_Q.trans hQ_ball) (convex_convexHull ℝ _)
    have hpt_dual : ConvexOn ℝ (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ))
        (fun y : (ℝ ∙ u₀)ᗮ => ((1 - lam) / 2) * ‖y‖ ^ 2 - gnomonicPsiTilde r y) := by
      have heq : (fun y : (ℝ ∙ u₀)ᗮ => ((1 - lam) / 2) * ‖y‖ ^ 2 - gnomonicPsiTilde r y) =
          fun y : (ℝ ∙ u₀)ᗮ => (1 : ℝ) + gnomonicPsi y :=
        funext fun y => gnomonic_duality_psiTilde r y
      rw [heq]
      exact (convexOn_const 1 (convex_convexHull ℝ _)).add
        (convexOn_gnomonicPsi.subset (subset_univ _) (convex_convexHull ℝ _))
    obtain ⟨ap, bp, hp_val, hp_gap⟩ :=
      exists_affine_interp_gap_bound (hT.card_eq σ hσ) (hT.affineIndependent σ hσ) hpt_conv hpt_dual
    let aL : (ℝ ∙ u₀)ᗮ := (lam / 2) • ah + ap
    let bL : ℝ := 1 + (lam / 2) * bh + bp
    have hL_eq : ∀ y : (ℝ ∙ u₀)ᗮ, ⟪aL, y⟫ + bL =
        1 + (lam / 2) * (⟪ah, y⟫ + bh) + (⟪ap, y⟫ + bp) := fun y => by
      dsimp only [aL, bL]; rw [inner_add_left, inner_smul_left]; simp; ring
    have hlow : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
        1 + (lam / 2) * h y + gnomonicPsiTilde r y ≤ lowerEnvelope S_ball y := fun y hy =>
      le_lowerEnvelope_of_convexOn_le hG_conv (hQ_hull ▸ subset_convexHull ℝ _)
        (fun q hq => by rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩; exact le_rfl)
        (hQ_hull.symm ▸ hσ_sub_Q hy)
    have hup : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), lowerEnvelope S_ball y ≤ ⟪aL, y⟫ + bL :=
      fun y hy => lowerEnvelope_le_affine_on_simplex (fun v hv => by
        have hval : ⟪aL, v⟫ + bL = 1 + (lam / 2) * h v + gnomonicPsiTilde r v := by
          rw [hL_eq, ← haff v (subset_convexHull ℝ _ hv), hp_val v hv]
        rw [hval]
        exact Finset.mem_image.mpr ⟨v, mem_triangVertices.mpr ⟨σ, hσ, hv⟩, rfl⟩) hy
    have hpt : ∀ y ∈ convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ),
        |lowerEnvelope S_ball y - gnomonicNorm y| ≤
          (lam / 2) * |h y - ‖(y : E)‖ ^ 2| + ((1 - lam) / 2) * interpGap σ y := fun y hy => by
      have h1 := hlow y hy; have h2 := hup y hy; have h3 := hp_gap y hy; have h4 := hid y
      have h5 : (⟪aL, y⟫ + bL) - (1 + (lam / 2) * h y + gnomonicPsiTilde r y) =
          (⟪ap, y⟫ + bp) - gnomonicPsiTilde r y := by
        rw [hL_eq, ← haff y hy]; ring
      rw [abs_le]
      exact ⟨by nlinarith [neg_abs_le (h y - ‖(y : E)‖ ^ 2)],
        by nlinarith [le_abs_self (h y - ‖(y : E)‖ ^ 2)]⟩
    have hint_gap_σ : IntegrableOn (interpGap σ) (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      (continuous_interpGap σ).continuousOn.integrableOn_compact hσ_comp
    have hint_rhs_σ : IntegrableOn
        (fun y : (ℝ ∙ u₀)ᗮ => (lam / 2) * |h y - ‖(y : E)‖ ^ 2| + ((1 - lam) / 2) * interpGap σ y)
        (convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ)) :=
      ((hint_h_T σ hσ).const_mul (lam / 2)).add (hint_gap_σ.const_mul ((1 - lam) / 2))
    have hmono := setIntegral_mono_on (hint_gb_T σ hσ) hint_rhs_σ hσ_meas hpt
    rw [integral_add ((hint_h_T σ hσ).const_mul (lam / 2)) (hint_gap_σ.const_mul ((1 - lam) / 2)),
      integral_const_mul, integral_const_mul] at hmono
    have hcert := four_div_mul_setIntegral_interpGap_le hm (hT.card_eq σ hσ)
      (hT.affineIndependent σ hσ) haff
    have hgap_div : ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), interpGap σ y ≤
        c_m⁻¹ * ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |h y - ‖(y : E)‖ ^ 2| := by
      rw [inv_mul_eq_div, le_div_iff₀' hc_pos]; exact hcert
    calc ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |lowerEnvelope S_ball y - gnomonicNorm y|
        ≤ (lam / 2) * (∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |h y - ‖(y : E)‖ ^ 2|) +
            ((1 - lam) / 2) * (c_m⁻¹ *
              ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |h y - ‖(y : E)‖ ^ 2|) :=
          hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap_div (by positivity)))
      _ = (lam / 2 + (1 - lam) / (2 * c_m)) *
            ∫ y in convexHull ℝ (σ : Set (ℝ ∙ u₀)ᗮ), |h y - ‖(y : E)‖ ^ 2| := by
          field_simp [hc_pos.ne']
  rw [hT.setIntegral_eq_sum hint_gb_T, hT.setIntegral_eq_sum hint_h_T, Finset.mul_sum]
  exact Finset.sum_le_sum hper

/-- **Projective Convexity Duality (Upper Bound on Gauge):**
if every `q ∈ S_ball ⊆ (ℝ ∙ u₀)ᗮ × ℝ` has `q.2 > 0`, and `V` contains all lifted points
`q.2⁻¹ • (u₀ + q.1)`, then `gauge (conv V) (u₀ + y) ≤ lowerEnvelope S_ball y` whenever
`y ∈ conv(π(S_ball))` and `lowerEnvelope S_ball y > 0`. -/
theorem gauge_convexHull_lifted_le_lowerEnvelope {u₀ : E} {S_ball : Finset ((ℝ ∙ u₀)ᗮ × ℝ)}
    (hS_pos : ∀ q ∈ S_ball, 0 < q.2)
    {V : Set E} (hV : ∀ q ∈ S_ball, q.2⁻¹ • (u₀ + (q.1 : E)) ∈ V)
    {y : (ℝ ∙ u₀)ᗮ} (hy : y ∈ convexHull ℝ (Prod.fst '' (S_ball : Set ((ℝ ∙ u₀)ᗮ × ℝ))))
    (ht_pos : 0 < lowerEnvelope S_ball y) :
    gauge (convexHull ℝ V) (u₀ + (y : E)) ≤ lowerEnvelope S_ball y := by
  classical
  set t := lowerEnvelope S_ball y
  have hmem : (y, t) ∈ convexHull ℝ (S_ball : Set ((ℝ ∙ u₀)ᗮ × ℝ)) :=
    mem_convexHull_lowerEnvelope hy
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w, z, hw_nn, hw_sum, hzS, hcm⟩
  have hcm_y : ∑ i ∈ s, w i • (z i).1 = y := by
    have := congrArg Prod.fst hcm
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Prod.fst_sum] using this
  have hcm_t : ∑ i ∈ s, w i * (z i).2 = t := by
    have := congrArg Prod.snd hcm
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Prod.snd_sum] using this
  let μ : ι → ℝ := fun i => w i * (z i).2 / t
  have hμ_nn : ∀ i ∈ s, 0 ≤ μ i := fun i hi =>
    div_nonneg (mul_nonneg (hw_nn i hi) (hS_pos (z i) (hzS i hi)).le) ht_pos.le
  have hμ_sum : ∑ i ∈ s, μ i = 1 := by
    dsimp only [μ]; rw [← Finset.sum_div, hcm_t, div_self ht_pos.ne']
  have hpt : t⁻¹ • (u₀ + (y : E)) ∈ convexHull ℝ V := by
    have heq : t⁻¹ • (u₀ + (y : E)) =
        s.centerMass μ (fun i => (z i).2⁻¹ • (u₀ + ((z i).1 : E))) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hμ_sum]
      have hterm : ∀ i ∈ s, μ i • ((z i).2⁻¹ • (u₀ + ((z i).1 : E))) =
          t⁻¹ • (w i • (u₀ + ((z i).1 : E))) := fun i hi => by
        rw [smul_smul, smul_smul]; congr 1; dsimp only [μ]
        field_simp [(hS_pos (z i) (hzS i hi)).ne', ht_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
      congr 1
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      congr 1; rw [← hcm_y, Submodule.coe_sum]; rfl
    rw [heq]
    exact Finset.centerMass_mem_convexHull s hμ_nn (by linarith) fun i hi => hV (z i) (hzS i hi)
  refine csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨ht_pos, t⁻¹ • (u₀ + (y : E)), hpt, ?_⟩
  dsimp only; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- **Projective Convexity Duality (Supporting Halfspace):**
an affine minorant `L(y) = ⟪a, y⟫ + c` lifts to `w = c • u₀ + a ∈ E` with
`⟪u₀ + y, w⟫ = L(y)` for all `y ∈ (ℝ ∙ u₀)ᗮ` and `⟪t⁻¹ • (u₀ + y), w⟫ ≤ 1` when `L y ≤ t`. -/
lemma lifted_supporting_hyperplane {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    (a : (ℝ ∙ u₀)ᗮ) (c : ℝ) :
    let w : E := c • u₀ + (a : E)
    (∀ y : (ℝ ∙ u₀)ᗮ, ⟪u₀ + (y : E), w⟫ = ⟪a, y⟫ + c) ∧
    (∀ (y : (ℝ ∙ u₀)ᗮ) {t : ℝ}, 0 < t → ⟪a, y⟫ + c ≤ t →
      ⟪t⁻¹ • (u₀ + (y : E)), w⟫ ≤ 1) := by
  have ha : ⟪u₀, (a : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.property
  have hval : ∀ y : (ℝ ∙ u₀)ᗮ, ⟪u₀ + (y : E), c • u₀ + (a : E)⟫ = ⟪a, y⟫ + c := fun y => by
    have hy : ⟪(y : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, hy, mul_zero, ha, add_zero, zero_add]
    change c + ⟪y, a⟫ = ⟪a, y⟫ + c
    rw [real_inner_comm]; ring
  refine ⟨hval, fun y {t} ht hle => ?_⟩
  rw [inner_smul_left, RCLike.conj_to_real, hval y, ← div_eq_inv_mul, div_le_one ht]
  exact hle

/-- **Gnomonic Subgradient Stability:**
if `‖u₀‖ = 1`, `‖y‖ ≤ 1/2`, `√(2 η) ≤ ρ`, `closedBall y ρ ⊆ closedBall 0 (1/2)`,
`⟪u₀ + z, w⟫ ≤ φ(z) + η` on `closedBall y ρ`, and `φ(y) - η ≤ ⟪u₀ + y, w⟫`, then
`‖w - (hyperplaneRadialPoint hu₀ one_pos y).1‖ ≤ η + 4 * √(2 η)`. -/
theorem gnomonic_subgradient_close_to_unit {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {y : (ℝ ∙ u₀)ᗮ} (hy : ‖(y : E)‖ ≤ 1 / 2)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (hsqrt : Real.sqrt (2 * η) ≤ ρ)
    (hball : closedBall y ρ ⊆ closedBall (0 : (ℝ ∙ u₀)ᗮ) (1 / 2))
    {w : E} (hle : ∀ z ∈ closedBall y ρ, ⟪u₀ + (z : E), w⟫ ≤ gnomonicNorm z + η)
    (hge : gnomonicNorm y - η ≤ ⟪u₀ + (y : E), w⟫) :
    ‖w - (hyperplaneRadialPoint hu₀ one_pos y).val‖ ≤ η + 4 * Real.sqrt (2 * η) := by
  set u_y : E := (hyperplaneRadialPoint hu₀ one_pos y).val
  have hu_y_norm : ‖u_y‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hyperplaneRadialPoint hu₀ one_pos y).property
  have hu_y_eq : u_y = (gnomonicNorm y)⁻¹ • (u₀ + (y : E)) := by
    simp only [u_y, hyperplaneRadialPoint, one_smul, norm_add_orthogonal_eq_gnomonicNorm hu₀]
  have h_uy_smul : gnomonicNorm y • u_y = u₀ + (y : E) := by
    rw [hu_y_eq, smul_smul, mul_inv_cancel₀ (gnomonicNorm_pos y).ne', one_smul]
  have hφ_y_inner : ⟪u₀ + (y : E), u_y⟫ = gnomonicNorm y := by
    rw [hu_y_eq, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_add_orthogonal_eq_gnomonicNorm hu₀]
    field_simp [(gnomonicNorm_pos y).ne']
  have hquad : ∀ z : (ℝ ∙ u₀)ᗮ, ‖(z : E)‖ ≤ 1 / 2 →
      gnomonicNorm z - ⟪u₀ + (z : E), u_y⟫ ≤ ‖z - y‖ ^ 2 := fun z hz => by
    have hcs : ⟪u₀ + (z : E), u_y⟫ ≤ gnomonicNorm z :=
      calc ⟪u₀ + (z : E), u_y⟫ ≤ ‖u₀ + (z : E)‖ * ‖u_y‖ := real_inner_le_norm _ _
        _ = gnomonicNorm z := by rw [hu_y_norm, mul_one, norm_add_orthogonal_eq_gnomonicNorm hu₀]
    have hsum_ge : 1 ≤ gnomonicNorm z + ⟪u₀ + (z : E), u_y⟫ := by
      have hinner_ge : 0 ≤ ⟪u₀ + (z : E), u_y⟫ := by
        rw [hu_y_eq, inner_smul_right]
        refine mul_nonneg (inv_nonneg.mpr (gnomonicNorm_pos y).le) ?_
        have h1 : ⟪u₀ + (z : E), u₀ + (y : E)⟫ = 1 + ⟪(z : E), (y : E)⟫ := by
          have hz0 : ⟪(z : E),
            u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
          have hy0 : ⟪u₀,
            (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
          rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hu₀,
            one_pow, hz0, hy0]; ring
        rw [h1]
        have hcszy : -‖(z : E)‖ * ‖(y : E)‖ ≤ ⟪(z : E), (y : E)⟫ := by
          have := neg_abs_le ⟪(z : E), (y : E)⟫
          have := abs_real_inner_le_norm (z : E) (y : E)
          linarith
        nlinarith [norm_nonneg (z : E), norm_nonneg (y : E)]
      linarith [one_le_gnomonicNorm z]
    have hdiff_sq : (gnomonicNorm z) ^ 2 - ⟪u₀ + (z : E), u_y⟫ ^ 2 ≤ ‖z - y‖ ^ 2 := by
      have h1 : ‖(u₀ + (z : E)) - ⟪u₀ + (z : E), u_y⟫ • u_y‖ ^ 2 =
          (gnomonicNorm z) ^ 2 - ⟪u₀ + (z : E), u_y⟫ ^ 2 := by
        rw [norm_sub_sq_real, norm_add_orthogonal_eq_gnomonicNorm hu₀, inner_smul_right,
          norm_smul, Real.norm_eq_abs, hu_y_norm, mul_one, sq_abs]; ring
      have h2 : ‖(u₀ + (z : E)) - ⟪u₀ + (z : E), u_y⟫ • u_y‖ ^ 2 ≤
          ‖(u₀ + (z : E)) - (u₀ + (y : E))‖ ^ 2 := by
        have hsub : (u₀ + (z : E)) - (u₀ + (y : E)) =
            ((u₀ + (z : E)) - ⟪u₀ + (z : E), u_y⟫ • u_y) +
              (⟪u₀ + (z : E), u_y⟫ - gnomonicNorm y) • u_y := by
          rw [sub_smul, h_uy_smul]; abel
        have horth : ⟪(u₀ + (z : E)) - ⟪u₀ + (z : E), u_y⟫ • u_y, u_y⟫ = 0 := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hu_y_norm, one_pow, mul_one, sub_self]
        have h3 : ‖(u₀ + (z : E)) - (u₀ + (y : E))‖ ^ 2 =
            ‖(u₀ + (z : E)) - ⟪u₀ + (z : E), u_y⟫ • u_y‖ ^ 2 +
              (⟪u₀ + (z : E), u_y⟫ - gnomonicNorm y) ^ 2 := by
          rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu_y_norm, mul_one, sq_abs,
            inner_smul_right, horth, mul_zero, mul_zero, add_zero]
        nlinarith [sq_nonneg (⟪u₀ + (z : E), u_y⟫ - gnomonicNorm y)]
      have h3 : ‖(u₀ + (z : E)) - (u₀ + (y : E))‖ = ‖z - y‖ := by
        have heq : (u₀ + (z : E)) - (u₀ + (y : E)) = ((z - y : (ℝ ∙ u₀)ᗮ) : E) := by
          change (u₀ + (z : E)) - (u₀ + (y : E)) = (z : E) - (y : E); abel
        rw [heq]; rfl
      rw [h3] at h2; linarith
    nlinarith
  set d_H : (ℝ ∙ u₀)ᗮ := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (w - u_y)
  set c₀ : ℝ := ⟪w - u_y, u₀⟫
  have hdecomp : w - u_y = c₀ • u₀ + (d_H : E) := by
    have hmem : (w - u_y) - c₀ • u₀ ∈ (ℝ ∙ u₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, sub_self]
    have hu₀_zero : (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (c₀ • u₀) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
    have hproj : (d_H : E) = (w - u_y) - c₀ • u₀ := by
      have h1 : d_H = (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (((w - u_y) - c₀ • u₀) + c₀ • u₀) := by
        simp [d_H]
      rw [h1, map_add, hu₀_zero, add_zero]
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (⟨(w - u_y) - c₀ • u₀, hmem⟩ : (ℝ ∙ u₀)ᗮ))
    rw [hproj]; abel
  have hdH_step : ∀ s : ℝ, 0 < s → s ≤ ρ → s * ‖d_H‖ ≤ s ^ 2 + 2 * η := fun s hs0 hsρ => by
    by_cases hd0 : d_H = 0
    · rw [hd0, norm_zero, mul_zero]; positivity
    · have hdn : 0 < ‖d_H‖ := norm_pos_iff.mpr hd0
      let z : (ℝ ∙ u₀)ᗮ := y + (s / ‖d_H‖) • d_H
      have hzy : z - y = (s / ‖d_H‖) • d_H := by dsimp only [z]; abel
      have hzy_norm : ‖z - y‖ = s := by
        rw [hzy, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs0 hdn),
          div_mul_cancel₀ _ hdn.ne']
      have hz_ball : z ∈ closedBall y ρ := by
        rw [mem_closedBall, dist_eq_norm, hzy_norm]; exact hsρ
      have hz_half : ‖(z : E)‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp (hball hz_ball)
      have hdiff_in : ⟪((z - y : (ℝ ∙ u₀)ᗮ) : E), w - u_y⟫ = s * ‖d_H‖ := by
        rw [hdecomp, inner_add_right, inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (z - y).property, mul_zero, zero_add,
            hzy]
        change ⟪(s / ‖d_H‖) • (d_H : E), (d_H : E)⟫ = s * ‖d_H‖
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        change (s / ‖d_H‖) * ‖d_H‖ ^ 2 = s * ‖d_H‖
        field_simp [hdn.ne']
      have hdiff_eq : ⟪((z - y : (ℝ ∙ u₀)ᗮ) : E), w - u_y⟫ =
          (⟪u₀ + (z : E), w⟫ - ⟪u₀ + (z : E), u_y⟫) - (⟪u₀ + (y : E), w⟫ - gnomonicNorm y) := by
        rw [← hφ_y_inner]
        have heq : ((z - y : (ℝ ∙ u₀)ᗮ) : E) = (u₀ + (z : E)) - (u₀ + (y : E)) := by
          change (z : E) - (y : E) = (u₀ + (z : E)) - (u₀ + (y : E)); abel
        rw [heq, inner_sub_left, inner_sub_right, inner_sub_right]
      have h1 := hle z hz_ball
      have h2 := hquad z hz_half
      rw [hzy_norm] at h2
      linarith
  have hdH_le : ‖d_H‖ ≤ 2 * Real.sqrt (2 * η) := by
    by_cases hη0 : η = 0
    · subst hη0; rw [mul_zero, Real.sqrt_zero, mul_zero]
      by_contra hpos; push Not at hpos
      let s := min ρ (‖d_H‖ / 2)
      have hs0 : 0 < s := lt_min hρ (half_pos hpos)
      have h1 := hdH_step s hs0 (min_le_left _ _)
      have h2 : s ≤ ‖d_H‖ / 2 := min_le_right _ _
      nlinarith
    · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
      set s := Real.sqrt (2 * η)
      have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s ^ 2 = 2 * η := Real.sq_sqrt (by linarith)
      have h1 := hdH_step s hs0 hsqrt
      nlinarith
  have hc₀_le : |c₀| ≤ η + ‖(y : E)‖ * ‖d_H‖ := by
    have h1 : |⟪u₀ + (y : E), w - u_y⟫| ≤ η := by
      rw [inner_sub_right, hφ_y_inner, abs_le]
      exact ⟨by linarith, by linarith [hle y (mem_closedBall_self hρ.le)]⟩
    have h2 : ⟪u₀ + (y : E), w - u_y⟫ = c₀ + ⟪(y : E), (d_H : E)⟫ := by
      have hd0 : ⟪u₀,
        (d_H : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp d_H.property
      rw [hdecomp, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property, mul_zero, hd0]
      ring
    have hcs : |⟪(y : E), (d_H : E)⟫| ≤ ‖(y : E)‖ * ‖d_H‖ :=
      abs_real_inner_le_norm (y : E) (d_H : E)
    rw [h2] at h1; rw [abs_le] at h1 hcs ⊢
    exact ⟨by linarith, by linarith⟩
  calc ‖w - u_y‖ = ‖c₀ • u₀ + (d_H : E)‖ := by rw [hdecomp]
    _ ≤ ‖c₀ • u₀‖ + ‖(d_H : E)‖ := norm_add_le _ _
    _ = |c₀| + ‖d_H‖ := by rw [norm_smul, Real.norm_eq_abs, hu₀, mul_one]; rfl
    _ ≤ η + (1 + ‖(y : E)‖) * ‖d_H‖ := by linarith
    _ ≤ η + (3 / 2) * (2 * Real.sqrt (2 * η)) := by
        nlinarith [norm_nonneg d_H, Real.sqrt_nonneg (2 * η)]
    _ ≤ η + 4 * Real.sqrt (2 * η) := by linarith [Real.sqrt_nonneg (2 * η)]

/-- **Bernoulli Projective Bound on an Axis-Aligned Box:**
subdividing `B = ∏_i [l i, r i] ⊆ ℝ^m` with step `≤ h` yields radial-projection grid vertices
`W ⊆ S^{d-1}` inside `hyperplaneRadialProj u₀ 1 (Φ '' B)` with
`W.card ≤ ∏ i, (⌈(r i - l i) / h⌉ + 1)` such that every convex `P ⊇ W` satisfies
`gauge P u.1 ≤ 1 + (m / 8) h²` on `hyperplaneRadialProj u₀ 1 (Φ '' B)`. -/
theorem exists_bernGrid_box_bound {m : ℕ}
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (l r : Fin m → ℝ) (hlr : ∀ i, l i < r i) {h : ℝ} (hh : 0 < h) :
    let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Icc (l i) (r i)}
    ∃ W : Finset (sphere (0 : E) 1),
      W.card ≤ ∏ i : Fin m, (Nat.ceil ((r i - l i) / h) + 1) ∧
      (∀ w ∈ W, w ∈ hyperplaneRadialProj u₀ 1 (Φ '' B)) ∧
      (∀ P : Set E, Convex ℝ P → (∀ w ∈ W, w.val ∈ P) →
        ∀ u ∈ hyperplaneRadialProj u₀ 1 (Φ '' B),
          gauge P u.val ≤ 1 + (m : ℝ) / 8 * h ^ 2) := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Icc (l i) (r i)}
  let n : Fin m → ℕ := fun i => Nat.ceil ((r i - l i) / h)
  have hn_pos : ∀ i, 1 ≤ n i := fun i =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (hlr i)) hh)).ne'
  have hstep_le : ∀ i, (r i - l i) / (n i : ℝ) ≤ h := fun i => by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hn_pos i))]
    linarith [(div_le_iff₀ hh).mp (Nat.le_ceil ((r i - l i) / h))]
  let gridPt : ((i : Fin m) → Fin (n i + 1)) → EuclideanSpace ℝ (Fin m) := fun k =>
    WithLp.toLp 2 fun i => l i + ((k i : ℕ) : ℝ) * ((r i - l i) / (n i : ℝ))
  have hgrid_mem : ∀ k, gridPt k ∈ B := fun k i => by
    have hn_r : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn_pos i)
    have hk_le : ((k i : ℕ) : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ (k i).isLt)
    have hstep_nn : 0 ≤ (r i - l i) / (n i : ℝ) := div_nonneg (sub_pos.mpr (hlr i)).le hn_r.le
    change l i + ((k i : ℕ) : ℝ) * ((r i - l i) / (n i : ℝ)) ∈ Icc (l i) (r i)
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k i : ℕ)], ?_⟩
    have hle := mul_le_mul_of_nonneg_right hk_le hstep_nn
    rw [mul_div_cancel₀ _ hn_r.ne'] at hle; linarith
  let W : Finset (sphere (0 : E) 1) :=
    Finset.univ.image fun k => hyperplaneRadialPoint hu₀ one_pos (Φ (gridPt k))
  refine ⟨W, ?_, ?_, ?_⟩
  · calc W.card ≤ (Finset.univ : Finset ((i : Fin m) → Fin (n i + 1))).card := Finset.card_image_le
      _ = ∏ i : Fin m, (n i + 1) := by simp
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    refine ⟨(gnomonicNorm (Φ (gridPt k)))⁻¹, inv_pos.mpr (gnomonicNorm_pos _),
      Φ (gridPt k), ⟨gridPt k, hgrid_mem k, rfl⟩, ?_⟩
    simp [hyperplaneRadialPoint, norm_add_orthogonal_eq_gnomonicNorm hu₀]
  · intro P hPconv hWP u hu
    rcases hu with ⟨t_u, ht_u, _, ⟨x, hxB, rfl⟩, hu_eq⟩
    have hu_val : u.val = (gnomonicNorm (Φ x))⁻¹ • (u₀ + (Φ x : E)) := by
      have h1 : t_u * gnomonicNorm (Φ x) = 1 := by
        have := congrArg norm hu_eq
        rw [mem_sphere_zero_iff_norm.mp u.property, one_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_u, norm_add_orthogonal_eq_gnomonicNorm hu₀] at this
        exact this.symm
      simpa [eq_inv_of_mul_eq_one_left h1] using hu_eq
    let s : Fin m → ℝ := fun i => (r i - l i) / (n i : ℝ)
    have hs_pos : ∀ i, 0 < s i := fun i =>
      div_pos (sub_pos.mpr (hlr i)) (Nat.cast_pos.mpr (hn_pos i))
    have hcell : ∀ i : Fin m, ∃ j : Fin (n i),
        x i ∈ Icc (l i + (j : ℝ) * s i) (l i + ((j : ℕ) + 1 : ℝ) * s i) := fun i => by
      have hscaled_lo : 0 ≤ (x i - l i) / s i :=
        div_nonneg (sub_nonneg.mpr (hxB i).1) (hs_pos i).le
      let q : ℕ := min (Nat.floor ((x i - l i) / s i)) (n i - 1)
      have hq_lt : q < n i := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (hn_pos i) one_pos)
      refine ⟨⟨q, hq_lt⟩, ?_, ?_⟩
      · have hq_le : (q : ℝ) ≤ (x i - l i) / s i :=
          (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hscaled_lo)
        linarith [(le_div_iff₀ (hs_pos i)).mp hq_le]
      · by_cases hmin : Nat.floor ((x i - l i) / s i) ≤ n i - 1
        · have hlt := Nat.lt_floor_add_one ((x i - l i) / s i)
          rw [← min_eq_left hmin] at hlt; linarith [(div_le_iff₀ (hs_pos i)).mp hlt.le]
        · have hq_eq : q = n i - 1 := min_eq_right (by omega)
          rw [show ((q : ℕ) + 1 : ℝ) = (n i : ℝ) by exact_mod_cast (by omega : q + 1 = n i)]
          have : (n i : ℝ) * s i = r i - l i :=
            mul_div_cancel₀ _ (Nat.cast_pos.mpr (hn_pos i)).ne'
          linarith [(hxB i).2]
    choose j hj using hcell
    let t : Fin m → ℝ := fun i => (x i - (l i + (j i : ℝ) * s i)) / s i
    have ht_mem : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨div_nonneg (by linarith [(hj i).1]) (hs_pos i).le,
       (div_le_one (hs_pos i)).mpr (by linarith [(hj i).2])⟩
    let corner : (Fin m → Bool) → (i : Fin m) → Fin (n i + 1) := fun σ i =>
      if σ i then ⟨(j i : ℕ) + 1, Nat.succ_lt_succ (j i).isLt⟩
      else ⟨(j i : ℕ), Nat.lt_succ_of_lt (j i).isLt⟩
    let v : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) := fun σ => gridPt (corner σ)
    have hx_comb : ∑ σ : Fin m → Bool, bernWeight t σ • v σ = x := by
      ext i
      have hcoord : (∑ σ : Fin m → Bool, bernWeight t σ • v σ) i =
          ∑ σ : Fin m → Bool, bernWeight t σ *
            (if σ i then l i + ((j i : ℕ) + 1 : ℝ) * s i else l i + (j i : ℝ) * s i) := by
        rw [show (∑ σ : Fin m → Bool, bernWeight t σ • v σ) i =
            ∑ σ : Fin m → Bool, bernWeight t σ * (v σ) i from by
          change (WithLp.ofLp (∑ σ : Fin m → Bool, bernWeight t σ • v σ)) i = _
          simp [Finset.sum_apply]]
        refine Finset.sum_congr rfl fun σ _ => by
          dsimp only [v, gridPt, corner, s]; cases σ i <;> simp
      rw [hcoord, sum_bernWeight_coord]
      have hti : t i * s i = x i - (l i + (j i : ℝ) * s i) := div_mul_cancel₀ _ (hs_pos i).ne'
      linarith
    have hcomb_Φ : ∑ σ : Fin m → Bool, bernWeight t σ • Φ (v σ) = Φ x := by
      rw [← hx_comb, map_sum]; exact Finset.sum_congr rfl fun σ _ => (map_smul Φ _ _).symm
    have hquad_gap : ∑ σ : Fin m → Bool, bernWeight t σ * ‖v σ‖ ^ 2 - ‖x‖ ^ 2 ≤
        (m : ℝ) / 4 * h ^ 2 := by
      have hnorm_sum : ∑ σ : Fin m → Bool, bernWeight t σ * ‖v σ‖ ^ 2 =
          ∑ i : Fin m, ∑ σ : Fin m → Bool, bernWeight t σ * (v σ i) ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hnorm_sum, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib]
      calc ∑ i : Fin m, ((∑ σ : Fin m → Bool, bernWeight t σ * (v σ i) ^ 2) - (x i) ^ 2)
          = ∑ i : Fin m, t i * (1 - t i) * (s i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : ∑ σ : Fin m → Bool, bernWeight t σ * (v σ i) ^ 2 =
                t i * (l i + ((j i : ℕ) + 1 : ℝ) * s i) ^ 2 +
                  (1 - t i) * (l i + (j i : ℝ) * s i) ^ 2 := by
              rw [← sum_bernWeight_coord]
              refine Finset.sum_congr rfl fun σ _ => by
                dsimp only [v, gridPt, corner, s]; cases σ i <;> simp
            have hxi : x i = l i + (j i : ℝ) * s i + t i * s i := by
              have := div_mul_cancel₀ (x i - (l i + (j i : ℝ) * s i)) (hs_pos i).ne'
              dsimp only [t]; linarith
            rw [h1, hxi]; ring
        _ ≤ ∑ _i : Fin m, (1 / 4 : ℝ) * h ^ 2 := Finset.sum_le_sum fun i _ => by
            have ht14 : t i * (1 - t i) ≤ 1 / 4 := by nlinarith [sq_nonneg (t i - 1 / 2)]
            have hs2 : (s i) ^ 2 ≤ h ^ 2 := by nlinarith [hs_pos i, hstep_le i]
            have htnn : 0 ≤ t i * (1 - t i) := mul_nonneg (ht_mem i).1 (by linarith [(ht_mem i).2])
            nlinarith
        _ = (m : ℝ) / 4 * h ^ 2 := by simp; ring
    let c : (Fin m → Bool) → ℝ := fun σ => bernWeight t σ * gnomonicNorm (Φ (v σ))
    set C : ℝ := ∑ σ : Fin m → Bool, c σ
    have hc_nn : ∀ σ, 0 ≤ c σ := fun σ =>
      mul_nonneg (bernWeight_nonneg ht_mem σ) (gnomonicNorm_pos _).le
    have hC_ge : gnomonicNorm (Φ x) ≤ C := by
      have hconv_φ : ConvexOn ℝ Set.univ (gnomonicNorm (u₀ := u₀)) := by
        refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
        simp_rw [← norm_add_orthogonal_eq_gnomonicNorm hu₀]
        have heq : u₀ + ((a • y₁ + b • y₂ : (ℝ ∙ u₀)ᗮ) : E) =
            a • (u₀ + (y₁ : E)) + b • (u₀ + (y₂ : E)) := by
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
          rw [add_add_add_comm, ← add_smul, hab, one_smul]
        rw [heq]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul])
      have hle := hconv_φ.map_sum_le (t := Finset.univ) (w := bernWeight t)
        (p := fun σ => Φ (v σ)) (fun σ _ => bernWeight_nonneg ht_mem σ) (sum_bernWeight t)
        (fun _ _ => mem_univ _)
      rw [hcomb_Φ] at hle; simpa [C, c, smul_eq_mul] using hle
    have hC_pos : 0 < C := lt_of_lt_of_le (gnomonicNorm_pos _) hC_ge
    have hmemP : C⁻¹ • (u₀ + (Φ x : E)) ∈ P := by
      have heq : C⁻¹ • (u₀ + (Φ x : E)) =
          Finset.univ.centerMass (fun σ => c σ / C)
            (fun σ => (hyperplaneRadialPoint hu₀ one_pos (Φ (v σ))).val) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, div_self hC_pos.ne'])]
        have hterm : ∀ σ : Fin m → Bool,
            (c σ / C) • (hyperplaneRadialPoint hu₀ one_pos (Φ (v σ))).val =
              C⁻¹ • (bernWeight t σ • (u₀ + (Φ (v σ) : E))) := fun σ => by
          simp only [hyperplaneRadialPoint, one_smul, norm_add_orthogonal_eq_gnomonicNorm hu₀,
            smul_smul]; congr 1; dsimp only [c]
          field_simp [(gnomonicNorm_pos (Φ (v σ))).ne', hC_pos.ne']
        simp_rw [hterm, ← Finset.smul_sum]; congr 1
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_bernWeight, one_smul]
        congr 1; rw [← hcomb_Φ, Submodule.coe_sum]; rfl
      rw [heq]
      exact hPconv.centerMass_mem (fun σ _ => div_nonneg (hc_nn σ) hC_pos.le)
        (by rw [← Finset.sum_div, div_self hC_pos.ne']; norm_num)
        (fun σ _ => hWP _ (Finset.mem_image.mpr ⟨corner σ, Finset.mem_univ _, rfl⟩))
    have hC_sub : C - gnomonicNorm (Φ x) ≤ (m : ℝ) / 8 * h ^ 2 := by
      have hpsi_le := convexOn_gnomonicPsi.map_sum_le
        (t := Finset.univ) (w := bernWeight t) (p := fun σ => Φ (v σ))
        (fun σ _ => bernWeight_nonneg ht_mem σ) (sum_bernWeight t) (fun _ _ => mem_univ _)
      rw [hcomb_Φ] at hpsi_le
      have hexp : ∑ σ : Fin m → Bool, bernWeight t σ • gnomonicPsi (Φ (v σ)) =
          (1 / 2) * (∑ σ : Fin m → Bool, bernWeight t σ * ‖v σ‖ ^ 2) - C := by
        dsimp only [gnomonicPsi, C, c]
        simp_rw [smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          show ∀ σ, ‖(Φ (v σ) : E)‖ = ‖v σ‖ from fun σ => Φ.norm_map (v σ)]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
      have hΦx_norm : ‖(Φ x : E)‖ = ‖x‖ := Φ.norm_map x
      rw [hexp] at hpsi_le; dsimp only [gnomonicPsi] at hpsi_le; rw [hΦx_norm] at hpsi_le
      linarith
    have hgauge_le : gauge P u.val ≤ C / gnomonicNorm (Φ x) := by
      refine csInf_le ⟨0, fun _ hr => hr.1.le⟩
        ⟨div_pos hC_pos (gnomonicNorm_pos _), C⁻¹ • (u₀ + (Φ x : E)), hmemP, ?_⟩
      dsimp only; rw [hu_val, smul_smul]; congr 1
      field_simp [hC_pos.ne', (gnomonicNorm_pos (Φ x)).ne']
    calc gauge P u.val ≤ C / gnomonicNorm (Φ x) := hgauge_le
      _ = 1 + (C - gnomonicNorm (Φ x)) / gnomonicNorm (Φ x) := by
          field_simp [(gnomonicNorm_pos (Φ x)).ne']; ring
      _ ≤ 1 + (C - gnomonicNorm (Φ x)) :=
          add_le_add le_rfl (div_le_self (sub_nonneg.mpr hC_ge) (one_le_gnomonicNorm _))
      _ ≤ 1 + (m : ℝ) / 8 * h ^ 2 := by linarith

end ConvexLiftingTransfers

end

end ConvexGeom
