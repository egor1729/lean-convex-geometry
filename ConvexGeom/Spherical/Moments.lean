/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexVolume
public import ConvexGeom.Spherical.Integration
public import Mathlib.MeasureTheory.Constructions.Pi

import ConvexGeom.Probability.GaussianMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical moments and Miles's Second Moment

## Main definitions

* `ConvexGeom.augmentedSimplexMatrix`: `(d + 1) × (d + 1)` matrix with column `0` all ones and
  columns `1..d` equal to the coordinates of `v 0, …, v d`.

## Main statements

* `ConvexGeom.integral_sphereProb_id`, `ConvexGeom.integral_inner_sq_sphereProb`,
  `ConvexGeom.integral_inner_mul_inner_sphereProb`,
  `ConvexGeom.finrank_smul_integral_inner_smul_sphereProb`: spherical isotropic identities
  `∫ u, u = 0`, `∫ u, ⟪u, v⟫ * ⟪u, w⟫ = ⟪v, w⟫ / d`, and `d • ∫ u, ⟪x, u⟫ • u = x`.
* `ConvexGeom.integral_inner_pow_four_sphereProb`,
  `ConvexGeom.integral_inner_sq_mul_inner_sq_sphereProb_orthonormal`,
  `ConvexGeom.integral_inner_sq_mul_inner_sq_sphereProb`,
  `ConvexGeom.integral_inner_pow_six_sphereProb`,
  `ConvexGeom.integral_inner_pow_four_mul_sq_sphereProb`: 4th- and 6th-order spherical moments
  via Gaussian polar factorization.
* `ConvexGeom.det_augmentedSimplexMatrix_eq`,
  `ConvexGeom.integral_det_augmentedSimplexMatrix_sq_sphereProb`,
  `ConvexGeom.integral_volume_sq_random_spherical_simplex`: Miles's 2nd moment `(d + 1) / (d! d^d)`
  for a random simplex with `d + 1` i.i.d. uniform vertices on `S^{d-1}`.

## References

* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7.
* [R. E. Miles, *Isotropic random simplices*][miles1971], Adv. Appl. Probab. 3 (1971), 353–382.
-/

open MeasureTheory Set Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Matrix

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean of the unit vector on `sphere 0 1` under `sphereProb volume` is `0`. -/
theorem integral_sphereProb_id :
    ∫ u : sphere (0 : E) 1, (u : E) ∂(sphereProb (volume : Measure E)) = 0 := by
  have hmp := measurePreserving_sphereNeg_sphereProb (volume : Measure E)
  have hneg : ∫ u : sphere (0 : E) 1, (u : E) ∂(sphereProb (volume : Measure E)) =
      -(∫ u : sphere (0 : E) 1, (u : E) ∂(sphereProb (volume : Measure E))) := by
    have hcomp := hmp.integral_comp
      (sphereMap (LinearIsometryEquiv.neg ℝ (E := E))).measurableEmbedding
      (fun u : sphere (0 : E) 1 => (u : E))
    simpa [sphereMap_coe, integral_neg] using hcomp.symm
  have htwo : (2 : ℝ) • (∫ u : sphere (0 : E) 1, (u : E) ∂(sphereProb (volume : Measure E))) =
    0 := by
    rw [two_smul]
    conv_rhs =>
      rw [← add_neg_cancel (∫ u : sphere (0 : E) 1, (u : E) ∂(sphereProb (volume : Measure E)))]
    congr 1
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: reflection across `(v - w)⊥` maps unit vector `v` to unit vector `w`. -/
private lemma exists_linearIsometry_map_eq {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U v = w := by
  by_cases hvw : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hvw⟩
  · have hne : v - w ≠ 0 := sub_ne_zero.mpr hvw
    have hn_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hne
    let a : E := ‖v - w‖⁻¹ • (v - w)
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
    refine ⟨reflectHyperplane ha, ?_⟩
    rw [reflectHyperplane_apply]
    have hsq : ‖v - w‖ ^ 2 = 2 * (1 - ⟪v, w⟫) := by
      rw [norm_sub_sq_real, hv, hw]; ring
    have hinner : ⟪v, v - w⟫ = 1 - ⟪v, w⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hv, one_pow]
    have hcoeff : (2 * ⟪v, a⟫) * ‖v - w‖⁻¹ = 1 := by
      have h1 : ⟪v, a⟫ = ‖v - w‖⁻¹ * (1 - ⟪v, w⟫) := by
        dsimp only [a]
        rw [inner_smul_right, hinner]
      rw [h1]
      have h2 : 2 * (1 - ⟪v, w⟫) = ‖v - w‖ ^ 2 := hsq.symm
      field_simp [hn_pos.ne']
      linarith
    dsimp only [a]
    rw [smul_smul, hcoeff, one_smul, sub_sub_cancel]

/-- **Spherical Second Moment:**
for any `v : E` in dimension `d = finrank ℝ E ≥ 1`,
`∫ u, ⟪u, v⟫ ^ 2 ∂(sphereProb volume) = ‖v‖ ^ 2 / d`. -/
theorem integral_inner_sq_sphereProb [Nontrivial E] (v : E) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, v⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
      ‖v‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hunit_eq : ∀ {e₁ e₂ : E}, ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
        ∫ u : sphere (0 : E) 1, ⟪u.1, e₂⟫ ^ 2 ∂(sphereProb (volume : Measure E)) := by
    intro e₁ e₂ he₁ he₂
    obtain ⟨U, hU⟩ := exists_linearIsometry_map_eq he₁ he₂
    have hmp := measurePreserving_sphereMap_sphereProb (volume : Measure E) U.symm
      U.symm.measurePreserving
    have hcomp := hmp.integral_comp (sphereMap U.symm).measurableEmbedding
      (fun u : sphere (0 : E) 1 => ⟪u.1, e₁⟫ ^ 2)
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hinner : ⟪(sphereMap U.symm u : E), e₁⟫ = ⟪u.1, e₂⟫ := by
      rw [sphereMap_coe, ← hU, ← U.inner_map_map (U.symm u.1) e₁, U.apply_symm_apply]
    dsimp only
    rw [hinner]
  have hunit : ∀ {e : E}, ‖e‖ = 1 →
      ∫ u : sphere (0 : E) 1, ⟪u.1, e⟫ ^ 2 ∂(sphereProb (volume : Measure E)) = 1 / (d : ℝ) := by
    intro e he
    let b := stdOrthonormalBasis ℝ E
    have hint_i : ∀ i : Fin d,
        Integrable (fun u : sphere (0 : E) 1 => ⟪u.1, b i⟫ ^ 2)
          (sphereProb (volume : Measure E)) := fun i =>
      ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_pt : ∀ u : sphere (0 : E) 1, ∑ i : Fin d, ⟪u.1, b i⟫ ^ 2 = 1 := fun u => by
      have hnorm := b.sum_sq_inner_right u.1
      rw [mem_sphere_zero_iff_norm.mp u.2, one_pow] at hnorm
      simpa [real_inner_comm] using hnorm
    have hsum_int :
        (∑ i : Fin d, ∫ u : sphere (0 : E) 1, ⟪u.1, b i⟫ ^ 2 ∂(sphereProb (volume : Measure E))) =
          1 := by
      rw [← integral_finsetSum Finset.univ (fun i _ => hint_i i)]
      simp_rw [hsum_pt]
      simp [integral_const]
    have hconst : ∀ i : Fin d,
        ∫ u : sphere (0 : E) 1, ⟪u.1, b i⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
          ∫ u : sphere (0 : E) 1, ⟪u.1, e⟫ ^ 2 ∂(sphereProb (volume : Measure E)) := fun i =>
      hunit_eq (b.orthonormal.1 i) he
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_int
    exact eq_one_div_of_mul_eq_one_right hsum_int
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hfun : (fun u : sphere (0 : E) 1 => ⟪u.1, v⟫ ^ 2) =
        fun u : sphere (0 : E) 1 => ‖v‖ ^ 2 * ⟪u.1, e⟫ ^ 2 := by
      ext u
      conv_lhs => rw [hv_eq]
      rw [inner_smul_right, mul_pow]
    rw [hfun, integral_const_mul, hunit he, mul_one_div]

/-- **Spherical Bilinear Covariance:**
for any `v, w : E` in dimension `d = finrank ℝ E ≥ 1`,
`∫ u, ⟪u, v⟫ * ⟪u, w⟫ ∂(sphereProb volume) = ⟪v, w⟫ / d`. -/
theorem integral_inner_mul_inner_sphereProb [Nontrivial E] (v w : E) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, v⟫ * ⟪u.1, w⟫ ∂(sphereProb (volume : Measure E)) =
      ⟪v, w⟫ / (Module.finrank ℝ E : ℝ) := by
  have hint : ∀ z : E,
      Integrable (fun u : sphere (0 : E) 1 => ⟪u.1, z⟫ ^ 2)
        (sphereProb (volume : Measure E)) := fun z =>
    ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpol : (fun u : sphere (0 : E) 1 => ⟪u.1, v⟫ * ⟪u.1, w⟫) =
      fun u : sphere (0 : E) 1 => (1 / 4 : ℝ) * (⟪u.1, v + w⟫ ^ 2 - ⟪u.1, v - w⟫ ^ 2) := by
    ext u
    rw [inner_add_right, inner_sub_right]
    ring
  rw [hpol, integral_const_mul, integral_sub (hint (v + w)) (hint (v - w)),
    integral_inner_sq_sphereProb (v + w), integral_inner_sq_sphereProb (v - w),
    norm_add_sq_real, norm_sub_sq_real]
  ring

/-- **Vector-Valued Isotropic Identity:**
for every `x : E` in dimension `d = finrank ℝ E ≥ 1`,
`d • ∫ u, ⟪x, u⟫ • u ∂(sphereProb volume) = x`. -/
theorem finrank_smul_integral_inner_smul_sphereProb [Nontrivial E] (x : E) :
    (Module.finrank ℝ E : ℝ) •
        ∫ u : sphere (0 : E) 1, ⟪x, u.1⟫ • (u.1 : E) ∂(sphereProb (volume : Measure E)) =
      x := by
  set d := Module.finrank ℝ E
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine ext_inner_right ℝ fun v => ?_
  have hint : Integrable (fun u : sphere (0 : E) 1 => ⟪x, u.1⟫ • (u.1 : E))
      (sphereProb (volume : Measure E)) :=
    ((continuous_const.inner continuous_subtype_val).smul
      continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [inner_smul_left, RCLike.conj_to_real]
  have hcomm : ⟪∫ u : sphere (0 : E) 1, ⟪x, u.1⟫ • (u.1 : E) ∂(sphereProb (volume : Measure E)),
    v⟫ =
      ∫ u : sphere (0 : E) 1, ⟪u.1, x⟫ * ⟪u.1, v⟫ ∂(sphereProb (volume : Measure E)) := by
    have h := (innerSL ℝ v).integral_comp_comm hint
    rw [real_inner_comm v _]
    have h' : ⟪v, ∫ u : sphere (0 : E) 1, ⟪x, u.1⟫ • (u.1 : E) ∂(sphereProb (volume : Measure E))⟫ =
        ∫ u : sphere (0 : E) 1, ⟪x, u.1⟫ * ⟪v, u.1⟫ ∂(sphereProb (volume : Measure E)) := by
      simpa using h.symm
    rw [h']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [real_inner_comm x u.1, real_inner_comm v u.1]
  rw [hcomm, integral_inner_mul_inner_sphereProb x v, mul_div_cancel₀ _ hd_ne]

/-! ### Higher Spherical Moments (4th and 6th Order) -/

/-- **Spherical Fourth Moment:**
for any `v : E` in dimension `d = finrank ℝ E ≥ 1`,
$$\int_{S^{d-1}} \langle u, v\rangle^4\,d\sigma_d(u) = \frac{3\|v\|^4}{d(d + 2)}.$$ -/
theorem integral_inner_pow_four_sphereProb [Nontrivial E] (v : E) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, v⟫ ^ 4 ∂(sphereProb (volume : Measure E)) =
      3 * ‖v‖ ^ 4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) := by positivity
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hunit : ∫ u : sphere (0 : E) 1, ⟪u.1, e⟫ ^ 4 ∂(sphereProb (volume : Measure E)) =
        3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
      have hfac := integral_homog_stdGaussian (E := E) (k := 4) (f := fun x => ⟪x, e⟫ ^ 4)
        (fun t _ x => by rw [inner_smul_left, RCLike.conj_to_real, mul_pow])
      rw [integral_norm_pow_four_stdGaussian] at hfac
      have hgauss : ∫ x : E, ⟪x, e⟫ ^ 4 ∂stdGaussian E = 3 := by
        have hmp := measurePreserving_inner_stdGaussian he
        have hmap := integral_map (μ := stdGaussian E) hmp.measurable.aemeasurable
          (continuous_pow 4).aestronglyMeasurable
        rw [hmp.map_eq, integral_pow_four_gaussianReal] at hmap
        exact hmap.symm
      rw [hgauss] at hfac
      exact eq_div_of_mul_eq hden.ne' (by linarith)
    have hfun : (fun u : sphere (0 : E) 1 => ⟪u.1, v⟫ ^ 4) =
        fun u => ‖v‖ ^ 4 * ⟪u.1, e⟫ ^ 4 := by
      ext u; conv_lhs => rw [hv_eq]
      rw [inner_smul_right, mul_pow]
    rw [hfun, integral_const_mul, hunit]; ring

/-- **Orthonormal Spherical Cross Fourth Moment:**
for any orthonormal pair `e₁, e₂ ∈ E` in dimension `d = finrank ℝ E ≥ 1`,
$$\int_{S^{d-1}} \langle u, e_1\rangle^2 \langle u, e_2\rangle^2\,d\sigma_d(u)
  = \frac{1}{d(d + 2)}.$$ -/
theorem integral_inner_sq_mul_inner_sq_sphereProb_orthonormal [Nontrivial E] {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 2 * ⟪u.1, e₂⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
      1 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) := by positivity
  have hfac := integral_homog_stdGaussian (E := E) (k := 4)
    (f := fun x => ⟪x, e₁⟫ ^ 2 * ⟪x, e₂⟫ ^ 2) (fun t _ x => by
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]; ring)
  rw [integral_norm_pow_four_stdGaussian] at hfac
  have hgauss : ∫ x : E, ⟪x, e₁⟫ ^ 2 * ⟪x, e₂⟫ ^ 2 ∂stdGaussian E = 1 := by
    have hmp := measurePreserving_inner_pair_stdGaussian h₁ h₂ h12
    have hmap := integral_map (μ := stdGaussian E) (f := fun z : ℝ × ℝ => z.1 ^ 2 * z.2 ^ 2)
      hmp.measurable.aemeasurable
      (((continuous_fst.pow 2).mul (continuous_snd.pow 2)).aestronglyMeasurable)
    rw [hmp.map_eq, integral_prod_mul (f := fun t : ℝ => t ^ 2) (g := fun t : ℝ => t ^ 2),
      integral_sq_gaussianReal, one_mul] at hmap
    exact hmap.symm
  rw [hgauss] at hfac
  exact eq_div_of_mul_eq hden.ne' (by linarith)

/-- **General Spherical Cross Fourth Moment:**
for any `v, w : E` in dimension `d = finrank ℝ E ≥ 1`,
$$\int_{S^{d-1}} \langle u, v\rangle^2 \langle u, w\rangle^2\,d\sigma_d(u)
  = \frac{\|v\|^2 \|w\|^2 + 2\langle v, w\rangle^2}{d(d + 2)}.$$ -/
theorem integral_inner_sq_mul_inner_sq_sphereProb [Nontrivial E] (v w : E) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, v⟫ ^ 2 * ⟪u.1, w⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
      (‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * ⟪v, w⟫ ^ 2) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e₁ : E := ‖v‖⁻¹ • v
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    set c : ℝ := ⟪w, e₁⟫
    set w_perp : E := w - c • e₁
    have h1_orth : ⟪e₁, w_perp⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self]
    have hw_eq : w = c • e₁ + w_perp := by simp [w_perp]
    have hw_norm_sq : ‖w‖ ^ 2 = c ^ 2 + ‖w_perp‖ ^ 2 := by
      conv_lhs => rw [hw_eq]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs,
        inner_smul_left, RCLike.conj_to_real, h1_orth, mul_zero, mul_zero, add_zero]
    have hvw_eq : ⟪v, w⟫ = ‖v‖ * c := by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm w e₁]
    have hexp : (fun u : sphere (0 : E) 1 => ⟪u.1, v⟫ ^ 2 * ⟪u.1, w⟫ ^ 2) =
        fun u => ‖v‖ ^ 2 * (c ^ 2 * ⟪u.1, e₁⟫ ^ 4 +
          (2 * c) * (⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫) + ⟪u.1, e₁⟫ ^ 2 * ⟪u.1, w_perp⟫ ^ 2) := by
      ext u
      have hu1 : ⟪u.1, v⟫ = ‖v‖ * ⟪u.1, e₁⟫ := by
        conv_lhs => rw [hv_eq]
        exact inner_smul_right u.1 e₁ ‖v‖
      have hu2 : ⟪u.1, w⟫ = c * ⟪u.1, e₁⟫ + ⟪u.1, w_perp⟫ := by
        conv_lhs => rw [hw_eq]
        rw [inner_add_right, inner_smul_right u.1 e₁ c]
      rw [hu1, hu2]
      ring
    have hint1 : Integrable (fun u : sphere (0 : E) 1 => c ^ 2 * ⟪u.1, e₁⟫ ^ 4)
        (sphereProb (volume : Measure E)) :=
      (continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow
        4)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : sphere (0 : E) 1 => (2 * c) * (⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫))
        (sphereProb (volume : Measure E)) :=
      (continuous_const.mul (((continuous_subtype_val.inner continuous_const).pow 3).mul
        (continuous_subtype_val.inner continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint12 : Integrable (fun u : sphere (0 : E) 1 =>
        c ^ 2 * ⟪u.1, e₁⟫ ^ 4 + (2 * c) * (⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫))
        (sphereProb (volume : Measure E)) := hint1.add hint2
    have hint3 : Integrable (fun u : sphere (0 : E) 1 => ⟪u.1, e₁⟫ ^ 2 * ⟪u.1, w_perp⟫ ^ 2)
        (sphereProb (volume : Measure E)) :=
      (((continuous_subtype_val.inner continuous_const).pow 2).mul
        ((continuous_subtype_val.inner continuous_const).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hodd : ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫
        ∂(sphereProb (volume : Measure E)) = 0 := by
      by_cases hw0 : w_perp = 0
      · simp [hw0]
      · have hwn : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw0
        let e₂ : E := ‖w_perp‖⁻¹ • w_perp
        have he₂ : ‖e₂‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
        have h12 : ⟪e₁, e₂⟫ = 0 := by
          dsimp only [e₂]; rw [inner_smul_right, h1_orth, mul_zero]
        let Q := reflectHyperplane he₂
        have hQe₁ : Q e₁ = e₁ := by
          rw [reflectHyperplane_apply, h12, mul_zero, zero_smul, sub_zero]
        have hQw : Q w_perp = -w_perp := by
          rw [reflectHyperplane_apply]
          have hw2 : ⟪w_perp, e₂⟫ = ‖w_perp‖ := by
            dsimp only [e₂]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hwn.ne']
          dsimp only [e₂]
          rw [hw2, smul_smul, mul_assoc, mul_inv_cancel₀ hwn.ne', mul_one, two_smul]
          abel
        have hmp := measurePreserving_sphereMap_sphereProb (volume : Measure E) Q
          Q.measurePreserving
        have hcomp := hmp.integral_comp (sphereMap Q).measurableEmbedding
          (fun u : sphere (0 : E) 1 => ⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫)
        have hneg : ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫
              ∂(sphereProb (volume : Measure E)) =
            -(∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 3 * ⟪u.1, w_perp⟫
              ∂(sphereProb (volume : Measure E))) := by
          conv_lhs => rw [← hcomp]
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          dsimp only
          have h1 : ⟪Q u.1, e₁⟫ = ⟪u.1, e₁⟫ := by
            conv_lhs => rw [← hQe₁]
            exact Q.inner_map_map u.1 e₁
          have h2 : ⟪Q u.1, w_perp⟫ = -⟪u.1, w_perp⟫ := by
            have hQw' : Q (-w_perp) = w_perp := by rw [map_neg, hQw, neg_neg]
            conv_lhs => rw [← hQw']
            rw [Q.inner_map_map, inner_neg_right]
          rw [sphereMap_coe, h1, h2, mul_neg]
        linarith
    have hthird : ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 2 * ⟪u.1, w_perp⟫ ^ 2
        ∂(sphereProb (volume : Measure E)) =
        ‖w_perp‖ ^ 2 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
      by_cases hw0 : w_perp = 0
      · simp [hw0]
      · have hwn : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw0
        let e₂ : E := ‖w_perp‖⁻¹ • w_perp
        have he₂ : ‖e₂‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
        have h12 : ⟪e₁, e₂⟫ = 0 := by
          dsimp only [e₂]; rw [inner_smul_right, h1_orth, mul_zero]
        have hw_eq2 : w_perp = ‖w_perp‖ • e₂ := by
          dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
        have hfun : (fun u : sphere (0 : E) 1 => ⟪u.1, e₁⟫ ^ 2 * ⟪u.1, w_perp⟫ ^ 2) =
            fun u => ‖w_perp‖ ^ 2 * (⟪u.1, e₁⟫ ^ 2 * ⟪u.1, e₂⟫ ^ 2) := by
          ext u
          have huw : ⟪u.1, w_perp⟫ = ‖w_perp‖ * ⟪u.1, e₂⟫ := by
            conv_lhs => rw [hw_eq2]
            exact inner_smul_right u.1 e₂ ‖w_perp‖
          rw [huw]; ring
        rw [hfun, integral_const_mul,
          integral_inner_sq_mul_inner_sq_sphereProb_orthonormal he₁ he₂ h12, mul_one_div]
    rw [hexp, integral_const_mul, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_inner_pow_four_sphereProb e₁, he₁, one_pow,
      mul_one, hodd, mul_zero, add_zero, hthird, hw_norm_sq, hvw_eq]
    ring

/-- **Spherical Sixth Moment:**
for any `v : E` in dimension `d = finrank ℝ E ≥ 1`,
$$\int_{S^{d-1}} \langle u, v\rangle^6\,d\sigma_d(u) = \frac{15\|v\|^6}{d(d + 2)(d + 4)}.$$ -/
theorem integral_inner_pow_six_sphereProb [Nontrivial E] (v : E) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, v⟫ ^ 6 ∂(sphereProb (volume : Measure E)) =
      15 * ‖v‖ ^ 6 /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          ((Module.finrank ℝ E : ℝ) + 4)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) := by positivity
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hunit : ∫ u : sphere (0 : E) 1, ⟪u.1, e⟫ ^ 6 ∂(sphereProb (volume : Measure E)) =
        15 / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4)) := by
      have hfac := integral_homog_stdGaussian (E := E) (k := 6) (f := fun x => ⟪x, e⟫ ^ 6)
        (fun t _ x => by rw [inner_smul_left, RCLike.conj_to_real, mul_pow])
      rw [integral_norm_pow_six_stdGaussian] at hfac
      have hgauss : ∫ x : E, ⟪x, e⟫ ^ 6 ∂stdGaussian E = 15 := by
        have hmp := measurePreserving_inner_stdGaussian he
        have hmap := integral_map (μ := stdGaussian E) hmp.measurable.aemeasurable
          (continuous_pow 6).aestronglyMeasurable
        rw [hmp.map_eq, integral_pow_six_gaussianReal] at hmap
        exact hmap.symm
      rw [hgauss] at hfac
      exact eq_div_of_mul_eq hden.ne' (by linarith)
    have hfun : (fun u : sphere (0 : E) 1 => ⟪u.1, v⟫ ^ 6) =
        fun u => ‖v‖ ^ 6 * ⟪u.1, e⟫ ^ 6 := by
      ext u; conv_lhs => rw [hv_eq]
      rw [inner_smul_right, mul_pow]
    rw [hfun, integral_const_mul, hunit]; ring

/-- **Orthonormal Spherical Mixed Sixth Moment:**
for any orthonormal pair `e₁, e₂ ∈ E` in dimension `d = finrank ℝ E ≥ 1`,
$$\int_{S^{d-1}} \langle u, e_1\rangle^4 \langle u, e_2\rangle^2\,d\sigma_d(u)
  = \frac{3}{d(d + 2)(d + 4)}.$$ -/
theorem integral_inner_pow_four_mul_sq_sphereProb [Nontrivial E] {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    ∫ u : sphere (0 : E) 1, ⟪u.1, e₁⟫ ^ 4 * ⟪u.1, e₂⟫ ^ 2 ∂(sphereProb (volume : Measure E)) =
      3 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        ((Module.finrank ℝ E : ℝ) + 4)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) := by positivity
  have hfac := integral_homog_stdGaussian (E := E) (k := 6)
    (f := fun x => ⟪x, e₁⟫ ^ 4 * ⟪x, e₂⟫ ^ 2) (fun t _ x => by
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]; ring)
  rw [integral_norm_pow_six_stdGaussian] at hfac
  have hgauss : ∫ x : E, ⟪x, e₁⟫ ^ 4 * ⟪x, e₂⟫ ^ 2 ∂stdGaussian E = 3 := by
    have hmp := measurePreserving_inner_pair_stdGaussian h₁ h₂ h12
    have hmap := integral_map (μ := stdGaussian E) (f := fun z : ℝ × ℝ => z.1 ^ 4 * z.2 ^ 2)
      hmp.measurable.aemeasurable
      (((continuous_fst.pow 4).mul (continuous_snd.pow 2)).aestronglyMeasurable)
    rw [hmp.map_eq, integral_prod_mul (f := fun t : ℝ => t ^ 4) (g := fun t : ℝ => t ^ 2),
      integral_pow_four_gaussianReal, integral_sq_gaussianReal, mul_one] at hmap
    exact hmap.symm
  rw [hgauss] at hfac
  exact eq_div_of_mul_eq hden.ne' (by linarith)

/-! ### Augmented Simplex Determinant and Miles's Second Moment -/

section MilesSecondMoment

/-- The `(d + 1) × (d + 1)` augmented simplex matrix with column `0` all ones and row `i` equal to
`(1, v i 0, …, v i (d - 1))`. -/
@[expose]
def augmentedSimplexMatrix {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i => Fin.cons (1 : ℝ) (v i)

@[simp]
lemma augmentedSimplexMatrix_zero {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) (i : Fin (d + 1)) :
    augmentedSimplexMatrix v i 0 = 1 := rfl

@[simp]
lemma augmentedSimplexMatrix_succ {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ))
    (i : Fin (d + 1)) (j : Fin d) :
    augmentedSimplexMatrix v i j.succ = v i j := rfl

/-- The determinant of `augmentedSimplexMatrix v` equals `(simplexEdgeMatrix v).det`. -/
theorem det_augmentedSimplexMatrix_eq {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    (augmentedSimplexMatrix v).det = (simplexEdgeMatrix v).det := by
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i k => if i = k then 1 else if k = 0 then -1 else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i k hik
    change i < k at hik
    have hne : i ≠ k := ne_of_lt hik
    have hk0 : k ≠ 0 := by
      intro h0; subst h0; exact not_lt_zero hik
    simp [E, hne, hk0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    simp [E]
  have hprod : (E * augmentedSimplexMatrix v).det = (augmentedSimplexMatrix v).det := by
    rw [Matrix.det_mul, hE_det, one_mul]
  rw [← hprod, Matrix.det_succ_column_zero]
  have hcol0 : ∀ i : Fin d, (E * augmentedSimplexMatrix v) i.succ 0 = 0 := fun i => by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin d, E i.succ j.succ * augmentedSimplexMatrix v j.succ 0 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [E]
      · intro j _ hji
        have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
        simp [E, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hrest]; simp [E]
  rw [Fin.sum_univ_succ]
  have hzero : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) *
      (E * augmentedSimplexMatrix v) i.succ 0 *
      ((E * augmentedSimplexMatrix v).submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcol0 i, mul_zero, zero_mul]
  rw [hzero, add_zero]
  have h00 : (E * augmentedSimplexMatrix v) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin d, E 0 j.succ * augmentedSimplexMatrix v j.succ 0 = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [E, (Fin.succ_ne_zero j).symm]
    rw [hrest]; simp [E]
  rw [h00, Fin.val_zero, pow_zero, one_mul, one_mul]
  have hsub : (E * augmentedSimplexMatrix v).submatrix (0 : Fin (d + 1)).succAbove Fin.succ =
      (simplexEdgeMatrix v)ᵀ := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply, Matrix.transpose_apply,
      simplexEdgeMatrix_apply, Fin.sum_univ_succ]
    have hrest : ∑ k : Fin d, E i.succ k.succ * augmentedSimplexMatrix v k.succ j.succ =
        v i.succ j := by
      rw [Finset.sum_eq_single i]
      · simp [E]
      · intro k _ hki
        have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
        simp [E, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hrest]; simp [E, sub_eq_neg_add]
  rw [hsub, Matrix.det_transpose]

/-- Volume of a `d`-simplex in `EuclideanSpace ℝ (Fin d)` via `augmentedSimplexMatrix`. -/
theorem volume_real_convexHull_simplex_eq_abs_det_augmented {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    volume.real (convexHull ℝ (Set.range v)) =
      |(augmentedSimplexMatrix (fun i => (v i).ofLp)).det| / (d.factorial : ℝ) := by
  rw [Measure.real, volume_convexHull_simplex_euclideanSpace_matrix,
    ← det_augmentedSimplexMatrix_eq, ENNReal.toReal_ofReal (by positivity)]

/-- Helper: coordinate functions `a_0(u) = 1`, `a_{j+1}(u) = u_j` are pairwise orthogonal in
`L²(S^{d-1}, sphereProb)` with squared norms `1` (at `0`) and `1 / d` (at `j.succ`). -/
private lemma integral_augCoord_mul_sphereProb {d : ℕ} [NeZero d] (p q : Fin (d + 1)) :
    let F := EuclideanSpace ℝ (Fin d)
    let a : Fin (d + 1) → sphere (0 : F) 1 → ℝ := fun k u =>
      Fin.cases (1 : ℝ) (fun j => (u.1 : F).ofLp j) k
    ∫ u : sphere (0 : F) 1, a p u * a q u ∂(sphereProb (volume : Measure F)) =
      if p = q then (if p = 0 then 1 else (d : ℝ)⁻¹) else 0 := by
  intro F a
  have : Nontrivial F := by
    have hd : 0 < d := NeZero.pos d
    exact ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => by
      have := congrArg (fun x : F => x.ofLp ⟨0, hd⟩) h
      simp at this⟩⟩
  have hfin : (Module.finrank ℝ F : ℝ) = (d : ℝ) := by simp [F]
  have hcoord : ∀ (j : Fin d) (u : sphere (0 : F) 1),
      (u.1 : F).ofLp j = ⟪u.1, EuclideanSpace.single j (1 : ℝ)⟫ := fun j u => by
    rw [EuclideanSpace.inner_single_right]; simp
  have hint_inner : ∀ v : F,
      ∫ u : sphere (0 : F) 1, ⟪u.1, v⟫ ∂(sphereProb (volume : Measure F)) = 0 := fun v => by
    have hcomm := (innerSL ℝ v).integral_comp_comm
      (continuous_subtype_val.integrable_of_hasCompactSupport
        (μ := sphereProb (volume : Measure F))
        (HasCompactSupport.of_compactSpace (f := (Subtype.val : sphere (0 : F) 1 → F))))
    simp only [innerSL_apply_apply] at hcomm
    calc ∫ u : sphere (0 : F) 1, ⟪u.1, v⟫ ∂(sphereProb (volume : Measure F))
        = ∫ u : sphere (0 : F) 1, ⟪v, u.1⟫ ∂(sphereProb (volume : Measure F)) := by
          simp_rw [real_inner_comm]
      _ = ⟪v, ∫ u : sphere (0 : F) 1, u.1 ∂(sphereProb (volume : Measure F))⟫ := hcomm
      _ = 0 := by rw [integral_sphereProb_id, inner_zero_right]
  refine Fin.cases ?_ (fun j => ?_) p <;> refine Fin.cases ?_ (fun k => ?_) q
  · simp [a]
  · simp only [a, Fin.cases_zero, Fin.cases_succ, one_mul, (Fin.succ_ne_zero k).symm, ↓reduceIte]
    simp_rw [hcoord]
    exact hint_inner (EuclideanSpace.single k 1)
  · simp only [a, Fin.cases_zero, Fin.cases_succ, mul_one, Fin.succ_ne_zero, ↓reduceIte]
    simp_rw [hcoord]
    exact hint_inner (EuclideanSpace.single j 1)
  · simp only [a, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    simp_rw [hcoord]
    rw [integral_inner_mul_inner_sphereProb (E := F), hfin, EuclideanSpace.inner_single_right]
    by_cases hjk : j = k
    · subst hjk; simp [div_eq_mul_inv]
    · simp [hjk, Ne.symm hjk]

/-- **Second Moment of the Augmented Spherical Simplex Determinant:**
for `d ≥ 1` and `d + 1` i.i.d. uniform points `U₀, …, U_d` on `S^{d-1}`,
$$\mathbb E\bigl[(\det A(U))^2\bigr] = \frac{(d + 1)!}{d^d}.$$ -/
theorem integral_det_augmentedSimplexMatrix_sq_sphereProb {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := Measure.pi (fun _ : Fin (d + 1) => sphereProb (volume : Measure F))
    ∫ U : Fin (d + 1) → sphere (0 : F) 1,
      ((augmentedSimplexMatrix (fun i => (U i).1.ofLp)).det) ^ 2 ∂μ =
      ((d + 1).factorial : ℝ) / (d : ℝ) ^ d := by
  intro F μ
  let a : Fin (d + 1) → sphere (0 : F) 1 → ℝ := fun k u =>
    Fin.cases (1 : ℝ) (fun j => (u.1 : F).ofLp j) k
  have hA : ∀ (U : Fin (d + 1) → sphere (0 : F) 1) (i k : Fin (d + 1)),
      augmentedSimplexMatrix (fun m => (U m).1.ofLp) i k = a k (U i) := fun U i k => by
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [a]
  have hexp : ∀ U : Fin (d + 1) → sphere (0 : F) 1,
      ((augmentedSimplexMatrix (fun i => (U i).1.ofLp)).det) ^ 2 =
        ∑ π : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ i : Fin (d + 1), (a (π i) (U i) * a (τ i) (U i)) := fun U => by
    rw [← Matrix.det_transpose (augmentedSimplexMatrix (fun i => (U i).1.ofLp)),
      sq, Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod : (∏ i : Fin (d + 1), (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (π i) i) *
        (∏ i : Fin (d + 1), (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (τ i) i) =
        ∏ i : Fin (d + 1), (a (π i) (U i) * a (τ i) (U i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.transpose_apply, hA]
    calc ((Equiv.Perm.sign π : ℝ) *
            ∏ i, (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (π i) i) *
          ((Equiv.Perm.sign τ : ℝ) *
            ∏ i, (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (τ i) i)
        = ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ((∏ i, (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (π i) i) *
              (∏ i, (augmentedSimplexMatrix (fun i => (U i).1.ofLp))ᵀ (τ i) i)) := by ring
      _ = _ := by rw [hprod]
  have ha_cont : ∀ k : Fin (d + 1), Continuous (a k) := fun k => by
    refine Fin.cases continuous_const (fun j => ?_) k
    change Continuous (fun u : sphere (0 : F) 1 => (u.1 : F).ofLp j)
    exact (EuclideanSpace.proj j).continuous.comp continuous_subtype_val
  have hterm_int : ∀ (π τ : Equiv.Perm (Fin (d + 1))),
      Integrable (fun U : Fin (d + 1) → sphere (0 : F) 1 =>
        ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ i : Fin (d + 1), (a (π i) (U i) * a (τ i) (U i))) μ := fun π τ => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun i _ => ?_)
    exact ((ha_cont (π i)).comp (continuous_apply i)).mul
      ((ha_cont (τ i)).comp (continuous_apply i))
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ (fun π _ =>
    integrable_finsetSum Finset.univ (fun τ _ => hterm_int π τ))]
  have hinner : ∀ π : Equiv.Perm (Fin (d + 1)),
      ∫ U : Fin (d + 1) → sphere (0 : F) 1,
        ∑ τ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ i : Fin (d + 1), (a (π i) (U i) * a (τ i) (U i)) ∂μ = ((d : ℝ) ^ d)⁻¹ := by
    intro π
    rw [integral_finsetSum Finset.univ (fun τ _ => hterm_int π τ)]
    rw [Finset.sum_eq_single π]
    · rw [integral_const_mul]
      have hsign : (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [hsign, one_mul]
      dsimp only [μ]
      rw [integral_fintype_prod_eq_prod (f := fun i u => a (π i) u * a (π i) u)]
      have hprod : ∏ i : Fin (d + 1),
          ∫ u : sphere (0 : F) 1, a (π i) u * a (π i) u ∂(sphereProb (volume : Measure F)) =
          ∏ k : Fin (d + 1), (if k = 0 then (1 : ℝ) else (d : ℝ)⁻¹) := by
        have heq : ∀ i : Fin (d + 1),
            ∫ u : sphere (0 : F) 1, a (π i) u * a (π i) u ∂(sphereProb (volume : Measure F)) =
              if π i = 0 then (1 : ℝ) else (d : ℝ)⁻¹ := fun i => by
          simpa using integral_augCoord_mul_sphereProb (d := d) (π i) (π i)
        simp_rw [heq]
        exact Equiv.prod_comp π (fun k : Fin (d + 1) => if k = 0 then (1 : ℝ) else (d : ℝ)⁻¹)
      rw [hprod, Fin.prod_univ_succ]
      simp
    · intro τ _ hτπ
      rw [integral_const_mul]
      dsimp only [μ]
      rw [integral_fintype_prod_eq_prod (f := fun i u => a (π i) u * a (τ i) u)]
      have hex : ∃ i : Fin (d + 1), π i ≠ τ i := by
        by_contra hall; push Not at hall
        exact hτπ (Equiv.ext fun i => (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∫ u : sphere (0 : F) 1, a (π i₀) u * a (τ i₀) u
          ∂(sphereProb (volume : Measure F)) = 0 := by
        have := integral_augCoord_mul_sphereProb (d := d) (π i₀) (τ i₀)
        simpa [hi₀] using this
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
    · intro hπ; exact absurd (Finset.mem_univ π) hπ
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]

/-- **Miles's Second Moment of a Random Spherical Simplex (Miles 1971):**
for `d ≥ 1` and `d + 1` i.i.d. uniform points `U₀, …, U_d` on `S^{d-1}`,
$$\mathbb E\bigl[\mathrm{vol}_d(\mathrm{conv}\{U_0, \dots, U_d\})^2\bigr]
  = \frac{d + 1}{d!\,d^d}.$$ -/
theorem integral_volume_sq_random_spherical_simplex {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := Measure.pi (fun _ : Fin (d + 1) => sphereProb (volume : Measure F))
    ∫ U : Fin (d + 1) → sphere (0 : F) 1,
      (volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 ∂μ =
      ((d : ℝ) + 1) / ((d.factorial : ℝ) * (d : ℝ) ^ d) := by
  intro F μ
  have hvol : ∀ U : Fin (d + 1) → sphere (0 : F) 1,
      (volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 =
        ((d.factorial : ℝ) ^ 2)⁻¹ *
          ((augmentedSimplexMatrix (fun i => (U i).1.ofLp)).det) ^ 2 := fun U => by
    rw [volume_real_convexHull_simplex_eq_abs_det_augmented, div_pow, sq_abs, div_eq_inv_mul]
  simp_rw [hvol]
  rw [integral_const_mul, integral_det_augmentedSimplexMatrix_sq_sphereProb]
  have hfac : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [hfac]
  field_simp [hfac_ne]

end MilesSecondMoment

end

end ConvexGeom
