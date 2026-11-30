/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Integration

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spherical moments

## Main statements

* `ConvexGeom.integral_sphereProb_id`, `ConvexGeom.integral_inner_sq_sphereProb`,
  `ConvexGeom.integral_inner_mul_inner_sphereProb`,
  `ConvexGeom.finrank_smul_integral_inner_smul_sphereProb`: spherical isotropic identities
  `∫ u, u = 0`, `∫ u, ⟪u, v⟫ * ⟪u, w⟫ = ⟪v, w⟫ / d`, and `d • ∫ u, ⟪x, u⟫ • u = x`.

## References

* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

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

end

end ConvexGeom
