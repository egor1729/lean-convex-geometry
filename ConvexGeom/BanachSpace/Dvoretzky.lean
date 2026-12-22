/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianLinearMapConcentration
public import ConvexGeom.Volume.ReverseIsoperimetric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dvoretzky's Theorem

Gaussian increment concentration and chaining give uniform control of the restriction to a
random subspace. John's position gives the dimension bound for arbitrary symmetric convex bodies.

## Main statements

* `ConvexGeom.gaussianLinearMap_uniform_tail`: uniform deviation bound on the unit sphere.
* `ConvexGeom.milman_gaussian_dvoretzky_of_lipschitzWith`: the Gaussian critical-dimension
  bound in terms of the mean gauge and its Lipschitz constant.
* `ConvexGeom.gaussianLinearMap_gauge_bounds_tail`: the probability bound for the normalized map.
* `ConvexGeom.dvoretzky_theorem`: Dvoretzky's theorem — every origin-symmetric convex body in
  a real normed space of dimension `d` has a `k`-dimensional `(1 + ε)`-Euclidean central section for
  `k ≤ c * ε² * log d` when `0 < ε ≤ 1`.
* `ConvexGeom.dvoretzky_normedSpace` and `ConvexGeom.dvoretzky_infiniteDimensional`:
  the finite- and infinite-dimensional normed-space formulations.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 9.
* [G. Schechtman, *A remark concerning the dependence on ε in Dvoretzky's theorem*][schechtman1989].
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Dvoretzky's Theorem (Ball, Lecture 9) -/

section Dvoretzky

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_Icc_gaussianPDFReal_le_of_rescale {r b u : ℝ} (hr : 0 ≤ r) (hb : 0 < b)
    (hquad : ∀ t : ℝ, (t + r) ^ 2 / 2 ≤ u + (b * t) ^ 2 / 2) :
    ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - b⁻¹ * Real.exp (-u) := by
  let φ := gaussianPDFReal 0 1
  have hint : Integrable φ := integrable_gaussianPDFReal 0 1
  have hsymm (a : ℝ) : ∫ t in Iio (-a), φ t = ∫ t in Ioi a, φ t := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [φ, gaussianPDFReal_def]
  have hhalf : ∫ t in Ioi (0 : ℝ), φ t = 1 / 2 := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint.integrableOn hint.integrableOn
    rw [integral_Iic_eq_integral_Iio, show Iio (0 : ℝ) = Iio (-(0 : ℝ)) by simp, hsymm] at h
    change _ = ∫ t, gaussianPDFReal 0 1 t at h
    rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
    linarith
  have htail_hi : b⁻¹ * Real.exp (-u) / 2 ≤ ∫ t in Ioi r, φ t := by
    have htrans : ∫ t in Ioi (0 : ℝ), φ (t + r) = ∫ t in Ioi r, φ t := by
      have h := (measurePreserving_add_right (volume : Measure ℝ) r).setIntegral_preimage_emb
        (Homeomorph.addRight r).measurableEmbedding φ (Ioi r)
      have hpre : (fun t : ℝ => t + r) ⁻¹' Ioi r = Ioi 0 := by
        ext t
        simp
      rwa [hpre] at h
    have hint₁ : Integrable (fun t => Real.exp (-u) * φ (b * t)) :=
      (hint.comp_mul_left' hb.ne').const_mul _
    have hint₂ : Integrable (fun t => φ (t + r)) := by
      simpa only [φ, gaussianPDFReal_add, zero_sub] using integrable_gaussianPDFReal (-r) 1
    rw [← htrans]
    calc
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-u) * φ (b * t) := by
        rw [integral_const_mul, integral_comp_mul_left_Ioi φ 0 hb, mul_zero, hhalf, smul_eq_mul]
        ring
      _ ≤ _ := by
        refine setIntegral_mono_on hint₁.integrableOn hint₂.integrableOn measurableSet_Ioi ?_
        intro t _
        dsimp only [φ]
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_left_comm, ← Real.exp_add]
        gcongr
        linarith [hquad t]
  have htail_lo := hsymm r
  -- Partition `ℝ = Iio (-r) ∪ Icc (-r) r ∪ Ioi r`.
  have hpart : (∫ t in Iio (-r), gaussianPDFReal 0 1 t) +
      (∫ t in Icc (-r) r, gaussianPDFReal 0 1 t) +
      (∫ t in Ioi r, gaussianPDFReal 0 1 t) = 1 := by
    have hdisj1 : Disjoint (Iio (-r)) (Icc (-r) r) := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      have h1 := mem_Iio.mp ht1; have h2 := mem_Icc.mp ht2; linarith
    have hdisj2 : Disjoint (Iio (-r) ∪ Icc (-r) r) (Ioi r) := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      have h2 := mem_Ioi.mp ht2
      rcases ht1 with h | h
      · have h1 := mem_Iio.mp h; linarith
      · have h1 := mem_Icc.mp h; linarith
    have hunion : (Iio (-r) ∪ Icc (-r) r) ∪ Ioi r = Set.univ := by
      ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      by_cases h1 : t < -r
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t ≤ r
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
        · exact Or.inr (not_le.mp h2)
    rw [← setIntegral_union hdisj1 measurableSet_Icc hint.integrableOn hint.integrableOn,
      ← setIntegral_union hdisj2 measurableSet_Ioi
        (hint.integrableOn.union hint.integrableOn) hint.integrableOn,
      hunion, setIntegral_univ, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For an origin-symmetric convex body `K` with `closedBall 0 1 ⊆ K`, `gauge K` is 1-Lipschitz. -/
lemma lipschitzWith_gauge_of_closedBall_subset (K : ConvexBody E)
    (hsym : IsOriginSymmetric (K : Set E)) (hball : closedBall (0 : E) 1 ⊆ (K : Set E)) :
    LipschitzWith 1 (fun x : E => gauge (K : Set E) x) := by
  have h0 : (0 : E) ∈ interior (K : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : E) zero_lt_one) hball
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hle_norm : ∀ z : E, gauge (K : Set E) z ≤ ‖z‖ := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hmem : z ∈ ‖z‖ • (K : Set E) := by
        refine ⟨‖z‖⁻¹ • z, hball ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
        · dsimp only; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      exact gauge_le_of_mem hnorm_pos.le hmem
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : gauge (K : Set E) x ≤ gauge (K : Set E) y + gauge (K : Set E) (x - y) := by
    have := gauge_add_le K.convex habs y (x - y)
    simpa [add_sub_cancel] using this
  have h2 : gauge (K : Set E) y ≤ gauge (K : Set E) x + gauge (K : Set E) (x - y) := by
    have := gauge_add_le K.convex habs x (y - x)
    rw [add_sub_cancel, show y - x = -(x - y) by abel,
      gauge_neg_of_isOriginSymmetric hsym] at this
    exact this
  exact ⟨by linarith [hle_norm (x - y)], by linarith [hle_norm (x - y)]⟩

private lemma mul_le_integral_gaussian_gauge_of_interval_bound [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hJ : IsJohnPosition (K : Set E))
    {r p q : ℝ} (hr_pos : 0 < r)
    (hI_le : ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - p)
    (hq : Real.exp (-((Module.finrank ℝ E : ℝ) * p)) ≤ 1 - q) :
    r * q ≤ ∫ x : E, gauge (K : Set E) x ∂stdGaussian E := by
  let d := Module.finrank ℝ E
  have hlip := lipschitzWith_gauge_of_closedBall_subset K hsym hJ.1
  have hint_g := integrable_lipschitz_stdGaussian hlip
  -- `{x | gauge K x < r} ⊆ r • K`.
  have hsub_rK : {x : E | gauge (K : Set E) x < r} ⊆ r • (K : Set E) := by
    intro x hx
    have h0 : (0 : E) ∈ interior (K : Set E) := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : E) zero_lt_one) hJ.1
    have hlt1 : gauge (K : Set E) (r⁻¹ • x) < 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), smul_eq_mul]
      exact (inv_mul_lt_one₀ hr_pos).mpr hx
    have hmemK : r⁻¹ • x ∈ (K : Set E) :=
      interior_subset
        ((gauge_lt_one_iff_mem_interior K.convex (mem_interior_iff_mem_nhds.mp h0)).mp hlt1)
    exact ⟨r⁻¹ • x, hmemK, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩
  -- Apply `john_position_gaussian_measure_le` from `BrascampLieb`.
  have hbl := john_position_gaussian_measure_le K hsym hJ hr_pos
  have hmeas_rK : stdGaussian E (r • (K : Set E)) ≤ ENNReal.ofReal (1 - q) := by
    rw [stdGaussian_eq_withDensity,
      withDensity_apply _ (K.isCompact.smul r).isClosed.measurableSet]
    refine hbl.trans ?_
    have hI_nn : 0 ≤ ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg 0 1 _
    rw [← ENNReal.ofReal_pow hI_nn]
    apply ENNReal.ofReal_le_ofReal
    have hexp : ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ Real.exp (-p) :=
      hI_le.trans (by linarith [Real.add_one_le_exp (-p)])
    calc
      _ ≤ Real.exp (-p) ^ d := pow_le_pow_left₀ hI_nn hexp d
      _ = Real.exp (-((d : ℝ) * p)) := by rw [← Real.exp_natCast_mul, mul_neg]
      _ ≤ _ := hq
  set S : Set E := {x : E | r ≤ gauge (K : Set E) x}
  have hSm : MeasurableSet S := (isClosed_le continuous_const hlip.continuous).measurableSet
  have hSc_le : stdGaussian E Sᶜ ≤ ENNReal.ofReal (1 - q) := by
    have hSc_eq : Sᶜ = {x : E | gauge (K : Set E) x < r} := by ext x; simp [S]
    rw [hSc_eq]
    exact (measure_mono hsub_rK).trans hmeas_rK
  have hS_ge : q ≤ (stdGaussian E).real S := by
    have hsum : stdGaussian E S + stdGaussian E Sᶜ = 1 := by
      rw [measure_add_measure_compl hSm, measure_univ]
    have h1 : (stdGaussian E).real S + (stdGaussian E).real Sᶜ = 1 := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at this
      exact this
    have h2 : (stdGaussian E).real Sᶜ ≤ 1 - q := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSc_le).trans_eq
        (ENNReal.toReal_ofReal ((Real.exp_pos _).le.trans hq))
    linarith
  have hM_ge : r * (stdGaussian E).real S ≤ ∫ x : E, gauge (K : Set E) x ∂stdGaussian E := by
    have h1 : r * (stdGaussian E).real S = ∫ _x in S, r ∂stdGaussian E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    calc
      ∫ _x in S, r ∂stdGaussian E
        ≤ ∫ x in S, gauge (K : Set E) x ∂stdGaussian E :=
          setIntegral_mono_on (integrable_const r).integrableOn hint_g.integrableOn hSm
            fun x hx => hx
      _ ≤ ∫ x : E, gauge (K : Set E) x ∂stdGaussian E :=
          setIntegral_le_integral hint_g (ae_of_all _ fun x => gauge_nonneg x)
  exact (mul_le_mul_of_nonneg_left hS_ge hr_pos.le).trans hM_ge

/-- **John-Position Gaussian Gauge Lower Bound (Ball, Lecture 9):**
for any origin-symmetric convex body `K : ConvexBody E` in John's position in dimension `d ≥ 2`,
$$\int_E \|x\|_K\,d\gamma_d(x) \ge \sqrt{\tfrac{3}{8}\log d}.$$ -/
theorem john_position_gaussian_gauge_lower_bound
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) (hd2 : 2 ≤ Module.finrank ℝ E) :
    Real.sqrt ((3 / 8 : ℝ) * Real.log (Module.finrank ℝ E : ℝ)) ≤
      ∫ x : E, gauge (K : Set E) x ∂stdGaussian E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set d : ℕ := Module.finrank ℝ E
  set M : ℝ := ∫ x : E, gauge (K : Set E) x ∂stdGaussian E
  have hlip : LipschitzWith 1 (fun x : E => gauge (K : Set E) x) :=
    lipschitzWith_gauge_of_closedBall_subset K hsym hJ.1
  have hint_g : Integrable (fun x : E => gauge (K : Set E) x) (stdGaussian E) :=
    integrable_lipschitz_stdGaussian hlip
  by_cases hd9 : 9 ≤ d
  · have hd_r : (9 : ℝ) ≤ d := by exact_mod_cast hd9
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
    let r := Real.sqrt (Real.log (d : ℝ) / 2)
    have hr_pos : 0 < r := by positivity
    let p := (Real.sqrt 2)⁻¹ * Real.exp (-(r ^ 2))
    have hI : ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - p :=
      integral_Icc_gaussianPDFReal_le_of_rescale (b := Real.sqrt 2) (u := r ^ 2)
        hr_pos.le (by positivity) fun t => by
        rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [sq_nonneg (t - r)]
    have hsqrt_d : 0 < Real.sqrt (d : ℝ) := by positivity
    have hsqrt_two : 0 < Real.sqrt 2 := by positivity
    have hexp : Real.exp (-(r ^ 2)) = (Real.sqrt (d : ℝ))⁻¹ := by
      rw [show r ^ 2 = Real.log (d : ℝ) / 2 from Real.sq_sqrt (by positivity), Real.exp_neg,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : 0 < (d : ℝ))]
      congr 2
      ring
    have hdp : (d : ℝ) * p = Real.sqrt (d : ℝ) / Real.sqrt 2 := by
      dsimp only [p]
      rw [hexp]
      field_simp [hsqrt_d.ne', hsqrt_two.ne']
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)]
    have hdp_ge : (21 / 10 : ℝ) ≤ (d : ℝ) * p := by
      rw [hdp, le_div_iff₀ hsqrt_two]
      apply le_of_sq_le_sq _ hsqrt_d.le
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
      linarith
    have he : (8 : ℝ) ≤ Real.exp (21 / 10) := by
      have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc
        (8 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 * (1 / 10 + 1) := by norm_num
        _ ≤ (Real.exp 1) ^ 2 * Real.exp (1 / 10) := by
          gcongr
          exact Real.add_one_le_exp _
        _ = Real.exp (21 / 10) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have hq : Real.exp (-((d : ℝ) * p)) ≤ 1 - 7 / 8 := by
      calc
        _ ≤ Real.exp (-(21 / 10)) := Real.exp_le_exp.mpr (neg_le_neg hdp_ge)
        _ ≤ 1 / 8 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he
        _ = _ := by norm_num
    have hrad : Real.sqrt ((3 / 8 : ℝ) * Real.log (d : ℝ)) ≤ r * (7 / 8) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show r ^ 2 = Real.log (d : ℝ) / 2 from Real.sq_sqrt (by positivity)]
      linarith
    exact hrad.trans (mul_le_integral_gaussian_gauge_of_interval_bound K hsym hJ hr_pos hI hq)
  · have hd_le8 : (d : ℝ) ≤ 8 := by exact_mod_cast (show d ≤ 8 by omega)
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hK_sub : (K : Set E) ⊆ Real.sqrt (d : ℝ) • closedBall (0 : E) 1 :=
      subset_sqrt_finrank_smul_of_john_position K hsym hJ
    have hgauge_ge : ∀ x : E, ‖x‖ / Real.sqrt (d : ℝ) ≤ gauge (K : Set E) x := fun x => by
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hball_eq : Real.sqrt (d : ℝ) • closedBall (0 : E) 1 =
        closedBall (0 : E) (Real.sqrt (d : ℝ)) := by
        ext y
        simp only [mem_smul_set, mem_closedBall_zero_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
          nlinarith
        · intro hy
          refine ⟨(Real.sqrt (d : ℝ))⁻¹ • y, ?_,
            by rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos)]
          exact (inv_mul_le_one₀ hsqrt_pos).mpr hy
      have hK_sub' : (K : Set E) ⊆ closedBall (0 : E) (Real.sqrt (d : ℝ)) := hball_eq ▸ hK_sub
      have h0 : (0 : E) ∈ interior (K : Set E) := by
        rw [mem_interior_iff_mem_nhds]
        exact Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : E) zero_lt_one) hJ.1
      have h1 := gauge_mono (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)) hK_sub' x
      have hball_gauge : gauge (closedBall (0 : E) (Real.sqrt (d : ℝ))) x =
        ‖x‖ / Real.sqrt (d : ℝ) :=
        gauge_closedBall (Real.sqrt_nonneg _) x
      linarith
    have hM_ge : (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) + 2)) ≤ M := by
      have h1 :=
        integral_mono (integrable_norm_stdGaussian.div_const (Real.sqrt (d : ℝ))) hint_g hgauge_ge
      rw [integral_div] at h1
      have hnorm := div_sqrt_le_integral_norm_stdGaussian (E := E)
      calc
        (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) + 2))
          = ((d : ℝ) / Real.sqrt ((d : ℝ) + 2)) / Real.sqrt (d : ℝ) := by
            rw [div_div, mul_comm]
        _ ≤ (∫ x : E, ‖x‖ ∂stdGaussian E) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_right hnorm (Real.sqrt_nonneg _)
        _ ≤ M := h1
    refine le_trans ?_ hM_ge
    have hd_pos : (0 : ℝ) < d := by linarith
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
    have hlog8 : Real.log 8 ≤ 25 / 12 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    have hlog_d : Real.log (d : ℝ) ≤ 13 / 12 + (d : ℝ) / 8 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hd_pos (by norm_num : (0 : ℝ) < 8))
      rw [Real.log_div hd_pos.ne' (by norm_num)] at h
      linarith
    have hlog_mul : Real.log (d : ℝ) * ((d : ℝ) + 2) ≤ (8 / 3) * d := by
      calc
        _ ≤ (13 / 12 + (d : ℝ) / 8) * ((d : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hlog_d (by positivity)
        _ ≤ _ := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hd_ge2)
            (show 0 ≤ 13 / 12 - (d : ℝ) / 8 by linarith)]
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ hd_pos.le
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlog_mul (show 0 ≤ (3 / 8 : ℝ) * d by positivity)]

/-- The Gaussian mean gauge in John's position is at least `√((5 / 4) * log d)` once
`log d ≥ 45 / 4`. -/
theorem john_position_gaussian_gauge_lower_bound_of_log_finrank
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E))
    (hd : (45 / 4 : ℝ) ≤ Real.log (Module.finrank ℝ E : ℝ)) :
    Real.sqrt ((5 / 4 : ℝ) * Real.log (Module.finrank ℝ E : ℝ)) ≤
      ∫ x : E, gauge (K : Set E) x ∂stdGaussian E := by
  let d := Module.finrank ℝ E
  have hlog : 0 < Real.log (d : ℝ) := (by norm_num : (0 : ℝ) < 45 / 4).trans_le hd
  have hdpos : (0 : ℝ) < d :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp hlog)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (Nat.cast_pos.mp hdpos)
  let r := Real.sqrt ((4 / 3 : ℝ) * Real.log (d : ℝ))
  have hr : 0 < r := by positivity
  have hrsq : r ^ 2 = (4 / 3 : ℝ) * Real.log (d : ℝ) := Real.sq_sqrt (by positivity)
  let p := (1 / 3 : ℝ) * Real.exp (-((9 / 16 : ℝ) * r ^ 2))
  have hI : ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - p := by
    simpa only [p, one_div] using
      integral_Icc_gaussianPDFReal_le_of_rescale (u := (9 / 16) * r ^ 2)
        hr.le (by norm_num : (0 : ℝ) < 3) fun t => by nlinarith [sq_nonneg (r - 8 * t)]
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : (15 : ℝ) ≤ Real.exp (14 / 5) := by
    have hsmall : (53 / 25 : ℝ) ≤ Real.exp (4 / 5) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
      norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h ⊢
      linarith
    calc
      _ ≤ (27 / 10 : ℝ) ^ 2 * (53 / 25) := by norm_num
      _ ≤ (Real.exp 1) ^ 2 * Real.exp (4 / 5) := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have hp : (5 : ℝ) ≤ (d : ℝ) * p := by
    calc
      _ = (1 / 3 : ℝ) * 15 := by norm_num
      _ ≤ (1 / 3 : ℝ) * Real.exp (14 / 5) := by gcongr
      _ ≤ (1 / 3 : ℝ) * Real.exp ((1 / 4 : ℝ) * Real.log (d : ℝ)) := by
        gcongr
        linarith
      _ = (1 / 3 : ℝ) * (Real.exp (Real.log (d : ℝ)) * Real.exp (-((9 / 16 : ℝ) * r ^ 2))) := by
        rw [← Real.exp_add, hrsq]
        congr 2
        ring
      _ = _ := by dsimp only [p]; rw [Real.exp_log hdpos]; ring
  have hexp5 : (100 : ℝ) ≤ Real.exp 5 := by
    calc
      _ ≤ (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (5 : ℕ) := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hq : Real.exp (-((d : ℝ) * p)) ≤ 1 - 99 / 100 := by
    calc
      _ ≤ Real.exp (-5) := Real.exp_le_exp.mpr (neg_le_neg hp)
      _ ≤ 1 / 100 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp5
      _ = _ := by norm_num
  have hrad : Real.sqrt ((5 / 4 : ℝ) * Real.log (d : ℝ)) ≤ r * (99 / 100) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hrsq]
    linarith
  exact hrad.trans (mul_le_integral_gaussian_gauge_of_interval_bound K hsym hJ hr hI hq)

/-- Given the dimension condition, a Gaussian linear map scaled by `(M - c)⁻¹` fails
the `(1 + ε)` gauge bounds with probability at most `(3 / 4) * exp (-s)`. Here `M` is the
Gaussian mean of the gauge and `c = (15 / 4) * L * sqrt (k + s)`. -/
theorem gaussianLinearMap_gauge_bounds_tail (K : Set E) {L : ℝ≥0} (hL : 0 < L)
    (hLip : LipschitzWith L (gauge K)) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    {s : ℝ} (hs : 0 ≤ s)
    (hk_bd : (225 / 16 : ℝ) * ((k : ℝ) + s) * (L : ℝ) ^ 2 * (2 + ε) ^ 2 ≤
      (ε * ∫ x : E, gauge K x ∂stdGaussian E) ^ 2) :
    let r := (∫ x : E, gauge K x ∂stdGaussian E) - (15 / 4) * (L : ℝ) * Real.sqrt ((k : ℝ) + s)
    (Measure.pi (fun _ : Fin k => stdGaussian E)) {g | ¬ ∀ w : EuclideanSpace ℝ (Fin k),
      let y := r⁻¹ • gaussianLinearMap g w
      ‖w‖ ≤ gauge K y ∧ gauge K y ≤ (1 + ε) * ‖w‖} ≤
        (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-s)) := by
  let X := EuclideanSpace ℝ (Fin k)
  let M := ∫ x : E, gauge K x ∂stdGaussian E
  let c := (15 / 4) * (L : ℝ) * Real.sqrt ((k : ℝ) + s)
  refine (measure_mono ?_).trans (gaussianLinearMap_uniform_tail hL hLip hk hs)
  intro g hg
  by_contra hgood
  apply hg
  have hM : 0 ≤ M := integral_nonneg fun _ => gauge_nonneg _
  have hc : 0 < c := by
    have hL₀ : (0 : ℝ) < L := hL
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only [c]
    positivity
  have hrsq : ((2 + ε) * c) ^ 2 ≤ (ε * M) ^ 2 := by
    refine le_trans ?_ hk_bd
    dsimp only [c]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have hratio : (2 + ε) * c ≤ ε * M := le_of_sq_le_sq hrsq (by positivity)
  let r := M - c
  have hr : 0 < r := by
    by_contra! h
    have hMc : ε * M ≤ ε * c := mul_le_mul_of_nonneg_left (by linarith [show r = M - c from rfl])
      hε.le
    nlinarith
  have hunit (z : X) (hz : ‖z‖ = 1) :
      r ≤ gauge K (gaussianLinearMap g z) ∧
        gauge K (gaussianLinearMap g z) ≤ (1 + ε) * r := by
    have h := abs_le.mp (not_lt.mp fun hlt => hgood ⟨z, hz, hlt⟩)
    change -c ≤ gauge K (gaussianLinearMap g z) - M ∧
      gauge K (gaussianLinearMap g z) - M ≤ c at h
    dsimp only [r]
    constructor <;> nlinarith
  let G : X →ₗ[ℝ] E := r⁻¹ • gaussianLinearMap g
  have hbounds (w : X) :
      ‖w‖ ≤ gauge K (G w) ∧ gauge K (G w) ≤ (1 + ε) * ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    let z : X := ‖w‖⁻¹ • w
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hz : ‖z‖ = 1 := by
      rw [show z = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have heq : G w = (‖w‖ / r) • gaussianLinearMap g z := by
      dsimp only [G, z, LinearMap.smul_apply]
      rw [map_smul, smul_smul]
      congr 1
      field_simp
    rw [heq, gauge_smul_of_nonneg (by positivity), smul_eq_mul]
    have h := hunit z hz
    have hscale : ‖w‖ / r * r = ‖w‖ := div_mul_cancel₀ _ hr.ne'
    have hnonneg : 0 ≤ ‖w‖ / r := div_nonneg (norm_nonneg _) hr.le
    constructor
    · exact hscale.ge.trans (mul_le_mul_of_nonneg_left h.1 hnonneg)
    · calc
        _ ≤ ‖w‖ / r * ((1 + ε) * r) := mul_le_mul_of_nonneg_left h.2 hnonneg
        _ = (1 + ε) * ‖w‖ := by rw [mul_left_comm, hscale]
  exact hbounds

/-- **Gaussian critical-dimension theorem.** If `M` is the Gaussian mean of the gauge and
`L > 0` is a Lipschitz constant, the dimension condition
`(225 / 16) * k * L² * (2 + ε)² ≤ (ε * M)²` gives an embedding of distortion at most `1 + ε`. -/
theorem milman_gaussian_dvoretzky_of_lipschitzWith (K : ConvexBody E) {L : ℝ≥0} (hL : 0 < L)
    (hLip : LipschitzWith L (gauge (K : Set E))) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    (hk_bd : (225 / 16 : ℝ) * (k : ℝ) * (L : ℝ) ^ 2 * (2 + ε) ^ 2 ≤
      (ε * ∫ x : E, gauge (K : Set E) x ∂stdGaussian E) ^ 2) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      ∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ := by
  let X := EuclideanSpace ℝ (Fin k)
  let M := ∫ x : E, gauge (K : Set E) x ∂stdGaussian E
  let c := (15 / 4) * (L : ℝ) * Real.sqrt (k : ℝ)
  let μ := Measure.pi (fun _ : Fin k => stdGaussian E)
  let r := M - c
  let G (g : Fin k → E) : X →ₗ[ℝ] E := r⁻¹ • gaussianLinearMap g
  let Bad : Set (Fin k → E) := {g | ¬ ∀ w : X,
    ‖w‖ ≤ gauge (K : Set E) (G g w) ∧ gauge (K : Set E) (G g w) ≤ (1 + ε) * ‖w‖}
  have hBad : μ Bad ≤ 3 / 4 := by
    simpa only [Bad, G, r, c, μ, M, X, LinearMap.smul_apply, add_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one, mul_one] using
      gaussianLinearMap_gauge_bounds_tail (K : Set E) hL hLip hε hk (s := 0) le_rfl
        (by simpa only [add_zero] using hk_bd)
  have hne : ∃ g, g ∉ Bad := by
    by_contra! h
    rw [eq_univ_of_forall h, measure_univ] at hBad
    have hlt : (3 / 4 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp)), one_mul]
      norm_num
    exact hlt.not_ge hBad
  obtain ⟨g, hg⟩ := hne
  have hbounds := not_not.mp hg
  have hinj : Function.Injective (G g) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact norm_le_zero_iff.mp (by simpa [hw] using (hbounds w).1)
  let T := LinearEquiv.ofInjective (G g) hinj
  refine ⟨(G g).range, T, ?_, hbounds⟩
  rw [← T.finrank_eq, finrank_euclideanSpace_fin]

/-- Gaussian Dvoretzky for bodies containing the Euclidean unit ball. -/
theorem milman_gaussian_dvoretzky (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hball : closedBall (0 : E) 1 ⊆ (K : Set E)) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    (hk_bd : (225 / 16 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤
      (ε * ∫ x : E, gauge (K : Set E) x ∂stdGaussian E) ^ 2) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      ∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ :=
  milman_gaussian_dvoretzky_of_lipschitzWith K zero_lt_one
    (lipschitzWith_gauge_of_closedBall_subset K hsym hball) hε hk (by simpa using hk_bd)

/-- **Dvoretzky's Theorem:**
for every origin-symmetric convex body `K : ConvexBody E` with `0 ∈ interior K` in a
finite-dimensional real normed space `E` of dimension `d`, every `ε > 0`, and
every target dimension `k : ℕ` satisfying
$$(45/4)\,k\,(2 + \varepsilon)^2 \le \varepsilon^2 \log d,$$
there exists a `k`-dimensional subspace `F : Submodule ℝ E` and a linear equivalence
`T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F` such that:
1. For every `w : EuclideanSpace ℝ (Fin k)`, `‖w‖ ≤ gauge K (T w) ≤ (1 + ε) * ‖w‖`;
2. Equivalently, letting `E_F := (F.subtype.comp T.toLinearMap) '' closedBall 0 1` be the
   corresponding `k`-dimensional ellipsoid inside `F`,
   $$(1 + \varepsilon)^{-1} E_F \subseteq K \cap F \subseteq E_F.$$ -/
theorem dvoretzky_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E))
    {ε : ℝ} (hε0 : 0 < ε) {k : ℕ}
    (hk_bd : (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤
      ε ^ 2 * Real.log (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖) ∧
      ((1 + ε)⁻¹ • ((F.subtype.comp T.toLinearMap) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) ⊆
          (K : Set E) ∩ (F : Set E) ∧
        (K : Set E) ∩ (F : Set E) ⊆
          (F.subtype.comp T.toLinearMap) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  -- Helper deriving the geometric ellipsoid inclusion from the gauge sandwich.
  have hgeom : ∀ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖) →
      (1 + ε)⁻¹ • ((F.subtype.comp T.toLinearMap) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) ⊆
          (K : Set E) ∩ (F : Set E) ∧
        (K : Set E) ∩ (F : Set E) ⊆
          (F.subtype.comp T.toLinearMap) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    intro F T hbounds
    have h1ε_pos : 0 < 1 + ε := by linarith
    constructor
    · rintro x ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hTwF : (1 + ε)⁻¹ • ((T w : F) : E) ∈ (F : Set E) := F.smul_mem _ (T w).property
      refine ⟨?_, hTwF⟩
      have hg_le : gauge (K : Set E) ((1 + ε)⁻¹ • ((T w : F) : E)) ≤ 1 := by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr h1ε_pos.le), smul_eq_mul]
        have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
        have h2 := (hbounds w).2
        calc
          (1 + ε)⁻¹ * gauge (K : Set E) (T w : E)
            ≤ (1 + ε)⁻¹ * ((1 + ε) * ‖w‖) :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h1ε_pos.le)
          _ = ‖w‖ := by field_simp [h1ε_pos.ne']
          _ ≤ 1 := hw1
      rw [← K.isClosed.closure_eq]
      exact (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp h0)).mp hg_le
    · rintro x ⟨hxK, hxF⟩
      let w : EuclideanSpace ℝ (Fin k) := T.symm ⟨x, hxF⟩
      refine ⟨w, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        have hlo := (hbounds w).1
        have hTw : (T w : E) = x := congrArg Subtype.val (T.apply_symm_apply ⟨x, hxF⟩)
        rw [hTw] at hlo
        exact hlo.trans (gauge_le_one_of_mem hxK)
      · exact congrArg Subtype.val (T.apply_symm_apply ⟨x, hxF⟩)
  -- Handle trivial `k = 0` separately.
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · let F : Submodule ℝ E := ⊥
    let T : EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] F :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun w => by apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
        right_inv := fun ⟨v, hv⟩ => Subtype.ext ((Submodule.mem_bot ℝ).mp hv).symm
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hbounds : ∀ w : EuclideanSpace ℝ (Fin 0),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ :=
          fun w => by
      have hw0 : w = 0 := by apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
      subst hw0; simp [T]
    refine ⟨F, T, ?_, hbounds, hgeom F T hbounds⟩
    simp [F]
  have hlog_large : (45 / 4 : ℝ) ≤ Real.log (Module.finrank ℝ E : ℝ) := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hsq : ε ^ 2 ≤ (2 + ε) ^ 2 := by nlinarith
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hε0)).mp
    calc
      _ = (45 / 4 : ℝ) * 1 * ε ^ 2 := by ring
      _ ≤ (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hsq (sq_nonneg _) (by positivity)
      _ ≤ ε ^ 2 * Real.log (Module.finrank ℝ E : ℝ) := hk_bd
  have hlogd : 0 < Real.log (Module.finrank ℝ E : ℝ) :=
    (by norm_num : (0 : ℝ) < 45 / 4).trans_le hlog_large
  have hd2 : 2 ≤ Module.finrank ℝ E := by
    have : 1 < Module.finrank ℝ E := by
      exact_mod_cast (Real.log_pos_iff (Nat.cast_nonneg _)).mp hlogd
    omega
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ X = Module.finrank ℝ E := finrank_euclideanSpace_fin
  let A : E ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  let KX := mapLinear A.toContinuousLinearMap K
  have hKX : (KX : Set X) = A '' (K : Set E) := coe_mapLinear _ _
  have hsymX : IsOriginSymmetric (KX : Set X) := by
    rw [hKX]
    exact isOriginSymmetric_linearMap_image A.toLinearMap hsym
  have h0X : (0 : X) ∈ interior (KX : Set X) := by
    rw [hKX]
    change (0 : X) ∈ interior (A.toHomeomorph '' (K : Set E))
    rw [← A.toHomeomorph.image_interior]
    exact ⟨0, h0, map_zero A⟩
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (M := X) (by omega)
  obtain ⟨S, hJ⟩ := exists_linearEquiv_isJohnPosition_of_isOriginSymmetric KX hsymX h0X
  let B : E ≃ₗ[ℝ] X := A.toLinearEquiv.trans S
  let KJ : ConvexBody X := mapLinear S.toLinearMap.toContinuousLinearMap KX
  have hKJ_J : IsJohnPosition (KJ : Set X) := by simpa [KJ] using hJ
  have hKJ_coe : (KJ : Set X) = B '' (K : Set E) := by
    rw [coe_mapLinear, hKX, Set.image_image]
    rfl
  have hKJ_sym : IsOriginSymmetric (KJ : Set X) := by
    rw [hKJ_coe]
    exact isOriginSymmetric_linearMap_image B.toLinearMap hsym
  have hM_ge := john_position_gaussian_gauge_lower_bound_of_log_finrank KJ hKJ_sym hKJ_J
    (by rwa [hdim])
  rw [hdim] at hM_ge
  have hk_milman : (225 / 16 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤
      (ε * ∫ x : X, gauge (KJ : Set X) x ∂stdGaussian X) ^ 2 := by
    have hM_sq : (5 / 4 : ℝ) * Real.log (Module.finrank ℝ E : ℝ) ≤
        (∫ x : X, gauge (KJ : Set X) x ∂stdGaussian X) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_ge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hεM : (5 / 4 : ℝ) * (ε ^ 2 * Real.log (Module.finrank ℝ E : ℝ)) ≤
        (ε * ∫ x : X, gauge (KJ : Set X) x ∂stdGaussian X) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg ε]
    linarith
  obtain ⟨FJ, TJ, -, hTJ_bounds⟩ :=
    milman_gaussian_dvoretzky KJ hKJ_sym hKJ_J.1 hε0 hk1 hk_milman
  let F : Submodule ℝ E := FJ.map B.symm.toLinearMap
  let eF : FJ ≃ₗ[ℝ] F := B.symm.submoduleMap FJ
  let T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F := TJ.trans eF
  have hgauge_pull (x : E) : gauge (KJ : Set X) (B x) = gauge (K : Set E) x := by
    simp_rw [gauge_def', hKJ_coe, ← map_smul, B.injective.mem_set_image]
  have hT_bounds : ∀ w : EuclideanSpace ℝ (Fin k),
      ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ := fun w => by
    have hST : B (T w : E) = (TJ w : X) := B.apply_symm_apply _
    rw [← hgauge_pull (T w : E), hST]
    exact hTJ_bounds w
  refine ⟨F, T, ?_, hT_bounds, hgeom F T hT_bounds⟩
  rw [← T.finrank_eq, finrank_euclideanSpace_fin]

end Dvoretzky

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite-dimensional real normed space admits a `k`-dimensional subspace linearly
equivalent to Euclidean space with distortion at most `1 + ε` under the stated dimension bound. -/
theorem dvoretzky_normedSpace [FiniteDimensional ℝ V]
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤ ε ^ 2 * Real.log (Module.finrank ℝ V : ℝ)) :
    ∃ (F : Submodule ℝ V) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧ ∀ w, ‖w‖ ≤ ‖T w‖ ∧ ‖T w‖ ≤ (1 + ε) * ‖w‖ := by
  let K := bodyClosedBall (0 : V) zero_le_one
  have hsym : IsOriginSymmetric (K : Set V) := by
    simpa only [K, coe_bodyClosedBall] using isOriginSymmetric_closedBall (E := V) 1
  have h0 : (0 : V) ∈ interior (K : Set V) := by
    dsimp only [K]
    rw [coe_bodyClosedBall, mem_interior_iff_mem_nhds]
    exact closedBall_mem_nhds 0 zero_lt_one
  obtain ⟨F, T, hdim, hT, -⟩ := dvoretzky_theorem K hsym h0 hε hk
  exact ⟨F, T, hdim, by simpa only [K, coe_bodyClosedBall, gauge_closedBall zero_le_one, div_one,
    Submodule.norm_coe] using hT⟩

/-- An infinite-dimensional real normed space has a `(1 + ε)`-Euclidean subspace of every
finite dimension. -/
theorem dvoretzky_infiniteDimensional (hV : ¬ FiniteDimensional ℝ V)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ (F : Submodule ℝ V) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧ ∀ w, ‖w‖ ≤ ‖T w‖ ∧ ‖T w‖ ≤ (1 + ε) * ‖w‖ := by
  let a := (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 / ε ^ 2
  obtain ⟨d, hd⟩ := exists_nat_gt (max 2 (Real.exp a))
  have hd₂ : 2 ≤ d := by exact_mod_cast (le_max_left (2 : ℝ) (Real.exp a)).trans hd.le
  have hlog : a ≤ Real.log (d : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < d))).mpr
      ((le_max_right _ _).trans hd.le)
  have hrank : Cardinal.aleph0 ≤ Module.rank ℝ V :=
    not_lt.mp fun h => hV (Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n := d)).le.trans hrank)
  let G := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ G := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hdG : Module.finrank ℝ G = d := (finrank_span_eq_card hv).trans (Fintype.card_fin d)
  have hk : (45 / 4 : ℝ) * (k : ℝ) * (2 + ε) ^ 2 ≤
      ε ^ 2 * Real.log (Module.finrank ℝ G : ℝ) := by
    rw [hdG, mul_comm (ε ^ 2)]
    exact (div_le_iff₀ (by positivity)).mp hlog
  obtain ⟨F, T, -, hT⟩ := dvoretzky_normedSpace (V := G) hε hk
  let H := F.map G.subtype
  let U := T.trans (Submodule.equivMapOfInjective G.subtype G.injective_subtype F)
  refine ⟨H, U, ?_, hT⟩
  rw [← U.finrank_eq, finrank_euclideanSpace_fin]

end NormedSpace

end

end ConvexGeom
