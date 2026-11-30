/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Asymptotic.GaussianConcentration
public import ConvexGeom.Asymptotic.ReverseIsoperimetric
public import ConvexGeom.Volume.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dvoretzky's Theorem

This module proves Milman's probabilistic Gaussian Dvoretzky theorem (via Gaussian Lipschitz
concentration and a covering-number net argument) and deduces **Dvoretzky's Theorem** on
almost-Euclidean central sections of origin-symmetric convex bodies in John's position.

## Main statements

* `ConvexGeom.milman_gaussian_dvoretzky`: Milman's probabilistic Dvoretzky theorem for random
  Gaussian embeddings.
* `ConvexGeom.dvoretzky_theorem`: Dvoretzky's theorem — every origin-symmetric convex body in
  dimension `d` has a `k`-dimensional `(1 + ε)`-Euclidean central section for
  `k ≍ ε² log d / log (1 / ε)`.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 9.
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

/-- Elementary 1D Gaussian interval complement lower bound:
for every `r ≥ 0`, `∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - (1 / 5) * exp (-r²)`. -/
private lemma integral_Icc_gaussianPDFReal_le {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤ 1 - (1 / 5 : ℝ) * Real.exp (-(r ^ 2)) := by
  have hint := integrable_gaussianPDFReal 0 1
  -- Lower bound the upper tail on `[r, r + 1]`.
  have htail_hi : (1 / 10 : ℝ) * Real.exp (-(r ^ 2)) ≤ ∫ t in Ioi r, gaussianPDFReal 0 1 t := by
    have hsub : Icc r (r + 1) ⊆ Ioi r ∪ {r} := fun t ht => by
      rcases lt_or_eq_of_le ht.1 with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    have h1 : ∫ t in Icc r (r + 1), gaussianPDFReal 0 1 t ≤ ∫ t in Ioi r,
      gaussianPDFReal 0 1 t := by
      rw [← setIntegral_congr_set (Ioo_ae_eq_Icc (a := r) (b := r + 1))]
      exact setIntegral_mono_set hint.integrableOn
        (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t)
        (ae_of_all _ fun t ht => ht.1)
    have hpt : ∀ t ∈ Icc r (r + 1),
        (1 / 10 : ℝ) * Real.exp (-(r ^ 2)) ≤ gaussianPDFReal 0 1 t := fun t ht => by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
        linarith [Real.pi_lt_d2]
      have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [one_div]
        exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr hsqrt
      have hexp1 : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
      have ht_sq : -(r ^ 2) - 1 ≤ -(t ^ 2) / 2 := by
        have h1 : t ≤ r + 1 := ht.2
        have h2 : 0 ≤ t := hr.trans ht.1
        nlinarith [sq_nonneg (r - 1)]
      calc
        (1 / 10 : ℝ) * Real.exp (-(r ^ 2))
          ≤ ((1 / 3 : ℝ) * (1 / 3 : ℝ)) * Real.exp (-(r ^ 2)) := by
            gcongr; norm_num
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) * Real.exp (-(r ^ 2)) := by
            gcongr
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2) - 1) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
            gcongr
    have h2 : (1 / 10 : ℝ) * Real.exp (-(r ^ 2)) ≤ ∫ t in Icc r (r + 1), gaussianPDFReal 0 1 t := by
      calc
        (1 / 10 : ℝ) * Real.exp (-(r ^ 2))
          = ∫ _t in Icc r (r + 1), ((1 / 10 : ℝ) * Real.exp (-(r ^ 2))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
        _ ≤ ∫ t in Icc r (r + 1), gaussianPDFReal 0 1 t :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
              measurableSet_Icc hpt
    exact h2.trans h1
  -- By symmetry `gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t` , the lower tail equals the
  -- upper tail.
  have htail_lo : ∫ t in Iio (-r), gaussianPDFReal 0 1 t = ∫ t in Ioi r, gaussianPDFReal 0 1 t := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [gaussianPDFReal_def]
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

/-- **John-Position Gaussian Gauge Lower Bound (Ball, Lecture 9):**
for any origin-symmetric convex body `K : ConvexBody E` in John's position in dimension `d ≥ 2`,
$$\int_E \|x\|_K\,d\gamma_d(x) \ge \frac{1}{4}\sqrt{\log d}.$$ -/
theorem john_position_gaussian_gauge_lower_bound
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) (hd2 : 2 ≤ Module.finrank ℝ E) :
    (1 / 4 : ℝ) * Real.sqrt (Real.log (Module.finrank ℝ E : ℝ)) ≤
      ∫ x : E, gauge (K : Set E) x ∂stdGaussian E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set d : ℕ := Module.finrank ℝ E
  set M : ℝ := ∫ x : E, gauge (K : Set E) x ∂stdGaussian E
  have hlip : LipschitzWith 1 (fun x : E => gauge (K : Set E) x) :=
    lipschitzWith_gauge_of_closedBall_subset K hsym hJ.1
  have hint_g : Integrable (fun x : E => gauge (K : Set E) x) (stdGaussian E) :=
    integrable_lipschitz_stdGaussian hlip
  by_cases hd16 : 16 ≤ d
  · -- Large dimension `d ≥ 16`: use `john_position_gaussian_measure_le` at `r = (1/2) * √(log d)`.
    have hd_r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
    set r : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.log (d : ℝ))
    have hr_pos : 0 < r := by positivity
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
    have hmeas_rK : stdGaussian E (r • (K : Set E)) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [stdGaussian_eq_withDensity,
        withDensity_apply _ (K.isCompact.smul r).isClosed.measurableSet]
      refine hbl.trans ?_
      have hI_le := integral_Icc_gaussianPDFReal_le hr_pos.le
      have hI_nn : 0 ≤ ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg 0 1 _
      rw [← ENNReal.ofReal_pow hI_nn]
      apply ENNReal.ofReal_le_ofReal
      have hexp1 : ∫ t in Icc (-r) r, gaussianPDFReal 0 1 t ≤
          Real.exp (-((1 / 5 : ℝ) * Real.exp (-(r ^ 2)))) :=
        hI_le.trans (by linarith [Real.add_one_le_exp (-((1 / 5 : ℝ) * Real.exp (-(r ^ 2))))])
      have hpow_le : (∫ t in Icc (-r) r, gaussianPDFReal 0 1 t) ^ d ≤
          Real.exp (-((d : ℝ) / 5) * Real.exp (-(r ^ 2))) := by
        calc
          (∫ t in Icc (-r) r, gaussianPDFReal 0 1 t) ^ d
            ≤ (Real.exp (-((1 / 5 : ℝ) * Real.exp (-(r ^ 2))))) ^ d :=
              pow_le_pow_left₀ hI_nn hexp1 d
          _ = Real.exp ((d : ℝ) * -((1 / 5 : ℝ) * Real.exp (-(r ^ 2)))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (-((d : ℝ) / 5) * Real.exp (-(r ^ 2))) := by congr 1; ring
      refine hpow_le.trans ?_
      -- Compute `exp (-r²) = d^(-1/4)` so `(d / 5) * exp (-r²) = d^(3/4) / 5 ≥ 8 / 5 ≥ 1`.
      have hr_sq : r ^ 2 = (1 / 4 : ℝ) * Real.log (d : ℝ) := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
      have hexp_r : Real.exp (-(r ^ 2)) = (d : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [hr_sq, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < d)]
        congr 1; ring
      have hd34 : (8 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 4) := by
        have h16 : (8 : ℝ) = (16 : ℝ) ^ ((3 : ℝ) / 4) := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h16]
        exact Real.rpow_le_rpow (by norm_num) hd_r (by norm_num)
      have hprod_ge : (1 : ℝ) ≤ ((d : ℝ) / 5) * Real.exp (-(r ^ 2)) := by
        rw [hexp_r, div_mul_eq_mul_div]
        have hmul : (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 4) = (d : ℝ) ^ ((3 : ℝ) / 4) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < d)]
          congr 1; ring
        rw [hmul]; linarith
      have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos 1) two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
    -- Now Markov's inequality on `{x | r ≤ gauge K x}` (which has measure ≥ 1/2).
    set S : Set E := {x : E | r ≤ gauge (K : Set E) x}
    have hSm : MeasurableSet S := (isClosed_le continuous_const hlip.continuous).measurableSet
    have hSc_le : stdGaussian E Sᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      have hSc_eq : Sᶜ = {x : E | gauge (K : Set E) x < r} := by ext x; simp [S]
      rw [hSc_eq]
      exact (measure_mono hsub_rK).trans hmeas_rK
    have hS_ge : (1 / 2 : ℝ) ≤ (stdGaussian E).real S := by
      have hsum : stdGaussian E S + stdGaussian E Sᶜ = 1 := by
        rw [measure_add_measure_compl hSm, measure_univ]
      have h1 : (stdGaussian E).real S + (stdGaussian E).real Sᶜ = 1 := by
        have := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at this
        exact this
      have h2 : (stdGaussian E).real Sᶜ ≤ 1 / 2 := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSc_le).trans_eq
          (ENNReal.toReal_ofReal (by norm_num))
      linarith
    have hM_ge : r * (stdGaussian E).real S ≤ M := by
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
    calc
      (1 / 4 : ℝ) * Real.sqrt (Real.log (d : ℝ)) = r * (1 / 2) := by dsimp only [r]; ring
      _ ≤ r * (stdGaussian E).real S := by gcongr
      _ ≤ M := hM_ge
  · -- Small dimension `2 ≤ d < 16`: use `K ⊆ √d • B₂` so `gauge K x ≥ ‖x‖ / √d`.
    push Not at hd16
    have hd_lt16 : (d : ℝ) < 16 := by exact_mod_cast hd16
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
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
    have hhalf_le : (1 / 2 : ℝ) ≤ (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : ((1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) + 2))) ^ 2 ≤
        (d : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    have hlog_lt4 : Real.log (d : ℝ) < 4 := by
      rw [Real.log_lt_iff_lt_exp (by linarith)]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc
          (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hsqrt_lt2 : Real.sqrt (Real.log (d : ℝ)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

/-- **Milman's Gaussian Dvoretzky Theorem (Ball, Lecture 9):**
for any origin-symmetric convex body `K : ConvexBody E` with `closedBall 0 1 ⊆ K`,
`M := ∫ x, gauge K x ∂stdGaussian E`, `ε ∈ (0, 1)`, and `k ≥ 1` satisfying
`512 * k * log (48 / ε) ≤ (ε * M)²`, there exists a `k`-dimensional subspace `F : Submodule ℝ E`
and a linear equivalence `T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F` such that for every
`w : EuclideanSpace ℝ (Fin k)`:
$$\|w\| \le \|T w\|_K \le (1 + \varepsilon)\|w\|.$$ -/
theorem milman_gaussian_dvoretzky
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hball : closedBall (0 : E) 1 ⊆ (K : Set E))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_bd : (512 : ℝ) * (k : ℝ) * Real.log (48 / ε) ≤
      (ε * ∫ x : E, gauge (K : Set E) x ∂stdGaussian E) ^ 2) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      ∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ := by
  set M : ℝ := ∫ x : E, gauge (K : Set E) x ∂stdGaussian E
  have hlog48_pos : 0 < Real.log (48 / ε) := Real.log_pos (by
    rw [one_lt_div hε0]; linarith)
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => gauge_nonneg _
  have hM_pos : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM_nn
    rw [hMeq, mul_zero, zero_pow two_ne_zero] at hk_bd
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpos : (0 : ℝ) < 512 * (k : ℝ) * Real.log (48 / ε) := by positivity
    linarith
  have hlip : LipschitzWith 1 (fun x : E => gauge (K : Set E) x) :=
    lipschitzWith_gauge_of_closedBall_subset K hsym hball
  -- Step 1: Extract a finite `δ` -net `N ⊆ sphere 0 1` in `EuclideanSpace ℝ (Fin k)` with
  -- `δ = ε / 8` .
  set δ : ℝ := ε / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 8 := by dsimp only [δ]; linarith
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  let S : Set (EuclideanSpace ℝ (Fin k)) := sphere (0 : EuclideanSpace ℝ (Fin k)) 1
  have hcov_le : (Metric.coveringNumber δnn S : ℝ≥0∞) ≤ ENNReal.ofReal ((48 / ε) ^ k) := by
    have h1 : Metric.coveringNumber δnn S ≤
        Metric.coveringNumber (δnn / 2) (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      Metric.coveringNumber_subset_le Metric.sphere_subset_closedBall
    have hδ2_pos : (0 : ℝ≥0) < δnn / 2 := by
      change (0 : ℝ) < δ / 2; positivity
    have hδ2_le1 : δnn / 2 ≤ 1 := by
      change δ / 2 ≤ 1; linarith
    have h2 := coveringNumber_closedBall_le_three_div (E := EuclideanSpace ℝ (Fin k))
      volume hδ2_pos hδ2_le1
    rw [finrank_euclideanSpace_fin] at h2
    have hcast : (Metric.coveringNumber δnn S : ℝ≥0∞) ≤
        (Metric.coveringNumber (δnn / 2) (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) : ℝ≥0∞) := by
      exact_mod_cast h1
    refine hcast.trans (h2.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hratio : 3 / ((δnn / 2 : ℝ≥0) : ℝ) = 48 / ε := by
      change 3 / (δ / 2) = 48 / ε
      dsimp only [δ]; field_simp [hε0.ne']; ring
    rw [hratio]
  have hcov_ne_top : Metric.coveringNumber δnn S ≠ ⊤ := by
    intro htop
    rw [htop] at hcov_le
    simp at hcov_le
  obtain ⟨Nset, hNsub, hNfin, hNcov, hNcard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  let N : Finset (EuclideanSpace ℝ (Fin k)) := hNfin.toFinset
  have hN_card_le : (N.card : ℝ) ≤ (48 / ε) ^ k := by
    have h1 : (N.card : ℝ≥0∞) ≤ ENNReal.ofReal ((48 / ε) ^ k) := by
      have hcard_eq : (N.card : ℕ∞) = Nset.encard := by
        simpa [N] using hNfin.encard_eq_coe_toFinset_card.symm
      have hcard_enn : (N.card : ℝ≥0∞) = (Metric.coveringNumber δnn S : ℝ≥0∞) := by
        rw [← hNcard, ← hcard_eq]; simp
      rwa [hcard_enn]
    rw [← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  -- Step 2: Probabilistic union bound on `μ = Measure.pi (fun _ : Fin k => stdGaussian E)`.
  let μ := Measure.pi (fun _ : Fin k => stdGaussian E)
  let G_of : (Fin k → E) → (EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) := fun g =>
    { toFun := fun w => ∑ j : Fin k, WithLp.ofLp w j • g j
      map_add' := fun w₁ w₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp [smul_smul, Finset.smul_sum] }
  let bad : EuclideanSpace ℝ (Fin k) → Set (Fin k → E) := fun z =>
    {g : Fin k → E | δ * M ≤ |gauge (K : Set E) (G_of g z) - M|}
  have hbad_le : ∀ z ∈ N, μ (bad z) ≤ ENNReal.ofReal (2 * Real.exp (-((δ * M) ^ 2) / 4)) :=
    fun z hz => by
    have hzS : z ∈ S := hNsub (hNfin.mem_toFinset.mp hz)
    have hz_sum : ∑ j : Fin k, WithLp.ofLp z j ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hzS, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hmp_z : MeasurePreserving (fun g : Fin k → E => G_of g z) μ (stdGaussian E) :=
      measurePreserving_linearComb_stdGaussian hz_sum
    have hmeas_set : MeasurableSet {x : E | δ * M ≤ |gauge (K : Set E) x - M|} :=
      (isClosed_le continuous_const (hlip.continuous.sub continuous_const).abs).measurableSet
    have hpre : bad z =
      (fun g : Fin k → E => G_of g z) ⁻¹' {x : E | δ * M ≤ |gauge (K : Set E) x - M|} := rfl
    rw [hpre, hmp_z.measure_preimage hmeas_set.nullMeasurableSet]
    have hconc := gaussian_lipschitz_concentration_mean (L :=
      1) zero_lt_one hlip (mul_nonneg hδ_pos.le hM_pos.le)
    simpa [M] using hconc
  have hunion_lt : μ (⋃ z ∈ N, bad z) < 1 := by
    have h1 : μ (⋃ z ∈ N, bad z) ≤ ∑ z ∈ N, μ (bad z) := measure_biUnion_finset_le _ _
    have h2 : ∑ z ∈ N, μ (bad z) ≤
        (N.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-((δ * M) ^ 2) / 4)) := by
      calc
        ∑ z ∈ N, μ (bad z)
          ≤ ∑ _z ∈ N, ENNReal.ofReal (2 * Real.exp (-((δ * M) ^ 2) / 4)) :=
            Finset.sum_le_sum fun z hz => hbad_le z hz
        _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-((δ * M) ^ 2) / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hreal_lt : (N.card : ℝ) * (2 * Real.exp (-((δ * M) ^ 2) / 4)) < 1 := by
      have hlog2_lt : Real.log 2 < Real.log (48 / ε) :=
        Real.log_lt_log two_pos (by rw [lt_div_iff₀ hε0]; linarith)
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hlog_sum : (k : ℝ) * Real.log (48 / ε) + Real.log 2 < (δ * M) ^ 2 / 4 := by
        have hδ_eq : (δ * M) ^ 2 / 4 = (ε * M) ^ 2 / 256 := by dsimp only [δ]; ring
        rw [hδ_eq]
        have : Real.log 2 < (k : ℝ) * Real.log (48 / ε) :=
          hlog2_lt.trans_le (le_mul_of_one_le_left hlog48_pos.le hk_r)
        linarith
      have hprod_lt : (48 / ε) ^ k * (2 * Real.exp (-((δ * M) ^ 2) / 4)) < 1 := by
        have hpos48 : 0 < 48 / ε := by positivity
        have hrewrite : (48 / ε) ^ k * (2 * Real.exp (-((δ * M) ^ 2) / 4)) =
            Real.exp ((k : ℝ) * Real.log (48 / ε) + Real.log 2 - (δ * M) ^ 2 / 4) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log two_pos, mul_comm (k : ℝ),
            Real.exp_mul, Real.exp_log hpos48, Real.rpow_natCast,
            show -(δ * M) ^ 2 / 4 = -((δ * M) ^ 2 / 4) by ring, Real.exp_neg, div_eq_mul_inv]
          ring
        rw [hrewrite, Real.exp_lt_one_iff]
        linarith
      exact (mul_le_mul_of_nonneg_right hN_card_le (by positivity)).trans_lt hprod_lt
    calc
      μ (⋃ z ∈ N, bad z)
        ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-((δ * M) ^ 2) / 4)) := h1.trans h2
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-((δ * M) ^ 2) / 4))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hreal_lt
      _ = 1 := ENNReal.ofReal_one
  have hne_good : ((⋃ z ∈ N, bad z)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp, measure_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨g, hg⟩ := hne_good
  have hnet_good : ∀ z ∈ N, |gauge (K : Set E) (G_of g z) - M| < δ * M := fun z hz => by
    have hnot : g ∉ bad z := fun hmem => hg (Set.mem_biUnion hz hmem)
    exact not_le.mp hnot
  -- Step 3: Successive approximation from the `δ`-net `N` to the entire unit sphere `S`.
  have h0 : (0 : E) ∈ interior (K : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : E) zero_lt_one) hball
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hG_cont : Continuous (fun w : EuclideanSpace ℝ (Fin k) => gauge (K : Set E) (G_of g w)) :=
    hlip.continuous.comp (LinearMap.continuous_of_finiteDimensional (G_of g))
  have hS_ne : S.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk1⟩ 1
    exact ⟨e0, by simp [S, e0]⟩
  obtain ⟨w0, hw0S, hw0_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_isMaxOn
    hS_ne hG_cont.continuousOn
  set A : ℝ := gauge (K : Set E) (G_of g w0)
  have hA_bound : ∀ v : EuclideanSpace ℝ (Fin k), gauge (K : Set E) (G_of g v) ≤ A * ‖v‖ :=
    fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have huS : (‖v‖⁻¹ • v) ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hmax : gauge (K : Set E) (G_of g (‖v‖⁻¹ • v)) ≤ A := hw0_max huS
      rw [map_smul, gauge_smul_of_nonneg (inv_nonneg.mpr hv_pos.le), smul_eq_mul] at hmax
      have := mul_le_mul_of_nonneg_right hmax hv_pos.le
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at this
  have hcover_dist : ∀ w ∈ S, ∃ z ∈ N, ‖w - z‖ ≤ δ := fun w hw => by
    obtain ⟨z, hzN, hdz⟩ := hNcov hw
    refine ⟨z, hNfin.mem_toFinset.mpr hzN, ?_⟩
    rw [← dist_eq_norm]
    exact (edist_le_coe.mp hdz)
  -- Upper bound on `A`: `A ≤ ((1 + δ) / (1 - δ)) * M`.
  have hA_le : A ≤ ((1 + δ) / (1 - δ)) * M := by
    obtain ⟨z0, hz0N, hz0_dist⟩ := hcover_dist w0 hw0S
    have htri : A ≤ gauge (K : Set E) (G_of g z0) + gauge (K : Set E) (G_of g (w0 - z0)) := by
      have h := gauge_add_le K.convex habs (G_of g z0) (G_of g (w0 - z0))
      rw [← map_add, add_sub_cancel] at h
      exact h
    have hz0_hi : gauge (K : Set E) (G_of g z0) ≤ (1 + δ) * M := by
      linarith [(abs_lt.mp (hnet_good z0 hz0N)).2]
    have hdiff_le : gauge (K : Set E) (G_of g (w0 - z0)) ≤ A * δ :=
      (hA_bound (w0 - z0)).trans (mul_le_mul_of_nonneg_left hz0_dist (gauge_nonneg _))
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1 : (1 - δ) * A ≤ (1 + δ) * M := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1δ_pos]
    linarith
  -- Lower bound on the entire sphere `S`: `((1 - 3 δ) / (1 - δ)) * M ≤ gauge K (G_of g w)`.
  set r : ℝ := ((1 - 3 * δ) / (1 - δ)) * M
  have hr_pos : 0 < r := by
    have h1 : 0 < 1 - 3 * δ := by linarith
    have h2 : 0 < 1 - δ := by linarith
    positivity
  have hS_lo : ∀ w ∈ S, r ≤ gauge (K : Set E) (G_of g w) := fun w hw => by
    obtain ⟨z, hzN, hz_dist⟩ := hcover_dist w hw
    have htri : gauge (K : Set E) (G_of g z) ≤
        gauge (K : Set E) (G_of g w) + gauge (K : Set E) (G_of g (z - w)) := by
      have h := gauge_add_le K.convex habs (G_of g w) (G_of g (z - w))
      rw [← map_add, add_sub_cancel] at h
      exact h
    have hz_lo : (1 - δ) * M ≤ gauge (K : Set E) (G_of g z) := by
      linarith [(abs_lt.mp (hnet_good z hzN)).1]
    have hdiff_le : gauge (K : Set E) (G_of g (z - w)) ≤ A * δ := by
      have hzw : ‖z - w‖ ≤ δ := by rwa [norm_sub_rev]
      exact (hA_bound (z - w)).trans (mul_le_mul_of_nonneg_left hzw (gauge_nonneg _))
    have hAδ : A * δ ≤ (((1 + δ) / (1 - δ)) * M) * δ :=
      mul_le_mul_of_nonneg_right hA_le hδ_pos.le
    have halg : (1 - δ) * M - (((1 + δ) / (1 - δ)) * M) * δ = r := by
      dsimp only [r]
      have h1δ : 1 - δ ≠ 0 := by linarith
      field_simp [h1δ]; ring
    linarith
  -- Ratio bound: `A ≤ (1 + ε) * r` for `δ = ε / 8` and `0 < ε < 1`.
  have hratio : A ≤ (1 + ε) * r := by
    refine hA_le.trans ?_
    dsimp only [r]
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hcoeff : (1 + δ) / (1 - δ) ≤ (1 + ε) * ((1 - 3 * δ) / (1 - δ)) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h1δ_pos]
      dsimp only [δ]
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoeff hM_pos.le
    simpa [mul_assoc] using this
  -- Step 4: Scale `G_of g` by `r⁻¹` so `‖w‖ ≤ gauge K (G' w) ≤ (1 + ε) * ‖w‖` for all `w`.
  let G' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E := r⁻¹ • G_of g
  have hG'_bounds : ∀ w : EuclideanSpace ℝ (Fin k),
      ‖w‖ ≤ gauge (K : Set E) (G' w) ∧ gauge (K : Set E) (G' w) ≤ (1 + ε) * ‖w‖ := fun w => by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set u : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w
      have huS : u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
      have hscale : gauge (K : Set E) (G' w) = (‖w‖ / r) * gauge (K : Set E) (G_of g u) := by
        have h1 : G' w = (‖w‖ / r) • G_of g u := by
          dsimp only [G', u]
          rw [LinearMap.smul_apply, map_smul, smul_smul]
          congr 1; field_simp [hr_pos.ne', hw_pos.ne']
        rw [h1, gauge_smul_of_nonneg (div_nonneg hw_pos.le hr_pos.le), smul_eq_mul]
      rw [hscale]
      constructor
      · calc
          ‖w‖ = (‖w‖ / r) * r := by field_simp [hr_pos.ne']
          _ ≤ (‖w‖ / r) * gauge (K : Set E) (G_of g u) :=
              mul_le_mul_of_nonneg_left (hS_lo u huS) (div_nonneg hw_pos.le hr_pos.le)
      · calc
          (‖w‖ / r) * gauge (K : Set E) (G_of g u)
            ≤ (‖w‖ / r) * A :=
              mul_le_mul_of_nonneg_left (hw0_max huS) (div_nonneg hw_pos.le hr_pos.le)
          _ ≤ (‖w‖ / r) * ((1 + ε) * r) :=
              mul_le_mul_of_nonneg_left hratio (div_nonneg hw_pos.le hr_pos.le)
          _ = (1 + ε) * ‖w‖ := by field_simp [hr_pos.ne']
  have hG'_inj : Function.Injective G' := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hlo := (hG'_bounds w).1
    rw [hw, gauge_zero] at hlo
    exact norm_le_zero_iff.mp hlo
  let F : Submodule ℝ E := LinearMap.range G'
  let T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F := LinearEquiv.ofInjective G' hG'_inj
  refine ⟨F, T, ?_, fun w => ?_⟩
  · rw [← T.finrank_eq, finrank_euclideanSpace_fin]
  · exact hG'_bounds w

/-- **Dvoretzky's Theorem (Ball, Lecture 9):**
for every origin-symmetric convex body `K : ConvexBody E` with `0 ∈ interior K` in a
finite-dimensional real inner product space `E` of dimension `d ≥ 2`, every `ε ∈ (0, 1)`, and
every target dimension `k : ℕ` satisfying
$$8192\,k\,\log(48 / \varepsilon) \le \varepsilon^2 \log d,$$
there exists a `k`-dimensional subspace `F : Submodule ℝ E` and a linear equivalence
`T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F` such that:
1. For every `w : EuclideanSpace ℝ (Fin k)`, `‖w‖ ≤ gauge K (T w) ≤ (1 + ε) * ‖w‖`;
2. Equivalently, letting `E_F := (F.subtype.comp T.toLinearMap) '' closedBall 0 1` be the
   corresponding `k`-dimensional ellipsoid inside `F`,
   $$(1 + \varepsilon)^{-1} E_F \subseteq K \cap F \subseteq E_F.$$ -/
theorem dvoretzky_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (hd2 : 2 ≤ Module.finrank ℝ E)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hk_bd : (8192 : ℝ) * (k : ℝ) * Real.log (48 / ε) ≤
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
      have hTwF : (1 + ε)⁻¹ • ((T w : F) : E) ∈ (F : Set E) := F.smul_mem _ (T w).2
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
      -- Since `K` is closed convex with `0 ∈ interior K`, `gauge K y ≤ 1 → y ∈ K`.
      have hmemK : ∀ y : E, gauge (K : Set E) y ≤ 1 → y ∈ (K : Set E) := fun y hy => by
        have hnhds : (K : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
        have htend : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) • y) atTop (𝓝 y) := by
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have heq : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ =>
              1 - ((n : ℝ) + 1)⁻¹ := by
              ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
            rw [heq]; simpa using tendsto_const_nhds.sub hinv
          simpa [one_smul] using h1.smul_const y
        refine K.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n => ?_)
        have hlt1 : gauge (K : Set E) (((n : ℝ) / ((n : ℝ) + 1)) • y) < 1 := by
          rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul]
          have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          calc
            (n : ℝ) / ((n : ℝ) + 1) * gauge (K : Set E) y
              ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hy (by positivity)
            _ < 1 := by linarith
        exact interior_subset ((gauge_lt_one_iff_mem_interior K.convex hnhds).mp hlt1)
      exact hmemK _ hg_le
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
  -- Main case `k ≥ 1`: install Borel structure, transform `K` to John's position, and apply Milman.
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨S, hJ⟩ := exists_linearEquiv_isJohnPosition_of_isOriginSymmetric K hsym h0
  let KJ : ConvexBody E := mapLinear S.toLinearMap.toContinuousLinearMap K
  have hKJ_coe : (KJ : Set E) = S '' (K : Set E) := by simp [KJ]
  have hKJ_sym : IsOriginSymmetric (KJ : Set E) := by
    rw [hKJ_coe]; exact isOriginSymmetric_linearMap_image S.toLinearMap hsym
  have hKJ_J : IsJohnPosition (KJ : Set E) := hKJ_coe ▸ hJ
  have hM_ge := john_position_gaussian_gauge_lower_bound KJ hKJ_sym hKJ_J hd2
  have hk_milman : (512 : ℝ) * (k : ℝ) * Real.log (48 / ε) ≤
      (ε * ∫ x : E, gauge (KJ : Set E) x ∂stdGaussian E) ^ 2 := by
    have hlogd_nn : 0 ≤ Real.log (Module.finrank ℝ E : ℝ) := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd2
      exact Real.log_nonneg (by linarith)
    have hM_sq : (1 / 16 : ℝ) * Real.log (Module.finrank ℝ E : ℝ) ≤
        (∫ x : E, gauge (KJ : Set E) x ∂stdGaussian E) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_ge 2
      rw [mul_pow, Real.sq_sqrt hlogd_nn] at h1
      linarith
    have hεM : (1 / 16 : ℝ) * (ε ^ 2 * Real.log (Module.finrank ℝ E : ℝ)) ≤
        (ε * ∫ x : E, gauge (KJ : Set E) x ∂stdGaussian E) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg ε]
    linarith
  obtain ⟨FJ, TJ, hFJ_dim, hTJ_bounds⟩ :=
    milman_gaussian_dvoretzky KJ hKJ_sym hKJ_J.1 hε0 hε1 hk1 hk_milman
  -- Pull back `(FJ, TJ)` via `S.symm`.
  let F : Submodule ℝ E := FJ.map S.symm.toLinearMap
  let eF : FJ ≃ₗ[ℝ] F := S.symm.submoduleMap FJ
  let T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F := TJ.trans eF
  have hgauge_pull : ∀ x : E, gauge (KJ : Set E) (S x) = gauge (K : Set E) x := fun x => by
    have heq : {r : ℝ | 0 < r ∧ S x ∈ r • (KJ : Set E)} =
      {r : ℝ | 0 < r ∧ x ∈ r • (K : Set E)} := by
      ext r
      simp only [mem_ofPred_eq, hKJ_coe, mem_smul_set, mem_image, and_congr_right_iff]
      intro _
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
        refine ⟨y, hy, S.injective ?_⟩
        rw [map_smul, hyx]
      · rintro ⟨y, hy, hyx⟩
        exact ⟨S y, ⟨y, hy, rfl⟩, by rw [← map_smul, hyx]⟩
    change sInf {r : ℝ | 0 < r ∧ S x ∈ r • (KJ : Set E)} =
      sInf {r : ℝ | 0 < r ∧ x ∈ r • (K : Set E)}
    rw [heq]
  have hT_bounds : ∀ w : EuclideanSpace ℝ (Fin k),
      ‖w‖ ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ (1 + ε) * ‖w‖ := fun w => by
    have hST : S (T w : E) = (TJ w : E) := by
      change S (S.symm (TJ w : E)) = (TJ w : E)
      exact S.apply_symm_apply _
    rw [← hgauge_pull (T w : E), hST]
    exact hTJ_bounds w
  refine ⟨F, T, ?_, hT_bounds, hgeom F T hT_bounds⟩
  rw [← T.finrank_eq, finrank_euclideanSpace_fin]

end Dvoretzky

end

end ConvexGeom
