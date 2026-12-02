/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Volume.DirectionalSteiner

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Heat Kernel, Heat Flow, and Divergence Integration by Parts

This module develops the Euclidean heat semigroup `(P_t g)(y) = ∫ g(z) G_t(y - z) dz` on an
arbitrary finite-dimensional real inner product space `V`, together with the 1D divergence
integration-by-parts lemma along a unit direction.

## Main definitions

* `ConvexGeom.heatKernel`: Euclidean heat kernel
  $G_t(y) = (2\pi t)^{-d/2} \exp(-\|y\|^2 / (2t))$.
* `ConvexGeom.heatFlow`: heat-flow convolution $(P_t g)(y) = \int_V g(z) G_t(y - z)\,dz$.
* `ConvexGeom.heatFlowGrad`: spatial gradient $\nabla (P_t g)(y)$.
* `ConvexGeom.heatFlowLap`: spatial Laplacian $\Delta (P_t g)(y)$.
* `ConvexGeom.heatFlowDirDeriv2`: second directional derivative $\partial_e^2 (P_t g)(y)$.

## Main statements

* `ConvexGeom.integral_heatKernel`: `∫ y, heatKernel t y = 1`.
* `ConvexGeom.hasDerivAt_heatFlow_time`: heat equation `∂_t (P_t g) = (1 / 2) * Δ (P_t g)`.
* `ConvexGeom.hasDerivAt_heatFlow_dir`, `ConvexGeom.hasDerivAt_heatFlowGrad_inner_dir`:
  first and second spatial directional derivatives of `P_t g`.
* `ConvexGeom.tendsto_heatFlow_zero`: `P_t g y → g y` as `t → 0⁺`.
* `ConvexGeom.integral_directional_deriv_eq_zero`: 1D divergence theorem along a unit vector.

## References

* [E. A. Carlen, E. H. Lieb, and M. Loss, *A sharp analog of Young's inequality on `S^N` and
  related entropy inequalities*][carlenliebloss2004].
* [J. Bennett, A. Carbery, M. Christ, and T. Tao, *The Brascamp–Lieb inequalities: finiteness,
  structure and extremals*][bcct2008].
-/

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Gaussian Decay and Heat Kernel -/

section HeatFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Euclidean heat kernel on `V` at time `t > 0`:
`G_t(y) = (2 * π * t) ^ (-dim V / 2) * exp (-‖y‖^2 / (2 * t))`. -/
@[expose]
noncomputable def heatKernel (t : ℝ) (y : V) : ℝ :=
  (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / (2 * t))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (y : V) : 0 < heatKernel t y := by
  unfold heatKernel; positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (y : V) : 0 ≤ heatKernel t y :=
  (heatKernel_pos ht y).le

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_le {t : ℝ} (ht : 0 < t) (y : V) :
    heatKernel t y ≤ (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
  unfold heatKernel
  have hexp : Real.exp (-(‖y‖ ^ 2) / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity :
    (0 : ℝ) ≤ (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_heatKernel {t : ℝ} : Continuous (heatKernel t : V → ℝ) := by
  unfold heatKernel; fun_prop

/-- Integrability of `stdGaussianDensity` on `V`. -/
lemma integrable_stdGaussianDensity :
    Integrable (stdGaussianDensity : V → ℝ) volume := by
  refine ⟨continuous_stdGaussianDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => stdGaussianDensity_nonneg x),
    lintegral_stdGaussianDensity_eq_one]
  exact ENNReal.one_lt_top

/-- Bochner integral of `stdGaussianDensity` on `V` equals `1`. -/
lemma integral_stdGaussianDensity_eq_one :
    ∫ z : V, stdGaussianDensity z = 1 := by
  have h1 : ENNReal.ofReal (∫ z : V, stdGaussianDensity z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_stdGaussianDensity
      (ae_of_all _ fun z => stdGaussianDensity_nonneg z)]
    exact lintegral_stdGaussianDensity_eq_one
  rwa [← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => stdGaussianDensity_nonneg z)
      zero_le_one] at h1

/-- Integrability of `exp (-a * ‖x‖^2)` on `V` for any `a > 0`. -/
lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  set s : ℝ := Real.sqrt (2 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 / 2 = a := by rw [Real.sq_sqrt (by positivity)]; ring
  let c₀ : ℝ := (2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2)
  have hcomp : Integrable (fun x : V => stdGaussianDensity (s • x)) volume :=
    integrable_stdGaussianDensity.comp_smul hs_pos.ne'
  have heq : (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) =
      fun x : V => c₀ * stdGaussianDensity (s • x) := by
    ext x
    unfold stdGaussianDensity c₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, ← mul_assoc,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hexp : (Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
    congr 1
    have h1 : -(s ^ 2 * ‖x‖ ^ 2) / 2 = -(s ^ 2 / 2) * ‖x‖ ^ 2 := by ring
    rw [h1, hs_sq]
  rw [heq]
  exact hcomp.const_mul c₀

/-- Integrability of `(1 + ‖x‖^2) * exp (-a * ‖x‖^2)` on `V` for any `a > 0`. -/
lemma integrable_one_add_norm_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => (1 + ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hbase : Integrable (fun x : V => (1 + 2 / a) * Real.exp (-(a / 2) * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (half_pos ha)).const_mul (1 + 2 / a)
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp_ge : 1 + (a / 2) * ‖x‖ ^ 2 ≤ Real.exp ((a / 2) * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * ‖x‖ ^ 2)]
  have hpoly : 1 + ‖x‖ ^ 2 ≤ (1 + 2 / a) * (1 + (a / 2) * ‖x‖ ^ 2) := by
    have hmul : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
    have hnn : 0 ≤ (a / 2) * ‖x‖ ^ 2 := by positivity
    have h2nn : 0 ≤ 2 / a := by positivity
    nlinarith
  have hle1 : 1 + ‖x‖ ^ 2 ≤ (1 + 2 / a) * Real.exp ((a / 2) * ‖x‖ ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  calc
    (1 + ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2)
        ≤ ((1 + 2 / a) * Real.exp ((a / 2) * ‖x‖ ^ 2)) * Real.exp (-a * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = (1 + 2 / a) * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The heat kernel integrates to `1` for every `t > 0`. -/
lemma integral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ y : V, heatKernel t y = 1 := by
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hrew : ∀ y : V, heatKernel t y =
      s ^ (-(Module.finrank ℝ V : ℝ)) * stdGaussianDensity (s⁻¹ • y) := fun y => by
    unfold heatKernel stdGaussianDensity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow, inv_pow, hs_sq,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le]
    have htpow : t ^ (-(Module.finrank ℝ V : ℝ) / 2) = s ^ (-(Module.finrank ℝ V : ℝ)) := by
      rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      congr 1; push_cast; ring
    rw [htpow, show -(t⁻¹ * ‖y‖ ^ 2) / 2 = -(‖y‖ ^ 2) / (2 * t) by field_simp [ht.ne']]; ring
  simp_rw [hrew, integral_const_mul]
  have hcomp : ∫ y : V, stdGaussianDensity (s⁻¹ • y) =
      s ^ Module.finrank ℝ V * ∫ z : V, stdGaussianDensity z := by
    rw [Measure.integral_comp_inv_smul volume (stdGaussianDensity : V → ℝ) s, smul_eq_mul,
      abs_of_pos (pow_pos hs_pos _)]
  rw [hcomp, integral_stdGaussianDensity_eq_one, mul_one, ← Real.rpow_natCast s,
    ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Time derivative of the heat kernel `s ↦ heatKernel s w` at `t > 0`. -/
lemma hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (w : V) :
    HasDerivAt (fun s : ℝ => heatKernel s w)
      ((‖w‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)) * heatKernel t w) t := by
  unfold heatKernel
  set a : ℝ := -(Module.finrank ℝ V : ℝ) / 2
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ a)
      (a * (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (Real.hasDerivAt_rpow_const (Or.inl (by positivity : (2 * Real.pi * t) ≠ 0))).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(‖w‖ ^ 2) / (2 * s)))
      (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2))) t := by
    have harg : HasDerivAt (fun s : ℝ => -(‖w‖ ^ 2) / (2 * s)) (‖w‖ ^ 2 / (2 * t ^ 2)) t := by
      have hrew : (fun s : ℝ => -(‖w‖ ^ 2) / (2 * s)) = fun s : ℝ => (-(‖w‖ ^ 2) / 2) * s⁻¹ := by
        ext s; ring
      rw [hrew]
      convert (hasDerivAt_inv ht.ne').const_mul (-(‖w‖ ^ 2) / 2) using 1
      ring
    simpa [mul_comm] using harg.exp
  convert h1.mul h2 using 1
  have hpow : (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi) = (2 * Real.pi * t) ^ a / t := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2 * Real.pi * t), Real.rpow_one]
    field_simp [Real.pi_ne_zero, ht.ne']
  symm
  calc
    a * (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)))
      = a * ((2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi)) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)) := by
          ring
    _ = a * ((2 * Real.pi * t) ^ a / t) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)) := by
          rw [hpow]
    _ = (‖w‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)) *
          ((2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t))) := by
          dsimp only [a]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- First directional derivative of `s ↦ heatKernel t (w + s • e)` at `s = 0`. -/
lemma hasDerivAt_heatKernel_dir {t : ℝ} (ht : 0 < t) (w e : V) :
    HasDerivAt (fun s : ℝ => heatKernel t (w + s • e))
      ((-(⟪w, e⟫ / t)) * heatKernel t w) 0 := by
  unfold heatKernel
  have hnorm : HasDerivAt (fun s : ℝ => ‖w + s • e‖ ^ 2) (2 * ⟪w, e⟫) 0 := by
    have hrew : (fun s : ℝ => ‖w + s • e‖ ^ 2) =
        fun s : ℝ => ‖w‖ ^ 2 + (2 * ⟪w, e⟫) * s + ‖e‖ ^ 2 * s ^ 2 := by
      ext s
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hrew]
    have h1 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + (2 * ⟪w, e⟫) * s) (2 * ⟪w, e⟫) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪w, e⟫)).const_add (‖w‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => ‖e‖ ^ 2 * s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖e‖ ^ 2))
    simpa using h1.fun_add h2
  have harg : HasDerivAt (fun s : ℝ => -(‖w + s • e‖ ^ 2) / (2 * t)) (-(⟪w, e⟫ / t)) 0 := by
    convert (hnorm.neg).div_const (2 * t) using 1
    field_simp [ht.ne']
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(‖w + s • e‖ ^ 2) / (2 * t)))
      (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (-(⟪w, e⟫ / t))) 0 := by
    simpa using harg.exp
  convert hexp.const_mul ((2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)) using 1
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Second directional derivative of `heatKernel t` along `e` at `s = 0`. -/
lemma hasDerivAt_heatKernel_dir_second {t : ℝ} (ht : 0 < t) (w e : V) :
    HasDerivAt (fun s : ℝ => (-(⟪w + s • e, e⟫ / t)) * heatKernel t (w + s • e))
      ((⟪w, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t w) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => -(⟪w + s • e, e⟫ / t)) (-(‖e‖ ^ 2 / t)) 0 := by
    have hrew : (fun s : ℝ => -(⟪w + s • e, e⟫ / t)) =
        fun s : ℝ => -(⟪w, e⟫ / t) + (-(‖e‖ ^ 2 / t)) * s := by
      ext s
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    rw [hrew]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(‖e‖ ^ 2 / t))).const_add (-(⟪w, e⟫ / t))
  convert hlin.mul (hasDerivAt_heatKernel_dir ht w e) using 1
  simp only [zero_smul, add_zero]
  ring

/-! ### 2. Heat Flow, Derivatives, Bounds, and Regularity -/

/-- Heat flow `(P_t g)(y) = ∫ g(z) G_t(y - z) dz`. -/
@[expose]
noncomputable def heatFlow (g : V → ℝ) (t : ℝ) (y : V) : ℝ :=
  ∫ z : V, g z * heatKernel t (y - z)

/-- Spatial gradient vector of `heatFlow g t` at `y`. -/
@[expose]
noncomputable def heatFlowGrad (g : V → ℝ) (t : ℝ) (y : V) : V :=
  ∫ z : V, (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))

/-- Spatial Laplacian of `heatFlow g t` at `y`. -/
@[expose]
noncomputable def heatFlowLap (g : V → ℝ) (t : ℝ) (y : V) : ℝ :=
  ∫ z : V, g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) * heatKernel t (y - z))

/-- Second spatial directional derivative `∂_e² (heatFlow g t)` at `y`. -/
@[expose]
noncomputable def heatFlowDirDeriv2 (g : V → ℝ) (t : ℝ) (y e : V) : ℝ :=
  ∫ z : V, g z * ((⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y - z))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma exists_support_radius {g : V → ℝ} (hg_supp : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, g z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨r, hr⟩ := hg_supp.isBounded.subset_closedBall (0 : V)
  refine ⟨max r 0, le_max_right r 0, fun z hz => ?_⟩
  have hmem : z ∈ closedBall (0 : V) r := hr (subset_tsupport g hz)
  rw [mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left r 0)

/-- Strictly positive heat flow for continuous compactly supported `g ≥ 0` with `∫ g > 0`. -/
lemma heatFlow_pos {g : V → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_int_pos : 0 < ∫ z, g z) {t : ℝ} (ht : 0 < t) (y : V) :
    0 < heatFlow g t y := by
  have hg_nz : ∃ z₀ : V, g z₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h0 : ∫ z : V, g z = 0 := by simp [hnot]
    linarith
  obtain ⟨z₀, hz₀⟩ := hg_nz
  have hcont : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
    hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport hg_supp.mul_right)
    (fun z => mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
    (mul_ne_zero hz₀ (heatKernel_pos ht _).ne')

lemma heatFlow_nonneg {g : V → ℝ} (hg_nn : ∀ z, 0 ≤ g z) {t : ℝ} (ht : 0 < t) (y : V) :
    0 ≤ heatFlow g t y :=
  integral_nonneg fun z => mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)

/-- Pointwise upper bound on `heatFlow g t y` for `g` supported in `closedBall 0 R` and
`t ∈ [t₀, t₁]`. -/
lemma heatFlow_le_gaussian {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R)
    {t₀ t₁ t : ℝ} (ht₀ : 0 < t₀) (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₁) (y : V) :
    heatFlow g t y ≤
      ((∫ z, g z) * (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (R ^ 2 / (2 * t₀))) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁)) := by
  have ht : 0 < t := ht₀.trans_le ht_lo
  have ht₁ : 0 < t₁ := ht.trans_le ht_hi
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  set C₀ : ℝ := (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * t₀)) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁))
  have hpt : ∀ z : V, g z * heatKernel t (y - z) ≤ g z * C₀ := fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hzR : ‖z‖ ≤ R := hR z hgz
      have hsq_tri : ‖y‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * R ^ 2 := by
        have h1 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
        nlinarith [sq_nonneg (‖y - z‖ - R), norm_nonneg y, norm_nonneg (y - z)]
      have hexp_le : -(‖y - z‖ ^ 2) / (2 * t) ≤ R ^ 2 / (2 * t₀) + -(‖y‖ ^ 2) / (4 * t₁) := by
        have h1 : -(‖y - z‖ ^ 2) / (2 * t) ≤ (R ^ 2 - ‖y‖ ^ 2 / 2) / (2 * t) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : R ^ 2 / (2 * t) ≤ R ^ 2 / (2 * t₀) :=
          div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
        have h3 : ‖y‖ ^ 2 / (4 * t₁) ≤ ‖y‖ ^ 2 / (4 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hsplit : (R ^ 2 - ‖y‖ ^ 2 / 2) / (2 * t) = R ^ 2 / (2 * t) - ‖y‖ ^ 2 / (4 * t) := by
          ring
        have hneg : -(‖y‖ ^ 2) / (4 * t₁) = -(‖y‖ ^ 2 / (4 * t₁)) := neg_div _ _
        linarith
      have hpref_le : (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) ≤
          (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
          (by have : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _; linarith)
      have hkern : heatKernel t (y - z) ≤ C₀ := by
        unfold heatKernel; dsimp only [C₀]
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul hpref_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left hkern (hg_nn z)
  have hint1 : Integrable (fun z : V => g z * heatKernel t (y - z)) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  calc
    heatFlow g t y ≤ ∫ z : V, g z * C₀ := integral_mono hint1 (hg_int.mul_const C₀) hpt
    _ = (∫ z, g z) * C₀ := integral_mul_const C₀ g
    _ = ((∫ z, g z) * (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
          Real.exp (R ^ 2 / (2 * t₀))) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁)) := by
          dsimp only [C₀]; ring

/-- Norm bound on `heatFlowGrad`: `‖∇ u(t, y)‖ ≤ ((‖y‖ + R) / t) * u(t, y)`. -/
lemma norm_heatFlowGrad_le {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (y : V) :
    ‖heatFlowGrad g t y‖ ≤ ((‖y‖ + R) / t) * heatFlow g t y := by
  have hcont_u : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
    hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
  have hint_u : Integrable (fun z : V => g z * heatKernel t (y - z)) volume :=
    hcont_u.integrable_of_hasCompactSupport hg_supp.mul_right
  have hpt : ∀ z : V, ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖ ≤
      ((‖y‖ + R) / t) * (g z * heatKernel t (y - z)) := fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hdist : ‖y - z‖ ≤ ‖y‖ + R := by linarith [norm_sub_le y z, hR z hgz]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)),
        abs_neg, abs_of_pos (one_div_pos.mpr ht),
        show g z * heatKernel t (y - z) * (1 / t * ‖y - z‖) =
          (‖y - z‖ / t) * (g z * heatKernel t (y - z)) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist ht.le)
        (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
  have hint_g : Integrable (fun z : V =>
      ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖) volume :=
    ((hcont_u.smul (continuous_const.smul (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport hg_supp.mul_right.smul_right).norm
  calc
    ‖heatFlowGrad g t y‖
        ≤ ∫ z : V, ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, ((‖y‖ + R) / t) * (g z * heatKernel t (y - z)) :=
          integral_mono hint_g (hint_u.const_mul _) hpt
    _ = ((‖y‖ + R) / t) * heatFlow g t y := integral_const_mul _ _

/-- Absolute value bound on `heatFlowLap`:
`|Δ u(t, y)| ≤ ((‖y‖ + R)^2 / t^2 + dim V / t) * u(t, y)`. -/
lemma abs_heatFlowLap_le {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (y : V) :
    |heatFlowLap g t y| ≤
      ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * heatFlow g t y := by
  have hint_u : Integrable (fun z : V => g z * heatKernel t (y - z)) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hpt : ∀ z : V,
      ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) * heatKernel t (y - z))‖ ≤
        ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * (g z * heatKernel t (y - z)) :=
    fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hdist : ‖y - z‖ ≤ ‖y‖ + R := by linarith [norm_sub_le y z, hR z hgz]
      have habs : |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| ≤
          (‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
        calc
          |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t|
              ≤ |‖y - z‖ ^ 2 / t ^ 2| + |(Module.finrank ℝ V : ℝ) / t| := abs_sub _ _
          _ = ‖y - z‖ ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ (‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
        abs_of_nonneg (heatKernel_nonneg ht _),
        show g z * (|‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| *
          heatKernel t (y - z)) =
          |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| * (g z * heatKernel t (y - z))
          by ring]
      exact mul_le_mul_of_nonneg_right habs (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
  have hint_l : Integrable (fun z : V =>
      ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) *
        heatKernel t (y - z))‖) volume :=
    ((hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).mul
        ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))))
      |>.integrable_of_hasCompactSupport hg_supp.mul_right).norm
  calc
    |heatFlowLap g t y| = ‖heatFlowLap g t y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : V, ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) *
          heatKernel t (y - z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) *
          (g z * heatKernel t (y - z)) := integral_mono hint_l (hint_u.const_mul _) hpt
    _ = ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * heatFlow g t y :=
          integral_const_mul _ _

/-- Absolute value bound on `heatFlowDirDeriv2`:
`|∂_e² u(t, y)| ≤ (((‖y‖ + R) * ‖e‖)^2 / t^2 + ‖e‖^2 / t) * u(t, y)`. -/
lemma abs_heatFlowDirDeriv2_le {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (y e : V) :
    |heatFlowDirDeriv2 g t y e| ≤
      (((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * heatFlow g t y := by
  have hint_u : Integrable (fun z : V => g z * heatKernel t (y - z)) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hpt : ∀ z : V,
      ‖g z * ((⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y - z))‖ ≤
        (((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * (g z * heatKernel t (y - z)) := fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hdist : ‖y - z‖ ≤ ‖y‖ + R := by linarith [norm_sub_le y z, hR z hgz]
      have hinner_sq : ⟪y - z, e⟫ ^ 2 ≤ ((‖y‖ + R) * ‖e‖) ^ 2 := by
        have h1 : |⟪y - z, e⟫| ≤ (‖y‖ + R) * ‖e‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have habs : |⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| ≤
          ((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
        calc
          |⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t|
              ≤ |⟪y - z, e⟫ ^ 2 / t ^ 2| + |‖e‖ ^ 2 / t| := abs_sub _ _
          _ = ⟪y - z, e⟫ ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ ((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
        abs_of_nonneg (heatKernel_nonneg ht _),
        show g z * (|⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| * heatKernel t (y - z)) =
          |⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| * (g z * heatKernel t (y - z)) by ring]
      exact mul_le_mul_of_nonneg_right habs (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
  have hint_s : Integrable (fun z : V =>
      ‖g z * ((⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y - z))‖) volume :=
    ((hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t).mul
        ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))))
      |>.integrable_of_hasCompactSupport hg_supp.mul_right).norm
  calc
    |heatFlowDirDeriv2 g t y e| = ‖heatFlowDirDeriv2 g t y e‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : V, ‖g z * ((⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y - z))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, (((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) *
          (g z * heatKernel t (y - z)) := integral_mono hint_s (hint_u.const_mul _) hpt
    _ = (((‖y‖ + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * heatFlow g t y := integral_const_mul _ _

/-- **Heat Equation for `heatFlow g`:** for continuous compactly supported `g ≥ 0` and `t > 0`,
`∂_t (heatFlow g t y) = (1 / 2) * heatFlowLap g t y`. -/
lemma hasDerivAt_heatFlow_time {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y : V) :
    HasDerivAt (fun s : ℝ => heatFlow g s y) ((1 / 2) * heatFlowLap g t y) t := by
  obtain ⟨R', hR'_nn, hR'⟩ := exists_support_radius hg_supp
  set t₀ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  set C_k : ℝ := (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := ((‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀)) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hbound_int : Integrable bound volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_b
  let F : ℝ → V → ℝ := fun s z => g z * heatKernel s (y - z)
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)) * heatKernel s (y - z))
  have hs_mem : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds (half_lt_self ht)
  have hmeas_F : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((continuous_heatKernel (t := s)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint_F : Integrable (F t) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' t) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ‖y - z‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)).mul
        ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))))
      |>.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ Ioi t₀, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs_pos : 0 < s := ht₀.trans hs
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hdist : ‖y - z‖ ≤ ‖y‖ + R' := by linarith [norm_sub_le y z, hR' z hgz]
        have hkern_le : heatKernel s (y - z) ≤ C_k :=
          (heatKernel_le hs_pos (y - z)).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hs.le])
              (by have : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _; linarith))
        have hcoeff : |‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)| ≤
            (‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀) := by
          calc
            |‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)|
                ≤ |‖y - z‖ ^ 2 / (2 * s ^ 2)| + |(Module.finrank ℝ V : ℝ) / (2 * s)| := abs_sub _ _
            _ = ‖y - z‖ ^ 2 / (2 * s ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * s) := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ (‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀) := by
                  have hlt : t₀ ≤ s := hs.le; gcongr
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg hs_pos _)]
        have hprod := mul_le_mul hcoeff hkern_le (heatKernel_nonneg hs_pos _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ Ioi t₀, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s hs =>
      (hasDerivAt_heatKernel_time (ht₀.trans hs) (y - z)).const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  have hrew : ∫ z : V, F' t z = (1 / 2) * heatFlowLap g t y := by
    unfold heatFlowLap
    rw [← integral_const_mul]
    congr 1; ext z; dsimp only [F']; ring
  rwa [hrew] at hres

/-- First directional derivative of `heatFlow g t` along `e : V` at `s = 0`. -/
lemma hasDerivAt_heatFlow_dir {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y e : V) :
    HasDerivAt (fun s : ℝ => heatFlow g t (y + s • e)) ⟪heatFlowGrad g t y, e⟫ 0 := by
  obtain ⟨R', _, hR'⟩ := exists_support_radius hg_supp
  set C_k : ℝ := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := ((‖y‖ + ‖e‖ + R') * ‖e‖ / t) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hbound_int : Integrable bound volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_b
  let F : ℝ → V → ℝ := fun s z => g z * heatKernel t (y + s • e - z)
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
  have hs_mem : ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 zero_lt_one
  have hmeas_F : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint_F : Integrable (F 0) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' 0) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + (0 : ℝ) • e - z, e⟫ / t)).mul
      ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))))
      |>.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs1 : |s| ≤ 1 := (by simpa [mem_ball, Real.dist_eq] using hs : |s| < 1).le
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hdist : ‖y + s • e - z‖ ≤ ‖y‖ + ‖e‖ + R' := by
          have h1 : ‖y + s • e - z‖ ≤ ‖y‖ + ‖s • e‖ + ‖z‖ := by
            linarith [norm_sub_le (y + s • e) z, norm_add_le y (s • e)]
          rw [norm_smul, Real.norm_eq_abs] at h1
          have hse : |s| * ‖e‖ ≤ ‖e‖ := by nlinarith [norm_nonneg e]
          linarith [hR' z hgz]
        have hinner_le : |⟪y + s • e - z, e⟫| ≤ (‖y‖ + ‖e‖ + R') * ‖e‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos ht,
          abs_of_nonneg (hg_nn z), abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod := mul_le_mul (div_le_div_of_nonneg_right hinner_le ht.le)
          (heatKernel_le ht (y + s • e - z)) (heatKernel_nonneg ht _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s _ => by
      have hshift : (fun u : ℝ => heatKernel t (y + u • e - z)) =
          fun u : ℝ => heatKernel t ((y + s • e - z) + (u - s) • e) := by
        ext u; congr 1; rw [sub_smul]; abel
      have hk0 : HasDerivAt (fun v : ℝ => heatKernel t ((y + s • e - z) + v • e))
          ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
          ((fun u : ℝ => u - s) s) := by
        simpa only [sub_self] using hasDerivAt_heatKernel_dir ht (y + s • e - z) e
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s hk0
        ((hasDerivAt_id' s).sub_const s)
      simp only [Function.comp_def, mul_one] at h0
      rw [← hshift] at h0
      exact h0.const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  have hint_g : Integrable (fun z : V =>
      (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))) volume :=
    ((hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).smul
        (continuous_const.smul (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport hg_supp.mul_right.smul_right
  have hrew : ∫ z : V, F' 0 z = ⟪heatFlowGrad g t y, e⟫ := by
    unfold heatFlowGrad
    have hcomm : ⟪∫ z : V, (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z)), e⟫ =
        ∫ z : V, ⟪(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z)), e⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ e).integral_comp_comm hint_g).symm
    rw [hcomm]
    congr 1; ext z; dsimp only [F']
    simp only [zero_smul, add_zero, inner_smul_left, RCLike.conj_to_real]; ring
  rwa [hrew] at hres

/-- Second directional derivative of `heatFlow g t` along `e : V` at `s = 0`. -/
lemma hasDerivAt_heatFlowGrad_inner_dir {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y e : V) :
    HasDerivAt (fun s : ℝ => ⟪heatFlowGrad g t (y + s • e), e⟫)
      (heatFlowDirDeriv2 g t y e) 0 := by
  have hrew_fn : ∀ s : ℝ, ⟪heatFlowGrad g t (y + s • e), e⟫ =
      ∫ z : V, g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z)) := fun s => by
    have hint_g : Integrable (fun z : V =>
        (g z * heatKernel t (y + s • e - z)) • ((-(1 / t)) • (y + s • e - z))) volume :=
      ((hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).smul
          (continuous_const.smul (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport hg_supp.mul_right.smul_right
    unfold heatFlowGrad
    have hcomm : ⟪∫ z : V,
        (g z * heatKernel t (y + s • e - z)) • ((-(1 / t)) • (y + s • e - z)), e⟫ =
        ∫ z : V, ⟪(g z * heatKernel t (y + s • e - z)) •
          ((-(1 / t)) • (y + s • e - z)), e⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ e).integral_comp_comm hint_g).symm
    rw [hcomm]
    congr 1; ext z
    simp only [inner_smul_left, RCLike.conj_to_real]; ring
  simp_rw [hrew_fn]
  obtain ⟨R', _, hR'⟩ := exists_support_radius hg_supp
  set C_k : ℝ := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := (((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hbound_int : Integrable bound volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_b
  let F : ℝ → V → ℝ := fun s z =>
    g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y + s • e - z))
  have hs_mem : ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 zero_lt_one
  have hmeas_F : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + s • e - z, e⟫ / t)).mul
        ((continuous_heatKernel (t := t)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hint_F : Integrable (F 0) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + (0 : ℝ) • e - z, e⟫ / t)).mul
      ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' 0) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ⟪y + (0 : ℝ) • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t).mul
        ((continuous_heatKernel (t := t)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs1 : |s| ≤ 1 := (by simpa [mem_ball, Real.dist_eq] using hs : |s| < 1).le
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hdist : ‖y + s • e - z‖ ≤ ‖y‖ + ‖e‖ + R' := by
          have h1 : ‖y + s • e - z‖ ≤ ‖y‖ + ‖s • e‖ + ‖z‖ := by
            linarith [norm_sub_le (y + s • e) z, norm_add_le y (s • e)]
          rw [norm_smul, Real.norm_eq_abs] at h1
          have hse : |s| * ‖e‖ ≤ ‖e‖ := by nlinarith [norm_nonneg e]
          linarith [hR' z hgz]
        have hinner_sq : ⟪y + s • e - z, e⟫ ^ 2 ≤ ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 := by
          have h1 : |⟪y + s • e - z, e⟫| ≤ (‖y‖ + ‖e‖ + R') * ‖e‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have habs : |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| ≤
            ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
          calc
            |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t|
                ≤ |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2| + |‖e‖ ^ 2 / t| := abs_sub _ _
            _ = ⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by gcongr
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod := mul_le_mul habs (heatKernel_le ht (y + s • e - z))
          (heatKernel_nonneg ht _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s _ => by
      have hshift : (fun u : ℝ =>
          (-(⟪y + u • e - z, e⟫ / t)) * heatKernel t (y + u • e - z)) =
          fun u : ℝ => (-(⟪(y + s • e - z) + (u - s) • e, e⟫ / t)) *
            heatKernel t ((y + s • e - z) + (u - s) • e) := by
        ext u
        have hv : y + u • e - z = (y + s • e - z) + (u - s) • e := by rw [sub_smul]; abel
        rw [hv]
      have hk0 : HasDerivAt (fun v : ℝ =>
          (-(⟪(y + s • e - z) + v • e, e⟫ / t)) * heatKernel t ((y + s • e - z) + v • e))
          ((⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y + s • e - z))
          ((fun u : ℝ => u - s) s) := by
        simpa only [sub_self] using hasDerivAt_heatKernel_dir_second ht (y + s • e - z) e
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s hk0
        ((hasDerivAt_id' s).sub_const s)
      simp only [Function.comp_def, mul_one] at h0
      rw [← hshift] at h0
      exact h0.const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  simpa only [F, F', zero_smul, add_zero, heatFlowDirDeriv2] using hres

/-- Continuity of `heatFlow g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
lemma continuous_heatFlow {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlow g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      (hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn z),
        abs_of_nonneg (heatKernel_nonneg ht _)]
      exact (mul_le_mul_of_nonneg_left (heatKernel_le ht _) (hg_nn z)).trans_eq (mul_comm _ _))
    ((hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_k)
    (ae_of_all _ fun z =>
      continuousAt_const.mul (((continuous_heatKernel (t := t)).comp
        (continuous_id.sub continuous_const)).continuousAt))

/-- Continuity of `heatFlowGrad g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
lemma continuous_heatFlowGrad {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlowGrad g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_g := ((‖y₀‖ + 1 + R) / t) * C_k
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      ((hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).smul
          (continuous_const.smul (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (by
      filter_upwards [ball_mem_nhds y₀ zero_lt_one] with y hy
      refine ae_of_all _ fun z => ?_
      by_cases hgz : g z = 0
      · simp [hgz]
      · have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have hdist : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (y - y₀) y₀; rw [sub_add_cancel] at h1; linarith
        have hdist : ‖y - z‖ ≤ ‖y₀‖ + 1 + R := by linarith [norm_sub_le y z, hR z hgz]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)),
          abs_neg, abs_of_pos (one_div_pos.mpr ht)]
        have hprod : (1 / t * ‖y - z‖) * heatKernel t (y - z) ≤ C_g := by
          have h1 : 1 / t * ‖y - z‖ ≤ (‖y₀‖ + 1 + R) / t := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hdist ht.le
          exact mul_le_mul h1 (heatKernel_le ht _) (heatKernel_nonneg ht _)
            ((by positivity : (0 : ℝ) ≤ 1 / t * ‖y - z‖).trans h1)
        calc
          g z * heatKernel t (y - z) * (1 / t * ‖y - z‖)
              = g z * ((1 / t * ‖y - z‖) * heatKernel t (y - z)) := by ring
          _ ≤ g z * C_g := mul_le_mul_of_nonneg_left hprod (hg_nn z)
          _ = C_g * g z := mul_comm _ _)
    ((hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_g)
    (ae_of_all _ fun z =>
      (continuousAt_const.mul (((continuous_heatKernel (t := t)).comp
        (continuous_id.sub continuous_const)).continuousAt)).smul
          (continuousAt_const.smul (continuousAt_id.sub continuousAt_const)))

/-- Continuity of `heatFlowLap g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
lemma continuous_heatFlowLap {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlowLap g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_l := ((‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * C_k
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
        ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).mul
          ((continuous_heatKernel (t := t)).comp
            (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (by
      filter_upwards [ball_mem_nhds y₀ zero_lt_one] with y hy
      refine ae_of_all _ fun z => ?_
      by_cases hgz : g z = 0
      · simp [hgz]
      · have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have hdist : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (y - y₀) y₀; rw [sub_add_cancel] at h1; linarith
        have hdist : ‖y - z‖ ≤ ‖y₀‖ + 1 + R := by linarith [norm_sub_le y z, hR z hgz]
        have habs : |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| ≤
            (‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
          calc
            |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t|
                ≤ |‖y - z‖ ^ 2 / t ^ 2| + |(Module.finrank ℝ V : ℝ) / t| := abs_sub _ _
            _ = ‖y - z‖ ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ (‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by gcongr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod := mul_le_mul habs (heatKernel_le ht (y - z))
          (heatKernel_nonneg ht _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _))
    ((hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_l)
    (ae_of_all _ fun z =>
      continuousAt_const.mul ((by fun_prop : Continuous fun y : V =>
        ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).continuousAt.mul
          (((continuous_heatKernel (t := t)).comp
            (continuous_id.sub continuous_const)).continuousAt)))

/-- Continuity of `y ↦ heatFlowDirDeriv2 g t y e` for fixed direction `e : V`. -/
lemma continuous_heatFlowDirDeriv2 {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (e : V) :
    Continuous (fun y : V => heatFlowDirDeriv2 g t y e) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_s := (((‖y₀‖ + 1 + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * C_k
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
        ⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t).mul
          ((continuous_heatKernel (t := t)).comp
            (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (by
      filter_upwards [ball_mem_nhds y₀ zero_lt_one] with y hy
      refine ae_of_all _ fun z => ?_
      by_cases hgz : g z = 0
      · simp [hgz]
      · have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have hdist : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (y - y₀) y₀; rw [sub_add_cancel] at h1; linarith
        have hdist : ‖y - z‖ ≤ ‖y₀‖ + 1 + R := by linarith [norm_sub_le y z, hR z hgz]
        have hinner_sq : ⟪y - z, e⟫ ^ 2 ≤ ((‖y₀‖ + 1 + R) * ‖e‖) ^ 2 := by
          have h1 : |⟪y - z, e⟫| ≤ (‖y₀‖ + 1 + R) * ‖e‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have habs : |⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| ≤
            ((‖y₀‖ + 1 + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
          calc
            |⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t|
                ≤ |⟪y - z, e⟫ ^ 2 / t ^ 2| + |‖e‖ ^ 2 / t| := abs_sub _ _
            _ = ⟪y - z, e⟫ ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ ((‖y₀‖ + 1 + R) * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by gcongr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod := mul_le_mul habs (heatKernel_le ht (y - z))
          (heatKernel_nonneg ht _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _))
    ((hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_s)
    (ae_of_all _ fun z =>
      continuousAt_const.mul ((by fun_prop : Continuous fun y : V =>
        ⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t).continuousAt.mul
          (((continuous_heatKernel (t := t)).comp
            (continuous_id.sub continuous_const)).continuousAt)))

/-- Pointwise convergence `heatFlow g t y → g y` as `t → 0⁺` for continuous compactly supported
`g : V → ℝ`. -/
lemma tendsto_heatFlow_zero {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (y : V) :
    Tendsto (fun t : ℝ => heatFlow g t y) (𝓝[>] (0 : ℝ)) (𝓝 (g y)) := by
  have hrew : ∀ t : ℝ, 0 < t →
      heatFlow g t y = ∫ w : V, g (y - Real.sqrt t • w) * stdGaussianDensity w := fun t ht => by
    set s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
    have hch1 : heatFlow g t y = ∫ u : V, g (y - u) * heatKernel t u := by
      unfold heatFlow
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun z => g z * heatKernel t (y - z)) volume y).symm
    rw [hch1]
    have hch2 := Measure.integral_comp_smul_of_nonneg volume
      (fun u : V => g (y - u) * heatKernel t u) s (hR := hs_pos.le)
    have hscale : ∀ w : V, heatKernel t (s • w) =
        s ^ (-(Module.finrank ℝ V : ℝ)) * stdGaussianDensity w := fun w => by
      unfold heatKernel stdGaussianDensity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le]
      have htpow : t ^ (-(Module.finrank ℝ V : ℝ) / 2) = s ^ (-(Module.finrank ℝ V : ℝ)) := by
        rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
        congr 1; push_cast; ring
      rw [htpow, show -(t * ‖w‖ ^ 2) / (2 * t) = -(‖w‖ ^ 2) / 2 by field_simp [ht.ne']]; ring
    have h1 : ∫ u : V, g (y - u) * heatKernel t u =
        s ^ Module.finrank ℝ V * ∫ w : V, g (y - s • w) * heatKernel t (s • w) := by
      rw [hch2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos _).ne', one_mul]
    rw [h1]
    have h2 : ∫ w : V, g (y - s • w) * heatKernel t (s • w) =
        s ^ (-(Module.finrank ℝ V : ℝ)) * ∫ w : V, g (y - s • w) * stdGaussianDensity w := by
      rw [← integral_const_mul]; congr 1; ext w; rw [hscale w]; ring
    rw [h2, ← mul_assoc, ← Real.rpow_natCast s, ← Real.rpow_add hs_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  obtain ⟨B_g, hBg⟩ := hg_cont.norm.bounded_above_of_compact_support hg_supp.norm
  have hlim : Tendsto (fun t : ℝ => ∫ w : V, g (y - Real.sqrt t • w) * stdGaussianDensity w)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w : V, g y * stdGaussianDensity w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => B_g * stdGaussianDensity w)
      (Eventually.of_forall fun t =>
        ((hg_cont.comp (continuous_const.sub (continuous_const.smul continuous_id))).mul
          continuous_stdGaussianDensity).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianDensity_nonneg w)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hBg (y - Real.sqrt t • w))
          (stdGaussianDensity_nonneg w))
      (integrable_stdGaussianDensity.const_mul B_g)
      (ae_of_all _ fun w => by
        have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        have harg : Tendsto (fun t : ℝ => y - Real.sqrt t • w) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
          simpa using tendsto_const_nhds.sub (hsqrt.smul_const w)
        exact ((hg_cont.tendsto y).comp harg).mul_const (stdGaussianDensity w))
  rw [integral_const_mul, integral_stdGaussianDensity_eq_one, mul_one] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hrew t ht).symm)

end HeatFlow

/-! ### 3. Divergence Integration by Parts along a Unit Direction -/

section DivergenceZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polynomial-times-Gaussian decay along any filter where `|s| → ∞`. -/
lemma tendsto_abs_add_mul_exp_neg_sq {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {l : Filter ℝ} (hlt : Tendsto (fun s : ℝ => |s|) l atTop) :
    Tendsto (fun s : ℝ => (|s| + C) * Real.exp (-a * s ^ 2)) l (𝓝 0) := by
  have hexp_bound : ∀ s : ℝ, 1 ≤ |s| →
      (|s| + C) * Real.exp (-a * s ^ 2) ≤ ((1 + C) / a) / |s| := fun s hs1 => by
    have hs_pos : 0 < |s| := by linarith
    have hs2_pos : 0 < s ^ 2 := by rw [← sq_abs]; positivity
    have he : a * s ^ 2 ≤ Real.exp (a * s ^ 2) := by linarith [Real.add_one_le_exp (a * s ^ 2)]
    have hinv : Real.exp (-a * s ^ 2) ≤ (1 / a) / s ^ 2 := by
      rw [show -a * s ^ 2 = -(a * s ^ 2) by ring, Real.exp_neg,
        le_div_iff₀ hs2_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
      have h1 : s ^ 2 = (1 / a) * (a * s ^ 2) := by field_simp [ha.ne']
      calc
        s ^ 2 = (1 / a) * (a * s ^ 2) := h1
        _ ≤ (1 / a) * Real.exp (a * s ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = Real.exp (a * s ^ 2) * (1 / a) := mul_comm _ _
    calc
      (|s| + C) * Real.exp (-a * s ^ 2)
          ≤ (|s| + C) * ((1 / a) / s ^ 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ ((1 + C) * |s|) * ((1 / a) / |s| ^ 2) := by
            rw [sq_abs]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ((1 + C) / a) / |s| := by field_simp [ha.ne', hs_pos.ne']
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds.div_atTop hlt) :
    Tendsto (fun s : ℝ => ((1 + C) / a) / |s|) _ (𝓝 0))
  filter_upwards [hlt.eventually (eventually_ge_atTop (1 : ℝ))] with s hs1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hexp_bound s hs1

/-- **1D Divergence Theorem along a Unit Vector:**
if `φ, φ' : E → ℝ` satisfy `∂_e φ = φ'`, `φ'` is continuous and integrable on `E`, and
`φ(s • e + y) → 0` as `s → ±∞` for every `y ∈ (ℝ ∙ e)ᗮ`, then `∫ x, φ' x = 0`. -/
lemma integral_directional_deriv_eq_zero {e : E} (he : ‖e‖ = 1)
    {φ φ' : E → ℝ} (hφ'_cont : Continuous φ') (hφ'_int : Integrable φ' volume)
    (hderiv : ∀ x : E, HasDerivAt (fun s : ℝ => φ (x + s • e)) (φ' x) 0)
    (htend_top : ∀ y : orthoHyperplane e, Tendsto (fun s : ℝ => φ (s • e + (y : E))) atTop (𝓝 0))
    (htend_bot : ∀ y : orthoHyperplane e, Tendsto (fun s : ℝ => φ (s • e + (y : E))) atBot (𝓝 0)) :
    ∫ x : E, φ' x = 0 := by
  let ψ := orthoSplitProd he
  let ψe : E ≃ᵐ ℝ × orthoHyperplane e := ψ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving ψe volume volume := measurePreserving_orthoSplitProd he
  have hsymm_eq : ∀ (s : ℝ) (y : orthoHyperplane e), ψe.symm (s, y) = s • e + (y : E) :=
    fun s y => orthoSplitProd_symm_apply he (s, y)
  have hcomp_int : Integrable (fun p : ℝ × orthoHyperplane e => φ' (ψe.symm p)) volume :=
    ((hmp.symm ψe).integrable_comp_emb ψe.symm.measurableEmbedding).mpr hφ'_int
  have hFub : ∫ x : E, φ' x =
      ∫ y : orthoHyperplane e, ∫ s : ℝ, φ' (s • e + (y : E)) := by
    have h1 : ∫ x : E, φ' x = ∫ p : ℝ × orthoHyperplane e, φ' (ψe.symm p) :=
      ((hmp.symm ψe).integral_comp' φ').symm
    rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hcomp_int]
    simp_rw [hsymm_eq]
  rw [hFub]
  have hae_int : ∀ᵐ y : orthoHyperplane e ∂volume,
      Integrable (fun s : ℝ => φ' (s • e + (y : E))) volume := by
    have hprod_left := (Measure.volume_eq_prod (α := ℝ) (β := orthoHyperplane e) ▸
      hcomp_int).prod_left_ae
    simpa [hsymm_eq] using hprod_left
  have hae_zero : ∀ᵐ y : orthoHyperplane e ∂volume, ∫ s : ℝ, φ' (s • e + (y : E)) = 0 := by
    filter_upwards [hae_int] with y hy_int
    have hftc : ∀ M : ℝ, ∫ s in (-M)..M, φ' (s • e + (y : E)) =
        φ (M • e + (y : E)) - φ ((-M) • e + (y : E)) := fun M => by
      have hcont_line : Continuous (fun s : ℝ => φ' (s • e + (y : E))) :=
        hφ'_cont.comp ((continuous_id.smul continuous_const).add continuous_const)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => φ (s • e + (y : E))) (fun s _ => ?_)
        (hcont_line.intervalIntegrable (-M) M)
      have hshift : (fun u : ℝ => φ (u • e + (y : E))) =
          fun u : ℝ => φ ((s • e + (y : E)) + (u - s) • e) := by
        ext u; congr 1; rw [sub_smul]; abel
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s
        (by simpa [sub_self] using hderiv (s • e + (y : E)))
        ((hasDerivAt_id' s).sub_const s)
      simp only [Function.comp_def, mul_one] at h0
      rwa [← hshift] at h0
    have htend1 : Tendsto (fun M : ℝ => ∫ s in (-M)..M, φ' (s • e + (y : E))) atTop
        (𝓝 (∫ s : ℝ, φ' (s • e + (y : E)))) :=
      intervalIntegral_tendsto_integral hy_int tendsto_neg_atTop_atBot tendsto_id
    have htend2 : Tendsto (fun M : ℝ => ∫ s in (-M)..M, φ' (s • e + (y : E))) atTop (𝓝 0) := by
      simpa [hftc] using (htend_top y).sub ((htend_bot y).comp tendsto_neg_atTop_atBot)
    exact tendsto_nhds_unique htend1 htend2
  rw [integral_congr_ae hae_zero, integral_zero]

end DivergenceZero

end

end ConvexGeom
