/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Moments
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Beta

import ConvexGeom.Probability.GaussianMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical Slice Formula, Spherical Caps, and Ball-Volume Ratio

This module develops exact cylindrical/slice integration on the Euclidean unit sphere `S^{d-1}`,
sharp two-sided and exponential bounds for spherical cap measures, and Gautschi-type bounds on the
ball-volume ratio `A_d = d κ_d / κ_{d-1}`.

## Main definitions

* `ConvexGeom.ballVolumeRatio`: `A_d = 2 √π Γ((d + 1) / 2) / Γ(d / 2) = d κ_d / κ_{d-1}`.
* `ConvexGeom.sphereCap`: spherical cap `{u ∈ S^{d-1} | h ≤ ⟪u, e⟫}`.
* `ConvexGeom.sphereSlab`: spherical slab `{u ∈ S^{d-1} | |⟪u, e⟫| ≤ h}`.

## Main statements

* `ConvexGeom.ballVolumeRatio_mul_succ`, `ConvexGeom.sqrt_le_ballVolumeRatio`,
  `ConvexGeom.ballVolumeRatio_le_sqrt`, `ConvexGeom.pi_le_ballVolumeRatio`:
  exact recursion and sharp Gautschi bounds `√(2 π (d - 1)) ≤ A_d ≤ √(2 π d)`.
* `ConvexGeom.lintegral_comp_inner_sphereProb`, `ConvexGeom.integral_comp_inner_sphereProb`:
  exact spherical slice / cylindrical coarea formula
  `∫ u, g ⟪u, e⟫ dσ_d = ((d - 1) / A_d) ∫_{-1}^{1} g(t) (1 - t²)^{(d - 3)/2} dt`.
* `ConvexGeom.sphereProb_sphereCap_eq_integral`, `ConvexGeom.hasDerivAt_sphereProb_sphereCap`,
  `ConvexGeom.sphereProb_sphereSlab_eq_integral`, `ConvexGeom.hasDerivAt_sphereProb_inner_sq_le`:
  exact integral formulas and derivatives for spherical caps and squared-coordinate slabs.
* `ConvexGeom.sphereProb_sphereCap_ge`, `ConvexGeom.sphereProb_sphereCap_le`,
  `ConvexGeom.sphereProb_sphereCap_le_rpow`, `ConvexGeom.sphereProb_sphereCap_le_exp`:
  two-sided cap–radius bounds and Ball's exponential cap bound `σ_d(cap(e, h)) ≤ exp(-d h² / 2)`.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 2.
* [R. Schneider and W. Weil, *Stochastic and Integral Geometry*][schneider2008], §6.5.
-/

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Ball-Volume Ratio `A_d = d κ_d / κ_{d-1}` and Gautschi Bounds -/

/-- The ratio `A_d = d κ_d / κ_{d-1} = 2 √π Γ((d + 1) / 2) / Γ(d / 2)` relating the surface area
of `S^{d-1}` to the `(d - 1)`-dimensional unit ball volume (`d ≥ 1`). -/
@[expose]
noncomputable def ballVolumeRatio (d : ℕ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)

lemma ballVolumeRatio_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ballVolumeRatio d := by
  unfold ballVolumeRatio
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact div_pos
    (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by positivity)))
    (Real.Gamma_pos_of_pos (by positivity))

lemma ballVolumeRatio_one : ballVolumeRatio 1 = 2 := by
  unfold ballVolumeRatio
  norm_num [Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

lemma ballVolumeRatio_two : ballVolumeRatio 2 = Real.pi := by
  unfold ballVolumeRatio
  rw [Nat.cast_ofNat, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
  ring_nf; rw [Real.sq_sqrt Real.pi_pos.le]

lemma ballVolumeRatio_three : ballVolumeRatio 3 = 4 := by
  unfold ballVolumeRatio
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
  rw [Nat.cast_ofNat, show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
    show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, hG2, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Exact adjacent product identity: `A_d * A_{d+1} = 2 π d` for every `d ≥ 1`. -/
theorem ballVolumeRatio_mul_succ {d : ℕ} (hd : 1 ≤ d) :
    ballVolumeRatio d * ballVolumeRatio (d + 1) = 2 * Real.pi * (d : ℝ) := by
  unfold ballVolumeRatio
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hG1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [show (((d + 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 by push_cast; ring,
    show ((d + 1 : ℕ) : ℝ) / 2 = ((d : ℝ) + 1) / 2 by push_cast; ring,
    Real.Gamma_add_one (by positivity)]
  field_simp [hG1, hG2]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Two-step recursion: `A_{d+2} = ((d + 1) / d) * A_d` for every `d ≥ 1`. -/
theorem ballVolumeRatio_add_two {d : ℕ} (hd : 1 ≤ d) :
    ballVolumeRatio (d + 2) = (((d : ℝ) + 1) / (d : ℝ)) * ballVolumeRatio d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := ballVolumeRatio_mul_succ hd
  have h2 := ballVolumeRatio_mul_succ (d := d + 1) (by omega)
  refine mul_right_cancel₀ (ballVolumeRatio_pos (d := d + 1) (by omega)).ne' ?_
  calc
    ballVolumeRatio (d + 2) * ballVolumeRatio (d + 1)
      = 2 * Real.pi * ((d + 1 : ℕ) : ℝ) := by rw [mul_comm, h2]
    _ = (((d : ℝ) + 1) / (d : ℝ)) * (2 * Real.pi * (d : ℝ)) := by
        push_cast; field_simp [hd_pos.ne']
    _ = (((d : ℝ) + 1) / (d : ℝ)) * ballVolumeRatio d * ballVolumeRatio (d + 1) := by
        rw [← h1]; ring

/-- Beta-function representation: for `d ≥ 2`,
`A_d = (d - 1) * B(1 / 2, (d - 1) / 2)`. -/
theorem ballVolumeRatio_eq_beta {d : ℕ} (hd : 2 ≤ d) :
    ballVolumeRatio d =
      ((d : ℝ) - 1) * ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring]
  unfold ballVolumeRatio
  rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  ring

/-- Log-convexity inequality `Γ(a + 1 / 2)² ≤ a Γ(a)²` for every `a > 0`. -/
lemma gamma_add_half_sq_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ a * Real.Gamma a ^ 2 := by
  have hmid := Real.convexOn_log_Gamma.2 ha (by positivity : (0 : ℝ) < a + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + 1) = a + 1 / 2 by simp only [smul_eq_mul]; ring]
    at hmid
  simp only [Function.comp_apply, smul_eq_mul] at hmid
  have hG0 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hG1 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hexp := Real.exp_le_exp.mpr (by linarith : 2 * Real.log (Real.Gamma (a + 1 / 2)) ≤
    Real.log (Real.Gamma a) + Real.log (Real.Gamma (a + 1)))
  rw [show (2 : ℝ) * Real.log (Real.Gamma (a + 1 / 2)) =
      Real.log (Real.Gamma (a + 1 / 2) ^ 2) by rw [Real.log_pow]; norm_num,
    ← Real.log_mul hG0.ne' hG2.ne',
    Real.exp_log (sq_pos_of_pos hG1), Real.exp_log (mul_pos hG0 hG2),
    Real.Gamma_add_one ha.ne'] at hexp
  nlinarith

/-- Gautschi upper bound: `A_d ≤ √(2 π d)` for every `d ≥ 1`. -/
theorem ballVolumeRatio_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    ballVolumeRatio d ≤ Real.sqrt (2 * Real.pi * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine Real.le_sqrt_of_sq_le ?_
  unfold ballVolumeRatio
  have hG := gamma_add_half_sq_le (a := (d : ℝ) / 2) (by positivity)
  rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring] at hG
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity))),
    show (2 * Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ^ 2 =
      4 * Real.pi * Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring]
  nlinarith [Real.pi_pos]

/-- Gautschi lower bound: `√(2 π (d - 1)) ≤ A_d` for every `d ≥ 2`. -/
theorem sqrt_le_ballVolumeRatio {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (2 * Real.pi * ((d : ℝ) - 1)) ≤ ballVolumeRatio d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]
  refine le_of_mul_le_mul_left ?_ (ballVolumeRatio_pos hk)
  rw [ballVolumeRatio_mul_succ hk]
  conv_rhs => rw [← Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * k)]
  exact mul_le_mul_of_nonneg_right (ballVolumeRatio_le_sqrt hk) (Real.sqrt_nonneg _)

/-- Lower bound `π ≤ A_d` for every `d ≥ 2`. -/
theorem pi_le_ballVolumeRatio {d : ℕ} (hd : 2 ≤ d) : Real.pi ≤ ballVolumeRatio d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
    · rw [ballVolumeRatio_two]
    · rw [ballVolumeRatio_three]; linarith [Real.pi_lt_four]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [ballVolumeRatio_add_two (d := k) (by omega)]
      have hge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
      exact (ih k (by omega) (by omega)).trans
        ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hge1
          (ballVolumeRatio_pos (by omega)).le))

/-- Identification with Euclidean ball volumes:
for `d ≥ 2`, `A_d = d * vol(B_1^d) / vol(B_1^{d-1})`. -/
theorem ballVolumeRatio_eq_volume_ratio {d : ℕ} (hd : 2 ≤ d) :
    ballVolumeRatio d =
      (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have h1 : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  have h2 : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) =
      Real.sqrt Real.pi ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  rw [h1, h2]
  have hpow : Real.sqrt Real.pi ^ d = Real.sqrt Real.pi * Real.sqrt Real.pi ^ (d - 1) := by
    have hsplit : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ, mul_comm]
  have harg : ((d - 1 : ℕ) : ℝ) / 2 + 1 = ((d : ℝ) + 1) / 2 := by
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ d)]
    rw [this]; ring
  rw [hpow, harg, Real.Gamma_add_one (by positivity)]
  have hsq_ne : Real.sqrt Real.pi ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold ballVolumeRatio
  field_simp [hsq_ne, hG1, hG2, hd_pos.ne']

/-! ### 2. Spherical Caps, Slabs, and the Spherical Slice Formula -/

section SliceAndCaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spherical cap centered at `e` with height threshold `h`:
`{u ∈ S^{d-1} | h ≤ ⟪u, e⟫}`. -/
@[expose]
def sphereCap (e : E) (h : ℝ) : Set (sphere (0 : E) 1) :=
  {u | h ≤ ⟪u.1, e⟫}

/-- The spherical slab orthogonal to `e` with half-width `h`:
`{u ∈ S^{d-1} | |⟪u, e⟫| ≤ h}`. -/
@[expose]
def sphereSlab (e : E) (h : ℝ) : Set (sphere (0 : E) 1) :=
  {u | |⟪u.1, e⟫| ≤ h}

lemma isClosed_sphereCap (e : E) (h : ℝ) : IsClosed (sphereCap e h) :=
  isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

lemma measurableSet_sphereCap [MeasurableSpace E] [BorelSpace E] (e : E) (h : ℝ) :
    MeasurableSet (sphereCap e h) :=
  (isClosed_sphereCap e h).measurableSet

lemma isClosed_sphereSlab (e : E) (h : ℝ) : IsClosed (sphereSlab e h) :=
  isClosed_le (continuous_subtype_val.inner continuous_const).abs continuous_const

lemma measurableSet_sphereSlab [MeasurableSpace E] [BorelSpace E] (e : E) (h : ℝ) :
    MeasurableSet (sphereSlab e h) :=
  (isClosed_sphereSlab e h).measurableSet

private lemma measurable_one_sub_sq_rpow (p : ℝ) :
    Measurable (fun t : ℝ => (1 - t ^ 2) ^ p) :=
  (continuous_const.sub (continuous_pow 2)).measurable.pow_const p

private lemma measurePreserving_subtype_comap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    MeasurePreserving (Subtype.val : s → α) (μ.comap Subtype.val) (μ.restrict s) := by
  have hemb : MeasurableEmbedding (Subtype.val : s → α) := MeasurableEmbedding.subtype_coe hs
  refine ⟨measurable_subtype_coe, ?_⟩
  ext t ht
  rw [Measure.map_apply measurable_subtype_coe ht, Measure.restrict_apply ht,
    Measure.comap_apply _ Subtype.val_injective (fun u hu => hemb.measurableSet_image.mpr hu) _
      (ht.preimage measurable_subtype_coe)]
  congr 1; ext y; simp [and_comm]

private lemma lintegral_neg_Ioo_one_sub_sq_rpow (d : ℕ) (h : ℝ) :
    ∫⁻ t in Ioo (-h) 0, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      ∫⁻ t in Ioo (0 : ℝ) h, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  have himg : (fun t : ℝ => -t) '' Ioo (0 : ℝ) h = Ioo (-h) 0 := by
    ext x; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨h0, h1⟩, htx⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ => ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) h) measurableSet_Ioo
    (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn
    (fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)))
  rw [himg] at hchg; rw [hchg]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by simp

/-- Exact half-interval Beta integral `∫⁻_{(0, 1)} (1 - t²)^((d-3)/2) = A_d / (2 (d - 1))`. -/
private lemma lintegral_Ioo_zero_one_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d) :
    2 * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      ENNReal.ofReal (ballVolumeRatio d / ((d : ℝ) - 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hbeta :
      ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (((d : ℝ) - 3) / 2)) =
        ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)) := by
    have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((d : ℝ) - 1) / 2)
    rw [ProbabilityTheory.lintegral_betaPDF] at h1
    have hb_pos : 0 < ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) :=
      ProbabilityTheory.beta_pos (by norm_num) (by positivity)
    have hfactor : ∀ s ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) *
            s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ (((d : ℝ) - 1) / 2 - 1)) =
          ENNReal.ofReal (1 / ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)) *
            ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (((d : ℝ) - 3) / 2)) := fun s _ => by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        show ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 by ring,
        mul_assoc, ENNReal.ofReal_mul (one_div_nonneg.mpr hb_pos.le)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hfactor,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have hmul := congrArg (ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)) * ·)
      h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul hb_pos.le, mul_one_div_cancel hb_pos.ne',
      ENNReal.ofReal_one, one_mul, mul_one] at hmul
    exact hmul
  have himg : (fun t : ℝ => t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext s; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, ht⟩ => ht ▸ ⟨sq_pos_of_pos ht0, by nlinarith⟩,
      fun ⟨hs0, hs1⟩ => ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, by
        have := Real.sqrt_lt_sqrt hs0.le hs1; rwa [Real.sqrt_one] at this⟩, Real.sq_sqrt hs0.le⟩⟩
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun x hx y hy hxy => (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy)
    (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (((d : ℝ) - 3) / 2)))
  rw [himg, hbeta] at hchg
  rw [ballVolumeRatio_eq_beta hd, mul_div_cancel_left₀ _ hd1.ne', hchg,
    ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, _⟩ => ?_
  rw [abs_of_pos (by linarith : 0 < 2 * t), ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * t),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  have htsq : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
      show (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 by push_cast; ring, Real.rpow_neg_one]
  rw [htsq]; field_simp [ht0.ne']

/-- Helper: exact integral `∫⁻ t in (-1, 1), (1 - t²)^((d - 3)/2) = A_d / (d - 1)` for `d ≥ 2`. -/
lemma lintegral_Ioo_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      ENNReal.ofReal (ballVolumeRatio d / ((d : ℝ) - 1)) := by
  have hae : (Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
    have hdiff : (Ioo (-1 : ℝ) 1 : Set ℝ) = (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) ∪ {0} := by
      ext x; simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨h1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hgt, h2⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
    rw [hdiff]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton 0))
  rw [setLIntegral_congr hae,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]),
    lintegral_neg_Ioo_one_sub_sq_rpow d 1, ← two_mul, lintegral_Ioo_zero_one_one_sub_sq_rpow hd]

/-- Integrability helper: `(1 - t²)^((d - 3)/2)` is integrable on `Ioo (-1) 1` for `d ≥ 2`. -/
private lemma integrableOn_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) volume := by
  refine ⟨(measurable_one_sub_sq_rpow _).aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ t in Ioo (-1 : ℝ) 1, ‖(1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)‖ₑ ≤
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)])
  rw [lintegral_Ioo_one_sub_sq_rpow hd] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Helper: `stdGaussianRadial E univ = 1` for nontrivial `E`. -/
private lemma stdGaussianRadial_univ [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    stdGaussianRadial E Set.univ = 1 := by
  have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := E)
  have h1 := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Set.univ_prod_univ,
    Set.preimage_univ] at h1
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  rw [Measure.comap_apply _ Subtype.val_injective (fun t ht => hemb.measurableSet_image.mpr ht) _
    MeasurableSet.univ, Subtype.coe_image_univ] at h1
  have hzero : stdGaussian E {0} = 0 := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton 0)]
  rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hzero,
    tsub_zero] at h1
  exact h1.symm

/-- **Spherical Slice Formula (`ℝ≥0∞` form) on `EuclideanSpace ℝ (Fin (k + 2))`:**
for every measurable `g : ℝ → ℝ≥0∞`, the uniform spherical integral of `g (u 0)` equals
`((k + 1) / A_{k + 2}) ∫⁻_{(-1, 1)} g(t) (1 - t²)^((k - 1)/2) dt`. -/
private lemma lintegral_comp_coord_sphereProb_euclidean (k : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, g (u.1.ofLp 0)
        ∂(sphereProb (volume : Measure (EuclideanSpace ℝ (Fin (k + 2))))) =
      ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) - 1) / ballVolumeRatio (k + 2)) *
        ∫⁻ t in Ioo (-1 : ℝ) 1,
          g t * ENNReal.ofReal ((1 - t ^ 2) ^ ((((k + 2 : ℕ) : ℝ) - 3) / 2)) := by
  let E2 := EuclideanSpace ℝ (Fin (k + 2))
  let E1 := EuclideanSpace ℝ (Fin (k + 1))
  -- Step 1: express the spherical integral as a `stdGaussian E2` integral via polar factorization.
  have hgauss_eq : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ u : sphere (0 : E2) 1, f (u.1.ofLp 0) ∂(sphereProb (volume : Measure E2)) =
        ∫⁻ x : E2, f (x.ofLp 0 / ‖x‖) ∂(stdGaussian E2) := by
    intro f hf
    have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := E2)
    have hcomp := hmp.lintegral_comp_emb (homeomorphUnitSphereProd E2).measurableEmbedding
      (fun p : sphere (0 : E2) 1 × Ioi (0 : ℝ) => f (p.1.1.ofLp 0))
    have hrhs : ∫⁻ p : sphere (0 : E2) 1 × Ioi (0 : ℝ), f (p.1.1.ofLp 0)
        ∂((sphereProb (volume : Measure E2)).prod (stdGaussianRadial E2)) =
        ∫⁻ u : sphere (0 : E2) 1, f (u.1.ofLp 0) ∂(sphereProb (volume : Measure E2)) := by
      have hf1 : Measurable (fun p : sphere (0 : E2) 1 × Ioi (0 : ℝ) => f (p.1.1.ofLp 0)) :=
        hf.comp (((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) 0).comp
          continuous_subtype_val).comp continuous_fst).measurable
      rw [lintegral_prod _ hf1.aemeasurable]
      simp_rw [lintegral_const, stdGaussianRadial_univ, mul_one]
    rw [hrhs] at hcomp; rw [← hcomp]
    have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E2) → E2) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E2)).compl
    have hzero : stdGaussian E2 {0} = 0 := by
      rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
        setLIntegral_measure_zero _ _ (measure_singleton 0)]
    have hres := (measurePreserving_subtype_comap (stdGaussian E2)
      (measurableSet_singleton (0 : E2)).compl).lintegral_comp_emb hemb
      (fun x : E2 => f (x.ofLp 0 / ‖x‖))
    have hpt : ∀ x : ({0}ᶜ : Set E2),
        f (((homeomorphUnitSphereProd E2 x).1 : E2).ofLp 0) = f (x.1.ofLp 0 / ‖x.1‖) := fun x => by
      congr 1; rw [homeomorphUnitSphereProd_apply_fst_coe, div_eq_inv_mul]; rfl
    simp_rw [hpt]
    rw [hres, Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hzero)]
  -- Step 2: cylindrical coordinates `(t, x') ∈ ℝ × E1` + polar on `E1` + two 1D scalings
  -- + `s = t / √(1 - t²)`.
  let I0 : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (k + 1) * Real.exp (-(u ^ 2) / 2))
  let C : ℝ≥0∞ :=
    ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 2 : ℕ) : ℝ) / 2)) *
      (volume : Measure E1).toSphere Set.univ * I0
  have hcyl : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ x : E2, f (x.ofLp 0 / ‖x‖) ∂(stdGaussian E2) =
        C * ∫⁻ t in Ioo (-1 : ℝ) 1,
          f t * ENNReal.ofReal ((1 - t ^ 2) ^ ((((k + 2 : ℕ) : ℝ) - 3) / 2)) := by
    intro f hf
    have hρ_m : Measurable (fun x : E2 => ENNReal.ofReal (stdGaussianDensity x)) :=
      ENNReal.measurable_ofReal.comp measurable_stdGaussianDensity
    have hf_m : Measurable (fun x : E2 => f (x.ofLp 0 / ‖x‖)) :=
      hf.comp ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) 0).measurable.div
        continuous_norm.measurable)
    rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hρ_m hf_m]
    simp only [Pi.mul_apply]
    let e_lp : E2 ≃ᵐ (Fin (k + 2) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).symm
    let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
    let e_lp1 : (Fin (k + 1) → ℝ) ≃ᵐ E1 := MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
    let Φ : E2 ≃ᵐ ℝ × E1 := (e_lp.trans e_split).trans (MeasurableEquiv.refl ℝ |>.prodCongr e_lp1)
    have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
      have h1 : MeasurePreserving e_lp volume volume :=
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 2))
      have h2 : MeasurePreserving e_split volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
      have h3 : MeasurePreserving (MeasurableEquiv.refl ℝ |>.prodCongr e_lp1)
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).symm
      exact h3.comp (h2.comp h1)
    have hΦ_symm_0 : ∀ (t : ℝ) (x' : E1), (Φ.symm (t, x')).ofLp 0 = t := fun t x' => by
      change (WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (k + 2) => ℝ) t x'.ofLp)).ofLp 0 = t
      simp
    have hΦ_symm_norm_sq : ∀ (t : ℝ) (x' : E1), ‖Φ.symm (t, x')‖ ^ 2 = t ^ 2 + ‖x'‖ ^ 2 := by
      intro t x'
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hΦ_symm_0,
        Real.norm_eq_abs, sq_abs]
      congr 1
    have hΦ_symm_norm : ∀ (t : ℝ) (x' : E1), ‖Φ.symm (t, x')‖ = Real.sqrt (t ^ 2 + ‖x'‖ ^ 2) :=
      fun t x' => by rw [← Real.sqrt_sq (norm_nonneg _), hΦ_symm_norm_sq]
    have hstep1 :
        ∫⁻ x : E2, ENNReal.ofReal (stdGaussianDensity x) * f (x.ofLp 0 / ‖x‖) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 2 : ℕ) : ℝ) / 2)) *
            ∫⁻ t : ℝ, ∫⁻ x' : E1,
              ENNReal.ofReal (Real.exp (-(t ^ 2 + ‖x'‖ ^ 2) / 2)) *
                f (t / Real.sqrt (t ^ 2 + ‖x'‖ ^ 2)) := by
      have hcomp := hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding
        (fun p : ℝ × E1 =>
          ENNReal.ofReal (stdGaussianDensity (Φ.symm p)) * f ((Φ.symm p).ofLp 0 / ‖Φ.symm p‖))
      have hrew :
          ∫⁻ x : E2, ENNReal.ofReal (stdGaussianDensity x) * f (x.ofLp 0 / ‖x‖) =
            ∫⁻ p : ℝ × E1,
              ENNReal.ofReal (stdGaussianDensity (Φ.symm p)) *
                f ((Φ.symm p).ofLp 0 / ‖Φ.symm p‖) ∂(volume.prod volume) := by
        rw [← hcomp]; exact lintegral_congr fun x => by simp
      rw [hrew]
      have hpt : ∀ p : ℝ × E1,
          ENNReal.ofReal (stdGaussianDensity (Φ.symm p)) * f ((Φ.symm p).ofLp 0 / ‖Φ.symm p‖) =
            ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 2 : ℕ) : ℝ) / 2)) *
              (ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2) / 2)) *
                f (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))) := fun ⟨t, x'⟩ => by
        rw [stdGaussianDensity, finrank_euclideanSpace_fin, hΦ_symm_norm_sq, hΦ_symm_norm,
          hΦ_symm_0, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
      simp_rw [hpt]
      have hm_in : Measurable (fun p : ℝ × E1 =>
          ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2) / 2)) *
            f (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hf.comp (measurable_fst.div (by fun_prop)))
      rw [lintegral_const_mul _ hm_in, lintegral_prod _ hm_in.aemeasurable]
    rw [hstep1]
    have hpolar : ∀ t : ℝ,
        ∫⁻ x' : E1,
            ENNReal.ofReal (Real.exp (-(t ^ 2 + ‖x'‖ ^ 2) / 2)) *
              f (t / Real.sqrt (t ^ 2 + ‖x'‖ ^ 2)) =
          (volume : Measure E1).toSphere Set.univ *
            ∫⁻ ρ in Ioi (0 : ℝ),
              ENNReal.ofReal (ρ ^ k) *
                (ENNReal.ofReal (Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) *
                  f (t / Real.sqrt (t ^ 2 + ρ ^ 2))) := by
      intro t
      let h_rad : ℝ → ℝ≥0∞ := fun ρ =>
        ENNReal.ofReal (Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) * f (t / Real.sqrt (t ^ 2 + ρ ^ 2))
      have hh_meas : Measurable h_rad :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hf.comp (measurable_const.div (by fun_prop)))
      have h1 : ∫⁻ x' : E1, h_rad ‖x'‖ =
          ∫⁻ x' : ({0}ᶜ : Set E1), h_rad ‖x'.1‖ ∂((volume : Measure E1).comap Subtype.val) := by
        have hres1 : (volume : Measure E1).restrict ({0}ᶜ : Set E1) = volume :=
          Measure.restrict_eq_self_of_ae_mem
            (by rw [ae_iff]; simp)
        conv_lhs => rw [← hres1]
        exact ((measurePreserving_subtype_comap (volume : Measure E1)
          (measurableSet_singleton (0 : E1)).compl).lintegral_comp_emb
          (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E1)).compl)
          (fun x' : E1 => h_rad ‖x'‖)).symm
      rw [h1]
      have h2 := (Measure.measurePreserving_homeomorphUnitSphereProd
        (volume : Measure E1)).lintegral_comp_emb (homeomorphUnitSphereProd E1).measurableEmbedding
        (fun p : sphere (0 : E1) 1 × Ioi (0 : ℝ) => h_rad (p.2 : ℝ))
      simp_rw [show ∀ x' : ({0}ᶜ : Set E1),
        h_rad ((homeomorphUnitSphereProd E1 x').2 : ℝ) = h_rad ‖x'.1‖ from
        fun x' => by simp [homeomorphUnitSphereProd_apply_snd_coe]] at h2
      have hm_prod : Measurable (fun p : sphere (0 : E1) 1 × Ioi (0 : ℝ) => h_rad (p.2 : ℝ)) :=
        hh_meas.comp (continuous_subtype_val.comp continuous_snd).measurable
      rw [h2, lintegral_prod _ hm_prod.aemeasurable]
      simp_rw [lintegral_const]
      rw [mul_comm]; congr 1
      have h_rad_m : Measurable (fun ρ : Ioi (0 : ℝ) => h_rad (ρ : ℝ)) :=
        hh_meas.comp continuous_subtype_val.measurable
      rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel, Measure.volumeIoiPow,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h_rad_m]
      simp only [Pi.mul_apply]
      have hcomp_Ioi := (measurePreserving_subtype_comap (volume : Measure ℝ)
        (measurableSet_Ioi (a := (0 : ℝ)))).lintegral_comp_emb
        (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ))))
        (fun ρ : ℝ => ENNReal.ofReal (ρ ^ k) * h_rad ρ)
      rw [← hcomp_Ioi]
    simp_rw [hpolar]
    rw [lintegral_const_mul' _ _ (measure_ne_top _ _), ← mul_assoc]
    have hm_pair : Measurable (Function.uncurry fun (t ρ : ℝ) =>
        ENNReal.ofReal (ρ ^ k) *
          (ENNReal.ofReal (Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) *
            f (t / Real.sqrt (t ^ 2 + ρ ^ 2)))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hf.comp (measurable_fst.div (by fun_prop))))
    rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    have hscale_t : ∀ ρ ∈ Ioi (0 : ℝ),
        ∫⁻ t : ℝ,
            ENNReal.ofReal (ρ ^ k) *
              (ENNReal.ofReal (Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) *
                f (t / Real.sqrt (t ^ 2 + ρ ^ 2))) =
          ∫⁻ s : ℝ,
            ENNReal.ofReal (ρ ^ (k + 1) * Real.exp (-(ρ ^ 2 * (1 + s ^ 2)) / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      have himg : (fun s : ℝ => ρ * s) '' (univ : Set ℝ) = univ := by
        ext t; simp only [mem_image, mem_univ, true_and, iff_true]
        exact ⟨t / ρ, mul_div_cancel₀ t hρ0.ne'⟩
      have hchg := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun s _ => by simpa [mul_one] using (hasDerivAt_id s).const_mul ρ)
        ((mul_right_injective₀ hρ0.ne').injOn)
        (fun t : ℝ =>
          ENNReal.ofReal (ρ ^ k) *
            (ENNReal.ofReal (Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) *
              f (t / Real.sqrt (t ^ 2 + ρ ^ 2))))
      rw [himg, Measure.restrict_univ] at hchg; rw [hchg]
      refine lintegral_congr fun s => ?_
      have hsq : Real.sqrt ((ρ * s) ^ 2 + ρ ^ 2) = ρ * Real.sqrt (1 + s ^ 2) := by
        rw [show (ρ * s) ^ 2 + ρ ^ 2 = ρ ^ 2 * (1 + s ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0.le]
      have hdiv : ρ * s / Real.sqrt ((ρ * s) ^ 2 + ρ ^ 2) = s / Real.sqrt (1 + s ^ 2) := by
        rw [hsq, mul_div_mul_left _ _ hρ0.ne']
      rw [abs_of_pos hρ0, hdiv, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg hρ0.le k))]
      congr 2
      rw [show ρ * ρ ^ k = ρ ^ (k + 1) by rw [pow_succ, mul_comm]]
      congr 1; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hscale_t]
    have hm_pair2 : Measurable (Function.uncurry fun (ρ s : ℝ) =>
        ENNReal.ofReal (ρ ^ (k + 1) * Real.exp (-(ρ ^ 2 * (1 + s ^ 2)) / 2)) *
          f (s / Real.sqrt (1 + s ^ 2))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hf.comp (measurable_snd.div (by fun_prop)))
    rw [lintegral_lintegral_swap hm_pair2.aemeasurable]
    have hscale_ρ : ∀ s : ℝ,
        ∫⁻ ρ in Ioi (0 : ℝ),
            ENNReal.ofReal (ρ ^ (k + 1) * Real.exp (-(ρ ^ 2 * (1 + s ^ 2)) / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)) =
          I0 * (f (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal ((1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2))) := by
      intro s
      have h1s : 0 < 1 + s ^ 2 := by positivity
      set α : ℝ := (Real.sqrt (1 + s ^ 2))⁻¹
      have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr h1s)
      have himg : (fun u : ℝ => α * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext ρ; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, h⟩ => h ▸ mul_pos hα hu,
          fun hρ => ⟨ρ / α, div_pos hρ hα, mul_div_cancel₀ ρ hα.ne'⟩⟩
      have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (fun u _ => by simpa [mul_one] using ((hasDerivAt_id u).const_mul α).hasDerivWithinAt)
        ((mul_right_injective₀ hα.ne').injOn)
        (fun ρ : ℝ =>
          ENNReal.ofReal (ρ ^ (k + 1) * Real.exp (-(ρ ^ 2 * (1 + s ^ 2)) / 2)) *
            f (s / Real.sqrt (1 + s ^ 2)))
      rw [himg] at hchg; rw [hchg]
      have hα_pow : α * α ^ (k + 1) = (1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2) := by
        have h1 : α * α ^ (k + 1) = α ^ (k + 2) := by ring
        rw [h1]; dsimp only [α]
        rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (k + 2),
          ← Real.rpow_mul h1s.le, ← Real.rpow_neg h1s.le]
        congr 1; ring
      have hpt : ∀ u ∈ Ioi (0 : ℝ),
          ENNReal.ofReal |α| *
              (ENNReal.ofReal ((α * u) ^ (k + 1) * Real.exp (-((α * u) ^ 2 * (1 + s ^ 2)) / 2)) *
                f (s / Real.sqrt (1 + s ^ 2))) =
            (f (s / Real.sqrt (1 + s ^ 2)) *
                ENNReal.ofReal ((1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2))) *
              ENNReal.ofReal (u ^ (k + 1) * Real.exp (-(u ^ 2) / 2)) := by
        intro u _
        have hsq : (α * u) ^ 2 * (1 + s ^ 2) = u ^ 2 := by
          dsimp only [α]; rw [mul_pow, inv_pow, Real.sq_sqrt h1s.le]; field_simp [h1s.ne']
        rw [abs_of_pos hα, hsq, mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul hα.le]
        have hrearr :
            α * (α ^ (k + 1) * u ^ (k + 1) * Real.exp (-(u ^ 2) / 2)) =
              (1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2) * (u ^ (k + 1) * Real.exp (-(u ^ 2) / 2)) := by
          rw [← hα_pow]; ring
        rw [hrearr, ENNReal.ofReal_mul (Real.rpow_nonneg h1s.le _)]
        ring
      have hm_u : Measurable (fun u : ℝ =>
          ENNReal.ofReal (u ^ (k + 1) * Real.exp (-(u ^ 2) / 2))) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ hm_u, mul_comm]
    simp_rw [hscale_ρ]
    have hm_s : Measurable (fun s : ℝ =>
        f (s / Real.sqrt (1 + s ^ 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2))) :=
      (hf.comp (measurable_id.div (by fun_prop))).mul
        (ENNReal.measurable_ofReal.comp
          ((continuous_const.add (continuous_pow 2)).measurable.pow_const _))
    rw [lintegral_const_mul _ hm_s, ← mul_assoc]
    congr 1
    let ψ : ℝ → ℝ := fun t => t / Real.sqrt (1 - t ^ 2)
    have hψ_sq : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 + ψ t ^ 2 = (1 - t ^ 2)⁻¹ := fun t ⟨h1, h2⟩ => by
      have hpos : 0 < 1 - t ^ 2 := by nlinarith
      dsimp only [ψ]; rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
    have hψ_inv : ∀ t ∈ Ioo (-1 : ℝ) 1, ψ t / Real.sqrt (1 + ψ t ^ 2) = t := fun t ht => by
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [hψ_sq t ht, Real.sqrt_inv]
      dsimp only [ψ]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
    have hψ_img : ψ '' Ioo (-1 : ℝ) 1 = univ := by
      ext s; simp only [mem_image, mem_Ioo, mem_univ, iff_true]
      have h1s : 0 < 1 + s ^ 2 := by positivity
      let t := s / Real.sqrt (1 + s ^ 2)
      have ht_sq : t ^ 2 = s ^ 2 / (1 + s ^ 2) := by
        dsimp only [t]; rw [div_pow, Real.sq_sqrt h1s.le]
      have ht_lt : t ^ 2 < 1 := by rw [ht_sq, div_lt_one h1s]; linarith
      refine ⟨t, abs_lt.mp (by nlinarith [sq_abs t]), ?_⟩
      have h1t : 1 - t ^ 2 = (1 + s ^ 2)⁻¹ := by rw [ht_sq]; field_simp [h1s.ne']; ring
      dsimp only [ψ, t]
      rw [h1t, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1s).ne']
    have hψ_inj : InjOn ψ (Ioo (-1 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h => by
      rw [← hψ_inv t₁ ht₁, ← hψ_inv t₂ ht₂, h]
    have hψ_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivWithinAt ψ ((1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Ioo (-1 : ℝ) 1) t := by
      intro t ⟨h1, h2⟩
      have hpos : 0 < 1 - t ^ 2 := by nlinarith
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      have hd_div := (hasDerivAt_id t).div (hd1.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
      have hval :
          (1 * Real.sqrt (1 - t ^ 2) - t * (-2 * t / (2 * Real.sqrt (1 - t ^ 2)))) /
              Real.sqrt (1 - t ^ 2) ^ 2 = (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
        have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
        rw [Real.sq_sqrt hpos.le]
        have hlhs :
            (1 * Real.sqrt (1 - t ^ 2) - t * (-2 * t / (2 * Real.sqrt (1 - t ^ 2)))) /
                (1 - t ^ 2) = 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) := by
          field_simp [hpos.ne', hsq_pos.ne']; nlinarith [Real.sq_sqrt hpos.le]
        rw [hlhs, Real.sqrt_eq_rpow,
          show (1 - t ^ 2) * (1 - t ^ 2) ^ (1 / 2 : ℝ) = (1 - t ^ 2) ^ ((3 : ℝ) / 2) by
            conv_lhs => arg 1; rw [← Real.rpow_one (1 - t ^ 2)]
            rw [← Real.rpow_add hpos]; norm_num,
          one_div, ← Real.rpow_neg hpos.le]
        congr 1; ring
      convert hd_div.hasDerivWithinAt using 1
      · rfl
      · exact hval.symm
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hψ_deriv hψ_inj
      (fun s : ℝ =>
        f (s / Real.sqrt (1 + s ^ 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-((k + 2 : ℕ) : ℝ) / 2)))
    rw [hψ_img, Measure.restrict_univ] at hchg; rw [hchg]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), hψ_inv t ht, hψ_sq t ht,
      mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
    congr 2
    rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    congr 1; push_cast; ring
  have hC : C = ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) - 1) / ballVolumeRatio (k + 2)) := by
    have h1 := hgauss_eq (fun _ => 1) measurable_const
    rw [hcyl (fun _ => 1) measurable_const, lintegral_const, measure_univ, one_mul] at h1
    simp_rw [one_mul] at h1
    rw [lintegral_Ioo_one_sub_sq_rpow (by omega : 2 ≤ k + 2)] at h1
    have hA_pos : 0 < ballVolumeRatio (k + 2) := ballVolumeRatio_pos (by omega)
    have hd1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hmul := congrArg (· * ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) - 1) / ballVolumeRatio (k + 2)))
      h1.symm
    rw [mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hA_pos.le hd1.le), one_mul] at hmul
    have hcancel : ballVolumeRatio (k + 2) / (((k + 2 : ℕ) : ℝ) - 1) *
        ((((k + 2 : ℕ) : ℝ) - 1) / ballVolumeRatio (k + 2)) = 1 := by
      field_simp [hA_pos.ne', hd1.ne']
    rwa [hcancel, ENNReal.ofReal_one, mul_one] at hmul
  rw [hgauss_eq g hg, hcyl g hg, hC]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Spherical Slice / Cylindrical Coarea Formula (`ℝ≥0∞` form):**
for any Euclidean space `E` with `d = finrank ℝ E ≥ 2`, any unit vector `e : E` (`‖e‖ = 1`),
and any measurable `g : ℝ → ℝ≥0∞`:
$$\int_{S^{d-1}} g(\langle u, e\rangle)\,d\sigma_d(u)
  = \frac{d - 1}{A_d} \int_{-1}^1 g(t)\,(1 - t^2)^{(d - 3)/2}\,dt.$$ -/
theorem lintegral_comp_inner_sphereProb
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : sphere (0 : E) 1, g ⟪u.1, e⟫ ∂(sphereProb (volume : Measure E)) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) - 1) / ballVolumeRatio (Module.finrank ℝ E)) *
        ∫⁻ t in Ioo (-1 : ℝ) 1,
          g t * ENNReal.ofReal ((1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2)) := by
  set d := Module.finrank ℝ E
  obtain ⟨k, hk⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hcard_orth : Module.finrank ℝ (ℝ ∙ e)ᗮ = k + 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    have h2 : Module.finrank ℝ (ℝ ∙ e) = 1 :=
      finrank_span_singleton (fun h => by rw [h, norm_zero] at he; norm_num at he)
    omega
  let b_orth := stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ
  let f : Fin (k + 2) → E := fun i =>
    if h : i.val = 0 then e else (b_orth ⟨i.val - 1, by omega⟩ : E)
  have hf_orth : Orthonormal ℝ f := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp only [f]; split_ifs
      · exact he
      · exact b_orth.orthonormal.1 _
    · dsimp only [f]; split_ifs with hi hj
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b_orth _).2
      · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b_orth _).2
      · have hne : (⟨i.val - 1, by omega⟩ : Fin (Module.finrank ℝ (ℝ ∙ e)ᗮ)) ≠
            ⟨j.val - 1, by omega⟩ := fun h => hij (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
        exact b_orth.orthonormal.2 hne
  let b : OrthonormalBasis (Fin (k + 2)) ℝ E :=
    Module.Basis.toOrthonormalBasis (basisOfOrthonormalOfCardEqFinrank hf_orth (by simp [d, hk]))
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hf_orth)
  have hb0 : b 0 = e := by
    dsimp only [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    simp [f]
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) := b.repr
  have hU_mem : ∀ u : sphere (0 : E) 1, U u.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    fun u => by rw [mem_sphere_zero_iff_norm, U.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2
  have hU_symm_mem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      U.symm u.1 ∈ sphere (0 : E) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, U.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2
  let sU : sphere (0 : E) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    { toFun := fun u => ⟨U u.1, hU_mem u⟩
      invFun := fun u => ⟨U.symm u.1, hU_symm_mem u⟩
      left_inv := fun u => Subtype.ext (U.symm_apply_apply u.1)
      right_inv := fun u => Subtype.ext (U.apply_symm_apply u.1)
      continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk hU_mem
      continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk hU_symm_mem }
  have hsU_mp : MeasurePreserving sU (sphereProb (volume : Measure E))
      (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin (k + 2))))) := by
    have hU_mp : MeasurePreserving U volume volume := b.measurePreserving_repr
    have htoS : MeasurePreserving sU (volume : Measure E).toSphere
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))).toSphere := by
      refine ⟨sU.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sU.continuous.measurable hs,
        Measure.toSphere_apply' _ (sU.continuous.measurable hs), Measure.toSphere_apply' _ hs,
        show Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) by
          rw [finrank_euclideanSpace_fin]; exact hk]
      congr 1
      have hpre : Ioo (0 : ℝ) 1 • (Subtype.val '' (sU ⁻¹' s)) =
          U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
        ext x
        simp only [Set.mem_smul, mem_image, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨t, ht, _, ⟨u, hu, hUs, rfl⟩, rfl⟩
          exact ⟨t, ht, U u, ⟨U u, by simpa [mem_sphere_zero_iff_norm] using hu, hUs, rfl⟩,
            by rw [map_smul]⟩
        · rintro ⟨t, ht, _, ⟨v, hv, hvs, rfl⟩, hUx⟩
          refine ⟨t, ht, U.symm v,
            ⟨U.symm v, by simpa [mem_sphere_zero_iff_norm] using hv, ?_, rfl⟩, ?_⟩
          · change sU ⟨U.symm v, _⟩ ∈ s
            have heq : sU ⟨U.symm v, by simpa [mem_sphere_zero_iff_norm] using hv⟩ = ⟨v, hv⟩ := by
              ext; simp [sU]
            rwa [heq]
          · apply U.injective; rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hUx]
      rw [hpre, hU_mp.measure_preimage (measurableSet_sphericalSector hs one_pos).nullMeasurableSet]
    refine ⟨htoS.measurable, ?_⟩
    have huniv : (volume : Measure E).toSphere Set.univ =
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))).toSphere Set.univ := by
      simpa using htoS.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [sphereProb, sphereProb, huniv, Measure.map_smul, htoS.map_eq]
    exact htoS.measurable.aemeasurable
  have hcomp := hsU_mp.lintegral_comp_emb sU.measurableEmbedding
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 => g (u.1.ofLp 0))
  have hpt : ∀ u : sphere (0 : E) 1, g ((sU u).1.ofLp 0) = g ⟪u.1, e⟫ := fun u => by
    congr 1; change (b.repr u.1).ofLp 0 = ⟪u.1, e⟫
    rw [b.repr_apply_apply, hb0, real_inner_comm]
  simp_rw [hpt] at hcomp
  rw [hcomp, lintegral_comp_coord_sphereProb_euclidean k hg]
  simp only [d, hk]

/-- **Spherical Slice / Cylindrical Coarea Formula (Bochner integral form):**
for any Euclidean space `E` with `d = finrank ℝ E ≥ 2`, any unit vector `e : E`, and any
continuous `g : ℝ → ℝ`:
$$\int_{S^{d-1}} g(\langle u, e\rangle)\,d\sigma_d(u)
  = \frac{d - 1}{A_d} \int_{-1}^1 g(t)\,(1 - t^2)^{(d - 3)/2}\,dt.$$ -/
theorem integral_comp_inner_sphereProb [Nontrivial E]
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : sphere (0 : E) 1, g ⟪u.1, e⟫ ∂(sphereProb (volume : Measure E)) =
      (((Module.finrank ℝ E : ℝ) - 1) / ballVolumeRatio (Module.finrank ℝ E)) *
        ∫ t in Ioo (-1 : ℝ) 1, g t * (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) := by
  set d := Module.finrank ℝ E
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hA_pos : 0 < ballVolumeRatio d := ballVolumeRatio_pos (by omega)
  have hconst_pos : 0 < ((d : ℝ) - 1) / ballVolumeRatio d := div_pos hd1 hA_pos
  have hint_I : ∀ f : ℝ → ℝ, Continuous f →
      IntegrableOn (fun t : ℝ => f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))
        (Ioo (-1 : ℝ) 1) volume := by
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ((integrableOn_one_sub_sq_rpow hd).const_mul M).mono'
      (hf.measurable.mul (measurable_one_sub_sq_rpow _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    have hnn : 0 ≤ (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2.le⟩) hnn
  have hnonneg : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
      ∫ u : sphere (0 : E) 1, f ⟪u.1, e⟫ ∂(sphereProb (volume : Measure E)) =
        (((d : ℝ) - 1) / ballVolumeRatio d) *
          ∫ t in Ioo (-1 : ℝ) 1, f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    intro f hf hf0
    have hlin := lintegral_comp_inner_sphereProb hd he
      (g := fun t => ENNReal.ofReal (f t)) (ENNReal.measurable_ofReal.comp hf.measurable)
    have hint_S : Integrable (fun u : sphere (0 : E) 1 => f ⟪u.1, e⟫)
        (sphereProb (volume : Measure E)) :=
      (hf.comp (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlin_lhs : ∫⁻ u : sphere (0 : E) 1, ENNReal.ofReal (f ⟪u.1, e⟫)
        ∂(sphereProb (volume : Measure E)) =
        ENNReal.ofReal (∫ u : sphere (0 : E) 1, f ⟪u.1, e⟫ ∂(sphereProb (volume : Measure E))) :=
      (ofReal_integral_eq_lintegral_ofReal hint_S (ae_of_all _ fun u => hf0 _)).symm
    have hpt_rhs : ∀ t ∈ Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (f t) * ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
          ENNReal.ofReal (f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := fun t _ =>
      (ENNReal.ofReal_mul (hf0 t)).symm
    rw [hlin_lhs, setLIntegral_congr_fun measurableSet_Ioo hpt_rhs] at hlin
    have hnn_I : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t : ℝ => f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        mul_nonneg (hf0 t) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_I f hf) hnn_I,
      ← ENNReal.ofReal_mul hconst_pos.le] at hlin
    have hres := congrArg ENNReal.toReal hlin
    rw [ENNReal.toReal_ofReal (integral_nonneg fun u => hf0 _),
      ENNReal.toReal_ofReal (mul_nonneg hconst_pos.le
        (setIntegral_nonneg measurableSet_Ioo fun t ht =>
          mul_nonneg (hf0 t) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)))] at hres
    exact hres
  let gp : ℝ → ℝ := fun t => max (g t) 0
  let gm : ℝ → ℝ := fun t => max (-g t) 0
  have hgp_cont : Continuous gp := hg.max continuous_const
  have hgm_cont : Continuous gm := hg.neg.max continuous_const
  have hsub : ∀ t, g t = gp t - gm t := fun t => by
    dsimp only [gp, gm]
    rcases le_total 0 (g t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hint_S : ∀ f : ℝ → ℝ, Continuous f →
      Integrable (fun u : sphere (0 : E) 1 => f ⟪u.1, e⟫) (sphereProb (volume : Measure E)) :=
    fun f hf =>
      (hf.comp (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h1 : (fun u : sphere (0 : E) 1 => g ⟪u.1, e⟫) =
      fun u => gp ⟪u.1, e⟫ - gm ⟪u.1, e⟫ := funext fun u => hsub _
  have h2 : (fun t : ℝ => g t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      fun t => gp t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) -
        gm t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := funext fun t => by rw [hsub t, sub_mul]
  rw [h1, integral_sub (hint_S gp hgp_cont) (hint_S gm hgm_cont),
    hnonneg gp hgp_cont (fun _ => le_max_right _ _),
    hnonneg gm hgm_cont (fun _ => le_max_right _ _), ← mul_sub,
    ← integral_sub (hint_I gp hgp_cont) (hint_I gm hgm_cont), ← h2]

/-! ### 3. Exact Spherical Cap & Slab Measures, Derivatives, and Sharp Bounds -/

/-- Exact integral formula for the spherical cap measure (`d ≥ 2`, `h ∈ [-1, 1]`):
$$\sigma_d(\{u : \langle u, e\rangle \ge h\})
  = \frac{d - 1}{A_d} \int_h^1 (1 - t^2)^{(d - 3)/2}\,dt.$$ -/
theorem sphereProb_sphereCap_eq_integral
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh1 : -1 ≤ h) (hh2 : h ≤ 1) :
    (sphereProb (volume : Measure E)).real (sphereCap e h) =
      (((Module.finrank ℝ E : ℝ) - 1) / ballVolumeRatio (Module.finrank ℝ E)) *
        ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) := by
  set d := Module.finrank ℝ E
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hconst_pos : 0 < ((d : ℝ) - 1) / ballVolumeRatio d :=
    div_pos hd1 (ballVolumeRatio_pos (by omega))
  have hlin := lintegral_comp_inner_sphereProb hd he
    (g := (Ici h).indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator measurableSet_Ici)
  have hlhs : ∫⁻ u : sphere (0 : E) 1, (Ici h).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫
      ∂(sphereProb (volume : Measure E)) = sphereProb (volume : Measure E) (sphereCap e h) := by
    have hind : (fun u : sphere (0 : E) 1 => (Ici h).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫) =
        (sphereCap e h).indicator 1 := by
      ext u; by_cases hu : h ≤ ⟪u.1, e⟫ <;> simp [sphereCap, hu]
    rw [hind, lintegral_indicator_one (measurableSet_sphereCap e h)]
  have hrhs :
      ∫⁻ t in Ioo (-1 : ℝ) 1,
          (Ici h).indicator (1 : ℝ → ℝ≥0∞) t *
            ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
        ∫⁻ t in Ioo h 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    simp_rw [show ∀ t : ℝ, (Ici h).indicator (1 : ℝ → ℝ≥0∞) t *
        ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
        (Ici h).indicator (fun x => ENNReal.ofReal ((1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))) t from
      fun t => by by_cases ht : h ≤ t <;> simp [ht]]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hae : (Ici h ∩ Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo h 1 := by
      have hset : Ici h ∩ Ioo (-1 : ℝ) 1 = Ioo h 1 ∪ ({h} ∩ Ioo (-1 : ℝ) 1) := by
        ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨ht, h1, h2⟩
          rcases eq_or_lt_of_le ht with rfl | hgt
          · exact Or.inr ⟨rfl, h1, h2⟩
          · exact Or.inl ⟨hgt, h2⟩
        · rintro (⟨hgt, h2⟩ | ⟨rfl, h1, h2⟩)
          · exact ⟨hgt.le, lt_of_le_of_lt hh1 hgt, h2⟩
          · exact ⟨le_rfl, h1, h2⟩
      rw [hset]
      exact union_ae_eq_left_of_ae_eq_empty
        (ae_eq_empty.mpr (measure_mono_null inter_subset_left (measure_singleton h)))
    exact setLIntegral_congr hae
  rw [hlhs, hrhs] at hlin
  have hint_I := (integrableOn_one_sub_sq_rpow hd).mono_set (Ioo_subset_Ioo_left hh1)
  have hnn_I : 0 ≤ᵐ[volume.restrict (Ioo h 1)]
      fun t : ℝ => (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh1]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_I hnn_I,
    ← ENNReal.ofReal_mul hconst_pos.le] at hlin
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_ofReal (mul_nonneg hconst_pos.le
    (setIntegral_nonneg measurableSet_Ioo fun t ht =>
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh1]) _))] at hreal
  exact hreal

/-- Exact derivative of the spherical cap measure on `(-1, 1)`:
$$\frac{d}{dh} \sigma_d(\mathrm{cap}(e, h)) = -\frac{d - 1}{A_d} (1 - h^2)^{(d - 3)/2}.$$ -/
theorem hasDerivAt_sphereProb_sphereCap
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => (sphereProb (volume : Measure E)).real (sphereCap e x))
      (-(((Module.finrank ℝ E : ℝ) - 1) / ballVolumeRatio (Module.finrank ℝ E)) *
        (1 - h ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2)) h := by
  set d := Module.finrank ℝ E
  set c : ℝ := ((d : ℝ) - 1) / ballVolumeRatio d
  let g : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hg_cont : ContinuousOn g (Ioo (-1 : ℝ) 1) := fun t ht =>
    (((continuous_const.sub (continuous_pow 2)).continuousAt).rpow_const
      (Or.inl (by nlinarith [ht.1, ht.2] : (1 - t ^ 2) ≠ 0))).continuousWithinAt
  have hint_full : IntegrableOn g (Ioo (-1 : ℝ) 1) volume := integrableOn_one_sub_sq_rpow hd
  have heq_nhds : ∀ x ∈ Ioo (-1 : ℝ) 1,
      (sphereProb (volume : Measure E)).real (sphereCap e x) =
        c * (∫ t in Ioo (0 : ℝ) 1, g t) - c * (∫ t in (0 : ℝ)..x, g t) := by
    intro x hx
    rw [sphereProb_sphereCap_eq_integral hd he hx.1.le hx.2.le]
    have hsplit : (∫ t in Ioo x 1, g t) = (∫ t in Ioo (0 : ℝ) 1, g t) - ∫ t in (0 : ℝ)..x, g t := by
      rcases le_total 0 x with h0x | hx0
      · rw [intervalIntegral.integral_of_le h0x, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc h0x hx.2.le,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hint_full.mono_set (Ioo_subset_Ioo (by norm_num) hx.2.le)).congr_set_ae
              Ioo_ae_eq_Ioc.symm)
            ((hint_full.mono_set (Ioo_subset_Ioo_left hx.1.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)]
        ring
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx0,
          ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← Ioc_union_Ioc_eq_Ioc hx0 zero_le_one,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hint_full.mono_set (Ioo_subset_Ioo hx.1.le zero_le_one)).congr_set_ae
              Ioo_ae_eq_Ioc.symm)
            ((hint_full.mono_set (Ioo_subset_Ioo_left (by norm_num))).congr_set_ae
              Ioo_ae_eq_Ioc.symm)]
        ring
    rw [hsplit, mul_sub]
  have hf_deriv : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g h) h := by
    have hint_int : IntervalIntegrable g volume 0 h :=
      (hg_cont.mono fun x hx => by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      ).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_int
      (measurable_one_sub_sq_rpow _).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hh))
  have hmain : HasDerivAt
      (fun x => c * (∫ t in Ioo (0 : ℝ) 1, g t) - c * (∫ t in (0 : ℝ)..x, g t)) (-c * g h) h := by
    convert (hasDerivAt_const h (c * ∫ t in Ioo (0 : ℝ) 1, g t)).sub (hf_deriv.const_mul c) using 1
    ring
  exact hmain.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hh) heq_nhds)

/-- Exact spherical slab measure (`d ≥ 2`, `h ∈ [0, 1]`):
$$\sigma_d(\{u : |\langle u, e\rangle| \le h\})
  = \frac{2(d - 1)}{A_d} \int_0^h (1 - t^2)^{(d - 3)/2}\,dt.$$ -/
theorem sphereProb_sphereSlab_eq_integral
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (volume : Measure E)).real (sphereSlab e h) =
      (2 * ((Module.finrank ℝ E : ℝ) - 1) / ballVolumeRatio (Module.finrank ℝ E)) *
        ∫ t in Ioo (0 : ℝ) h, (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) := by
  set d := Module.finrank ℝ E
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hconst_pos : 0 < ((d : ℝ) - 1) / ballVolumeRatio d :=
    div_pos hd1 (ballVolumeRatio_pos (by omega))
  have hlin := lintegral_comp_inner_sphereProb hd he
    (g := (Icc (-h) h).indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator measurableSet_Icc)
  have hlhs : ∫⁻ u : sphere (0 : E) 1, (Icc (-h) h).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫
      ∂(sphereProb (volume : Measure E)) = sphereProb (volume : Measure E) (sphereSlab e h) := by
    have hind : (fun u : sphere (0 : E) 1 => (Icc (-h) h).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫) =
        (sphereSlab e h).indicator 1 := by
      ext u; by_cases hu : |⟪u.1, e⟫| ≤ h
      · simp [sphereSlab, hu, abs_le.mp hu]
      · simp [sphereSlab, hu,
          show ¬(-h ≤ ⟪u.1, e⟫ ∧ ⟪u.1, e⟫ ≤ h) from fun c => hu (abs_le.mpr c)]
    rw [hind, lintegral_indicator_one (measurableSet_sphereSlab e h)]
  have hrhs :
      ∫⁻ t in Ioo (-1 : ℝ) 1,
          (Icc (-h) h).indicator (1 : ℝ → ℝ≥0∞) t *
            ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
        2 * ∫⁻ t in Ioo (0 : ℝ) h, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    simp_rw [show ∀ t : ℝ, (Icc (-h) h).indicator (1 : ℝ → ℝ≥0∞) t *
        ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
        (Icc (-h) h).indicator (fun x => ENNReal.ofReal ((1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))) t from
      fun t => by by_cases ht : t ∈ Icc (-h) h <;> simp [ht]]
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hae : (Icc (-h) h ∩ Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-h) 0 ∪ Ioo 0 h := by
      have hsub : Ioo (-h) 0 ∪ Ioo 0 h ⊆ Icc (-h) h ∩ Ioo (-1 : ℝ) 1 := by
        rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hdiff : (Icc (-h) h ∩ Ioo (-1 : ℝ) 1) \ (Ioo (-h) 0 ∪ Ioo 0 h) ⊆ {-h, 0, h} := by
        rintro t ⟨⟨⟨h1, h2⟩, _⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
        simp only [mem_insert_iff, mem_singleton_iff]
        by_cases hlt : t < 0
        · left; by_contra hne
          exact not_le_of_gt hlt (hnot.1 (lt_of_le_of_ne h1 (Ne.symm hne)))
        · by_cases h0 : t = 0
          · exact Or.inr (Or.inl h0)
          · right; right; linarith [hnot.2 (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0))]
      exact (MeasureTheory.ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
          measure_mono_null hdiff (Set.Finite.measure_zero (Set.toFinite _) volume)⟩).symm
    rw [setLIntegral_congr hae,
      lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]),
      lintegral_neg_Ioo_one_sub_sq_rpow d h, ← two_mul]
  rw [hlhs, hrhs] at hlin
  have hint_I := (integrableOn_one_sub_sq_rpow hd).mono_set
    (Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hh1)
  have hnn_I : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) h)]
      fun t : ℝ => (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh1]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_I hnn_I,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
    ← ENNReal.ofReal_mul hconst_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg hconst_pos.le (by norm_num))] at hlin
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hconst_pos.le (by norm_num))
    (setIntegral_nonneg measurableSet_Ioo fun t ht =>
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh1]) _))] at hreal
  rw [Measure.real, hreal]; ring

/-- Exact derivative of the squared-coordinate CDF `t ↦ σ_d({u | ⟪u, e⟫² ≤ t})` on `(0, 1)`:
$$G_d'(t) = \frac{t^{-1/2}(1 - t)^{(d - 3)/2}}{B(1 / 2, (d - 1) / 2)}.$$ -/
theorem hasDerivAt_sphereProb_inner_sq_le
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x => (sphereProb (volume : Measure E)).real {u : sphere (0 : E) 1 | ⟪u.1, e⟫ ^ 2 ≤ x})
      (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) /
        ProbabilityTheory.beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) t := by
  set d := Module.finrank ℝ E
  set c : ℝ := 2 * ((d : ℝ) - 1) / ballVolumeRatio d
  let g : ℝ → ℝ := fun s => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hg_cont : ContinuousOn g (Ioo (-1 : ℝ) 1) := fun s hs =>
    (((continuous_const.sub (continuous_pow 2)).continuousAt).rpow_const
      (Or.inl (by nlinarith [hs.1, hs.2] : (1 - s ^ 2) ≠ 0))).continuousWithinAt
  have heq_nhds : ∀ x ∈ Ioo (0 : ℝ) 1,
      (sphereProb (volume : Measure E)).real {u : sphere (0 : E) 1 | ⟪u.1, e⟫ ^ 2 ≤ x} =
        c * ∫ s in (0 : ℝ)..Real.sqrt x, g s := by
    intro x hx
    have hset : {u : sphere (0 : E) 1 | ⟪u.1, e⟫ ^ 2 ≤ x} = sphereSlab e (Real.sqrt x) := by
      ext u; simp only [mem_ofPred_eq, sphereSlab]
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff hx.1.le]
    have hsq1 : Real.sqrt x ≤ 1 := by
      have := Real.sqrt_le_sqrt hx.2.le; rwa [Real.sqrt_one] at this
    rw [hset, sphereProb_sphereSlab_eq_integral hd he (Real.sqrt_nonneg x) hsq1,
      intervalIntegral.integral_of_le (Real.sqrt_nonneg x), integral_Ioc_eq_integral_Ioo]
  have hsq_mem : Real.sqrt t ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr ht.1, by have := Real.sqrt_lt_sqrt ht.1.le ht.2; rwa [Real.sqrt_one] at this⟩
  have hF_deriv : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g (Real.sqrt t)) (Real.sqrt t) := by
    have hint_int : IntervalIntegrable g volume 0 (Real.sqrt t) :=
      (hg_cont.mono (by
        rw [uIcc_of_le hsq_mem.1.le]
        exact Icc_subset_Ioo (by norm_num) hsq_mem.2)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_int
      (measurable_one_sub_sq_rpow _).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hsq_mem.1], hsq_mem.2⟩))
  have hcomp : HasDerivAt (fun x => c * ∫ s in (0 : ℝ)..Real.sqrt x, g s)
      (c * (g (Real.sqrt t) * (1 / (2 * Real.sqrt t)))) t :=
    (hF_deriv.comp t (Real.hasDerivAt_sqrt ht.1.ne')).const_mul c
  have hval : c * (g (Real.sqrt t) * (1 / (2 * Real.sqrt t))) =
      t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 3) / 2) /
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) := by
    dsimp only [c, g]
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
    have hb_ne : ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).ne'
    have ht_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    rw [Real.sq_sqrt ht.1.le, ballVolumeRatio_eq_beta hd, Real.sqrt_eq_rpow,
      Real.rpow_neg ht.1.le]
    field_simp [hd1.ne', hb_ne, ht_ne]
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq_nhds)

private lemma integrableOn_mul_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d)
    {h : ℝ} (hh1 : -1 ≤ h) :
    IntegrableOn (fun t : ℝ => t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo h 1) volume := by
  refine ((integrableOn_one_sub_sq_rpow hd).mono_set (Ioo_subset_Ioo_left hh1)).mono'
    (measurable_id.mul (measurable_one_sub_sq_rpow _)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  have hnn : 0 ≤ (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh1]) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (abs_le.mpr ⟨by linarith [ht.1, hh1], ht.2.le⟩)

/-- Exact antiderivative helper on `(h, 1)`:
`∫_{t ∈ (h, 1)} t * (1 - t²)^((d-3)/2) dt = (1 - h²)^((d-1)/2) / (d - 1)`. -/
private lemma setIntegral_Ioo_mul_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d)
    {h : ℝ} (hh1 : -1 < h) (hh2 : h < 1) :
    ∫ t in Ioo h 1, t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) =
      (1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / ((d : ℝ) - 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  let F : ℝ → ℝ := fun t => -((1 - t ^ 2) ^ (((d : ℝ) - 1) / 2)) / ((d : ℝ) - 1)
  have hF_cont : ContinuousOn F (Icc h 1) := fun _ _ =>
    ((((continuous_const.sub (continuous_pow 2)).rpow_const
      (fun _ => Or.inr (by positivity : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2))).neg).div_const
      _).continuousWithinAt
  have hF_deriv : ∀ t ∈ Ioo h 1, HasDerivAt F (t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hh1]
    have hd_in : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    convert (hd_in.rpow_const (Or.inl hpos.ne') (p := ((d : ℝ) - 1) / 2)).neg.div_const
      ((d : ℝ) - 1) using 1
    rw [show ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 by ring]
    field_simp [hd1.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh2.le hF_cont hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hh2.le).mpr
      (integrableOn_mul_one_sub_sq_rpow hd hh1.le))
  rw [intervalIntegral.integral_of_le hh2.le, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]; dsimp only [F]
  rw [one_pow, sub_self, Real.zero_rpow (by positivity), neg_zero, zero_div, zero_sub, neg_div,
    neg_neg]

/-- **Two-Sided Spherical Cap Lower Bound:**
for `d = finrank ℝ E ≥ 2`, `‖e‖ = 1`, and `h ∈ (0, 1)`,
$$\frac{(1 - h^2)^{(d - 1)/2}}{A_d} \le \sigma_d(\mathrm{cap}(e, h)).$$ -/
theorem sphereProb_sphereCap_ge
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (1 - h ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) / ballVolumeRatio (Module.finrank ℝ E) ≤
      (sphereProb (volume : Measure E)).real (sphereCap e h) := by
  set d := Module.finrank ℝ E
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hA_pos : 0 < ballVolumeRatio d := ballVolumeRatio_pos (by omega)
  rw [sphereProb_sphereCap_eq_integral hd he (by linarith) hh1.le]
  have hmono : ∫ t in Ioo h 1, t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) ≤
      ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    setIntegral_mono_on (integrableOn_mul_one_sub_sq_rpow hd (by linarith))
      ((integrableOn_one_sub_sq_rpow hd).mono_set (Ioo_subset_Ioo_left (by linarith)))
      measurableSet_Ioo fun t ht =>
        mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh0]) _) ht.2.le
  rw [setIntegral_Ioo_mul_one_sub_sq_rpow hd (by linarith) hh1] at hmono
  calc
    (1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / ballVolumeRatio d
      = (((d : ℝ) - 1) / ballVolumeRatio d) *
          ((1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / ((d : ℝ) - 1)) := by
        field_simp [hd1.ne', hA_pos.ne']
    _ ≤ (((d : ℝ) - 1) / ballVolumeRatio d) *
          ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
        mul_le_mul_of_nonneg_left hmono (div_nonneg hd1.le hA_pos.le)

/-- **Two-Sided Spherical Cap Upper Bound:**
for `d = finrank ℝ E ≥ 2`, `‖e‖ = 1`, and `h ∈ (0, 1)`,
$$\sigma_d(\mathrm{cap}(e, h)) \le \frac{(1 - h^2)^{(d - 1)/2}}{A_d\, h}.$$ -/
theorem sphereProb_sphereCap_le
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
      (1 - h ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) /
        (ballVolumeRatio (Module.finrank ℝ E) * h) := by
  set d := Module.finrank ℝ E
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hA_pos : 0 < ballVolumeRatio d := ballVolumeRatio_pos (by omega)
  rw [sphereProb_sphereCap_eq_integral hd he (by linarith) hh1.le]
  have hmono : ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) ≤
      ∫ t in Ioo h 1, h⁻¹ * (t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
    setIntegral_mono_on
      ((integrableOn_one_sub_sq_rpow hd).mono_set (Ioo_subset_Ioo_left (by linarith)))
      ((integrableOn_mul_one_sub_sq_rpow hd (by linarith)).const_mul h⁻¹)
      measurableSet_Ioo fun t ht => by
        have hnn : 0 ≤ (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
          Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hh0]) _
        have h1 : 1 ≤ h⁻¹ * t := by rw [← div_eq_inv_mul, one_le_div hh0]; exact ht.1.le
        rw [← mul_assoc]; exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h1 hnn)
  rw [integral_const_mul, setIntegral_Ioo_mul_one_sub_sq_rpow hd (by linarith) hh1] at hmono
  calc
    (((d : ℝ) - 1) / ballVolumeRatio d) * ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)
      ≤ (((d : ℝ) - 1) / ballVolumeRatio d) *
          (h⁻¹ * ((1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hmono (div_nonneg hd1.le hA_pos.le)
    _ = (1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / (ballVolumeRatio d * h) := by
        field_simp [hd1.ne', hA_pos.ne', hh0.ne']

/-- **Small-Cap Bound:**
for `d = finrank ℝ E ≥ 2`, `‖e‖ = 1`, and `h ∈ [1 / 2, 1]`,
$$\sigma_d(\mathrm{cap}(e, h)) \le (1 - h^2)^{(d - 1)/2}.$$ -/
theorem sphereProb_sphereCap_le_rpow
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {h : ℝ} (hh0 : 1 / 2 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
      (1 - h ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  rcases eq_or_lt_of_le hh1 with rfl | hlt
  · rw [sphereProb_sphereCap_eq_integral hd he (by norm_num) le_rfl]
    have hd1 : (0 : ℝ) < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd; linarith
    simp [Real.zero_rpow hd1.ne']
  · have hup := sphereProb_sphereCap_le hd he (by linarith) hlt
    have hA := pi_le_ballVolumeRatio hd
    exact hup.trans
      (div_le_self (Real.rpow_nonneg (by nlinarith) _) (by nlinarith [Real.pi_gt_three]))

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Ball's Exponential Spherical Cap Bound:**
for EVERY dimension `d = finrank ℝ E ≥ 1`, every unit vector `e : E`, and every `h ∈ [0, 1]`,
$$\sigma_d(\mathrm{cap}(e, h)) \le e^{-d h^2 / 2}.$$ -/
theorem sphereProb_sphereCap_le_exp [Nontrivial E]
    {e : E} (he : ‖e‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) * h ^ 2 / 2) := by
  set d := Module.finrank ℝ E
  have hle_one : ∀ s : Set (sphere (0 : E) 1), (sphereProb (volume : Measure E)).real s ≤ 1 :=
    fun s => (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  rcases eq_or_lt_of_le hh0 with rfl | hpos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero]; exact hle_one _
  by_cases hd1 : d = 1
  · have hhalf : (sphereProb (volume : Measure E)).real (sphereCap e h) ≤ 1 / 2 := by
      have hdisj : Disjoint (sphereCap e h)
          (sphereMap (LinearIsometryEquiv.neg ℝ) ⁻¹' sphereCap e h) :=
        Set.disjoint_left.mpr fun u hu1 hu2 => by
          have h1 : h ≤ ⟪u.1, e⟫ := hu1
          have h2 : h ≤ ⟪(sphereMap (LinearIsometryEquiv.neg ℝ) u).1, e⟫ := hu2
          rw [sphereMap_coe] at h2
          change h ≤ ⟪-u.1, e⟫ at h2
          rw [inner_neg_left] at h2; linarith
      have hm1 := measurableSet_sphereCap e h
      have hpre : (sphereProb (volume : Measure E)).real
          (sphereMap (LinearIsometryEquiv.neg ℝ) ⁻¹' sphereCap e h) =
          (sphereProb (volume : Measure E)).real (sphereCap e h) := by
        rw [Measure.real, Measure.real,
          (measurePreserving_sphereNeg_sphereProb (volume : Measure E)).measure_preimage
            hm1.nullMeasurableSet]
      have hsum :
          (sphereProb (volume : Measure E)).real (sphereCap e h) +
            (sphereProb (volume : Measure E)).real
              (sphereMap (LinearIsometryEquiv.neg ℝ) ⁻¹' sphereCap e h) ≤ 1 := by
        rw [← measureReal_union hdisj
          (hm1.preimage (sphereMap (LinearIsometryEquiv.neg ℝ)).continuous.measurable)]
        exact hle_one _
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(d : ℝ) * h ^ 2 / 2) := by
      rw [hd1, Nat.cast_one]
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
        exact exp_half_lt_two.le
      exact h2.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact hhalf.trans hexp_ge
  have hd2 : 2 ≤ d := by have := Module.finrank_pos (R := ℝ) (M := E); omega
  rcases eq_or_lt_of_le hh1 with rfl | hlt1
  · rw [sphereProb_sphereCap_eq_integral hd2 he (by norm_num) le_rfl]
    simp [(Real.exp_pos _).le]
  have h1h : 0 < 1 - h ^ 2 := by nlinarith
  have hrpow_exp : ∀ {p : ℝ}, 0 ≤ p →
      (1 - h ^ 2) ^ p ≤ Real.exp (-p * h ^ 2) := fun {p} hp => by
    calc (1 - h ^ 2) ^ p ≤ (Real.exp (-(h ^ 2))) ^ p :=
          Real.rpow_le_rpow h1h.le (by linarith [Real.add_one_le_exp (-(h ^ 2))]) hp
      _ = Real.exp (-p * h ^ 2) := by rw [← Real.exp_mul]; congr 1; ring
  by_cases hlog : h ^ 2 ≤ Real.log 2
  · let τ : ℝ → ℝ := fun s => Real.sqrt (h ^ 2 + (1 - h ^ 2) * s ^ 2)
    have hτ_img : τ '' Ioo (0 : ℝ) 1 = Ioo h 1 := by
      ext t; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        have hs2 : 0 < s ^ 2 ∧ s ^ 2 < 1 := ⟨sq_pos_of_pos hs0, by nlinarith⟩
        exact ⟨by rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith),
          by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)⟩
      · rintro ⟨ht1, ht2⟩
        let s := Real.sqrt ((t ^ 2 - h ^ 2) / (1 - h ^ 2))
        have hnum : 0 < t ^ 2 - h ^ 2 := by nlinarith
        refine ⟨s, ⟨Real.sqrt_pos.mpr (div_pos hnum h1h),
          by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (div_nonneg hnum.le h1h.le)
              ((div_lt_one h1h).mpr (by nlinarith))⟩, ?_⟩
        dsimp only [τ, s]
        rw [Real.sq_sqrt (div_nonneg hnum.le h1h.le), mul_div_cancel₀ _ h1h.ne',
          add_sub_cancel, Real.sqrt_sq (lt_trans hpos ht1).le]
    have hτ_inj : InjOn τ (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h => by
      have hsq : τ s₁ ^ 2 = τ s₂ ^ 2 := congrArg (· ^ 2) h
      dsimp only [τ] at hsq
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      exact (sq_eq_sq₀ hs₁.1.le hs₂.1.le).mp (by nlinarith)
    have hτ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt τ ((1 - h ^ 2) * s / τ s) (Ioo (0 : ℝ) 1) s := fun s _ => by
      have hrad : 0 < h ^ 2 + (1 - h ^ 2) * s ^ 2 := by positivity
      have hd_in : HasDerivAt (fun x : ℝ => h ^ 2 + (1 - h ^ 2) * x ^ 2)
          ((1 - h ^ 2) * (2 * s)) s := by
        convert (hasDerivAt_const s (h ^ 2)).add
          ((hasDerivAt_pow 2 s).const_mul (1 - h ^ 2)) using 1; ring
      convert (hd_in.sqrt hrad.ne').hasDerivWithinAt using 1; dsimp only [τ]; ring
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hτ_deriv hτ_inj
      (fun t : ℝ => ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)))
    rw [hτ_img] at hchg
    have hle_lin :
        ∫⁻ t in Ioo h 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) ≤
          ENNReal.ofReal ((1 - h ^ 2) ^ (((d : ℝ) - 2) / 2)) *
            ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
      rw [hchg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hτ_pos : 0 < τ s := Real.sqrt_pos.mpr (by positivity)
      have hderiv_le : |(1 - h ^ 2) * s / τ s| ≤ Real.sqrt (1 - h ^ 2) := by
        rw [abs_of_pos (div_pos (mul_pos h1h hs.1) hτ_pos), div_le_iff₀ hτ_pos]
        have hsq : ((1 - h ^ 2) * s) ^ 2 ≤ (Real.sqrt (1 - h ^ 2) * τ s) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt h1h.le, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg h, hs.1]
        nlinarith [mul_nonneg h1h.le hs.1.le, mul_nonneg (Real.sqrt_nonneg (1 - h ^ 2)) hτ_pos.le]
      have h1τ : 1 - τ s ^ 2 = (1 - h ^ 2) * (1 - s ^ 2) := by
        dsimp only [τ]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Real.rpow_nonneg h1h.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h1τ, Real.mul_rpow h1h.le h1s.le]
      calc
        |(1 - h ^ 2) * s / τ s| *
            ((1 - h ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
          ≤ Real.sqrt (1 - h ^ 2) *
              ((1 - h ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
            mul_le_mul_of_nonneg_right hderiv_le
              (mul_nonneg (Real.rpow_nonneg h1h.le _) (Real.rpow_nonneg h1s.le _))
        _ = (1 - h ^ 2) ^ (((d : ℝ) - 2) / 2) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
            rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add h1h]; congr 2; ring
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2; linarith
    have hA_pos : 0 < ballVolumeRatio d := ballVolumeRatio_pos (by omega)
    have hhalf_val :
        ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) =
          ENNReal.ofReal (ballVolumeRatio d / (2 * ((d : ℝ) - 1))) := by
      have hmul := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_Ioo_zero_one_one_sub_sq_rpow hd2)
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
            one_div],
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmul
      rw [hmul]; congr 1; field_simp [hd1_pos.ne']
    rw [hhalf_val, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1h.le _)] at hle_lin
    have hcap_le_half :
        (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
          (1 / 2 : ℝ) * (1 - h ^ 2) ^ (((d : ℝ) - 2) / 2) := by
      rw [sphereProb_sphereCap_eq_integral hd2 he (by linarith) hlt1.le]
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_one_sub_sq_rpow hd2).mono_set (Ioo_subset_Ioo_left (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
          Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hpos]) _)] at hle_lin
      have htoReal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg h1h.le _)
        (div_nonneg hA_pos.le (by positivity)))).mp hle_lin
      calc
        (((d : ℝ) - 1) / ballVolumeRatio d) * ∫ t in Ioo h 1, (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)
          ≤ (((d : ℝ) - 1) / ballVolumeRatio d) *
              ((1 - h ^ 2) ^ (((d : ℝ) - 2) / 2) * (ballVolumeRatio d / (2 * ((d : ℝ) - 1)))) :=
            mul_le_mul_of_nonneg_left htoReal (div_nonneg hd1_pos.le hA_pos.le)
        _ = (1 / 2 : ℝ) * (1 - h ^ 2) ^ (((d : ℝ) - 2) / 2) := by
            field_simp [hd1_pos.ne', hA_pos.ne']
    have hd2_nn : (0 : ℝ) ≤ ((d : ℝ) - 2) / 2 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2; linarith
    have hhalf_e : (1 / 2 : ℝ) * Real.exp (h ^ 2) ≤ 1 := by
      have := Real.exp_le_exp.mpr hlog; rw [Real.exp_log two_pos] at this; linarith
    calc
      (sphereProb (volume : Measure E)).real (sphereCap e h)
        ≤ (1 / 2 : ℝ) * (1 - h ^ 2) ^ (((d : ℝ) - 2) / 2) := hcap_le_half
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(((d : ℝ) - 2) / 2) * h ^ 2) :=
          mul_le_mul_of_nonneg_left (hrpow_exp hd2_nn) (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.exp (h ^ 2)) * Real.exp (-(d : ℝ) * h ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(d : ℝ) * h ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hhalf_e (Real.exp_pos _).le
      _ = Real.exp (-(d : ℝ) * h ^ 2 / 2) := one_mul _
  · push Not at hlog
    have hd1_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2; linarith
    have hlog_ge : (1 / 2 : ℝ) < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log two_pos]; exact exp_half_lt_two
    have hA_pos : 0 < ballVolumeRatio d := ballVolumeRatio_pos (by omega)
    have hAh_gt : Real.exp (h ^ 2 / 2) ≤ ballVolumeRatio d * h := by
      have he_le : Real.exp (h ^ 2 / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans exp_half_lt_two.le
      have hpi : (3 : ℝ) < ballVolumeRatio d :=
        lt_of_lt_of_le Real.pi_gt_three (pi_le_ballVolumeRatio hd2)
      have hAh_sq : (2 : ℝ) ^ 2 ≤ (ballVolumeRatio d * h) ^ 2 := by
        rw [mul_pow]; nlinarith [lt_trans hlog_ge hlog]
      nlinarith [mul_pos hA_pos hpos]
    calc
      (sphereProb (volume : Measure E)).real (sphereCap e h)
        ≤ (1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) / (ballVolumeRatio d * h) :=
          sphereProb_sphereCap_le hd2 he hpos hlt1
      _ ≤ Real.exp (-(((d : ℝ) - 1) / 2) * h ^ 2) / (ballVolumeRatio d * h) :=
          div_le_div_of_nonneg_right (hrpow_exp hd1_nn) (mul_pos hA_pos hpos).le
      _ = (Real.exp (h ^ 2 / 2) / (ballVolumeRatio d * h)) * Real.exp (-(d : ℝ) * h ^ 2 / 2) := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(d : ℝ) * h ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (mul_pos hA_pos hpos)).mpr hAh_gt)
            (Real.exp_pos _).le
      _ = Real.exp (-(d : ℝ) * h ^ 2 / 2) := one_mul _

end SliceAndCaps

end

end ConvexGeom
