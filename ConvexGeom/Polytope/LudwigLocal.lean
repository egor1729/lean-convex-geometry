/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.ParaboloidGluing

import ConvexGeom.Volume.Quantization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Ludwig's Local Laguerre–Delone Limit and Positivity

This module completes the local Laguerre–Delone theory on `[0, 1]^m` by combining the
interior-site limit (`tendsto_ldelErrInterior` in `ConvexGeom.Polytope.ParaboloidLocal`) with
the boundary-gluing theorem (`exists_boundaryModified_lowerEnvelope` in
`ConvexGeom.Polytope.ParaboloidGluing`).

## Main statements

* `ConvexGeom.tendsto_ldelErr`: **Ludwig's local Laguerre–Delone limit** (`ludwig_local`,
  Ludwig 1999, §2, Lemmas 3–4): for every `m ≥ 1`, `N^{2/m} ldelErr m N → ENNReal.ofReal L`.
* `ConvexGeom.ldelConst_pos`: `0 < ldelConst m` for every `m ≥ 1`.

## References

* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*][ludwig1999],
  §2, Lemmas 3–4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace ConvexGeom

public section

section LudwigLocal

private lemma tendsto_ldelErr_zero {m : ℕ} (hm : 1 ≤ m) {L_int : ℝ}
    (hL_tend : Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N)
      atTop (𝓝 (ENNReal.ofReal L_int))) :
    Tendsto (ldelErr m) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have hinv_zero : Tendsto (fun N : ℕ => ((N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)))⁻¹) atTop (𝓝 0) := by
    have hreal : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
    have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal (((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))⁻¹))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hNpos _), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_rpow_of_nonneg hNpos.le hexp_pos.le]
  have hprod_zero : Tendsto (fun N : ℕ =>
      ((N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ *
        ((N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N)) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul hinv_zero (Or.inr ENNReal.ofReal_ne_top)
      hL_tend (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ≥0∞) < N := Nat.cast_pos.mpr hN
  have hrpow_ne0 : (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 :=
    (ENNReal.rpow_pos hN_pos (ENNReal.natCast_ne_top N)).ne'
  have hrpow_top : (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp_pos.le (ENNReal.natCast_ne_top N)
  calc ldelErr m N ≤ ldelErrInterior m N := ldelErr_le_ldelErrInterior m N
    _ = ((N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ *
          ((N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hrpow_ne0 hrpow_top, one_mul]

private lemma ldelErr_eventually_gluing_params {m : ℕ} (hm : 1 ≤ m)
    {γ δ₀ δ_min η ε₀ : ℝ} (hγ0 : 0 < γ) (hδ₀_pos : 0 < δ₀) (hδ_min_pos : 0 < δ_min)
    (hη_eq : η = δ_min ^ 2 / 2000) (hε₀_pos : 0 < ε₀)
    (hcm_err : 2 * (m : ℝ) * (γ / (64 * (m : ℝ) * δ₀)) ^ (-(2 : ℝ) / (m : ℝ)) ≤ γ)
    (hldel_zero : Tendsto (ldelErr m) atTop (𝓝 0)) :
    let c : ℝ := γ / (64 * (m : ℝ) * δ₀)
    let M_f : ℕ → ℕ := fun N => Nat.floor ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    ∀ᶠ N in atTop,
      1 ≤ N ∧ 1 ≤ M_f N ∧
      (1 : ℝ) / (M_f N : ℝ) < δ_min / 16 ∧
      (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) + η < δ_min ^ 2 / 16 ∧
      4 * m * (Nat.floor (6 * δ₀ * (M_f N : ℝ)) + 2) * (M_f N + 1) ^ (m - 1) ≤
        Nat.floor (γ * (N : ℝ)) ∧
      (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * ((m : ℝ) / (2 * (M_f N : ℝ) ^ 2)) ≤ γ ∧
      ldelErr m N < ENNReal.ofReal (ε₀ / 2) := by
  intro c M_f
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < c := by positivity
  have hcN_tend : Tendsto (fun N : ℕ => (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
  have hM_tend : Tendsto (fun N : ℕ => (M_f N : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_)
      (hcN_tend.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    linarith [Nat.lt_floor_add_one ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))]
  have h1 : ∀ᶠ N in atTop, (1 : ℕ) ≤ N := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ N in atTop, (2 : ℝ) ≤ (M_f N : ℝ) := hM_tend.eventually_ge_atTop 2
  have h3 : ∀ᶠ N in atTop, 16 / δ_min < (M_f N : ℝ) := hM_tend.eventually_gt_atTop (16 / δ_min)
  have h4 : ∀ᶠ N in atTop, Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) < (M_f N : ℝ) :=
    hM_tend.eventually_gt_atTop _
  have h5 : ∀ᶠ N in atTop, 2 / δ₀ < (M_f N : ℝ) := hM_tend.eventually_gt_atTop (2 / δ₀)
  have h6 : ∀ᶠ N in atTop, (1 : ℝ) + 1 / (M_f N : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hdiv : Tendsto (fun N : ℕ => (1 : ℝ) / (M_f N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM_tend
    have hlim : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (M_f N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    exact (hlim.eventually (Iio_mem_nhds hgt)).mono fun _ h => h.le
  have h7 : ∀ᶠ (N : ℕ) in atTop, (2 : ℝ) ≤ (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
    hcN_tend.eventually_ge_atTop 2
  have h8 : ∀ᶠ N in atTop, ldelErr m N < ENNReal.ofReal (ε₀ / 2) :=
    hldel_zero.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε₀_pos)))
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with N hN1 hM2 hM3 hM4 hM5 hM6 hN7 hE8
  have hM_ge1 : 1 ≤ M_f N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ M_f N)
  have hM_pos : (0 : ℝ) < M_f N := by linarith
  refine ⟨hN1, hM_ge1, ?_, ?_, ?_, ?_, hE8⟩
  · rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hδ_min_pos).mp hM3; linarith
  · have hsq : 8 * (m : ℝ) / δ_min ^ 2 < (M_f N : ℝ) ^ 2 := by
      calc 8 * (m : ℝ) / δ_min ^ 2
          = (Real.sqrt (8 * (m : ℝ) / δ_min ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (M_f N : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (8 * (m : ℝ) / δ_min ^ 2)]
    have hterm : (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) < δ_min ^ 2 / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ (sq_pos_of_pos hδ_min_pos)).mp hsq; linarith
    rw [hη_eq]; linarith [sq_pos_of_pos hδ_min_pos]
  · have hM_pow : ((M_f N : ℝ)) ^ m ≤ c * (N : ℝ) := by
      have hfl : (M_f N : ℝ) ≤ (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
        Nat.floor_le (by positivity)
      calc (M_f N : ℝ) ^ m ≤ ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ hM_pos.le hfl m
        _ = (c * (N : ℝ)) ^ (((1 : ℝ) / (m : ℝ)) * (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = c * (N : ℝ) := by rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hratio : ((M_f N + 1 : ℝ)) ^ (m - 1) ≤ 2 * (M_f N : ℝ) ^ (m - 1) := by
      have hpow1 : (1 + 1 / (M_f N : ℝ)) ^ (m - 1) ≤ (1 + 1 / (M_f N : ℝ)) ^ m :=
        pow_le_pow_right₀ (by linarith [one_div_pos.mpr hM_pos]) (Nat.sub_le m 1)
      have hpow2 : (1 + 1 / (M_f N : ℝ)) ^ m ≤ 2 := by
        calc (1 + 1 / (M_f N : ℝ)) ^ m
            ≤ ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hM6 m
          _ = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hfac : ((M_f N : ℝ) + 1) ^ (m - 1) =
          (1 + 1 / (M_f N : ℝ)) ^ (m - 1) * (M_f N : ℝ) ^ (m - 1) := by
        rw [← mul_pow]; congr 1; field_simp [hM_pos.ne']
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (pow_nonneg hM_pos.le _)
    have hfl_le : (Nat.floor (6 * δ₀ * (M_f N : ℝ)) : ℝ) + 2 ≤ 8 * δ₀ * (M_f N : ℝ) := by
      have h1 := Nat.floor_le (by positivity : 0 ≤ 6 * δ₀ * (M_f N : ℝ))
      have h2 : 2 < (M_f N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hM5
      linarith
    have hreal_bound :
        ((4 * m * (Nat.floor (6 * δ₀ * (M_f N : ℝ)) + 2) * (M_f N + 1) ^ (m - 1) : ℕ) : ℝ) ≤
          γ * (N : ℝ) := by
      push_cast
      have hmul_pow : (M_f N : ℝ) * (M_f N : ℝ) ^ (m - 1) = (M_f N : ℝ) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      calc (4 : ℝ) * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M_f N : ℝ)) : ℝ) + 2) *
            ((M_f N : ℝ) + 1) ^ (m - 1)
          ≤ 4 * (m : ℝ) * (8 * δ₀ * (M_f N : ℝ)) * (2 * (M_f N : ℝ) ^ (m - 1)) := by
            have hA := mul_le_mul_of_nonneg_left hfl_le (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
            have hB : 0 ≤ 4 * (m : ℝ) * (8 * δ₀ * (M_f N : ℝ)) := by positivity
            exact mul_le_mul hA hratio (by positivity) hB
        _ = 64 * (m : ℝ) * δ₀ * ((M_f N : ℝ) * (M_f N : ℝ) ^ (m - 1)) := by ring
        _ = 64 * (m : ℝ) * δ₀ * (M_f N : ℝ) ^ m := by rw [hmul_pow]
        _ ≤ 64 * (m : ℝ) * δ₀ * (c * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_pow (by positivity)
        _ = γ * (N : ℝ) := by dsimp only [c]; field_simp [hm_pos.ne', hδ₀_pos.ne']
    exact Nat.le_floor hreal_bound
  · have hM_ge_half : (1 / 2) * (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤ (M_f N : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
      linarith
    have hM_sq : (1 / 4) * (c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) ≤ (M_f N : ℝ) ^ 2 := by
      have h1 : ((1 / 2) * (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ^ 2 ≤ (M_f N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_ge_half 2
      calc (1 / 4) * (c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ))
          = ((1 / 2) * (c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num; ring_nf
        _ ≤ (M_f N : ℝ) ^ 2 := h1
    have hdiv : (m : ℝ) / (2 * (M_f N : ℝ) ^ 2) ≤
        2 * (m : ℝ) * (c * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)) := by
      rw [show -(2 : ℝ) / (m : ℝ) = -((2 : ℝ) / (m : ℝ)) by ring, Real.rpow_neg (by positivity),
        div_le_iff₀ (by positivity)]
      have h1 : (c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
          ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h2 := mul_le_mul_of_nonneg_left hM_sq (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) *
        ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹)
      calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
        _ = (m : ℝ) * ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
              ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹) := by rw [h1]
        _ = 4 * (m : ℝ) * ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ *
              ((1 / 4) * (c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ))) := by ring
        _ ≤ 4 * (m : ℝ) * ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ * (M_f N : ℝ) ^ 2 := h2
        _ = 2 * (m : ℝ) * ((c * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ *
              (2 * (M_f N : ℝ) ^ 2) := by
            ring
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    calc (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * ((m : ℝ) / (2 * (M_f N : ℝ) ^ 2))
        ≤ (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            (2 * (m : ℝ) * (c * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * (m : ℝ) * c ^ (-(2 : ℝ) / (m : ℝ)) := by
          rw [Real.mul_rpow hc_pos.le hN_pos.le]
          have hcancel :
              (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) = 1 := by
            rw [← Real.rpow_add hN_pos, neg_div, add_neg_cancel, Real.rpow_zero]
          calc (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
                (2 * (m : ℝ) * (c ^ (-(2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))))
              = 2 * (m : ℝ) * c ^ (-(2 : ℝ) / (m : ℝ)) *
                  ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by ring
            _ = 2 * (m : ℝ) * c ^ (-(2 : ℝ) / (m : ℝ)) := by rw [hcancel, mul_one]
      _ ≤ γ := hcm_err

private lemma ldelErrInterior_le_glued {m K N M_N : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {γ δ₀ η ε₀ : ℝ} (hγ0 : 0 < γ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (h2m_K : (2 : ℝ) ^ m / (K : ℝ) ≤ γ) (hη_pos : 0 < η)
    (hη_small : 3 * Real.sqrt (2 * η) < (3 : ℝ)⁻¹ ^ K * δ₀ / 8)
    (hε₀_pos : 0 < ε₀)
    (hε₀ : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ (unitCube m) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube m) →
      (∫ x in unitCube m, |f x - ‖x‖ ^ 2|) ≤ ε₀ →
      ∀ x ∈ innerCube m ((3 : ℝ)⁻¹ ^ K * δ₀), |f x - ‖x‖ ^ 2| ≤ η)
    (hM1 : 1 ≤ M_N) (hM_step : (1 : ℝ) / (M_N : ℝ) < (3 : ℝ)⁻¹ ^ K * δ₀ / 16)
    (hM_quad : (m : ℝ) / (4 * (M_N : ℝ) ^ 2) + η < ((3 : ℝ)⁻¹ ^ K * δ₀) ^ 2 / 16)
    (hvert_ov : 4 * m * (Nat.floor (6 * δ₀ * (M_N : ℝ)) + 2) * (M_N + 1) ^ (m - 1) ≤
      Nat.floor (γ * (N : ℝ)))
    (hlt_ε : ldelErr m N < ENNReal.ofReal (ε₀ / 2)) :
    ldelErrInterior m (N + Nat.floor (γ * (N : ℝ))) ≤
      ENNReal.ofReal (1 + γ) * ldelErr m N +
        ENNReal.ofReal ((m : ℝ) / (2 * (M_N : ℝ) ^ 2)) := by
  classical
  have hδ_min_pos : 0 < (3 : ℝ)⁻¹ ^ K * δ₀ := by positivity
  refine ENNReal.le_of_forall_pos_le_add fun ξ hξ _ => ?_
  have hlt_min : ldelErr m N <
      min (ldelErr m N + ENNReal.ofReal (ξ / (1 + γ))) (ENNReal.ofReal (ε₀ / 2)) := by
    refine lt_min ?_ hlt_ε
    have hfin : ldelErr m N ≠ ⊤ := ne_top_of_lt (hlt_ε.trans ENNReal.ofReal_lt_top)
    exact ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  unfold ldelErr at hlt_min
  simp only [iInf_lt_iff] at hlt_min
  rcases hlt_min with ⟨s, p, b, hcard, hval_lt⟩
  have hval_lt_ε : ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤ ε₀ := by
    have h1 : ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) <
        ENNReal.ofReal (ε₀ / 2) := lt_of_lt_of_le hval_lt (min_le_right _ _)
    have h2 : ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| < ε₀ / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε₀_pos)).mp h1
    linarith
  have hval_lt_add :
      ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) <
        ldelErr m N + ENNReal.ofReal (ξ / (1 + γ)) :=
    lt_of_lt_of_le hval_lt (min_le_left _ _)
  have hle_eq := lowerEnvelope_laguerreVertices_eq (H := cubeHalfspaces m)
    (by rw [hPolyhedron_cubeHalfspaces]; exact (isCompact_unitCube m).isBounded) p b
  rw [hPolyhedron_cubeHalfspaces] at hle_eq
  obtain ⟨S_pb, hS_card, hS_dom, hle_val⟩ : ∃ S_pb : Finset (EuclideanSpace ℝ (Fin m) × ℝ),
      S_pb.card ≤ N ∧
      unitCube m ⊆ convexHull ℝ (Prod.fst '' (S_pb : Set (EuclideanSpace ℝ (Fin m) × ℝ))) ∧
      ∀ x ∈ unitCube m, lowerEnvelope S_pb x = piecewiseAffineMax p b x := by
    refine ⟨_, ?_, hle_eq.1.symm.subset, hle_eq.2⟩
    convert (Finset.card_image_le (f := fun v => (v, piecewiseAffineMax p b v))
      (s := laguerreVertices (cubeHalfspaces m) p b)).trans hcard
  have hS_linfty :
      ∀ x ∈ innerCube m ((3 : ℝ)⁻¹ ^ K * δ₀), |lowerEnvelope S_pb x - ‖x‖ ^ 2| ≤ η := by
    have hpb_int :
        IntegrableOn (fun x => |piecewiseAffineMax p b x - ‖x‖ ^ 2|) (unitCube m) :=
      (((continuous_piecewiseAffineMax p b).sub
        (continuous_norm.pow 2)).abs).continuousOn.integrableOn_compact
        (isCompact_unitCube m)
    have hpb_linfty := hε₀ (piecewiseAffineMax p b)
      ((convexOn_piecewiseAffineMax p b).subset (subset_univ _) (convex_unitCube m))
      hpb_int hval_lt_ε
    intro x hx
    rw [hle_val x (innerCube_subset_unitCube hδ_min_pos.le hx)]
    exact hpb_linfty x hx
  obtain ⟨S_star, n_star, p_star, b_star, _, _, hp_int, _, hcard_star, hverts_star, _, _, _,
    herr_star⟩ := exists_boundaryModified_lowerEnvelope hm hS_dom hK hδ₀_pos hδ₀_le
      hη_pos.le hS_linfty hη_small hM1 hM_step hM_quad
  have hcard_N' : (laguerreVertices (cubeHalfspaces m) p_star b_star).card ≤
      N + Nat.floor (γ * (N : ℝ)) := by
    omega
  have hmem_int : ldelErrInterior m (N + Nat.floor (γ * (N : ℝ))) ≤
      ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|) :=
    iInf_le_of_le n_star (iInf_le_of_le p_star (iInf_le_of_le b_star
      (iInf_le_of_le hp_int (iInf_le_of_le hcard_N' le_rfl))))
  have herr_le : ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| ≤
      (1 + γ) * (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) +
        (m : ℝ) / (2 * (M_N : ℝ) ^ 2) := by
    have heq_int : ∫ x in unitCube m, |lowerEnvelope S_pb x - ‖x‖ ^ 2| =
        ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| :=
      setIntegral_congr_fun (measurableSet_unitCube m) fun x hx => by rw [hle_val x hx]
    rw [heq_int] at herr_star
    have hnn : 0 ≤ ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| :=
      setIntegral_nonneg (measurableSet_unitCube m) fun _ _ => abs_nonneg _
    exact herr_star.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by linarith) hnn) le_rfl)
  calc ldelErrInterior m (N + Nat.floor (γ * (N : ℝ)))
      ≤ ENNReal.ofReal ((1 + γ) * (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) +
          (m : ℝ) / (2 * (M_N : ℝ) ^ 2)) :=
        hmem_int.trans (ENNReal.ofReal_le_ofReal herr_le)
    _ = ENNReal.ofReal (1 + γ) *
          ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) +
          ENNReal.ofReal ((m : ℝ) / (2 * (M_N : ℝ) ^ 2)) := by
        rw [ENNReal.ofReal_add (by
            exact mul_nonneg (by linarith) (setIntegral_nonneg (measurableSet_unitCube m)
              fun _ _ => abs_nonneg _)) (by positivity),
          ENNReal.ofReal_mul (by linarith)]
    _ ≤ ENNReal.ofReal (1 + γ) * (ldelErr m N + ENNReal.ofReal (ξ / (1 + γ))) +
          ENNReal.ofReal ((m : ℝ) / (2 * (M_N : ℝ) ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (1 + γ) * ldelErr m N +
          ENNReal.ofReal ((m : ℝ) / (2 * (M_N : ℝ) ^ 2)) + ENNReal.ofReal ξ := by
        rw [mul_add, ← ENNReal.ofReal_mul (by linarith),
          mul_div_cancel₀ _ (by linarith : (1 + γ) ≠ 0)]
        ring
    _ = ENNReal.ofReal (1 + γ) * ldelErr m N +
          ENNReal.ofReal ((m : ℝ) / (2 * (M_N : ℝ) ^ 2)) + (ξ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]

private lemma ldelErr_liminf_step_gamma {m : ℕ} (hm : 1 ≤ m) {L_int : ℝ}
    (hL_tend : Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N)
      atTop (𝓝 (ENNReal.ofReal L_int)))
    (hldel_zero : Tendsto (ldelErr m) atTop (𝓝 0)) {γ : ℝ} (hγ0 : 0 < γ) :
    ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ)) * L_int) ≤
      ENNReal.ofReal (1 + γ) *
        liminf (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N) atTop +
        ENNReal.ofReal γ := by
  set f : ℕ → ℝ≥0∞ := fun N => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N
  set g : ℕ → ℝ≥0∞ := fun N => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  let K : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ m / γ))
  have hK : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h2m_K : (2 : ℝ) ^ m / (K : ℝ) ≤ γ := by
    have h1 : (2 : ℝ) ^ m / γ ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [div_le_iff₀ hK_pos]
    exact (div_le_iff₀ hγ0).mp h1 |>.trans_eq (mul_comm _ _)
  let δ₀ : ℝ := min (1 / 12) ((γ / (64 * (m : ℝ))) * (γ / (2 * (m : ℝ))) ^ ((m : ℝ) / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 12 := min_le_left _ _
  let c : ℝ := γ / (64 * (m : ℝ) * δ₀)
  have hcm_err : 2 * (m : ℝ) * c ^ (-(2 : ℝ) / (m : ℝ)) ≤ γ := by
    have hδ_bound : δ₀ ≤ (γ / (64 * (m : ℝ))) * (γ / (2 * (m : ℝ))) ^ ((m : ℝ) / 2) :=
      min_le_right _ _
    have hc_ge : (γ / (2 * (m : ℝ))) ^ (-((m : ℝ) / 2)) ≤ c := by
      rw [Real.rpow_neg (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
      dsimp only [c]
      have h1 : 64 * (m : ℝ) * δ₀ ≤ γ * (γ / (2 * (m : ℝ))) ^ ((m : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hδ_bound (by positivity : (0 : ℝ) ≤ 64 * (m : ℝ))
        field_simp [hm_pos.ne'] at this ⊢; linarith
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      linarith
    have hpow : c ^ (-(2 : ℝ) / (m : ℝ)) ≤ γ / (2 * (m : ℝ)) := by
      have hneg : -(2 : ℝ) / (m : ℝ) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr hexp_pos.le
      calc c ^ (-(2 : ℝ) / (m : ℝ))
          ≤ ((γ / (2 * (m : ℝ))) ^ (-((m : ℝ) / 2))) ^ (-(2 : ℝ) / (m : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hc_ge hneg
        _ = (γ / (2 * (m : ℝ))) ^ ((-((m : ℝ) / 2)) * (-(2 : ℝ) / (m : ℝ))) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = γ / (2 * (m : ℝ)) := by
            have hex : (-((m : ℝ) / 2)) * (-(2 : ℝ) / (m : ℝ)) = 1 := by
              field_simp [hm_pos.ne']
            rw [hex, Real.rpow_one]
    calc 2 * (m : ℝ) * c ^ (-(2 : ℝ) / (m : ℝ))
        ≤ 2 * (m : ℝ) * (γ / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = γ := by field_simp [hm_pos.ne']
  set δ_min : ℝ := (3 : ℝ)⁻¹ ^ K * δ₀
  have hδ_min_pos : 0 < δ_min := by positivity
  let η : ℝ := δ_min ^ 2 / 2000
  have hη_pos : 0 < η := by positivity
  have hη_small : 3 * Real.sqrt (2 * η) < δ_min / 8 := by
    have h1 : 2 * η < (δ_min / 24) ^ 2 := by dsimp only [η]; nlinarith [sq_pos_of_pos hδ_min_pos]
    have h2 := (Real.sqrt_lt' (by positivity : 0 < δ_min / 24)).mpr h1
    linarith
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_l1_to_linfty_cube hm hδ_min_pos hη_pos
  let M_f : ℕ → ℕ := fun N => Nat.floor ((c * (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
  let N' : ℕ → ℕ := fun N => N + Nat.floor (γ * (N : ℝ))
  have hN'_tend : Tendsto N' atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right N _) tendsto_id
  have hev_all := ldelErr_eventually_gluing_params hm hγ0 hδ₀_pos hδ_min_pos rfl hε₀_pos
    hcm_err hldel_zero
  have hev_ineq : ∀ᶠ N in atTop,
      ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ))) * g (N' N) ≤
        ENNReal.ofReal (1 + γ) * f N + ENNReal.ofReal γ := by
    filter_upwards [hev_all] with N ⟨hN1, hM1, hM_step, hM_quad, hvert_ov, herr_ov, hlt_ε⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN'_le : (N' N : ℝ) ≤ (1 + γ) * (N : ℝ) := by
      dsimp only [N']; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ γ * (N : ℝ))]
    have hrpow_N' : ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ))) *
        (N' N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) ≤ (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) := by
      rw [← ENNReal.ofReal_natCast (N' N),
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hexp_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hexp_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 + γ) ^ (-(2 : ℝ) / (m : ℝ)) * (N' N : ℝ) ^ ((2 : ℝ) / (m : ℝ))
          ≤ (1 + γ) ^ (-(2 : ℝ) / (m : ℝ)) * ((1 + γ) * (N : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hN'_le hexp_pos.le) (by positivity)
        _ = ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ)) * (1 + γ) ^ ((2 : ℝ) / (m : ℝ))) *
              (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
            rw [Real.mul_rpow (by linarith) hN_pos.le, mul_assoc]
        _ = (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
            rw [← Real.rpow_add (by linarith), neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
    have hldel_bound := ldelErrInterior_le_glued hm hK hγ0 hδ₀_pos hδ₀_le h2m_K hη_pos
      hη_small hε₀_pos hε₀ hM1 hM_step hM_quad hvert_ov hlt_ε
    calc ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ))) * g (N' N)
        = (ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ))) *
            (N' N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ))) * ldelErrInterior m (N' N) := by
          dsimp only [g]; ring
      _ ≤ (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) *
            (ENNReal.ofReal (1 + γ) * ldelErr m N +
              ENNReal.ofReal ((m : ℝ) / (2 * (M_f N : ℝ) ^ 2))) :=
          mul_le_mul' hrpow_N' hldel_bound
      _ = ENNReal.ofReal (1 + γ) * f N +
            (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) *
              ENNReal.ofReal ((m : ℝ) / (2 * (M_f N : ℝ) ^ 2)) := by
          dsimp only [f]; ring
      _ ≤ ENNReal.ofReal (1 + γ) * f N + ENNReal.ofReal γ := by
          gcongr
          rw [← ENNReal.ofReal_natCast N,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) hexp_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
          exact ENNReal.ofReal_le_ofReal herr_ov
  have hlhs_tend : Tendsto (fun N => ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ))) * g (N' N))
      atTop (𝓝 (ENNReal.ofReal ((1 + γ) ^ (-(2 : ℝ) / (m : ℝ)) * L_int))) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.Tendsto.const_mul (hL_tend.comp hN'_tend) (Or.inr ENNReal.ofReal_ne_top)
  have hli_le := liminf_le_liminf hev_ineq (by isBoundedDefault) (by isBoundedDefault)
  rw [hlhs_tend.liminf_eq] at hli_le
  refine hli_le.trans ?_
  rcases eq_or_ne (liminf f atTop) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne', top_add]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hδ_pos : 0 < (ε : ℝ) / (1 + γ) := div_pos (NNReal.coe_pos.mpr hε) (by linarith)
    have hlt : liminf f atTop < liminf f atTop + ENNReal.ofReal ((ε : ℝ) / (1 + γ)) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    refine Filter.liminf_le_of_frequently_le' (hfreq.mono fun N hN => ?_)
    have h1 : ENNReal.ofReal (1 + γ) * f N + ENNReal.ofReal γ ≤
        ENNReal.ofReal (1 + γ) * (liminf f atTop + ENNReal.ofReal ((ε : ℝ) / (1 + γ))) +
          ENNReal.ofReal γ := by gcongr
    refine h1.trans_eq ?_
    rw [mul_add, ← ENNReal.ofReal_mul (by linarith),
      mul_div_cancel₀ _ (by linarith : (1 + γ) ≠ 0), ENNReal.ofReal_coe_nnreal]
    ring

/-- **Ludwig's Local Laguerre–Delone Limit (`ludwig_local`, Ludwig 1999, §2, Lemmas 3–4):**
For every `m ≥ 1`, the limit `ldel_m = lim_{N → ∞} N^{2/m} e_N^{ldel}([0, 1]^m)` exists and is
finite in `[0, ∞)` (and coincides with the interior-site limit). -/
theorem tendsto_ldelErr {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N) atTop
        (𝓝 (ENNReal.ofReal L)) := by
  classical
  obtain ⟨L_int, hL_nn, hL_tend⟩ := tendsto_ldelErrInterior hm
  set f : ℕ → ℝ≥0∞ := fun N => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N
  set g : ℕ → ℝ≥0∞ := fun N => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N
  have hfg : ∀ N, f N ≤ g N := fun N =>
    mul_le_mul_right (ldelErr_le_ldelErrInterior m N) _
  have hlimsup_le : limsup f atTop ≤ ENNReal.ofReal L_int := by
    calc limsup f atTop ≤ limsup g atTop :=
          limsup_le_limsup (Filter.Eventually.of_forall hfg)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal L_int := hL_tend.limsup_eq
  have hldel_zero : Tendsto (ldelErr m) atTop (𝓝 0) := tendsto_ldelErr_zero hm hL_tend
  have hL_le_liminf : ENNReal.ofReal L_int ≤ liminf f atTop := by
    let γf : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    have hγ_tend : Tendsto γf atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have h1_tend : Tendsto (fun k : ℕ => 1 + γf k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hγ_tend
    have hlhs_lim :
        Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + γf k) ^ (-(2 : ℝ) / (m : ℝ)) * L_int))
          atTop (𝓝 (ENNReal.ofReal L_int)) := by
      have hreal : Tendsto (fun k : ℕ => (1 + γf k) ^ (-(2 : ℝ) / (m : ℝ)) * L_int)
          atTop (𝓝 L_int) := by
        have hpow : Tendsto (fun k : ℕ => (1 + γf k) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
          simpa using h1_tend.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
        simpa using hpow.mul_const L_int
      exact (ENNReal.continuous_ofReal.tendsto L_int).comp hreal
    have hli_ls : liminf f atTop ≤ limsup f atTop := liminf_le_limsup
    have hliminf_fin : liminf f atTop ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hli_ls.trans hlimsup_le)
    have hrhs_lim : Tendsto (fun k : ℕ =>
          ENNReal.ofReal (1 + γf k) * liminf f atTop + ENNReal.ofReal (γf k))
        atTop (𝓝 (liminf f atTop)) := by
      have hA : Tendsto (fun k : ℕ => ENNReal.ofReal (1 + γf k)) atTop (𝓝 1) := by
        simpa [Function.comp_def, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto 1).comp h1_tend
      have hB : Tendsto (fun k : ℕ => ENNReal.ofReal (γf k)) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hγ_tend
      have hmul := ENNReal.Tendsto.mul_const hA (Or.inr hliminf_fin)
      simpa using hmul.add hB
    refine le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun k =>
      ldelErr_liminf_step_gamma hm hL_tend hldel_zero (by dsimp only [γf]; positivity)
  have hli_ls : liminf f atTop ≤ limsup f atTop := liminf_le_limsup
  have heq_li : liminf f atTop = ENNReal.ofReal L_int :=
    le_antisymm (hli_ls.trans hlimsup_le) hL_le_liminf
  have heq_ls : limsup f atTop = ENNReal.ofReal L_int :=
    le_antisymm hlimsup_le (hL_le_liminf.trans hli_ls)
  exact ⟨L_int, hL_nn, tendsto_of_liminf_eq_limsup heq_li heq_ls⟩

/-- **Positivity of Ludwig's Local Constant:** `0 < ldelConst m` for every `m ≥ 1`. -/
theorem ldelConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < ldelConst m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let κ_m : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hκ_pos : 0 < κ_m := by
    dsimp only [κ_m]; rw [Measure.real]
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩)
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).measure_lt_top.ne
  let c_m : ℝ := (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
    ((m : ℝ) / ((m : ℝ) + 2) * κ_m ^ (-(2 : ℝ) / (m : ℝ)))
  have hc_pos : 0 < c_m := by positivity
  -- Lower bound `ENNReal.ofReal c_m ≤ N^{2/m} ldelErr m N` for every `N ≥ 1`.
  have hlow : ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal c_m ≤ (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hfactor : ENNReal.ofReal c_m =
        (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) *
          ENNReal.ofReal (c_m * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by
      rw [← ENNReal.ofReal_natCast N,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      congr 1
      have hcancel : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) = 1 := by
        rw [← Real.rpow_add hN_pos, neg_div, add_neg_cancel, Real.rpow_zero]
      calc c_m = c_m * 1 := (mul_one _).symm
        _ = c_m * ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by
            rw [hcancel]
        _ = (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (c_m * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by ring
    rw [hfactor]
    refine mul_le_mul_right ?_ _
    refine le_iInf fun n => le_iInf fun p => le_iInf fun b => le_iInf fun hcard =>
      ENNReal.ofReal_le_ofReal ?_
    obtain ⟨T, hT, hVsub, haff⟩ := exists_conforming_triangulation_piecewiseAffineMax_fullDim
      (H := cubeHalfspaces m)
      (by rw [hPolyhedron_cubeHalfspaces]; exact (isCompact_unitCube m).isBounded)
      (by rw [hPolyhedron_cubeHalfspaces]; exact interior_unitCube_nonempty m) p b
    rw [hPolyhedron_cubeHalfspaces] at hT
    set V := triangVertices T
    have hVne : V.Nonempty := by
      obtain ⟨x, hx⟩ := (interior_unitCube_nonempty m).mono interior_subset
      rw [← hT.iUnion_eq] at hx
      rcases mem_iUnion₂.mp hx with ⟨σ, hσ, _⟩
      have hσne : σ.Nonempty := Finset.card_pos.mp (by rw [hT.card_eq σ hσ]; omega)
      exact hσne.mono (subset_triangVertices hσ)
    have hVN : V.card ≤ N := (Finset.card_le_card hVsub).trans hcard
    have hcont_inf :
        Continuous fun x : EuclideanSpace ℝ (Fin m) => V.inf' hVne fun v => ‖x - v‖ ^ 2 :=
      Continuous.finset_inf'_apply hVne fun _ _ => (continuous_id.sub continuous_const).norm.pow 2
    have hq := setIntegral_inf_dist_sq_ge (measurableSet_unitCube m)
      (by rw [volume_unitCube]; exact ENNReal.one_ne_top) V hVne
      (hcont_inf.continuousOn.integrableOn_compact (isCompact_unitCube m))
    rw [finrank_euclideanSpace_fin, volume_real_unitCube, Real.one_rpow, mul_one] at hq
    have hqN : (m : ℝ) / ((m : ℝ) + 2) * κ_m ^ (-(2 : ℝ) / (m : ℝ)) *
        (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤
        ∫ x in unitCube m, V.inf' hVne fun v => ‖x - v‖ ^ 2 := by
      have hmono : (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤ (V.card : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hVne.card_pos) (by exact_mod_cast hVN)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hq
    have hdist : ∫ x in unitCube m, V.inf' hVne (fun v => ‖x - v‖ ^ 2) ≤
        ∫ x in unitCube m, triangInterpGap T x := by
      rw [hT.setIntegral_triangInterpGap, hT.setIntegral_eq_sum fun σ _ =>
        hcont_inf.continuousOn.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ)]
      refine Finset.sum_le_sum fun σ hσ => setIntegral_mono_on
        (hcont_inf.continuousOn.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ))
        ((continuous_interpGap σ).continuousOn.integrableOn_compact
          (σ.finite_toSet.isCompact_convexHull ℝ))
        (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
        fun x hx => inf_dist_sq_le_interpGap (hT.card_eq σ hσ) (hT.affineIndependent σ hσ) hVne
          (subset_triangVertices hσ) hx
    have htr : (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
        ∫ x in unitCube m, triangInterpGap T x ≤
        ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| := by
      have hcont_abs : Continuous fun x : EuclideanSpace ℝ (Fin m) =>
          |piecewiseAffineMax p b x - ‖x‖ ^ 2| :=
        ((continuous_piecewiseAffineMax p b).sub (continuous_norm.pow 2)).abs
      rw [hT.setIntegral_triangInterpGap, Finset.mul_sum, hT.setIntegral_eq_sum fun σ _ =>
        hcont_abs.continuousOn.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ)]
      refine Finset.sum_le_sum fun σ hσ => ?_
      obtain ⟨i, hi⟩ := haff σ hσ
      simpa [finrank_euclideanSpace_fin] using four_div_mul_setIntegral_interpGap_le
        (hm := by rw [finrank_euclideanSpace_fin]; exact hm)
        (hcard := by simpa [finrank_euclideanSpace_fin] using hT.card_eq σ hσ)
        (hT.affineIndependent σ hσ) hi.2
    calc c_m * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))
        = (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
            ((m : ℝ) / ((m : ℝ) + 2) * κ_m ^ (-(2 : ℝ) / (m : ℝ)) *
              (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by dsimp only [c_m]; ring
      _ ≤ (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
            ∫ x in unitCube m, triangInterpGap T x :=
          mul_le_mul_of_nonneg_left (hqN.trans hdist) (by positivity)
      _ ≤ ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| := htr
  obtain ⟨L, hL_nn, hL_tend⟩ := tendsto_ldelErr hm
  have hle : ENNReal.ofReal c_m ≤ ENNReal.ofReal L :=
    ge_of_tendsto hL_tend ((Filter.eventually_ge_atTop 1).mono hlow)
  have hcL : c_m ≤ L := (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hle
  have hconst_eq : ldelConst m = L := by
    unfold ldelConst
    rw [hL_tend.limUnder_eq, ENNReal.toReal_ofReal hL_nn]
  linarith

end LudwigLocal

end

end ConvexGeom
