/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.LudwigLocal
public import ConvexGeom.Polytope.PolytopeApproximation

import ConvexGeom.Polytope.BallPolytopeConstruction
import ConvexGeom.Polytope.SphereCubePacking
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Asymptotic Upper Bound for Polytopal Approximation of the Euclidean Ball

This module establishes the asymptotic upper bound in Ludwig's theorem (`ludwig_ball`,
Ludwig 1999, Theorem 1 for `K = B_d`): for every `d ≥ 2` and every `ε > 0`, eventually as `N → ∞`,
$$
  N^{2/(d-1)} \operatorname{bestVertexErr}(B_d, N)
  \le \frac{\operatorname{ldel}_{d-1}}{2}
      \frac{(d |B_d|)^{(d+1)/(d-1)}}{|B_d|} + \varepsilon.
$$

## Proof outline

1. `bestVertexErr_closedBall_eventually_le_of_params`: Glue an optimal `n₀`-vertex Laguerre–Delone
   envelope on `[0, 1]^{d-1}` via `exists_boundaryModified_lowerEnvelope`, instantiate on an
   equal-side gnomonic packing via `upper_bound_cube_props` and `upper_bound_from_cube_sets`
   (from `ConvexGeom.Polytope.BallPolytopeConstruction`), and verify the vertex budget and error.
2. `eventually_bestVertexErr_closedBall_lt`: Send all auxiliary parameters to their limits along a
   single sequence `n → ∞`.

## References

* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*][ludwig1999],
  Theorem 1.
-/

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-- Pointwise gluing vertex-overhead bound: when `R = C_M (N / K)^{1/m}` is sufficiently large
and `56 m δ₀ C_M^m ≤ ε_v`, the total boundary-gluing vertex budget across `K` cubes is at most
`ε_v N`. -/
lemma gluing_vertex_overhead_le {m K N : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (hN : 1 ≤ N)
    {C_M δ₀ ε_v : ℝ} (hCM : 0 < C_M) (hδ₀ : 0 < δ₀)
    (hvert_ov : 56 * (m : ℝ) * δ₀ * C_M ^ m ≤ ε_v)
    (hR_ge : (6 * δ₀ + 2) / δ₀ ≤ C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    (hpow2 : (1 + 2 / (C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))) ^ (m - 1) ≤ (2 : ℝ)) :
    let M : ℕ := Nat.ceil (C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    (K : ℝ) * (4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) + 2) *
      ((M : ℝ) + 1) ^ (m - 1)) ≤ ε_v * (N : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set R : ℝ := C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
  set M : ℕ := Nat.ceil R
  have hR_pos : 0 < R := by positivity
  have hM_lt : (M : ℝ) < R + 1 := Nat.ceil_lt_add_one hR_pos.le
  have hfl_le : (Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) + 2 ≤ 7 * δ₀ * R := by
    have h1 : (Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) ≤ 6 * δ₀ * (M : ℝ) := Nat.floor_le (by positivity)
    have h2 : 6 * δ₀ + 2 ≤ R * δ₀ := (div_le_iff₀ hδ₀).mp hR_ge
    nlinarith
  have hM1_pow : ((M : ℝ) + 1) ^ (m - 1) ≤ 2 * R ^ (m - 1) := by
    have h1 : (M : ℝ) + 1 ≤ (1 + 2 / R) * R := by
      have : (1 + 2 / R) * R = R + 2 := by field_simp [hR_pos.ne']
      linarith
    calc ((M : ℝ) + 1) ^ (m - 1)
        ≤ ((1 + 2 / R) * R) ^ (m - 1) := pow_le_pow_left₀ (by positivity) h1 _
      _ = (1 + 2 / R) ^ (m - 1) * R ^ (m - 1) := mul_pow _ _ _
      _ ≤ 2 * R ^ (m - 1) := mul_le_mul_of_nonneg_right hpow2 (by positivity)
  have hRm : R ^ m = C_M ^ m * ((N : ℝ) / (K : ℝ)) := by
    dsimp only [R]
    rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) m,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  calc (K : ℝ) * (4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) + 2) *
          ((M : ℝ) + 1) ^ (m - 1))
      ≤ (K : ℝ) * (4 * (m : ℝ) * (7 * δ₀ * R) * (2 * R ^ (m - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hfl_le (by positivity)) hM1_pow
            (by positivity) (by positivity)) hK_pos.le
    _ = (K : ℝ) * (56 * (m : ℝ) * δ₀ * (R * R ^ (m - 1))) := by ring
    _ = (K : ℝ) * (56 * (m : ℝ) * δ₀ * R ^ m) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    _ = 56 * (m : ℝ) * δ₀ * C_M ^ m * (N : ℝ) := by rw [hRm]; field_simp [hK_pos.ne']
    _ ≤ ε_v * (N : ℝ) := mul_le_mul_of_nonneg_right hvert_ov hN_pos.le

end

section UpperBoundHelpers

/-- Pure real-algebra step combining the cube-gluing error `I_star` and gap-box error `hN^2 V_gap`
into the asymptotic upper-bound expression for `N^{2/m} * bestVertexErr B_1 N`. -/
private lemma bestVertexErr_closedBall_algebra {d : ℕ} (hd : 2 ≤ d)
    {r ε_v C_M δ₀ ε_pack : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ 1 / 6) {K_shell : ℕ} (hK_shell : 1 ≤ K_shell) (hCM : 1 ≤ C_M)
    {K N n₀ M : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hn₀ : 1 ≤ n₀) (hM : 1 ≤ M)
    {a η η_ball V_gap I_pb I_star err_N : ℝ}
    (ha_pos : 0 < a) (hVgap_nn : 0 ≤ V_gap) (hIstar_nn : 0 ≤ I_star)
    (hKa_hi : (K : ℝ) * a ^ (d - 1) ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hVgap_le_ub : V_gap ≤ (ε_pack + 2 * ((d - 1 : ℕ) : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) *
      (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hη_r2 : 2 * a ^ 2 * η ≤ r ^ 2 / 4) (hη_ball_r2 : η_ball ≤ r ^ 2 / 4)
    (hhN_r2 : let m := d - 1
      let hN := if 0 < V_gap then ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
        else r / (2 * (m : ℝ))
      ((m : ℝ) / 8) * hN ^ 2 ≤ r ^ 2 / 4)
    (hIpb_le : I_pb ≤ (ldelConst (d - 1) + ε_v) * (n₀ : ℝ) ^ (-(2 : ℝ) / ((d - 1 : ℕ) : ℝ)))
    (herr_star : I_star ≤ (1 + (2 : ℝ) ^ (d - 1) / (K_shell : ℝ)) * I_pb +
      ((d - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2))
    (hn0_lo : (1 - 3 * ε_v) * ((N : ℝ) / (K : ℝ)) ≤ (n₀ : ℝ))
    (hM_ge : C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤ (M : ℝ))
    (hvol_le : let m := d - 1
      let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
      let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
      let hN := if 0 < V_gap then ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
        else r / (2 * (m : ℝ))
      let ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * hN ^ 2)) (2 * a ^ 2 * η)
      err_N ≤ (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (K : ℝ) * (C_T2 * a ^ (m + 2) * I_star) +
        (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * hN ^ 2) * V_gap) :
    let m := d - 1
    let κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
    let A_vol : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
    let V_ub : ℝ := (ε_pack + 2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
    (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (err_N / κ_d) ≤
      ((1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) * C_T2 * A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) *
        ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
            (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2)) +
        (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
          V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ))) / κ_d := by
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn0_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
  have hCT2_pos : 0 < C_T2 := by
    have := gnomonicLambda_pos r; have := gnomonicLambda_le_one r; positivity
  set A_vol : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
  set V_ub : ℝ := (ε_pack + 2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
  let hN : ℝ := if 0 < V_gap then
    ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) else r / (2 * (m : ℝ))
  set ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * hN ^ 2)) (2 * a ^ 2 * η)
  have hεP_le_r2 : ε_P ≤ r ^ 2 / 4 := max_le (max_le hη_ball_r2 hhN_r2) hη_r2
  have hεP_le_half : ε_P ≤ 1 / 2 := hεP_le_r2.trans (by nlinarith)
  have h1r2_pos : (0 : ℝ) < 1 - (3 / 2) * r ^ 2 := by nlinarith
  have h1ep_pos : (0 : ℝ) < 1 - ε_P := by linarith
  have h12ep_pos : (0 : ℝ) < 1 - (2 * ε_P + r ^ 2) := by linarith
  have hfac1 : (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) ≤ (1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ h1r2_pos (by linarith)) (d + 1)
  have hfac2 : (1 - ε_P)⁻¹ ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity)
      (by rw [inv_le_comm₀ h1ep_pos two_pos]; linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num])
      (d + 1)
  have hterm1 : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ((1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (K : ℝ) * (C_T2 * a ^ (m + 2) * I_star)) ≤
      (1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) * C_T2 * A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) *
        ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
            (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2)) := by
    have hKa_rpow : (K : ℝ) * a ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) =
        ((K : ℝ) * a ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) *
          ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) := by
      have hexp_split : ((d : ℝ) + 1) / (m : ℝ) = 1 + (2 : ℝ) / (m : ℝ) := by
        have hdm : (d : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : d = m + 1)
        rw [hdm]; field_simp [hm_pos.ne']; ring
      rw [hexp_split, Real.rpow_add (by positivity), Real.rpow_one,
        Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_natCast a m,
        ← Real.rpow_mul ha_pos.le, mul_div_cancel₀ _ hm_pos.ne',
        Real.div_rpow hNpos.le hK_pos.le, pow_add, Real.rpow_natCast a m,
        Real.rpow_two a]
      have hKpow_ne : (K : ℝ) ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp [hKpow_ne]
    have hKa_pow_le : ((K : ℝ) * a ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) ≤
        A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hKa_hi (by positivity)
    have hNK_int : ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_star ≤
        (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
            (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2) := by
      have h1 : ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_pb ≤
          (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * (ldelConst m + ε_v) := by
        have h13e : 0 < 1 - 3 * ε_v := by linarith
        have hn0_rpow : (n₀ : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤
            ((1 - 3 * ε_v) * ((N : ℝ) / (K : ℝ))) ^ (-(2 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn0_lo (by rw [neg_div]; linarith)
        rw [Real.mul_rpow h13e.le (by positivity)] at hn0_rpow
        calc ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_pb
            ≤ ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
                ((ldelConst m + ε_v) * ((1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
                  ((N : ℝ) / (K : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (hIpb_le.trans (mul_le_mul_of_nonneg_left hn0_rpow
                  (by linarith [ldelConst_pos hm])))
                (by positivity)
          _ = (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * (ldelConst m + ε_v) *
                (((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
                  ((N : ℝ) / (K : ℝ)) ^ (-(2 : ℝ) / (m : ℝ))) := by ring
          _ = (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * (ldelConst m + ε_v) := by
              rw [← Real.rpow_add (by positivity),
                show (2 : ℝ) / (m : ℝ) + -(2 : ℝ) / (m : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
      have h2 : ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * ((m : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
          (m : ℝ) / (2 * C_M ^ 2) := by
        have hM_sq : C_M ^ 2 * ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) ≤ (M : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hM_ge 2
          rwa [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) 2,
            ← Real.rpow_mul (by positivity),
            show (1 : ℝ) / (m : ℝ) * (2 : ℕ) = (2 : ℝ) / (m : ℝ) by push_cast; ring] at hsq
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hM_sq (mul_nonneg two_pos.le hm_pos.le)
        linarith
      calc ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_star
          ≤ ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
              ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * I_pb + (m : ℝ) / (2 * (M : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left herr_star (by positivity)
        _ = (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_pb) +
              ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * ((m : ℝ) / (2 * (M : ℝ) ^ 2)) := by ring
        _ ≤ (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
              ((1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * (ldelConst m + ε_v)) +
              (m : ℝ) / (2 * C_M ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        _ = _ := by ring
    calc (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (K : ℝ) * (C_T2 * a ^ (m + 2) * I_star))
        = (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * C_T2 *
            ((K : ℝ) * a ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) * I_star := by ring
      _ = (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * C_T2 *
            ((K : ℝ) * a ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) *
            (((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) * I_star) := by rw [hKa_rpow]; ring
      _ ≤ (1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) * C_T2 * A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) *
            ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
                (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfac1 hCT2_pos.le)
            hKa_pow_le (by positivity) (by positivity)) hNK_int (by positivity) (by positivity)
  have hterm2 : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ((1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * hN ^ 2) * V_gap) ≤
      (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
        V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ)) := by
    by_cases hVg : 0 < V_gap
    · have hhsq : hN ^ 2 * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) =
          16 * V_gap ^ ((2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ)) := by
        simp only [hN, hVg, ↓reduceIte]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show (1 : ℝ) / (m : ℝ) * (2 : ℕ) = (2 : ℝ) / (m : ℝ) by push_cast; ring,
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hVg.le, Real.mul_rpow hεv0.le hNpos.le,
          ← Real.rpow_natCast (4 : ℝ) m, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ hm_pos.ne', Real.rpow_two, show (4 : ℝ) ^ 2 = 16 by norm_num]
        have hNpow_ne : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hεpow_ne : ε_v ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hεv0 _).ne'
        rw [show -(2 : ℝ) / (m : ℝ) = -((2 : ℝ) / (m : ℝ)) by ring, Real.rpow_neg hεv0.le]
        field_simp [hNpow_ne, hεpow_ne]
      have hVpow : V_gap ^ ((2 : ℝ) / (m : ℝ)) * V_gap ≤ V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) := by
        rw [show V_gap ^ ((2 : ℝ) / (m : ℝ)) * V_gap = V_gap ^ (1 + (2 : ℝ) / (m : ℝ)) by
          rw [Real.rpow_add hVg, Real.rpow_one, mul_comm]]
        exact Real.rpow_le_rpow hVg.le hVgap_le_ub (by positivity)
      calc (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            ((1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * hN ^ 2) * V_gap)
          = (1 - ε_P)⁻¹ ^ (d + 1) * ((m : ℝ) / 8) *
              (hN ^ 2 * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) * V_gap := by ring
        _ = (1 - ε_P)⁻¹ ^ (d + 1) * (2 * (m : ℝ)) *
              (V_gap ^ ((2 : ℝ) / (m : ℝ)) * V_gap) * ε_v ^ (-(2 : ℝ) / (m : ℝ)) := by
            rw [hhsq]; ring
        _ ≤ (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
              V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hfac2 (by positivity)) hVpow
                (by positivity) (by positivity)) (by positivity)
    · have hV0 : V_gap = 0 := le_antisymm (not_lt.mp hVg) hVgap_nn
      have hVub_nn : 0 ≤ V_ub := hVgap_nn.trans hVgap_le_ub
      rw [hV0, mul_zero, mul_zero]; positivity
  calc (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (err_N / κ_d)
      = ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * err_N) / κ_d := by ring
    _ ≤ ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (K : ℝ) * (C_T2 * a ^ (m + 2) * I_star) +
          (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * hN ^ 2) * V_gap)) / κ_d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (by positivity)) hκ_pos.le
    _ = ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (K : ℝ) * (C_T2 * a ^ (m + 2) * I_star)) +
        (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * hN ^ 2) * V_gap)) / κ_d := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hterm1 hterm2) hκ_pos.le

/-- Extract a near-optimal Laguerre–Delone configuration and apply boundary gluing for fixed `N`. -/
private lemma exists_glued_envelope_for_N {m K_shell n₀ M : ℕ} (hm : 1 ≤ m)
    (hK_shell : 1 ≤ K_shell) (hn1 : 1 ≤ n₀) (hM1 : 1 ≤ M)
    {ε_v δ₀ η ε₁ ε₂ C_T2 : ℝ} (hεv0 : 0 < ε_v) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (hη_pos : 0 < η) (hη_small : 3 * Real.sqrt (2 * η) < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 8)
    (hε₁_pos : 0 < ε₁) (hε₂_pos : 0 < ε₂) (hCT2_pos : 0 < C_T2)
    (hε₁ : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ (unitCube m) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube m) →
      ∫ x in unitCube m, |f x - ‖x‖ ^ 2| ≤ ε₁ →
      ∀ x ∈ innerCube m ((3 : ℝ)⁻¹ ^ K_shell * δ₀), |f x - ‖x‖ ^ 2| ≤ η)
    (hlt_ld : (n₀ : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m n₀ <
      ENNReal.ofReal (ldelConst m + ε_v))
    (hsm_ld : ldelErr m n₀ <
      ENNReal.ofReal (min (ε₁ / 2) (ε₂ / (8 * C_T2 * (1 + (2 : ℝ) ^ m / (K_shell : ℝ))))))
    (hM_step : (1 : ℝ) / (M : ℝ) < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 16)
    (hM_quad : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) ^ 2 / 16)
    (hM_eps2 : (m : ℝ) / (2 * (M : ℝ) ^ 2) ≤ ε₂ / (4 * C_T2)) :
    ∃ (S_star : Finset (EuclideanSpace ℝ (Fin m) × ℝ)) (n_star : ℕ)
      (p_star : Fin (n_star + 1) → EuclideanSpace ℝ (Fin m)) (b_star : Fin (n_star + 1) → ℝ)
      (I_pb : ℝ),
      convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) = unitCube m ∧
      (∀ x ∈ unitCube m, piecewiseAffineMax p_star b_star x = lowerEnvelope S_star x) ∧
      S_star.card ≤ n₀ + 4 * m * (Nat.floor (6 * δ₀ * (M : ℝ)) + 2) * (M + 1) ^ (m - 1) ∧
      (laguerreVertices (cubeHalfspaces m) p_star b_star).card ≤ S_star.card ∧
      (∀ x ∈ unitCube m \ innerCube m (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)),
        ‖x‖ ^ 2 ≤ piecewiseAffineMax p_star b_star x) ∧
      (∀ q ∈ S_star, ‖q.1‖ ^ 2 - η ≤ q.2) ∧
      I_pb ≤ (ldelConst m + ε_v) * (n₀ : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ∧
      ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| ≤
        (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * I_pb + (m : ℝ) / (2 * (M : ℝ) ^ 2) ∧
      2 * C_T2 * ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| ≤ ε₂ := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have hn0_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn1
  let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  have hδ_min_pos : 0 < δ_min := by positivity
  set target : ℝ := min (ε₁ / 2) (ε₂ / (8 * C_T2 * (1 + (2 : ℝ) ^ m / (K_shell : ℝ))))
  have ht_pos : 0 < target := lt_min (half_pos hε₁_pos) (by positivity)
  set t_N : ℝ := min ((ldelConst m + ε_v) * (n₀ : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) target
  have htN_pos : 0 < t_N := lt_min (mul_pos (by linarith [ldelConst_pos hm]) (by positivity)) ht_pos
  have hld_lt_tN : ldelErr m n₀ < ENNReal.ofReal t_N := by
    rw [ENNReal.ofReal_min]
    refine lt_min ?_ hsm_ld
    have hnp : 0 < (n₀ : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
    have h1 : (n₀ : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) =
        ENNReal.ofReal ((n₀ : ℝ) ^ ((2 : ℝ) / (m : ℝ))) := by
      rw [← ENNReal.ofReal_natCast n₀,
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hexp_pos.le]
    have hmul : ENNReal.ofReal ((n₀ : ℝ) ^ ((2 : ℝ) / (m : ℝ))) * ldelErr m n₀ <
        ENNReal.ofReal ((n₀ : ℝ) ^ ((2 : ℝ) / (m : ℝ))) *
          ENNReal.ofReal ((ldelConst m + ε_v) * (n₀ : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by
      refine (h1 ▸ hlt_ld).trans_eq ?_
      rw [← ENNReal.ofReal_mul hnp.le, mul_left_comm, ← Real.rpow_add hn0_pos,
        show (2 : ℝ) / (m : ℝ) + -(2 : ℝ) / (m : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
    exact lt_of_not_ge fun hge => not_le_of_gt hmul (mul_le_mul_right hge _)
  unfold ldelErr at hld_lt_tN
  simp only [iInf_lt_iff] at hld_lt_tN
  obtain ⟨s, p, b, hcard_pb, hval_lt⟩ := hld_lt_tN
  have hval_r : ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| < t_N :=
    (ENNReal.ofReal_lt_ofReal_iff htN_pos).mp hval_lt
  have hle_eq := lowerEnvelope_laguerreVertices_eq (H := cubeHalfspaces m)
    (by rw [hPolyhedron_cubeHalfspaces]; exact (isCompact_unitCube m).isBounded) p b
  rw [hPolyhedron_cubeHalfspaces] at hle_eq
  obtain ⟨S_pb, hS_card, hS_dom, hle_val⟩ : ∃ S_pb : Finset (EuclideanSpace ℝ (Fin m) × ℝ),
      S_pb.card ≤ n₀ ∧
      unitCube m ⊆ convexHull ℝ (Prod.fst '' (S_pb : Set (EuclideanSpace ℝ (Fin m) × ℝ))) ∧
      ∀ x ∈ unitCube m, lowerEnvelope S_pb x = piecewiseAffineMax p b x := by
    refine ⟨_, ?_, hle_eq.1.symm.subset, hle_eq.2⟩
    convert (Finset.card_image_le (f := fun v => (v, piecewiseAffineMax p b v))
      (s := laguerreVertices (cubeHalfspaces m) p b)).trans hcard_pb
  have hS_linfty : ∀ x ∈ innerCube m δ_min, |lowerEnvelope S_pb x - ‖x‖ ^ 2| ≤ η := by
    have hpb_int : IntegrableOn (fun x => |piecewiseAffineMax p b x - ‖x‖ ^ 2|) (unitCube m) :=
      (((continuous_piecewiseAffineMax p b).sub (continuous_norm.pow 2)).abs).continuousOn
        |>.integrableOn_compact (isCompact_unitCube m)
    have hpb_le_e1 : ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤ ε₁ :=
      hval_r.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    have hlinf := hε₁ (piecewiseAffineMax p b)
      ((convexOn_piecewiseAffineMax p b).subset (subset_univ _) (convex_unitCube m))
      hpb_int hpb_le_e1
    intro x hx
    rw [hle_val x (innerCube_subset_unitCube hδ_min_pos.le hx)]
    exact hlinf x hx
  obtain ⟨S_star, n_star, p_star, b_star, hdom_star, hrepr_star, _, _, hcard_star, hverts_star,
      _, houter_dom, hS_star_props, herr_star⟩ :=
    exists_boundaryModified_lowerEnvelope hm hS_dom hK_shell hδ₀_pos hδ₀_le hη_pos.le hS_linfty
      hη_small hM1 hM_step hM_quad
  have hint_eq : ∫ x in unitCube m, |lowerEnvelope S_pb x - ‖x‖ ^ 2| =
      ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| :=
    setIntegral_congr_fun (measurableSet_unitCube m) fun x hx => by rw [hle_val x hx]
  rw [hint_eq] at herr_star
  have hstar_small : 2 * C_T2 *
      ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| ≤ ε₂ := by
    have hpb_t : ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤
        ε₂ / (8 * C_T2 * (1 + (2 : ℝ) ^ m / (K_shell : ℝ))) :=
      hval_r.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
        ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤ ε₂ / (8 * C_T2) := by
      calc (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
            ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|
          ≤ (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
              (ε₂ / (8 * C_T2 * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpb_t (by positivity)
        _ = ε₂ / (8 * C_T2) := by
            have hposK : (0 : ℝ) < 1 + (2 : ℝ) ^ m / (K_shell : ℝ) := by positivity
            field_simp [hCT2_pos.ne', hposK.ne']
    have h2 : ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| ≤
        ε₂ / (8 * C_T2) + ε₂ / (4 * C_T2) := by linarith
    have h3 : 2 * C_T2 * (ε₂ / (8 * C_T2) + ε₂ / (4 * C_T2)) = (3 / 4) * ε₂ := by
      field_simp [hCT2_pos.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * C_T2)
    linarith
  exact ⟨S_star, n_star, p_star, b_star,
    ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|,
    hdom_star, hrepr_star, hcard_star.trans (Nat.add_le_add_right hS_card _),
    hverts_star, houter_dom, fun q hq => (hS_star_props q hq).2.2,
    hval_r.le.trans (min_le_left _ _), herr_star, hstar_small⟩

/-- Total gap-box grid vertex budget is at most `ε_v * N` once `hN` fits inside every gap box. -/
private lemma gapBox_vertex_card_le {d N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N)
    {r δ_pack ε_v : ℝ} (hεv0 : 0 < ε_v) (Pkg : SphereCubePacking d r δ_pack)
    (hhN_boxes : let V_gap := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
      let hN := if 0 < V_gap then
        ((4 : ℝ) ^ (d - 1) * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
        else r / (2 * ((d - 1 : ℕ) : ℝ))
      0 < V_gap → ∀ (g : Fin Pkg.G) (i : Fin (d - 1)),
        hN ≤ (Pkg.gapBox g).r i - (Pkg.gapBox g).l i) :
    let m := d - 1
    let V_gap := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
    let hN := if 0 < V_gap then
      ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
      else r / (2 * (m : ℝ))
    ((∑ g : Fin Pkg.G, ∏ i : Fin m,
      (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) + 1) : ℕ) : ℝ) ≤
        ε_v * (N : ℝ) := by
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set V_gap : ℝ := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
  have hVgap_nn : 0 ≤ V_gap := Finset.sum_nonneg fun g _ =>
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Pkg.gapBox g).hlr i).le
  set hN : ℝ := if 0 < V_gap then
    ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) else r / (2 * (m : ℝ))
  by_cases hVg : 0 < V_gap
  · have hhN_pos : 0 < hN := by simp only [hN, hVg, ↓reduceIte]; positivity
    have hper : ∀ g : Fin Pkg.G, (∏ i : Fin m,
          ((Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) : ℝ) + 1)) ≤
        (4 : ℝ) ^ m * (Pkg.gapBox g).boxVol / hN ^ m := fun g => by
      have hfac : ∀ i : Fin m,
          (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) : ℝ) + 1 ≤
            4 * (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) := fun i => by
        have hge1 : 1 ≤ ((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN :=
          (one_le_div hhN_pos).mpr (hhN_boxes hVg g i)
        have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤
          ((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN)
        linarith
      calc ∏ i : Fin m, ((Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) : ℝ) + 1)
          ≤ ∏ i : Fin m, (4 * (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hfac i
        _ = (4 : ℝ) ^ m * (Pkg.gapBox g).boxVol / hN ^ m := by
            simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, SphereGapBox.boxVol]; ring
    have hhm : hN ^ m = (4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ)) := by
      simp only [hN, hVg, ↓reduceIte]
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    calc ((∑ g : Fin Pkg.G, ∏ i : Fin m,
            (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) + 1) : ℕ) : ℝ)
        = ∑ g : Fin Pkg.G, ∏ i : Fin m,
            ((Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) : ℝ) + 1) := by
          push_cast; rfl
      _ ≤ ∑ g : Fin Pkg.G, ((4 : ℝ) ^ m * (Pkg.gapBox g).boxVol / hN ^ m) :=
          Finset.sum_le_sum fun g _ => hper g
      _ = (4 : ℝ) ^ m * V_gap / hN ^ m := by rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = ε_v * (N : ℝ) := by rw [hhm]; field_simp [hVg.ne', hεv0.ne', hNpos.ne']
  · have hV0 : V_gap = 0 := le_antisymm (not_lt.mp hVg) hVgap_nn
    have hemp : IsEmpty (Fin Pkg.G) := ⟨fun g => by
      have hpos_g : 0 < (Pkg.gapBox g).boxVol :=
        Finset.prod_pos fun i _ => sub_pos.mpr ((Pkg.gapBox g).hlr i)
      have hle_g : (Pkg.gapBox g).boxVol ≤ V_gap :=
        Finset.single_le_sum (fun g' _ =>
          Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Pkg.gapBox g').hlr i).le)
          (Finset.mem_univ g)
      linarith⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]; positivity

/-- Fixed-`N` assembly for `bestVertexErr_closedBall_eventually_le_of_params`: given a near-optimal
Laguerre–Delone configuration on `[0, 1]^{d-1}` and a valid packing `Pkg`, glue, lift, and bound
`N^{2/(d-1)} * bestVertexErr (closedBall 0 1) N`. -/
private lemma bestVertexErr_closedBall_le_at_N {d : ℕ} (hd : 2 ≤ d)
    {r ε_v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ 1 / 6)
    {K_shell : ℕ} (hK_shell : 1 ≤ K_shell) {C_M δ₀ ε_pack : ℝ}
    (hCM : 1 ≤ C_M) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hKa_hi : (Pkg.K : ℝ) * Pkg.a ^ (d - 1) ≤
      (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hVgap_le_ub : ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol ≤
      (ε_pack + 2 * ((d - 1 : ℕ) : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    {θ_A θ_B η η_ball ε₁ ε₂ : ℝ}
    (hθA_sep : ∀ (k₁ : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k₁) 1 (Pkg.cubeSet k₁ (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))) →
      ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        b ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
              (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂
                (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))))) ∪
            ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet →
        ⟪a.val, b.val⟫ ≤ 1 - θ_A)
    (hθB_sep : ∀ (k : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1
        (Pkg.cubeSet k (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))) →
      ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        b ∈ (⋃ j ∈ (Finset.univ.erase k),
              hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0)) ∪
            ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet →
        ⟪a.val, b.val⟫ ≤ 1 - θ_B)
    (hη_pos : 0 < η) (hη_ball_pos : 0 < η_ball)
    (hη_r2 : 2 * Pkg.a ^ 2 * η ≤ min (r ^ 2 / 4) (min (θ_A / 2) (θ_B / 4)))
    (hη_small : 3 * Real.sqrt (2 * η) < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 8)
    (hη_ball_r2 : η_ball ≤ r ^ 2 / 4)
    (hη_ball_sqrt : Real.sqrt (2 * η_ball) ≤ Pkg.a * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hη_ball_subg : η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4)
    (hε₁_pos : 0 < ε₁) (hε₂_pos : 0 < ε₂)
    (hε₁ : ∀ f : EuclideanSpace ℝ (Fin (d - 1)) → ℝ, ConvexOn ℝ (unitCube (d - 1)) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube (d - 1)) →
      ∫ x in unitCube (d - 1), |f x - ‖x‖ ^ 2| ≤ ε₁ →
      ∀ x ∈ innerCube (d - 1) ((3 : ℝ)⁻¹ ^ K_shell * δ₀), |f x - ‖x‖ ^ 2| ≤ η)
    (hε₂ : ∀ f : EuclideanSpace ℝ (Fin (d - 1)) → ℝ, ConvexOn ℝ (unitCube (d - 1)) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube (d - 1)) →
      ∫ x in unitCube (d - 1), |f x - ‖x‖ ^ 2| ≤ ε₂ →
      ∀ x ∈ innerCube (d - 1) ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)),
        |f x - ‖x‖ ^ 2| ≤ 2 * η_ball / Pkg.a ^ 2)
    {N : ℕ}
    (hlt_ld : (Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ)) : ℝ≥0∞) ^
        ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
      ldelErr (d - 1) (Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))) <
      ENNReal.ofReal (ldelConst (d - 1) + ε_v))
    (hsm_ld : ldelErr (d - 1) (Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))) <
      ENNReal.ofReal (min (ε₁ / 2) (ε₂ / (8 *
        (gnomonicLambda r / 2 + (1 - gnomonicLambda r) /
          (2 * (4 / ((((d - 1 : ℕ) : ℝ) + 2) * (((d - 1 : ℕ) : ℝ) + 3) *
            (((d - 1 : ℕ) : ℝ) + 4))))) *
        (1 + (2 : ℝ) ^ (d - 1) / (K_shell : ℝ))))))
    (hhN_r2 : let V_gap := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
      let hN := if 0 < V_gap then
        ((4 : ℝ) ^ (d - 1) * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
        else r / (2 * ((d - 1 : ℕ) : ℝ))
      (((d - 1 : ℕ) : ℝ) / 8) * hN ^ 2 ≤ r ^ 2 / 4)
    (hhN_boxes : let V_gap := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
      let hN := if 0 < V_gap then
        ((4 : ℝ) ^ (d - 1) * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
        else r / (2 * ((d - 1 : ℕ) : ℝ))
      0 < V_gap → ∀ (g : Fin Pkg.G) (i : Fin (d - 1)),
        hN ≤ (Pkg.gapBox g).r i - (Pkg.gapBox g).l i)
    (hM1 : 1 ≤ Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))))
    (hM_step : (1 : ℝ) /
        (Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) : ℝ) <
      ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 16)
    (hM_quad : ((d - 1 : ℕ) : ℝ) /
        (4 * (Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) : ℝ) ^ 2) +
        η < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) ^ 2 / 16)
    (hM_eps2 : ((d - 1 : ℕ) : ℝ) /
        (2 * (Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) : ℝ) ^ 2) ≤
      ε₂ / (4 * (gnomonicLambda r / 2 + (1 - gnomonicLambda r) /
        (2 * (4 / ((((d - 1 : ℕ) : ℝ) + 2) * (((d - 1 : ℕ) : ℝ) + 3) *
          (((d - 1 : ℕ) : ℝ) + 4)))))))
    (hN1 : 1 ≤ N)
    (hn1 : 1 ≤ Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ)))
    (hbound_N : (Pkg.K : ℝ) * (4 * ((d - 1 : ℕ) : ℝ) *
      ((Nat.floor (6 * δ₀ *
        (Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) : ℝ)) : ℝ) + 2) *
      ((Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) : ℝ) + 1) ^
        (d - 1 - 1)) ≤ ε_v * (N : ℝ))
    (hn0_lo : (1 - 3 * ε_v) * ((N : ℝ) / (Pkg.K : ℝ)) ≤
      (Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ)) : ℝ)) :
    let m := d - 1
    let κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
    let A_vol : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
    let V_ub : ℝ := (ε_pack + 2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
    (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N ≤
      ((1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) * C_T2 * A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) *
        ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
            (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2)) +
        (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
          V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ))) / κ_d := by
  classical
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hK_pos : (0 : ℝ) < Pkg.K := Nat.cast_pos.mpr Pkg.hK
  have hr24_le : r ^ 2 / 4 ≤ 1 / 8 := by nlinarith
  have hη_tiny : 2 * Pkg.a ^ 2 * η ≤ min (1 / 8) (min (θ_A / 2) (θ_B / 4)) :=
    hη_r2.trans (min_le_min_right _ hr24_le)
  have hη_ball_tiny : η_ball ≤ 1 / 8 := hη_ball_r2.trans hr24_le
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
  have hCT2_pos : 0 < C_T2 := by
    have := gnomonicLambda_pos r; have := gnomonicLambda_le_one r; positivity
  set V_gap : ℝ := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
  have hVgap_nn : 0 ≤ V_gap := Finset.sum_nonneg fun g _ =>
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Pkg.gapBox g).hlr i).le
  let n₀ := Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))
  let M := Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
  let hN := if 0 < V_gap then ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
    else r / (2 * (m : ℝ))
  have hhN_pos : 0 < hN := by dsimp only [hN]; split_ifs <;> positivity
  obtain ⟨S_star, n_star, p_star, b_star, I_pb, hdom_star, hrepr_star, hcard_star, hverts_star,
      houter_dom, hS_star_err, hIpb_le, herr_star, hstar_small⟩ :=
    exists_glued_envelope_for_N hm hK_shell hn1 hM1 hεv0 hδ₀_pos hδ₀_le hη_pos hη_small
      hε₁_pos hε₂_pos hCT2_pos hε₁ hlt_ld hsm_ld hM_step hM_quad hM_eps2
  obtain ⟨S_ball, hcube_props⟩ := upper_bound_cube_props hd hr0 hr1 hδ₀_pos Pkg hdom_star hrepr_star
    hverts_star houter_dom hη_pos.le hS_star_err (hη_tiny.trans (min_le_left _ _))
    (fun f hf_conv hf_int hf_l1 => hε₂ f hf_conv hf_int (hf_l1.trans hstar_small))
  obtain ⟨V_all, hV_ne, hV_card, hvol_le⟩ := upper_bound_from_cube_sets hd hr0 hr1 hδ₀_pos Pkg
    hθA_sep hθB_sep hη_pos.le hη_ball_pos hhN_pos hη_tiny hη_ball_tiny hη_ball_sqrt hη_ball_subg
    (hhN_r2.trans hr24_le) hcube_props
  have hgap_card_le := gapBox_vertex_card_le hd hN1 hεv0 Pkg hhN_boxes
  have hV_le_N : V_all.card ≤ N := by
    have hV_r : (V_all.card : ℝ) ≤ (N : ℝ) := by
      have hcard_r : (V_all.card : ℝ) ≤ (Pkg.K : ℝ) * (S_star.card : ℝ) +
          ((∑ g : Fin Pkg.G, ∏ i : Fin m,
            (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / hN) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hV_card
      have hSstar_r : (S_star.card : ℝ) ≤ (n₀ : ℝ) +
          4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) + 2) *
            ((M : ℝ) + 1) ^ (m - 1) := by exact_mod_cast hcard_star
      have hKn0 : (Pkg.K : ℝ) * (n₀ : ℝ) ≤ (1 - 2 * ε_v) * (N : ℝ) := by
        have h12e : 0 < 1 - 2 * ε_v := by linarith
        have hfl : (n₀ : ℝ) ≤ (1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ) := Nat.floor_le (by positivity)
        have := mul_le_mul_of_nonneg_left hfl hK_pos.le
        rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
      calc (V_all.card : ℝ)
          ≤ (Pkg.K : ℝ) * ((n₀ : ℝ) +
              4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M : ℝ)) : ℝ) + 2) *
                ((M : ℝ) + 1) ^ (m - 1)) + ε_v * (N : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hSstar_r hK_pos.le, hgap_card_le]
        _ ≤ (1 - 2 * ε_v) * (N : ℝ) + ε_v * (N : ℝ) + ε_v * (N : ℝ) := by linarith
        _ = (N : ℝ) := by ring
    exact_mod_cast hV_r
  have hbest_le : bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N ≤
      volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (convexHull ℝ (V_all : Set _))) / κ_d :=
    bestVertexErr_le_of_mem ⟨V_all, hV_ne, hV_le_N, rfl⟩
  have hIstar_nn : 0 ≤ ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| :=
    setIntegral_nonneg (measurableSet_unitCube m) fun _ _ => abs_nonneg _
  exact (mul_le_mul_of_nonneg_left hbest_le (by positivity)).trans
    (bestVertexErr_closedBall_algebra hd hr0 hr1 hεv0 hεv1 hK_shell hCM Pkg.hK hN1 hn1 hM1
      Pkg.ha hVgap_nn hIstar_nn hKa_hi hVgap_le_ub (hη_r2.trans (min_le_left _ _)) hη_ball_r2
      hhN_r2 hIpb_le herr_star hn0_lo (Nat.le_ceil _) hvol_le)

/-- Choose small tolerances `η, η_ball > 0` compatible with a packing's angular separations. -/
private lemma exists_packing_small_etas {r a δ_min θ_A θ_B : ℝ}
    (hr0 : 0 < r) (ha_pos : 0 < a) (hδ_min_pos : 0 < δ_min)
    (hθA_pos : 0 < θ_A) (hθB_pos : 0 < θ_B) :
    ∃ η η_ball : ℝ, 0 < η ∧ 0 < η_ball ∧
      2 * a ^ 2 * η ≤ min (r ^ 2 / 4) (min (θ_A / 2) (θ_B / 4)) ∧
      3 * Real.sqrt (2 * η) < δ_min / 8 ∧
      η ≤ δ_min ^ 2 / 64 ∧
      η_ball ≤ r ^ 2 / 4 ∧
      Real.sqrt (2 * η_ball) ≤ a * ((3 / 4) * δ_min) ∧
      η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4 := by
  let δ_pack : ℝ := (3 / 4) * δ_min
  have hδ_pack_pos : 0 < δ_pack := by positivity
  let η_lim1 : ℝ := min (r ^ 2 / 4) (min (θ_A / 2) (θ_B / 4)) / (4 * a ^ 2)
  let η_lim2 : ℝ := (δ_min / 24) ^ 2 / 4
  let η_lim3 : ℝ := δ_min ^ 2 / 64
  let η : ℝ := min η_lim1 (min η_lim2 η_lim3)
  let η_ball : ℝ := min (r ^ 2 / 4) (min ((a * δ_pack) ^ 2 / 4) ((min (θ_B / 32) 1) ^ 2 / 8))
  refine ⟨η, η_ball, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_, ?_,
    (min_le_right _ _).trans (min_le_right _ _), min_le_left _ _, ?_, ?_⟩
  · have h1 : η ≤ η_lim1 := min_le_left _ _
    have h2 : 2 * a ^ 2 * η_lim1 = min (r ^ 2 / 4) (min (θ_A / 2) (θ_B / 4)) / 2 := by
      dsimp only [η_lim1]; field_simp [ha_pos.ne']; ring
    have h3 : 0 < min (r ^ 2 / 4) (min (θ_A / 2) (θ_B / 4)) :=
      lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have h4 : 2 * a ^ 2 * η ≤ 2 * a ^ 2 * η_lim1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · have h1 : η ≤ η_lim2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Real.sqrt (2 * η) < δ_min / 24 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hsq_pos : 0 < (δ_min / 24) ^ 2 := by positivity
      dsimp only [η_lim2] at h1; linarith
    linarith
  · rw [Real.sqrt_le_left (by positivity)]
    have h1 : η_ball ≤ (a * δ_pack) ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [δ_pack] at h1
    linarith [sq_nonneg (a * (3 / 4 * δ_min))]
  · have h1 : η_ball ≤ (min (θ_B / 32) 1) ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hm1 : min (θ_B / 32) 1 ≤ θ_B / 32 := min_le_left _ _
    have hm2 : min (θ_B / 32) 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 < min (θ_B / 32) 1 := lt_min (by positivity) one_pos
    have hsq : Real.sqrt (2 * η_ball) ≤ min (θ_B / 32) 1 := by
      rw [Real.sqrt_le_left hm0.le]; linarith [sq_nonneg (min (θ_B / 32) 1)]
    have hη_le : η_ball ≤ θ_B / 32 := by
      have hsq1 : (min (θ_B / 32) 1) ^ 2 ≤ min (θ_B / 32) 1 := by
        rw [sq]; exact mul_le_of_le_one_right hm0.le hm2
      linarith
    linarith

/-- Eventual bounds on `h_f N`, `M_f N`, and vertex budgets as `N → ∞`. -/
private lemma eventually_packing_param_bounds {d : ℕ} (hd : 2 ≤ d)
    {r ε_v C_M δ₀ δ_min η ε₂ C_T2 : ℝ} (hr0 : 0 < r) (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ 1 / 6)
    (hCM : 1 ≤ C_M) (hδ₀_pos : 0 < δ₀) (hδ_min_pos : 0 < δ_min) (hη3 : η ≤ δ_min ^ 2 / 64)
    (hε₂_pos : 0 < ε₂) (hCT2_pos : 0 < C_T2)
    (hvert_ov : 56 * ((d - 1 : ℕ) : ℝ) * δ₀ * C_M ^ (d - 1) ≤ ε_v)
    (Pkg : SphereCubePacking d r ((3 / 4) * δ_min)) :
    let m := d - 1
    let V_gap : ℝ := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
    let n₀_f : ℕ → ℕ := fun N => Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))
    let M_f : ℕ → ℕ := fun N =>
      Nat.ceil (C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    let h_f : ℕ → ℝ := fun N =>
      if 0 < V_gap then ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
      else r / (2 * (m : ℝ))
    ∀ᶠ N : ℕ in atTop,
      ((m : ℝ) / 8) * (h_f N) ^ 2 ≤ r ^ 2 / 4 ∧
      (0 < V_gap → ∀ (g : Fin Pkg.G) (i : Fin m),
        h_f N ≤ (Pkg.gapBox g).r i - (Pkg.gapBox g).l i) ∧
      1 ≤ M_f N ∧ (1 : ℝ) / (M_f N : ℝ) < δ_min / 16 ∧
      (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) + η < δ_min ^ 2 / 16 ∧
      (m : ℝ) / (2 * (M_f N : ℝ) ^ 2) ≤ ε₂ / (4 * C_T2) ∧
      1 ≤ N ∧ 1 ≤ n₀_f N ∧
      (Pkg.K : ℝ) * (4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M_f N : ℝ)) : ℝ) + 2) *
          ((M_f N : ℝ) + 1) ^ (m - 1)) ≤ ε_v * (N : ℝ) ∧
      (1 - 3 * ε_v) * ((N : ℝ) / (Pkg.K : ℝ)) ≤ (n₀_f N : ℝ) := by
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < Pkg.K := Nat.cast_pos.mpr Pkg.hK
  set V_gap : ℝ := ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol
  let n₀_f : ℕ → ℕ := fun N => Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))
  let R_f : ℕ → ℝ := fun N => C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
  let M_f : ℕ → ℕ := fun N => Nat.ceil (R_f N)
  let h_f : ℕ → ℝ := fun N =>
    if 0 < V_gap then ((4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ))
    else r / (2 * (m : ℝ))
  have hn₀_tend : Tendsto n₀_f atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) * (Pkg.K : ℝ) / (1 - 2 * ε_v))
    refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
    have h1 : (b : ℝ) * (Pkg.K : ℝ) / (1 - 2 * ε_v) < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr hN)
    rw [le_div_iff₀ hK_pos]
    have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * ε_v)).mp h1
    rw [mul_comm (N : ℝ)] at h2; exact h2.le
  have hR_tend : Tendsto R_f atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (m : ℝ))).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hK_pos))
  have hM_tend : Tendsto (fun N => (M_f N : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_ceil _) hR_tend
  have hhf_tend : 0 < V_gap → Tendsto h_f atTop (𝓝 0) := fun hVg => by
    have h1 : Tendsto (fun N : ℕ => (4 : ℝ) ^ m * V_gap / (ε_v * (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop hεv0 tendsto_natCast_atTop_atTop)
    have h2 := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).tendsto 0
      |>.comp h1
    rw [Real.zero_rpow (by positivity)] at h2
    exact h2.congr fun N => by simp [h_f, hVg]
  have hev_hN : ∀ᶠ N : ℕ in atTop,
      ((m : ℝ) / 8) * (h_f N) ^ 2 ≤ r ^ 2 / 4 ∧
      (0 < V_gap → ∀ (g : Fin Pkg.G) (i : Fin m),
        h_f N ≤ (Pkg.gapBox g).r i - (Pkg.gapBox g).l i) := by
    by_cases hVg : 0 < V_gap
    · have h1 : ∀ᶠ N in atTop, ((m : ℝ) / 8) * (h_f N) ^ 2 ≤ r ^ 2 / 4 := by
        have ht : Tendsto (fun N => ((m : ℝ) / 8) * (h_f N) ^ 2) atTop (𝓝 0) := by
          simpa using ((hhf_tend hVg).pow 2).const_mul ((m : ℝ) / 8)
        exact ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < r ^ 2 / 4))
      have h2' : ∀ᶠ N in atTop, ∀ (g : Fin Pkg.G) (i : Fin m),
          h_f N ≤ (Pkg.gapBox g).r i - (Pkg.gapBox g).l i :=
        Filter.eventually_all.mpr fun g => Filter.eventually_all.mpr fun i =>
          (hhf_tend hVg).eventually (ge_mem_nhds (sub_pos.mpr ((Pkg.gapBox g).hlr i)))
      filter_upwards [h1, h2'] with N h1N h2N using ⟨h1N, fun _ => h2N⟩
    · refine Filter.Eventually.of_forall fun N => ⟨?_, fun h => absurd h hVg⟩
      simp only [h_f, hVg, ↓reduceIte]
      have h1 : ((m : ℝ) / 8) * (r / (2 * (m : ℝ))) ^ 2 = r ^ 2 / (32 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num)
        (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
  have hev_M_small : ∀ᶠ N in atTop,
      1 ≤ M_f N ∧ (1 : ℝ) / (M_f N : ℝ) < δ_min / 16 ∧
      (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) + η < δ_min ^ 2 / 16 ∧
      (m : ℝ) / (2 * (M_f N : ℝ) ^ 2) ≤ ε₂ / (4 * C_T2) := by
    have h1 := hM_tend.eventually_ge_atTop (max 1 (max (32 / δ_min)
      (max (Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) + 1) (Real.sqrt (2 * (m : ℝ) * C_T2 / ε₂) + 1))))
    filter_upwards [h1] with N hMge
    have hM1 : (1 : ℝ) ≤ (M_f N : ℝ) := (le_max_left _ _).trans hMge
    have hMpos : (0 : ℝ) < (M_f N : ℝ) := by linarith
    have hM2 : 32 / δ_min ≤ (M_f N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hMge
    have hM3 : Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) + 1 ≤ (M_f N : ℝ) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMge
    have hM4 : Real.sqrt (2 * (m : ℝ) * C_T2 / ε₂) + 1 ≤ (M_f N : ℝ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMge
    refine ⟨by exact_mod_cast hM1, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hMpos]; have := (div_le_iff₀ hδ_min_pos).mp hM2; linarith
    · have hsq : 8 * (m : ℝ) / δ_min ^ 2 < (M_f N : ℝ) ^ 2 := by
        calc 8 * (m : ℝ) / δ_min ^ 2 = (Real.sqrt (8 * (m : ℝ) / δ_min ^ 2)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < (M_f N : ℝ) ^ 2 :=
              pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) (by norm_num)
      have hdiv : (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) < δ_min ^ 2 / 32 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ (sq_pos_of_pos hδ_min_pos)).mp hsq; linarith
      linarith [sq_pos_of_pos hδ_min_pos]
    · have hsq : 2 * (m : ℝ) * C_T2 / ε₂ ≤ (M_f N : ℝ) ^ 2 := by
        calc 2 * (m : ℝ) * C_T2 / ε₂ = (Real.sqrt (2 * (m : ℝ) * C_T2 / ε₂)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (M_f N : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hε₂_pos).mp hsq; linarith
  have hR_big := hR_tend.eventually_ge_atTop (max 1 ((6 * δ₀ + 2) / δ₀))
  have hpow_le2 : ∀ᶠ N in atTop, (1 + 2 / R_f N) ^ (m - 1) ≤ (2 : ℝ) := by
    have hdiv : Tendsto (fun N => 2 / R_f N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR_tend
    have hlim : Tendsto (fun N => (1 + 2 / R_f N) ^ (m - 1)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow (m - 1)
    exact hlim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hN_big := Filter.eventually_ge_atTop (Nat.ceil ((Pkg.K : ℝ) / ε_v) + 1)
  filter_upwards [hev_hN, hev_M_small, hR_big, hpow_le2, hN_big, hn₀_tend.eventually_ge_atTop 1]
    with N ⟨hh1, hh2⟩ ⟨hM1, hM2, hM3, hM4⟩ hRb hpow2 hNb hn1
  have hN1 : 1 ≤ N := by omega
  have hbound_N := gluing_vertex_overhead_le hm Pkg.hK hN1 (by linarith) hδ₀_pos hvert_ov
    ((le_max_right _ _).trans hRb) hpow2
  refine ⟨hh1, hh2, hM1, hM2, hM3, hM4, hN1, hn1, hbound_N, ?_⟩
  have hN_ge : (Pkg.K : ℝ) / ε_v ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have h1 : (1 : ℝ) ≤ ε_v * (N : ℝ) / (Pkg.K : ℝ) := by
    rw [le_div_iff₀ hK_pos]; have := (div_le_iff₀ hεv0).mp hN_ge; linarith
  have hlt := Nat.lt_floor_add_one ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))
  have heq : (1 - 3 * ε_v) * ((N : ℝ) / (Pkg.K : ℝ)) =
      (1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ) - ε_v * (N : ℝ) / (Pkg.K : ℝ) := by ring
  linarith

/-- Fixed-parameter asymptotic upper bound on `N^{2/m} * bestVertexErr (closedBall 0 1) N`. -/
private lemma bestVertexErr_closedBall_eventually_le_of_params {d : ℕ} (hd : 2 ≤ d)
    {r ε_v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ 1 / 6)
    {K_shell : ℕ} (hK_shell : 1 ≤ K_shell) {C_M δ₀ ε_pack : ℝ}
    (hCM : 1 ≤ C_M) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (hεp0 : 0 < ε_pack) (hεp1 : ε_pack ≤ 1 / 4)
    (hvert_ov : 56 * ((d - 1 : ℕ) : ℝ) * δ₀ * C_M ^ (d - 1) ≤ ε_v) :
    let m := d - 1
    let κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
    let A_vol : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
    let V_ub : ℝ := (ε_pack + 2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N ≤
        ((1 - (3 / 2) * r ^ 2)⁻¹ ^ (d + 1) * C_T2 * A_vol ^ (((d : ℝ) + 1) / (m : ℝ)) *
          ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * (1 - 3 * ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
              (ldelConst m + ε_v) + (m : ℝ) / (2 * C_M ^ 2)) +
          (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
            V_ub ^ (1 + (2 : ℝ) / (m : ℝ)) * ε_v ^ (-(2 : ℝ) / (m : ℝ))) / κ_d := by
  classical
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  set δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  set δ_pack : ℝ := (3 / 4) * δ_min
  have hδ_min_pos : 0 < δ_min := by positivity
  have hδ_pack_pos : 0 < δ_pack := by positivity
  have hδ_pack_le_δ₀ : δ_pack ≤ δ₀ := by
    have hpow : (3 : ℝ)⁻¹ ^ K_shell ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h1 : δ_min ≤ δ₀ := by
      dsimp only [δ_min]; exact mul_le_of_le_one_left hδ₀_pos.le hpow
    dsimp only [δ_pack]; linarith
  obtain ⟨Pkg, _, hKa_hi, hVgap_hi⟩ :=
    exists_sphereCubePacking hd hr0 hr1 hεp0 hεp1 hδ_pack_pos (hδ_pack_le_δ₀.trans hδ₀_le)
  have hK_pos : (0 : ℝ) < Pkg.K := Nat.cast_pos.mpr Pkg.hK
  have ha_pos : 0 < Pkg.a := Pkg.ha
  obtain ⟨θ_A, θ_B, hθA_pos, hθB_pos, hθA_sep, hθB_sep⟩ :=
    exists_packing_angular_seps hd hδ₀_pos Pkg
  obtain ⟨η, η_ball, hη_pos, hη_ball_pos, hη_r2, hη_small, hη3, hη_ball_r2, hη_ball_sqrt,
      hη_ball_subg⟩ :=
    exists_packing_small_etas hr0 ha_pos hδ_min_pos hθA_pos hθB_pos
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_l1_to_linfty_cube hm hδ_min_pos hη_pos
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_l1_to_linfty_cube hm hδ_pack_pos
    (show (0 : ℝ) < 2 * η_ball / Pkg.a ^ 2 by positivity)
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
  have hCT2_pos : 0 < C_T2 := by
    have := gnomonicLambda_pos r; have := gnomonicLambda_le_one r; positivity
  set V_ub : ℝ := (ε_pack + 2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
  have hVgap_le_ub : ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol ≤ V_ub := by
    refine hVgap_hi.trans ?_
    have h1 : 2 * (m : ℝ) * δ_pack * (1 + r ^ 2) ^ ((d : ℝ) / 2) ≤
        2 * (m : ℝ) * δ₀ * (1 + r ^ 2) ^ ((d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_pack_le_δ₀ (by positivity))
        (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1) hd_pos.le)
      hκ_pos.le
  let n₀_f : ℕ → ℕ := fun N => Nat.floor ((1 - 2 * ε_v) * (N : ℝ) / (Pkg.K : ℝ))
  have hn₀_tend : Tendsto n₀_f atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) * (Pkg.K : ℝ) / (1 - 2 * ε_v))
    refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
    have h1 : (b : ℝ) * (Pkg.K : ℝ) / (1 - 2 * ε_v) < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr hN)
    rw [le_div_iff₀ hK_pos]
    have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * ε_v)).mp h1
    rw [mul_comm (N : ℝ)] at h2; exact h2.le
  obtain ⟨L_ld, hL_nn, hL_ld⟩ := tendsto_ldelErr hm
  have hL_eq : ldelConst m = L_ld := by
    unfold ldelConst; rw [hL_ld.limUnder_eq, ENNReal.toReal_ofReal hL_nn]
  have hld_tend : Tendsto (fun N => (n₀_f N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m (n₀_f N))
      atTop (𝓝 (ENNReal.ofReal (ldelConst m))) := by
    rw [hL_eq]; exact hL_ld.comp hn₀_tend
  have hld_ev_lt : ∀ᶠ N in atTop,
      (n₀_f N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m (n₀_f N) <
        ENNReal.ofReal (ldelConst m + ε_v) :=
    hld_tend.eventually (gt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith [ldelConst_pos hm])).mpr (by linarith)))
  set target : ℝ := min (ε₁ / 2) (ε₂ / (8 * C_T2 * (1 + (2 : ℝ) ^ m / (K_shell : ℝ))))
  have ht_pos : 0 < target := lt_min (half_pos hε₁_pos) (by positivity)
  have hld_ev_small : ∀ᶠ N in atTop, ldelErr m (n₀_f N) < ENNReal.ofReal target := by
    have hpow_top : Tendsto (fun N : ℕ => ((n₀_f N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))) atTop atTop :=
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).comp hn₀_tend
    have hbig := hpow_top.eventually_gt_atTop ((ldelConst m + ε_v) / target)
    filter_upwards [hld_ev_lt, hbig, hn₀_tend.eventually_ge_atTop 1] with N hlt hb hn1
    have hnp : 0 < (n₀_f N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
    have h1 : (n₀_f N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) =
        ENNReal.ofReal ((n₀_f N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) := by
      rw [← ENNReal.ofReal_natCast (n₀_f N),
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hexp_pos.le]
    have hmul_lt : ENNReal.ofReal ((n₀_f N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) * ldelErr m (n₀_f N) <
        ENNReal.ofReal ((n₀_f N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) * ENNReal.ofReal target := by
      refine (h1 ▸ hlt).trans ?_
      rw [← ENNReal.ofReal_mul hnp.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hnp ht_pos)).mpr
        (by have := (div_lt_iff₀ ht_pos).mp hb; linarith)
    exact lt_of_not_ge fun hge => not_le_of_gt hmul_lt (mul_le_mul_right hge _)
  have hev_params := eventually_packing_param_bounds hd hr0 hεv0 hεv1 hCM hδ₀_pos hδ_min_pos
    hη3 hε₂_pos hCT2_pos hvert_ov Pkg
  filter_upwards [hld_ev_lt, hld_ev_small, hev_params]
    with N hlt_ld hsm_ld ⟨hhN_r2, hhN_boxes, hM1, hM_step, hM_quad, hM_eps2,
      hN1, hn1, hbound_N, hn0_lo⟩
  exact bestVertexErr_closedBall_le_at_N hd hr0 hr1 hεv0 hεv1 hK_shell hCM hδ₀_pos hδ₀_le
    Pkg hKa_hi hVgap_le_ub hθA_sep hθB_sep hη_pos hη_ball_pos hη_r2 hη_small hη_ball_r2
    hη_ball_sqrt hη_ball_subg hε₁_pos hε₂_pos hε₁ hε₂ hlt_ld hsm_ld hhN_r2 hhN_boxes hM1 hM_step
    hM_quad hM_eps2 hN1 hn1 hbound_N hn0_lo

end UpperBoundHelpers

public section

/-- **Asymptotic Upper Bound for Polytopal Approximation of the Euclidean Ball:**
for every `d ≥ 2` and every upper threshold `b` strictly above Ludwig's ball constant,
`N^{2/(d-1)} * bestVertexErr (closedBall 0 1) N < b` eventually as `N → ∞`. -/
theorem eventually_bestVertexErr_closedBall_lt {d : ℕ} (hd : 2 ≤ d) {b : ℝ}
    (hb : ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < b) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
        bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N < b := by
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdm : ((d : ℝ) - 1) = (m : ℝ) := by
    have : (d : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : d = m + 1)
    linarith
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  have hcm_pos : 0 < c_m := by positivity
  -- Single-parameter sequence `n → ∞` driving all auxiliary tolerances to their limits.
  let r_n : ℕ → ℝ := fun n => ((n : ℝ) + 100)⁻¹
  let ε_n : ℕ → ℝ := fun n => ((n : ℝ) + 100)⁻¹
  let K_n : ℕ → ℕ := fun n => n + 1
  let CM_n : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ₀_n : ℕ → ℝ := fun n => (56 * (m : ℝ) * ((n : ℝ) + 100) * ((n : ℝ) + 1) ^ m)⁻¹
  let CT2_n : ℕ → ℝ := fun n =>
    gnomonicLambda (r_n n) / 2 + (1 - gnomonicLambda (r_n n)) / (2 * c_m)
  let A_n : ℕ → ℝ := fun n => (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
  let V_n : ℕ → ℝ := fun n =>
    (ε_n n + 2 * (m : ℝ) * δ₀_n n * (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * κ_d
  let RHS : ℕ → ℝ := fun n =>
    ((1 - (3 / 2) * (r_n n) ^ 2)⁻¹ ^ (d + 1) * CT2_n n * (A_n n) ^ (((d : ℝ) + 1) / (m : ℝ)) *
      ((1 + (2 : ℝ) ^ m / (K_n n : ℝ)) * (1 - 3 * ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) *
          (ldelConst m + ε_n n) + (m : ℝ) / (2 * (CM_n n) ^ 2)) +
      (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
        (V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) * (ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) / κ_d
  have hr_zero : Tendsto r_n atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1_r2 : Tendsto (fun n => 1 + (r_n n) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hr_zero.pow 2)
  have hfac1_lim : Tendsto (fun n => (1 - (3 / 2) * (r_n n) ^ 2)⁻¹ ^ (d + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - (3 / 2) * (r_n n) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hr_zero.pow 2).const_mul (3 / 2))
    simpa using (h1.inv₀ one_ne_zero).pow (d + 1)
  have hlam_lim : Tendsto (fun n => gnomonicLambda (r_n n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (1 + (r_n n) ^ 2) ^ (-(3 : ℝ) / 2)) atTop (𝓝 1) := by
      simpa using h1_r2.rpow_const (Or.inl one_ne_zero)
    exact h1
  have hCT2_lim : Tendsto CT2_n atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n => gnomonicLambda (r_n n) / 2) atTop (𝓝 (1 / 2)) :=
      hlam_lim.div_const 2
    have h2 : Tendsto (fun n => (1 - gnomonicLambda (r_n n)) / (2 * c_m)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim).div_const (2 * c_m)
    simpa using h1.add h2
  have hA_lim : Tendsto A_n atTop (𝓝 ((d : ℝ) * κ_d)) := by
    have h1 : Tendsto (fun n => (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
      simpa using h1_r2.rpow_const (Or.inl one_ne_zero)
    simpa using (h1.mul_const (d : ℝ)).mul_const κ_d
  have hApow_lim : Tendsto (fun n => (A_n n) ^ (((d : ℝ) + 1) / (m : ℝ))) atTop
      (𝓝 (((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)))) :=
    hA_lim.rpow_const (Or.inl (mul_pos hd_pos hκ_pos).ne')
  have hKn_top : Tendsto (fun n : ℕ => (K_n n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n => by
      dsimp only [K_n]; push_cast; rfl
  have hbracket_lim : Tendsto (fun n =>
        (1 + (2 : ℝ) ^ m / (K_n n : ℝ)) * (1 - 3 * ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) *
          (ldelConst m + ε_n n) + (m : ℝ) / (2 * (CM_n n) ^ 2))
      atTop (𝓝 (ldelConst m)) := by
    have h1 : Tendsto (fun n => 1 + (2 : ℝ) ^ m / (K_n n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hKn_top)
    have h2 : Tendsto (fun n => (1 - 3 * ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have h2a : Tendsto (fun n => 1 - 3 * ε_n n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr_zero.const_mul 3)
      simpa using h2a.rpow_const (Or.inl one_ne_zero)
    have h3 : Tendsto (fun n => ldelConst m + ε_n n) atTop (𝓝 (ldelConst m)) := by
      simpa using tendsto_const_nhds.add hr_zero
    have h4 : Tendsto (fun n => (m : ℝ) / (2 * (CM_n n) ^ 2)) atTop (𝓝 0) := by
      have hCM_top : Tendsto (fun n => 2 * (CM_n n) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop two_pos
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact tendsto_const_nhds.div_atTop hCM_top
    simpa using ((h1.mul h2).mul h3).add h4
  have hgap_lim : Tendsto (fun n => (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
        (V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) * (ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n => V_n n / ε_n n) atTop (𝓝 ((d : ℝ) * κ_d)) := by
      have hδ_div : Tendsto (fun n => δ₀_n n / ε_n n) atTop (𝓝 0) := by
        have heq : ∀ n : ℕ, δ₀_n n / ε_n n = (56 * (m : ℝ) * ((n : ℝ) + 1) ^ m)⁻¹ := fun n => by
          dsimp only [δ₀_n, ε_n]
          have h100 : (n : ℝ) + 100 ≠ 0 := by positivity
          have hm1 : (56 : ℝ) * (m : ℝ) * ((n : ℝ) + 1) ^ m ≠ 0 := by positivity
          field_simp [h100, hm1]
        simp_rw [heq]
        exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop (by omega : m ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      have h1r : Tendsto (fun n => (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
        simpa using h1_r2.rpow_const (Or.inl one_ne_zero)
      have heq : ∀ n : ℕ, V_n n / ε_n n =
          (1 + 2 * (m : ℝ) * (δ₀_n n / ε_n n) * (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) *
            (d : ℝ) * κ_d := fun n => by
        dsimp only [V_n]
        have hεne : ε_n n ≠ 0 := by dsimp only [ε_n]; positivity
        field_simp [hεne]
      simp_rw [heq]
      have hinner : Tendsto (fun n =>
          1 + 2 * (m : ℝ) * (δ₀_n n / ε_n n) * (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((hδ_div.const_mul (2 * (m : ℝ))).mul h1r)
      simpa using (hinner.mul_const (d : ℝ)).mul_const κ_d
    have hV_zero : Tendsto V_n atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, V_n n = (V_n n / ε_n n) * ε_n n := fun n => by
        have hεne : ε_n n ≠ 0 := by dsimp only [ε_n]; positivity
        exact (div_mul_cancel₀ _ hεne).symm
      simpa using (hratio.mul hr_zero).congr fun n => (heq n).symm
    have hprod : Tendsto (fun n => (V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) *
        (ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, (V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) * (ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) =
          V_n n * (V_n n / ε_n n) ^ ((2 : ℝ) / (m : ℝ)) := fun n => by
        have hVpos : 0 < V_n n := by dsimp only [V_n, ε_n, δ₀_n]; positivity
        have hεpos : 0 < ε_n n := by dsimp only [ε_n]; positivity
        rw [Real.rpow_add hVpos, Real.rpow_one, Real.div_rpow hVpos.le hεpos.le,
          show -(2 : ℝ) / (m : ℝ) = -((2 : ℝ) / (m : ℝ)) by ring, Real.rpow_neg hεpos.le]
        have hεpow : (ε_n n) ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hεpos _).ne'
        field_simp [hεpow]
      simp_rw [heq]
      simpa using hV_zero.mul (hratio.rpow_const (Or.inl (mul_pos hd_pos hκ_pos).ne'))
    have heq2 : ∀ n : ℕ, (2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)) *
        (V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) * (ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) =
        ((2 : ℝ) ^ (d + 1) * (2 * (m : ℝ))) *
          ((V_n n) ^ (1 + (2 : ℝ) / (m : ℝ)) * (ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) := fun _ => by ring
    simp_rw [heq2]; simpa using hprod.const_mul ((2 : ℝ) ^ (d + 1) * (2 * (m : ℝ)))
  have hRHS_lim : Tendsto RHS atTop
      (𝓝 (ldelConst m / 2 * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)) / κ_d)) := by
    have hnum := (((hfac1_lim.mul hCT2_lim).mul hApow_lim).mul hbracket_lim).add hgap_lim
    have hdiv := hnum.div_const κ_d
    convert hdiv using 2; ring
  rw [hdm] at hb
  obtain ⟨n₀, hn₀⟩ := (hRHS_lim.eventually (gt_mem_nhds hb)).exists
  have h100 : (100 : ℝ) ≤ (n₀ : ℝ) + 100 := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hr0 : 0 < r_n n₀ := by dsimp only [r_n]; positivity
  have hr1 : r_n n₀ ≤ 1 / 2 := by
    dsimp only [r_n]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hε1 : ε_n n₀ ≤ 1 / 6 := by
    dsimp only [ε_n]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hδ0 : 0 < δ₀_n n₀ := by dsimp only [δ₀_n]; positivity
  have hδ1 : δ₀_n n₀ ≤ 1 / 12 := by
    dsimp only [δ₀_n]; rw [one_div]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpow1 : (1 : ℝ) ≤ ((n₀ : ℝ) + 1) ^ m :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
    have h1 : (56 : ℝ) ≤ 56 * (m : ℝ) * ((n₀ : ℝ) + 100) := by nlinarith
    have h2 : (56 : ℝ) ≤ 56 * (m : ℝ) * ((n₀ : ℝ) + 100) * ((n₀ : ℝ) + 1) ^ m :=
      h1.trans (le_mul_of_one_le_right (by linarith) hpow1)
    exact inv_anti₀ (by norm_num) (by linarith)
  have hvert_ov : 56 * (m : ℝ) * δ₀_n n₀ * (CM_n n₀) ^ m ≤ ε_n n₀ := by
    dsimp only [δ₀_n, CM_n, ε_n]
    have h1 : (56 : ℝ) * (m : ℝ) * ((n₀ : ℝ) + 1) ^ m ≠ 0 := by positivity
    have h2 : (n₀ : ℝ) + 100 ≠ 0 := by positivity
    exact le_of_eq (by field_simp [h1, h2])
  have hev := bestVertexErr_closedBall_eventually_le_of_params hd hr0 hr1 hr0 hε1
    (Nat.succ_le_succ (Nat.zero_le n₀))
    (by dsimp only [CM_n]; linarith [Nat.cast_nonneg (α := ℝ) n₀])
    hδ0 hδ1 hr0 (hε1.trans (by norm_num)) hvert_ov
  exact hev.mono fun N hN => hN.trans_lt hn₀

end

end ConvexGeom
