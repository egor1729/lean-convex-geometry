/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Moments

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Steiner Point of a Convex Body

## Main definitions

* `ConvexGeom.steinerPoint`: the Steiner point
  `steinerPoint K := d • ∫ u, supportFn K u • u ∂(sphereProb volume)`.

## Main statements

* `ConvexGeom.steinerPoint_mem`: intrinsic selection `steinerPoint K ∈ (K : Set E)`.
* `ConvexGeom.dist_steinerPoint_le`, `ConvexGeom.lipschitzWith_steinerPoint`,
  `ConvexGeom.continuous_steinerPoint`: Hausdorff stability
  `dist (steinerPoint K) (steinerPoint L) ≤ √d * dist K L`.

## References

* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **Steiner point** of a convex body `K : ConvexBody E`:
`steinerPoint K := (finrank ℝ E : ℝ) • ∫ u, supportFn K u • u ∂(sphereProb volume)`. -/
@[expose]
noncomputable def steinerPoint (K : ConvexBody E) : E :=
  (Module.finrank ℝ E : ℝ) •
    ∫ u : sphere (0 : E) 1, supportFn K u.val • (u.val : E) ∂(sphereProb (volume : Measure E))

lemma integrable_supportFn_smul_sphereProb [Nontrivial E] (K : ConvexBody E) :
    Integrable (fun u : sphere (0 : E) 1 => supportFn K u.val • (u.val : E))
      (sphereProb (volume : Measure E)) :=
  (((continuous_supportFn K).comp continuous_subtypeVal).smul
    continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[simp]
theorem steinerPoint_bodySingleton [Nontrivial E] (x : E) :
    steinerPoint (bodySingleton x) = x := by
  unfold steinerPoint
  simp_rw [supportFn_bodySingleton]
  exact finrank_smul_integral_inner_smul_sphereProb x

theorem steinerPoint_add [Nontrivial E] (K L : ConvexBody E) :
    steinerPoint (K + L) = steinerPoint K + steinerPoint L := by
  unfold steinerPoint
  have hfun : (fun u : sphere (0 : E) 1 => supportFn (K + L) u.val • (u.val : E)) =
      fun u : sphere (0 : E) 1 =>
        supportFn K u.val • (u.val : E) + supportFn L u.val • (u.val : E) := by
    ext u; rw [supportFn_minkowski_add, add_smul]
  rw [hfun, integral_add (integrable_supportFn_smul_sphereProb K)
    (integrable_supportFn_smul_sphereProb L), smul_add]

theorem steinerPoint_smul (K : ConvexBody E) {c : ℝ} (hc : 0 ≤ c) :
    steinerPoint (c • K) = c • steinerPoint K := by
  unfold steinerPoint
  have hfun : (fun u : sphere (0 : E) 1 => supportFn (c • K) u.val • (u.val : E)) =
      fun u : sphere (0 : E) 1 => c • (supportFn K u.val • (u.val : E)) := by
    ext u; rw [supportFn_body_smul K hc, mul_smul]
  rw [hfun, integral_smul, smul_comm]

theorem steinerPoint_translate [Nontrivial E] (K : ConvexBody E) (x : E) :
    steinerPoint (K + bodySingleton x) = steinerPoint K + x := by
  rw [steinerPoint_add, steinerPoint_bodySingleton]

theorem steinerPoint_neg_one_smul (K : ConvexBody E) :
    steinerPoint ((-1 : ℝ) • K) = -steinerPoint K := by
  unfold steinerPoint
  have hmp := measurePreserving_sphereNeg_sphereProb (volume : Measure E)
  have hcomp := hmp.integral_comp
    (sphereMap (LinearIsometryEquiv.neg ℝ (E := E))).measurableEmbedding
    (fun u : sphere (0 : E) 1 => supportFn K u.val • (u.val : E))
  have hfun : (fun u : sphere (0 : E) 1 => supportFn ((-1 : ℝ) • K) u.val • (u.val : E)) =
      fun u : sphere (0 : E) 1 => -(supportFn K (-u.val) • (-u.val : E)) := by
    ext u
    rw [supportFn_neg_one_smul, smul_neg, neg_neg]
  rw [hfun, integral_neg]
  have hneg_eq :
      ∫ u : sphere (0 : E) 1,
        supportFn K (-u.val) • (-u.val : E) ∂(sphereProb (volume : Measure E)) =
        ∫ u : sphere (0 : E) 1,
          supportFn K u.val • (u.val : E) ∂(sphereProb (volume : Measure E)) := by
    simpa [sphereMap_coe] using hcomp
  rw [hneg_eq, smul_neg]

/-- Orthogonal equivariance of the Steiner point:
`steinerPoint (U K) = U (steinerPoint K)` for every `U : E ≃ₗᵢ[ℝ] E`. -/
theorem steinerPoint_mapLinearIsometry [Nontrivial E] (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    steinerPoint (mapLinear U.toLinearIsometry.toContinuousLinearMap K) = U (steinerPoint K) := by
  unfold steinerPoint
  rw [map_smul]
  congr 1
  have hcomm := U.toContinuousLinearMap.integral_comp_comm (integrable_supportFn_smul_sphereProb K)
  have hmp := measurePreserving_sphereMap_sphereProb (volume : Measure E) U.symm
    U.symm.measurePreserving
  have hcomp := hmp.integral_comp (sphereMap U.symm).measurableEmbedding
    (fun u : sphere (0 : E) 1 => supportFn K u.val • U u.val)
  have hfun : (fun u : sphere (0 : E) 1 =>
        supportFn (mapLinear U.toLinearIsometry.toContinuousLinearMap K) u.val • (u.val : E)) =
      fun u : sphere (0 : E) 1 => supportFn K (U.symm u.val) • U (U.symm u.val) := by
    ext u
    rw [supportFn_mapLinearIsometry, U.apply_symm_apply]
  rw [hfun]
  calc
    ∫ u : sphere (0 : E) 1, supportFn K (U.symm u.val) • U (U.symm u.val)
        ∂(sphereProb (volume : Measure E))
      = ∫ u : sphere (0 : E) 1, supportFn K u.val • U u.val
          ∂(sphereProb (volume : Measure E)) := by simpa [sphereMap_coe] using hcomp
    _ = ∫ u : sphere (0 : E) 1, U.toContinuousLinearMap (supportFn K u.val • (u.val : E))
          ∂(sphereProb (volume : Measure E)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          simp [map_smul]
    _ = U (∫ u : sphere (0 : E) 1, supportFn K u.val • (u.val : E)
          ∂(sphereProb (volume : Measure E))) := hcomm

@[simp]
theorem steinerPoint_bodyClosedBall [Nontrivial E] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    steinerPoint (bodyClosedBall c hr) = c := by
  unfold steinerPoint
  have hfun : (fun u : sphere (0 : E) 1 => supportFn (bodyClosedBall c hr) u.val • (u.val : E)) =
      fun u : sphere (0 : E) 1 => ⟪c, u.val⟫ • (u.val : E) + r • (u.val : E) := by
    ext u
    rw [supportFn_bodyClosedBall, mem_sphere_zero_iff_norm.mp u.property, mul_one, add_smul]
  have hint1 : Integrable (fun u : sphere (0 : E) 1 => ⟪c, u.val⟫ • (u.val : E))
      (sphereProb (volume : Measure E)) :=
    ((continuous_const.inner continuous_subtypeVal).smul
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : sphere (0 : E) 1 => r • (u.val : E))
      (sphereProb (volume : Measure E)) :=
    (continuous_const.smul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hfun, integral_add hint1 hint2, integral_smul, integral_sphereProb_id, smul_zero, add_zero]
  exact finrank_smul_integral_inner_smul_sphereProb c

/-- Helper: inner product of `steinerPoint K` with any `v : E`. -/
private lemma inner_steinerPoint [Nontrivial E] (K : ConvexBody E) (v : E) :
    ⟪steinerPoint K, v⟫ =
      (Module.finrank ℝ E : ℝ) *
        ∫ u : sphere (0 : E) 1, supportFn K u.val * ⟪u.val, v⟫
          ∂(sphereProb (volume : Measure E)) := by
  unfold steinerPoint
  rw [inner_smul_left, RCLike.conj_to_real]
  congr 1
  have hcomm := (innerSL ℝ v).integral_comp_comm (integrable_supportFn_smul_sphereProb K)
  rw [real_inner_comm v _]
  have hrew : ⟪v, ∫ u : sphere (0 : E) 1, supportFn K u.val • (u.val : E)
        ∂(sphereProb (volume : Measure E))⟫ =
      ∫ u : sphere (0 : E) 1, supportFn K u.val * ⟪v, u.val⟫
        ∂(sphereProb (volume : Measure E)) := by
    simpa using hcomm.symm
  rw [hrew]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [real_inner_comm v u.val]

/-- **Intrinsic Selection (`steinerPoint_mem`):**
for every convex body `K : ConvexBody E` in dimension `≥ 1`, its Steiner point lies in `K`. -/
theorem steinerPoint_mem [Nontrivial E] (K : ConvexBody E) :
    steinerPoint K ∈ (K : Set E) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  change steinerPoint K ∈ K
  rw [mem_iff_forall_inner_le_supportFn]
  have hunit : ∀ {v : E}, ‖v‖ = 1 → ⟪steinerPoint K, v⟫ ≤ supportFn K v := by
    intro v hv
    let R := reflectHyperplane hv
    have hmp := measurePreserving_sphereMap_sphereProb (volume : Measure E) R R.measurePreserving
    set I := ∫ u : sphere (0 : E) 1, supportFn K u.val * ⟪u.val, v⟫
      ∂(sphereProb (volume : Measure E))
    have hint1 : Integrable (fun u : sphere (0 : E) 1 => supportFn K u.val * ⟪u.val, v⟫)
        (sphereProb (volume : Measure E)) :=
      (((continuous_supportFn K).comp continuous_subtypeVal).mul
        (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : sphere (0 : E) 1 => supportFn K (R u.val) * ⟪u.val, v⟫)
        (sphereProb (volume : Measure E)) :=
      (((continuous_supportFn K).comp (R.continuous.comp continuous_subtypeVal)).mul
        (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI_refl : I =
        -(∫ u : sphere (0 : E) 1, supportFn K (R u.val) * ⟪u.val, v⟫
          ∂(sphereProb (volume : Measure E))) := by
      have hcomp := hmp.integral_comp (sphereMap R).measurableEmbedding
        (fun u : sphere (0 : E) 1 => supportFn K u.val * ⟪u.val, v⟫)
      dsimp only [I]
      rw [← hcomp]
      have hfun : (fun u : sphere (0 : E) 1 => supportFn K (sphereMap R u : E) *
            ⟪(sphereMap R u : E), v⟫) =
          fun u : sphere (0 : E) 1 => -(supportFn K (R u.val) * ⟪u.val, v⟫) := by
        ext u
        have hinner : ⟪R u.val, v⟫ = -⟪u.val, v⟫ := by
          rw [reflectHyperplane_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
          ring
        rw [sphereMap_coe, hinner, mul_neg]
      rw [hfun, integral_neg]
    have h2I : 2 * I =
        ∫ u : sphere (0 : E) 1, (supportFn K u.val - supportFn K (R u.val)) * ⟪u.val, v⟫
          ∂(sphereProb (volume : Measure E)) := by
      have hsub := integral_sub hint1 hint2
      have hrew : (fun u : sphere (0 : E) 1 => (supportFn K u.val - supportFn K (R u.val)) * ⟪u.val,
        v⟫) =
          fun u : sphere (0 : E) 1 =>
            supportFn K u.val * ⟪u.val, v⟫ - supportFn K (R u.val) * ⟪u.val, v⟫ := by
        ext u; ring
      rw [hrew, hsub]
      linarith
    have hpt : ∀ u : sphere (0 : E) 1,
        (supportFn K u.val - supportFn K (R u.val)) * ⟪u.val, v⟫ ≤
          (2 * supportFn K v) * ⟪u.val, v⟫ ^ 2 := fun u => by
      rcases le_total 0 ⟪u.val, v⟫ with hpos | hneg
      · have hu_eq : u.val = R u.val + (2 * ⟪u.val, v⟫) • v := by
          rw [reflectHyperplane_apply, sub_add_cancel]
        have hsub := supportFn_add_le K (R u.val) ((2 * ⟪u.val, v⟫) • v)
        rw [← hu_eq, supportFn_smul K (by linarith) v] at hsub
        have hdiff : supportFn K u.val - supportFn K (R u.val) ≤ 2 * ⟪u.val,
          v⟫ * supportFn K v := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdiff hpos
        linarith
      · have hRu_eq : R u.val = u.val + (-2 * ⟪u.val, v⟫) • v := by
          rw [reflectHyperplane_apply]
          module
        have hsub := supportFn_add_le K u.val ((-2 * ⟪u.val, v⟫) • v)
        rw [← hRu_eq, supportFn_smul K (by linarith) v] at hsub
        have hdiff : supportFn K (R u.val) - supportFn K u.val ≤ (-2 * ⟪u.val,
          v⟫) * supportFn K v := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdiff (by linarith : 0 ≤ -⟪u.val, v⟫)
        linarith
    have hint_lhs : Integrable (fun u : sphere (0 : E) 1 =>
          (supportFn K u.val - supportFn K (R u.val)) * ⟪u.val, v⟫)
        (sphereProb (volume : Measure E)) := by
      have hrew : (fun u : sphere (0 : E) 1 => (supportFn K u.val - supportFn K (R u.val)) * ⟪u.val,
        v⟫) =
          fun u : sphere (0 : E) 1 =>
            supportFn K u.val * ⟪u.val, v⟫ - supportFn K (R u.val) * ⟪u.val, v⟫ := by
        ext u; ring
      rw [hrew]
      exact hint1.sub hint2
    have hint_rhs : Integrable (fun u : sphere (0 : E) 1 => (2 * supportFn K v) * ⟪u.val, v⟫ ^ 2)
        (sphereProb (volume : Measure E)) :=
      (continuous_const.mul
        ((continuous_subtypeVal.inner continuous_const).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2I_le : 2 * I ≤ (2 * supportFn K v) / (d : ℝ) := by
      calc
        2 * I ≤ ∫ u : sphere (0 : E) 1, (2 * supportFn K v) * ⟪u.val, v⟫ ^ 2
            ∂(sphereProb (volume : Measure E)) := by
              rw [h2I]; exact integral_mono hint_lhs hint_rhs hpt
        _ = (2 * supportFn K v) *
              ∫ u : sphere (0 : E) 1, ⟪u.val, v⟫ ^ 2 ∂(sphereProb (volume : Measure E)) :=
              integral_const_mul _ _
        _ = (2 * supportFn K v) * (1 / (d : ℝ)) := by
              rw [integral_inner_sq_sphereProb v, hv, one_pow]
        _ = (2 * supportFn K v) / (d : ℝ) := by rw [mul_one_div]
    rw [inner_steinerPoint]
    have hdI : (d : ℝ) * I ≤ supportFn K v := by
      have hmul := mul_le_mul_of_nonneg_left h2I_le hd_pos.le
      rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul
      linarith
    exact hdI
  exact le_of_unit_of_posHomog (by simp) (fun _ u => inner_smul_right _ _ _)
    (fun h u => supportFn_smul K h u) hunit

/-- **Hausdorff Stability of the Steiner Point:**
`dist (steinerPoint K) (steinerPoint L) ≤ √(finrank ℝ E) * dist K L`. -/
theorem dist_steinerPoint_le [Nontrivial E] (K L : ConvexBody E) :
    dist (steinerPoint K) (steinerPoint L) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * dist K L := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  rw [dist_eq_norm]
  set w : E := steinerPoint K - steinerPoint L
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  have hnorm_eq : ‖w‖ = ⟪w, v⟫ := by
    dsimp only [v]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hwn.ne']
  have hinner_diff : ⟪w, v⟫ =
      (d : ℝ) * ∫ u : sphere (0 : E) 1, (supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫
        ∂(sphereProb (volume : Measure E)) := by
    dsimp only [w]
    rw [inner_sub_left, inner_steinerPoint, inner_steinerPoint, ← mul_sub]
    congr 1
    have hintK : Integrable (fun u : sphere (0 : E) 1 => supportFn K u.val * ⟪u.val, v⟫)
        (sphereProb (volume : Measure E)) :=
      (((continuous_supportFn K).comp continuous_subtypeVal).mul
        (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintL : Integrable (fun u : sphere (0 : E) 1 => supportFn L u.val * ⟪u.val, v⟫)
        (sphereProb (volume : Measure E)) :=
      (((continuous_supportFn L).comp continuous_subtypeVal).mul
        (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hintK hintL]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  -- Cauchy–Schwarz on `sphereProb volume`: `(∫ |⟪u, v⟫|)² ≤ ∫ ⟪u, v⟫² = 1 / d`.
  have hint_abs : Integrable (fun u : sphere (0 : E) 1 => |⟪u.val, v⟫|)
      (sphereProb (volume : Measure E)) :=
    (continuous_subtypeVal.inner continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun u : sphere (0 : E) 1 => ⟪u.val, v⟫ ^ 2)
      (sphereProb (volume : Measure E)) :=
    ((continuous_subtypeVal.inner continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set m := ∫ u : sphere (0 : E) 1, |⟪u.val, v⟫| ∂(sphereProb (volume : Measure E))
  have hm_nonneg : 0 ≤ m := integral_nonneg fun u => abs_nonneg _
  have hm_sq : m ^ 2 ≤ 1 / (d : ℝ) := by
    have h0 : 0 ≤ ∫ u : sphere (0 : E) 1, (|⟪u.val, v⟫| - m) ^ 2
        ∂(sphereProb (volume : Measure E)) := integral_nonneg fun _ => sq_nonneg _
    have hsplit :
        ∫ u : sphere (0 : E) 1, (|⟪u.val, v⟫| - m) ^ 2 ∂(sphereProb (volume : Measure E)) =
          (∫ u : sphere (0 : E) 1, ⟪u.val, v⟫ ^ 2 ∂(sphereProb (volume : Measure E))) -
            (2 * m) * (∫ u : sphere (0 : E) 1, |⟪u.val, v⟫| ∂(sphereProb (volume : Measure E))) +
            m ^ 2 := by
      have hexp : (fun u : sphere (0 : E) 1 => (|⟪u.val, v⟫| - m) ^ 2) =
          fun u : sphere (0 : E) 1 => (⟪u.val, v⟫ ^ 2 - (2 * m) * |⟪u.val, v⟫|) + m ^ 2 := by
        ext u; rw [sub_sq, sq_abs]; ring
      rw [hexp,
        integral_add (f := fun u : sphere (0 : E) 1 => ⟪u.val, v⟫ ^ 2 - (2 * m) * |⟪u.val, v⟫|)
          (g := fun _ => m ^ 2) (hint_sq.sub (hint_abs.const_mul _)) (integrable_const _),
        integral_sub (f := fun u : sphere (0 : E) 1 => ⟪u.val, v⟫ ^ 2)
          (g := fun u : sphere (0 : E) 1 => (2 * m) * |⟪u.val, v⟫|)
          hint_sq (hint_abs.const_mul _),
        integral_const_mul]
      simp [integral_const]
    rw [hsplit, integral_inner_sq_sphereProb v, hv, one_pow] at h0
    linarith
  have hm_le : m ≤ 1 / Real.sqrt (d : ℝ) := by
    calc
      m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nonneg).symm
      _ ≤ Real.sqrt (1 / (d : ℝ)) := Real.sqrt_le_sqrt hm_sq
      _ = 1 / Real.sqrt (d : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hpt_le : ∀ u : sphere (0 : E) 1,
      (supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫ ≤ dist K L * |⟪u.val, v⟫| := fun u => by
    have h1 : |supportFn K u.val - supportFn L u.val| ≤ dist K L :=
      (dist_le_iff_supportFn_sub_le dist_nonneg).mp le_rfl u.val
        (mem_sphere_zero_iff_norm.mp u.property).le
    calc
      (supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫
        ≤ |(supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫| := le_abs_self _
      _ = |supportFn K u.val - supportFn L u.val| * |⟪u.val, v⟫| := abs_mul _ _
      _ ≤ dist K L * |⟪u.val, v⟫| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hint_prod : Integrable
      (fun u : sphere (0 : E) 1 => (supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫)
      (sphereProb (volume : Measure E)) :=
    ((((continuous_supportFn K).comp continuous_subtypeVal).sub
      ((continuous_supportFn L).comp continuous_subtypeVal)).mul
      (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ‖w‖ = (d : ℝ) * ∫ u : sphere (0 : E) 1, (supportFn K u.val - supportFn L u.val) * ⟪u.val, v⟫
          ∂(sphereProb (volume : Measure E)) := by rw [hnorm_eq, hinner_diff]
    _ ≤ (d : ℝ) * ∫ u : sphere (0 : E) 1, dist K L * |⟪u.val, v⟫|
          ∂(sphereProb (volume : Measure E)) :=
        mul_le_mul_of_nonneg_left (integral_mono hint_prod (hint_abs.const_mul _) hpt_le) hd_pos.le
    _ = (d : ℝ) * (dist K L * m) := by rw [integral_const_mul]
    _ ≤ (d : ℝ) * (dist K L * (1 / Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le dist_nonneg) hd_pos.le
    _ = Real.sqrt (d : ℝ) * dist K L := by
        have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        field_simp [hsqrt_ne]
        rw [hsq]
        ring

theorem lipschitzWith_steinerPoint [Nontrivial E] :
    LipschitzWith ⟨Real.sqrt (Module.finrank ℝ E : ℝ), Real.sqrt_nonneg _⟩
      (steinerPoint (E := E)) :=
  LipschitzWith.of_dist_le_mul dist_steinerPoint_le

theorem continuous_steinerPoint [Nontrivial E] :
    Continuous (steinerPoint (E := E)) :=
  lipschitzWith_steinerPoint.continuous

end

end ConvexGeom
