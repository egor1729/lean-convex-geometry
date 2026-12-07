/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import ConvexGeom.Spherical.Integration
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Ball Second-Moment Minimization and Finite Quantization Lower Bound

This module establishes the general volumetric second-moment isoperimetric inequality and the
Graf–Luschgy finite quantization lower bound in any nontrivial finite-dimensional real inner
product space `E`:

1. **Exact second moment of a closed Euclidean ball:**
   $$\int_{B(c, r)} \|x - c\|^2 \, dx = \frac{d}{d + 2} r^2 \, \mathrm{vol}(B(c, r)).$$
2. **Bathtub / Ball second-moment minimization:**
   every measurable set `A` of finite volume satisfies
   $$\int_A \|x - c\|^2 \, dx
     \ge \frac{d}{d + 2} \mathrm{vol}(B_1)^{-2 / d} \mathrm{vol}(A)^{1 + 2 / d}.$$
3. **Graf–Luschgy finite quantization lower bound:**
   every nonempty finite codebook `V : Finset E` satisfies
   $$\int_A \min_{v \in V} \|x - v\|^2 \, dx
     \ge \frac{d}{d + 2} \mathrm{vol}(B_1)^{-2 / d} |V|^{-2 / d} \mathrm{vol}(A)^{1 + 2 / d}.$$

## Main statements

* `ConvexGeom.setIntegral_norm_sq_closedBall`, `ConvexGeom.setIntegral_norm_sub_sq_closedBall`
* `ConvexGeom.setIntegral_norm_sub_sq_ge_of_volume`
* `ConvexGeom.setIntegral_inf_dist_sq_ge`

## References

* [S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Springer, 2000][grafluschgy2000], Lemmas 2.8–2.9.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Exact Second Moment of a Closed Euclidean Ball -/

/-- Exact second moment of the centered closed Euclidean ball `closedBall 0 r`:
`∫ x in closedBall 0 r, ‖x‖ ^ 2 = (d / (d + 2)) * r ^ 2 * volume.real (closedBall 0 r)`. -/
theorem setIntegral_norm_sq_closedBall [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in closedBall (0 : E) r, ‖x‖ ^ 2 =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r ^ 2 *
        volume.real (closedBall (0 : E) r) := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [closedBall_zero]
  · let r' : Ioi (0 : ℝ) := ⟨r, hr_pos⟩
    have hcomp_meas : MeasurableSet (closedBall (0 : E) r \ {0}) :=
      measurableSet_closedBall.diff (measurableSet_singleton 0)
    have hlint_eq :
        ∫⁻ x in closedBall (0 : E) r, ENNReal.ofReal (‖x‖ ^ 2) =
          ∫⁻ x in closedBall (0 : E) r \ {0}, ENNReal.ofReal (‖x‖ ^ 2) := by
      refine (setLIntegral_congr ?_).symm
      exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))
    let S : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) := univ ×ˢ Iic r'
    have hSm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iic
    have hpolar :
        ∫⁻ x in closedBall (0 : E) r \ {0}, ENNReal.ofReal (‖x‖ ^ 2) =
          ∫⁻ p in S, ENNReal.ofReal ((p.2 : ℝ) ^ 2)
            ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
      have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
      have h1 :
          ∫⁻ p in S, ENNReal.ofReal ((p.2 : ℝ) ^ 2)
              ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) =
            ∫⁻ p, S.indicator (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
              ENNReal.ofReal ((p.2 : ℝ) ^ 2)) p
              ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) :=
        (lintegral_indicator hSm _).symm
      rw [h1, ← hmp.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding]
      have hemb := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
      have hmp_sub : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
          (Measure.comap (Subtype.val : ({0}ᶜ : Set E) → E) volume)
          (volume.restrict ({0}ᶜ : Set E)) := by
        refine ⟨continuous_subtype_val.measurable, ?_⟩
        ext t ht
        rw [Measure.map_apply continuous_subtype_val.measurable ht,
          Measure.comap_apply _ Subtype.val_injective (fun s hs => hemb.measurableSet_image.mpr hs)
            _ (continuous_subtype_val.measurable ht),
          Measure.restrict_apply ht]
        congr 1
        ext x
        simp [and_comm]
      have hrest :
          ∫⁻ x in closedBall (0 : E) r \ {0}, ENNReal.ofReal (‖x‖ ^ 2) =
            ∫⁻ x in ({0}ᶜ : Set E), (closedBall (0 : E) r \ {0}).indicator
              (fun z : E => ENNReal.ofReal (‖z‖ ^ 2)) x := by
        rw [← lintegral_indicator hcomp_meas,
          ← lintegral_add_compl _ (measurableSet_singleton (0 : E)).compl,
          compl_compl, setLIntegral_measure_zero _ _ (measure_singleton 0), add_zero]
      rw [hrest, ← hmp_sub.lintegral_comp_emb hemb]
      refine lintegral_congr fun ⟨x, hx⟩ => ?_
      by_cases hxr : ‖x‖ ≤ r
      · have hxS : homeomorphUnitSphereProd E ⟨x, hx⟩ ∈ S := by
          change True ∧ ((homeomorphUnitSphereProd E ⟨x, hx⟩).2 : ℝ) ≤ r
          simpa using hxr
        have hxd : x ∈ closedBall (0 : E) r \ {0} := ⟨by simpa [mem_closedBall], hx⟩
        simp [hxS, hxd]
      · have hxS : homeomorphUnitSphereProd E ⟨x, hx⟩ ∉ S := by
          change ¬ (True ∧ ((homeomorphUnitSphereProd E ⟨x, hx⟩).2 : ℝ) ≤ r)
          simpa using hxr
        have hxd : x ∉ closedBall (0 : E) r \ {0} :=
          fun h => hxr (by simpa [mem_closedBall] using h.1)
        simp [hxS, hxd]
    have hrad :
        ∫⁻ t in Iic r', ENNReal.ofReal ((t : ℝ) ^ 2) ∂(Measure.volumeIoiPow (d - 1)) =
          ENNReal.ofReal (r ^ (d + 2) / ((d : ℝ) + 2)) := by
      have hmeas_sq : Measurable (fun t : Ioi (0 : ℝ) => ENNReal.ofReal ((t : ℝ) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((continuous_subtype_val.pow 2).measurable)
      rw [Measure.volumeIoiPow, setLIntegral_withDensity_eq_setLIntegral_mul _
        (by fun_prop) hmeas_sq (measurableSet_Iic (a := r'))]
      have hmul :
          ∀ t : Ioi (0 : ℝ),
            ((fun u : Ioi (0 : ℝ) => ENNReal.ofReal ((u : ℝ) ^ (d - 1))) *
              (fun u : Ioi (0 : ℝ) => ENNReal.ofReal ((u : ℝ) ^ 2))) t =
              ENNReal.ofReal ((t : ℝ) ^ (d + 1)) := fun t => by
        change ENNReal.ofReal ((t : ℝ) ^ (d - 1)) * ENNReal.ofReal ((t : ℝ) ^ 2) = _
        rw [← ENNReal.ofReal_mul (pow_nonneg t.2.out.le _), ← pow_add,
          show d - 1 + 2 = d + 1 by omega]
      simp_rw [hmul]
      have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
      have hmp_ioi : MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ)
          (Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume)
          (volume.restrict (Ioi (0 : ℝ))) := by
        refine ⟨continuous_subtype_val.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply continuous_subtype_val.measurable hs,
          Measure.comap_apply _ Subtype.val_injective (fun t ht => hemb.measurableSet_image.mpr ht)
            _ (continuous_subtype_val.measurable hs),
          Measure.restrict_apply hs]
        congr 1
        ext x
        simp [and_comm]
      rw [← lintegral_indicator measurableSet_Iic]
      have hind :
          ∫⁻ t : Ioi (0 : ℝ), (Iic r').indicator (fun u : Ioi (0 : ℝ) =>
              ENNReal.ofReal ((u : ℝ) ^ (d + 1))) t
              ∂(Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume) =
            ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (x ^ (d + 1)) := by
        have hstep :
            ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (x ^ (d + 1)) =
              ∫⁻ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) r).indicator
                (fun x : ℝ => ENNReal.ofReal (x ^ (d + 1))) x := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Ioc_inter_Ioi, max_self]
        rw [hstep, ← hmp_ioi.lintegral_comp_emb hemb]
        refine lintegral_congr fun t => ?_
        by_cases ht : (t : ℝ) ≤ r
        · have ht1 : t ∈ Iic r' := ht
          have ht2 : (t : ℝ) ∈ Ioc (0 : ℝ) r := ⟨t.2, ht⟩
          simp [ht1, ht2]
        · have ht1 : t ∉ Iic r' := ht
          have ht2 : (t : ℝ) ∉ Ioc (0 : ℝ) r := fun h => ht h.2
          simp [ht1, ht2]
      rw [hind, ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow (d + 1)).integrableOn_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => pow_nonneg hx.1.le _),
        ← intervalIntegral.integral_of_le hr_pos.le, integral_pow]
      have hcast : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
      rw [zero_pow (by omega), sub_zero, hcast]
    have hprod :
        ∫⁻ p in S, ENNReal.ofReal ((p.2 : ℝ) ^ 2)
            ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) =
          (volume : Measure E).toSphere univ * ENNReal.ofReal (r ^ (d + 2) / ((d : ℝ) + 2)) := by
      dsimp only [S]
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => ENNReal.ofReal ((p.2 : ℝ) ^ 2))
          (by fun_prop)]
      simp_rw [hrad, lintegral_const]
      rw [mul_comm]
    have htotal :
        ∫⁻ x in closedBall (0 : E) r, ENNReal.ofReal (‖x‖ ^ 2) =
          (volume : Measure E).toSphere univ * ENNReal.ofReal (r ^ (d + 2) / ((d : ℝ) + 2)) := by
      rw [hlint_eq, hpolar, hprod]
    have hi : IntegrableOn (fun x : E => ‖x‖ ^ 2) (closedBall (0 : E) r) volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)] at htotal
    have hreal := congrArg ENNReal.toReal htotal
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ => sq_nonneg _),
      ENNReal.toReal_mul, Measure.toSphere_apply_univ,
      ← Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hvol_r : volume.real (closedBall (0 : E) r) =
        r ^ d * volume.real (closedBall (0 : E) 1) := by
      rw [show closedBall (0 : E) r = r • closedBall (0 : E) 1 by
            rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hr_pos,
              mul_one],
        Measure.real, Measure.addHaar_smul_of_nonneg volume hr_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)]
      rfl
    rw [hreal, hvol_r]
    change (d : ℝ) * volume.real (closedBall (0 : E) 1) * (r ^ (d + 2) / ((d : ℝ) + 2)) =
      ((d : ℝ) / ((d : ℝ) + 2)) * r ^ 2 * (r ^ d * volume.real (closedBall (0 : E) 1))
    rw [pow_add]
    ring

/-- Translated exact second moment of a closed Euclidean ball `closedBall c r`. -/
theorem setIntegral_norm_sub_sq_closedBall [Nontrivial E] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in closedBall c r, ‖x - c‖ ^ 2 =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r ^ 2 *
        volume.real (closedBall c r) := by
  have h1 : ∫ x in closedBall c r, ‖x - c‖ ^ 2 = ∫ x in closedBall (0 : E) r, ‖x‖ ^ 2 := by
    have hpre : closedBall c r = (fun x => x - c) ⁻¹' closedBall (0 : E) r := by
      ext x; simp [mem_closedBall, dist_eq_norm]
    rw [hpre]
    have hmp := measurePreserving_sub_right (volume : Measure E) c
    exact hmp.setIntegral_preimage_emb (measurableEmbedding_subRight c)
      (fun y : E => ‖y‖ ^ 2) (closedBall (0 : E) r)
  have hvol : volume.real (closedBall c r) = volume.real (closedBall (0 : E) r) := by
    simp [Measure.real, Measure.addHaar_closedBall_center]
  rw [h1, setIntegral_norm_sq_closedBall hr, hvol]

/-! ### 2. Bathtub / Ball Second-Moment Minimization -/

/-- **Bathtub / Ball Second-Moment Lower Bound:**
among all measurable sets `A` of finite volume in `E` (`d = finrank ℝ E ≥ 1`), the Euclidean ball
centered at `c` of the same volume minimizes `∫ x in A, ‖x - c‖ ^ 2`:
$$\frac{d}{d + 2} \mathrm{vol}(B_1)^{-2 / d} \mathrm{vol}(A)^{1 + 2 / d}
  \le \int_A \|x - c\|^2 \, dx.$$ -/
theorem setIntegral_norm_sub_sq_ge_of_volume [Nontrivial E]
    {A : Set E} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) (c : E)
    (hi : IntegrableOn (fun x : E => ‖x - c‖ ^ 2) A volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (volume.real (closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume.real A) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      ∫ x in A, ‖x - c‖ ^ 2 := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  by_cases hA0 : volume A = 0
  · have hreal0 : volume.real A = 0 := by simp [Measure.real, hA0]
    rw [hreal0, Real.zero_rpow (by positivity), mul_zero]
    exact setIntegral_nonneg hAm fun x _ => sq_nonneg _
  · set vB : ℝ := volume.real (closedBall (0 : E) 1)
    have hvB_pos : 0 < vB :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
        (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
    have hvA_pos : 0 < volume.real A := ENNReal.toReal_pos hA0 hAfin
    set r : ℝ := (volume.real A / vB) ^ ((1 : ℝ) / (d : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hvA_pos hvB_pos) _
    set B : Set E := closedBall c r
    have hBm : MeasurableSet B := measurableSet_closedBall
    have hBfin : volume B ≠ ⊤ := (isCompact_closedBall c r).measure_lt_top.ne
    have hvB_eq : volume.real B = volume.real A := by
      have hvolB : volume.real B = r ^ d * vB := by
        dsimp only [B, vB]
        rw [Measure.real, Measure.addHaar_closedBall_center,
          show closedBall (0 : E) r = r • closedBall (0 : E) 1 by
            rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hr_pos,
              mul_one],
          Measure.addHaar_smul_of_nonneg volume hr_pos.le, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)]
        rfl
      rw [hvolB]
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvA_pos.le hvB_pos.le),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hvB_pos.ne']
    have hiB : IntegrableOn (fun x : E => ‖x - c‖ ^ 2) B volume :=
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall c r)
    have hswap : ∫ x in B, ‖x - c‖ ^ 2 ≤ ∫ x in A, ‖x - c‖ ^ 2 := by
      have hABm : MeasurableSet (A \ B) := hAm.diff hBm
      have hBAm : MeasurableSet (B \ A) := hBm.diff hAm
      have hsplitA : ∫ x in A, ‖x - c‖ ^ 2 =
          (∫ x in A ∩ B, ‖x - c‖ ^ 2) + ∫ x in A \ B, ‖x - c‖ ^ 2 := by
        rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hABm
          (hi.mono_set inter_subset_left) (hi.mono_set sdiff_subset), inter_union_sdiff]
      have hsplitB : ∫ x in B, ‖x - c‖ ^ 2 =
          (∫ x in A ∩ B, ‖x - c‖ ^ 2) + ∫ x in B \ A, ‖x - c‖ ^ 2 := by
        rw [inter_comm A B,
          ← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hBAm
            (hiB.mono_set inter_subset_left) (hiB.mono_set sdiff_subset), inter_union_sdiff]
      have hvol_diff : volume.real (A \ B) = volume.real (B \ A) := by
        have h1 : volume.real A = volume.real (A ∩ B) + volume.real (A \ B) := by
          rw [← measureReal_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hABm
            (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left))
            (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)), inter_union_sdiff]
        have h2 : volume.real B = volume.real (A ∩ B) + volume.real (B \ A) := by
          rw [inter_comm A B,
            ← measureReal_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hBAm
              (ne_top_of_le_ne_top hBfin (measure_mono inter_subset_left))
              (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)), inter_union_sdiff]
        linarith
      have hlo : r ^ 2 * volume.real (A \ B) ≤ ∫ x in A \ B, ‖x - c‖ ^ 2 := by
        calc
          r ^ 2 * volume.real (A \ B)
            = ∫ _ in A \ B, r ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in A \ B, ‖x - c‖ ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const
                (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)))
                (hi.mono_set sdiff_subset) hABm fun x hx => ?_
              have hxgt : r < ‖x - c‖ := by
                have hnot : ¬ dist x c ≤ r := hx.2
                rw [dist_eq_norm] at hnot
                linarith
              nlinarith [hr_pos]
      have hhi : ∫ x in B \ A, ‖x - c‖ ^ 2 ≤ r ^ 2 * volume.real (B \ A) := by
        calc
          ∫ x in B \ A, ‖x - c‖ ^ 2
            ≤ ∫ _ in B \ A, r ^ 2 := by
              refine setIntegral_mono_on (hiB.mono_set sdiff_subset)
                (integrableOn_const (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)))
                hBAm fun x hx => ?_
              have hxle : ‖x - c‖ ≤ r := by simpa [B, mem_closedBall, dist_eq_norm] using hx.1
              nlinarith [norm_nonneg (x - c)]
          _ = r ^ 2 * volume.real (B \ A) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hvol_diff] at hlo
      linarith
    have hball_eq : ∫ x in B, ‖x - c‖ ^ 2 =
        ((d : ℝ) / ((d : ℝ) + 2)) * vB ^ (-(2 : ℝ) / (d : ℝ)) *
          (volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ)) := by
      rw [setIntegral_norm_sub_sq_closedBall c hr_pos.le, hvB_eq]
      have hr2 : r ^ 2 = vB ^ (-(2 : ℝ) / (d : ℝ)) * (volume.real A) ^ ((2 : ℝ) / (d : ℝ)) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvA_pos.le hvB_pos.le),
          Real.div_rpow hvA_pos.le hvB_pos.le, div_eq_mul_inv, ← Real.rpow_neg hvB_pos.le]
        have h1 : (1 : ℝ) / (d : ℝ) * (2 : ℕ) = (2 : ℝ) / (d : ℝ) := by push_cast; ring
        have h2 : -((2 : ℝ) / (d : ℝ)) = -(2 : ℝ) / (d : ℝ) := by ring
        rw [h1, h2, mul_comm]
      rw [hr2, Real.rpow_add hvA_pos, Real.rpow_one]
      ring
    linarith

/-! ### 3. Finite Quantization Lower Bound (Graf–Luschgy) -/

/-- **Graf–Luschgy Finite Quantization Lower Bound:**
for any measurable set `A` of finite volume in `E` (`d = finrank ℝ E ≥ 1`) and any nonempty
codebook `V : Finset E`:
$$\frac{d}{d + 2} \mathrm{vol}(B_1)^{-2 / d} |V|^{-2 / d} \mathrm{vol}(A)^{1 + 2 / d}
  \le \int_A \min_{v \in V} \|x - v\|^2 \, dx.$$ -/
theorem setIntegral_inf_dist_sq_ge [Nontrivial E]
    {A : Set E} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (V : Finset E) (hV : V.Nonempty)
    (hi : IntegrableOn (fun x : E => V.inf' hV fun v => ‖x - v‖ ^ 2) A volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (volume.real (closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (V.card : ℝ) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume.real A) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) := by
  classical
  set d := Module.finrank ℝ E
  set N := V.card
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hN_pos : 0 < N := Finset.card_pos.mpr hV
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let e : Fin N ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  -- Tie-broken Voronoi partition of `A`.
  let cell : Fin N → Set E := fun i =>
    {x ∈ A | (∀ j : Fin N, ‖x - (e i : E)‖ ^ 2 ≤ ‖x - (e j : E)‖ ^ 2) ∧
      (∀ j : Fin N, j < i → ‖x - (e i : E)‖ ^ 2 < ‖x - (e j : E)‖ ^ 2)}
  have hcell_sub : ∀ i, cell i ⊆ A := fun i _ hx => hx.1
  have hcell_meas : ∀ i, MeasurableSet (cell i) := fun i => by
    have h1 : MeasurableSet {x : E | ∀ j : Fin N, ‖x - (e i : E)‖ ^ 2 ≤ ‖x - (e j : E)‖ ^ 2} := by
      have : {x : E | ∀ j : Fin N, ‖x - (e i : E)‖ ^ 2 ≤ ‖x - (e j : E)‖ ^ 2} =
          ⋂ j : Fin N, {x : E | ‖x - (e i : E)‖ ^ 2 ≤ ‖x - (e j : E)‖ ^ 2} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        (isClosed_le ((continuous_id.sub continuous_const).norm.pow 2)
          ((continuous_id.sub continuous_const).norm.pow 2)).measurableSet
    have h2 : MeasurableSet {x : E | ∀ j : Fin N, j < i →
        ‖x - (e i : E)‖ ^ 2 < ‖x - (e j : E)‖ ^ 2} := by
      have : {x : E | ∀ j : Fin N, j < i → ‖x - (e i : E)‖ ^ 2 < ‖x - (e j : E)‖ ^ 2} =
          ⋂ (j : Fin N) (_ : j < i), {x : E | ‖x - (e i : E)‖ ^ 2 < ‖x - (e j : E)‖ ^ 2} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2)
          ((continuous_id.sub continuous_const).norm.pow 2)).measurableSet
    exact hAm.inter (h1.inter h2)
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro i j hij
    change Disjoint (cell i) (cell j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd (hxj.2.2 i hlt) (not_lt_of_ge (hxi.2.1 j))
    · exact absurd (hxi.2.2 j hgt) (not_lt_of_ge (hxj.2.1 i))
  have hcell_union : (⋃ i : Fin N, cell i) = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact hx.1
    · intro hxA
      let m : ℝ := V.inf' hV fun v => ‖x - v‖ ^ 2
      let S : Finset (Fin N) := Finset.univ.filter fun i => ‖x - (e i : E)‖ ^ 2 = m
      have hSne : S.Nonempty := by
        obtain ⟨v, hvV, hvm⟩ := Finset.exists_mem_eq_inf' hV fun v => ‖x - v‖ ^ 2
        refine ⟨e.symm ⟨v, hvV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [m] using hvm.symm
      let i₀ : Fin N := S.min' hSne
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
      have hi₀_eq : ‖x - (e i₀ : E)‖ ^ 2 = m := (Finset.mem_filter.mp hi₀_mem).2
      refine mem_iUnion.mpr ⟨i₀, hxA, fun j => ?_, fun j hj => ?_⟩
      · rw [hi₀_eq]
        exact Finset.inf'_le (f := fun v => ‖x - v‖ ^ 2) (e j).2
      · have hle : m ≤ ‖x - (e j : E)‖ ^ 2 :=
          Finset.inf'_le (f := fun v => ‖x - v‖ ^ 2) (e j).2
        have hne : ‖x - (e j : E)‖ ^ 2 ≠ m := fun heq => by
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact not_le_of_gt hj (Finset.min'_le S j hjS)
        rw [hi₀_eq]
        exact lt_of_le_of_ne hle hne.symm
  have hcell_eq : ∀ i, ∀ x ∈ cell i,
      (V.inf' hV fun v => ‖x - v‖ ^ 2) = ‖x - (e i : E)‖ ^ 2 := fun i x hx => by
    apply le_antisymm
    · exact Finset.inf'_le (f := fun v => ‖x - v‖ ^ 2) (e i).2
    · rw [Finset.le_inf'_iff]
      intro v hv
      have := hx.2.1 (e.symm ⟨v, hv⟩)
      simpa using this
  have hvol_sum : ∑ i : Fin N, volume.real (cell i) = volume.real A := by
    have hmeas_union : volume (⋃ i : Fin N, cell i) = ∑ i : Fin N, volume (cell i) := by
      rw [measure_iUnion hcell_disj hcell_meas, tsum_fintype]
    rw [← hcell_union, Measure.real, hmeas_union, ENNReal.toReal_sum]
    · rfl
    · intro i _
      exact ne_top_of_le_ne_top hAfin (measure_mono (hcell_sub i))
  have hint_sum : ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) =
      ∑ i : Fin N, ∫ x in cell i, ‖x - (e i : E)‖ ^ 2 := by
    rw [← hcell_union, integral_iUnion_fintype hcell_meas hcell_disj
      (fun i => hi.mono_set (hcell_sub i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact setIntegral_congr_fun (hcell_meas i) fun x hx => hcell_eq i x hx
  set c_d : ℝ := ((d : ℝ) / ((d : ℝ) + 2)) *
      (volume.real (closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (d : ℝ))
  have hcd_nonneg : 0 ≤ c_d := by
    dsimp only [c_d]
    positivity
  have hcell_bound : ∀ i : Fin N,
      c_d * (volume.real (cell i)) ^ (1 + (2 : ℝ) / (d : ℝ)) ≤
        ∫ x in cell i, ‖x - (e i : E)‖ ^ 2 := fun i => by
    have hi_cell : IntegrableOn (fun x : E => ‖x - (e i : E)‖ ^ 2) (cell i) volume := by
      refine (hi.mono_set (hcell_sub i)).congr_fun ?_ (hcell_meas i)
      intro x hx
      exact hcell_eq i x hx
    exact setIntegral_norm_sub_sq_ge_of_volume (hcell_meas i)
      (ne_top_of_le_ne_top hAfin (measure_mono (hcell_sub i))) (e i : E) hi_cell
  -- Jensen's inequality for `t ↦ t ^ (1 + 2 / d)` on `[0, ∞)`.
  have hjensen :
      (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ)) ≤
        ∑ i : Fin N, (volume.real (cell i)) ^ (1 + (2 : ℝ) / (d : ℝ)) := by
    have hexp_ge : (1 : ℝ) ≤ 1 + (2 : ℝ) / (d : ℝ) := by
      have : (0 : ℝ) ≤ 2 / (d : ℝ) := div_nonneg (by norm_num) hd_pos.le
      linarith
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => t ^ (1 + (2 : ℝ) / (d : ℝ))) :=
      convexOn_rpow hexp_ge
    have hmap := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin N => (N : ℝ)⁻¹)
      (p := fun i : Fin N => volume.real (cell i))
      (fun _ _ => inv_nonneg.mpr hN_real.le)
      (by simp [hN_real.ne'])
      (fun i _ => measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum, hvol_sum] at hmap
    have hmul : (N : ℝ) * (((N : ℝ)⁻¹ * volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ))) ≤
        ∑ i : Fin N, (volume.real (cell i)) ^ (1 + (2 : ℝ) / (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hmap hN_real.le
      rwa [← mul_assoc, mul_inv_cancel₀ hN_real.ne', one_mul] at h1
    have hlhs : (N : ℝ) * (((N : ℝ)⁻¹ * volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ))) =
        (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ)) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hN_real.le) measureReal_nonneg,
        Real.inv_rpow hN_real.le, ← Real.rpow_neg hN_real.le, ← mul_assoc]
      congr 1
      calc
        (N : ℝ) * (N : ℝ) ^ (-(1 + (2 : ℝ) / (d : ℝ)))
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 + (2 : ℝ) / (d : ℝ))) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + -(1 + (2 : ℝ) / (d : ℝ))) := (Real.rpow_add hN_real _ _).symm
        _ = (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by congr 1; ring
    rwa [← hlhs]
  calc
    c_d * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ))
      = c_d * ((N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (volume.real A) ^ (1 + (2 : ℝ) / (d : ℝ))) := by
          ring
    _ ≤ c_d * ∑ i : Fin N, (volume.real (cell i)) ^ (1 + (2 : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hjensen hcd_nonneg
    _ = ∑ i : Fin N, c_d * (volume.real (cell i)) ^ (1 + (2 : ℝ) / (d : ℝ)) := Finset.mul_sum ..
    _ ≤ ∑ i : Fin N, ∫ x in cell i, ‖x - (e i : E)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hcell_bound i
    _ = ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) := hint_sum.symm

end

end ConvexGeom
