/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Concentration around a median from two-set separation

The two tails of a Lipschitz function are separated by twice the distance from each tail to the
opposite median set. Applying the same separation bound to both tails controls their product.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ConvexGeom

public section

/-- A sub-Gaussian separation bound on the product of two set measures yields a concentration
bound for a Lipschitz function around any of its medians. -/
theorem measure_abs_sub_median_lt_le_of_measure_mul_le_exp_sq
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {a : ℝ}
    (hsep : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B → ∀ {r : ℝ}, 0 ≤ r →
      (∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y) → μ A * μ B ≤ ENNReal.ofReal (Real.exp (-a * r ^ 2)))
    {L : ℝ≥0} (hL : 0 < L) {f : X → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {x | f x ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {x | m ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    μ {x | t < |f x - m|} ≤ ENNReal.ofReal ((17 / 8) * Real.exp (-a * (t / (L : ℝ)) ^ 2)) := by
  let U := {x | m + t < f x}
  let V := {x | f x < m - t}
  let q := Real.exp (-a * (t / (L : ℝ)) ^ 2)
  have hq₀ : 0 < q := Real.exp_pos _
  have hL₀ : (0 : ℝ) < L := hL
  have hUm : MeasurableSet U := (isOpen_lt continuous_const hf.continuous).measurableSet
  have hVm : MeasurableSet V := (isOpen_lt hf.continuous continuous_const).measurableSet
  have hreal {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
      {s : ℝ} (hs : 0 ≤ s) (hgap : ∀ x ∈ A, ∀ y ∈ B, s ≤ f x - f y) :
      μ.real A * μ.real B ≤ Real.exp (-a * (s / (L : ℝ)) ^ 2) := by
    have h := hsep hA hB (div_nonneg hs hL₀.le) (fun x hx y hy => by
      have hdist := hf.dist_le_mul x y
      rw [Real.dist_eq, mul_comm] at hdist
      exact (div_le_iff₀ hL₀).mpr
        ((hgap x hx y hy).trans ((le_abs_self _).trans hdist)))
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have htail {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hgap : ∀ x ∈ A, ∀ y ∈ B, t ≤ f x - f y) : μ.real A * μ.real B ≤ q :=
    hreal hA hB ht hgap
  have hm {A : Set X} (h : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ A) : (1 / 2 : ℝ) ≤ μ.real A := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono (measure_ne_top μ A) h
  have hU : μ.real U ≤ 2 * q := by
    have hu := htail hUm ((isClosed_le hf.continuous continuous_const).measurableSet (α := X))
      (fun x hx y hy => by
        change m + t < f x at hx
        linarith [mem_ofPred_eq.mp hy])
    linarith [mul_le_mul_of_nonneg_left (hm hm_le) (measureReal_nonneg (μ := μ) (s := U))]
  have hV : μ.real V ≤ 2 * q := by
    have hv := htail ((isClosed_le continuous_const hf.continuous).measurableSet (α := X)) hVm
      (fun x hx y hy => by
        change f y < m - t at hy
        linarith [mem_ofPred_eq.mp hx])
    linarith [mul_le_mul_of_nonneg_right (hm hm_ge) (measureReal_nonneg (μ := μ) (s := V))]
  have hprod : μ.real U * μ.real V ≤ q ^ 4 := by
    refine (hreal hUm hVm (show 0 ≤ 2 * t by positivity) (fun x hx y hy => by
      change m + t < f x at hx
      change f y < m - t at hy
      linarith)).trans_eq ?_
    dsimp only [q]
    rw [← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) = 4 from rfl, mul_div_assoc, mul_pow]
    congr 1
    ring
  have hsub : {x | t < |f x - m|} ⊆ U ∪ V := by
    intro x hx
    rcases lt_abs.mp (mem_ofPred_eq.mp hx) with hx | hx
    · exact Or.inl (show m + t < f x by linarith)
    · exact Or.inr (show f x < m - t by linarith)
  have hbound : μ.real {x | t < |f x - m|} ≤ (17 / 8 : ℝ) * q := by
    have hqscale : 0 < 2 * q := by positivity
    by_cases hq : q ≤ 1 / 2
    · have hsum : μ.real U + μ.real V ≤ 2 * q + q ^ 3 / 2 := by
        apply (mul_le_mul_iff_left₀ hqscale).mp
        nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hV), hprod]
      calc
        _ ≤ μ.real (U ∪ V) := measureReal_mono hsub
        _ ≤ μ.real U + μ.real V := measureReal_union_le _ _
        _ ≤ 2 * q + q ^ 3 / 2 := hsum
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀.le hq 2) hq₀.le
          linarith only [show q ^ 3 ≤ q / 4 by nlinarith only [h]]
    · exact (measureReal_le_one (μ := μ)).trans (by linarith)
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).ge.trans (ENNReal.ofReal_le_ofReal hbound)

end

end ConvexGeom
