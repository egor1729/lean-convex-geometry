/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Integration

import ConvexGeom.Probability.Concentration
import ConvexGeom.Volume.BrunnMinkowski

/-!
# Spherical concentration of measure

Brunn–Minkowski bounds the measures of separated sets via their sectors in the unit ball.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 8.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_midpoint_smul_lt {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    {R : ℝ} (hR : 1 / 2 ≤ R) (hm : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ R) :
    ‖(1 / 2 : ℝ) • (r • u) + (1 / 2 : ℝ) • (s • v)‖ < R := by
  wlog hrs : r ≤ s generalizing u v r s
  · rw [add_comm]
    exact this hv hu hs hr (by rwa [add_comm]) (le_of_not_ge hrs)
  have heq : (1 / 2 : ℝ) • (r • u) + (1 / 2 : ℝ) • (s • v) =
      r • ((1 / 2 : ℝ) • (u + v)) + ((s - r) / 2) • v := by
    module
  rw [heq]
  calc
    _ ≤ ‖r • ((1 / 2 : ℝ) • (u + v))‖ + ‖((s - r) / 2) • v‖ := norm_add_le _ _
    _ = r * ‖(1 / 2 : ℝ) • (u + v)‖ + (s - r) * (1 / 2) := by
      rw [norm_smul r, norm_smul ((s - r) / 2) v, Real.norm_of_nonneg hr.1.le,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hrs) (by norm_num)), hv]
      ring
    _ ≤ r * R + (s - r) * R :=
      add_le_add (mul_le_mul_of_nonneg_left hm hr.1.le)
        (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hrs))
    _ = s * R := by ring
    _ < 1 * R := mul_lt_mul_of_pos_right hs.2 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR)
    _ = R := one_mul _

/-- **Spherical Enlargement Inequality (Two-Set Form):**
in dimension `d = finrank ℝ E ≥ 1`, if measurable sets of unit directions `A, B` are separated
by chordal distance at least `ε ≥ 0`, then
$$\sigma(A)\,\sigma(B) \le e^{-d \varepsilon^2 / 4}.$$ -/
theorem spherical_enlargement_two_sets [Nontrivial E]
    {A B : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ u ∈ A, ∀ v ∈ B, ε ≤ ‖u.val - v.val‖) :
    sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 4)) := by
  let d := Module.finrank ℝ E
  let R := Real.exp (-(ε ^ 2) / 8)
  let CA := Ioo (0 : ℝ) 1 • (Subtype.val '' A)
  let CB := Ioo (0 : ℝ) 1 • (Subtype.val '' B)
  have hR : 0 < R := Real.exp_pos _
  have hsub : (1 / 2 : ℝ) • CA + (1 / 2 : ℝ) • CB ⊆ ball (0 : E) R := by
    rintro _ ⟨_, ⟨_, ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩,
      _, ⟨_, ⟨s, hs, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hu1 : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hv1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hsep := hdist u hu v hv
    have hε₂ : ε ≤ 2 := hsep.trans (by
      calc
        _ ≤ ‖u.val‖ + ‖v.val‖ := norm_sub_le _ _
        _ = 2 := by rw [hu1, hv1]; norm_num)
    have hRhalf : (1 / 2 : ℝ) ≤ R := by
      dsimp only [R]
      linarith [Real.add_one_le_exp (-(ε ^ 2) / 8), pow_le_pow_left₀ hε hε₂ 2]
    have hm : ‖(1 / 2 : ℝ) • (u.val + v.val)‖ ≤ R := by
      apply le_of_sq_le_sq _ hR.le
      have hpara := parallelogram_law_with_norm ℝ u.val v.val
      rw [hu1, hv1] at hpara
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_pow]
      have hsq : R ^ 2 = Real.exp (-(ε ^ 2) / 4) := by
        dsimp only [R]
        rw [← Real.exp_natCast_mul]
        congr 1
        norm_num
        ring
      rw [hsq]
      linarith [Real.add_one_le_exp (-(ε ^ 2) / 4), pow_le_pow_left₀ hε hsep 2]
    exact mem_ball_zero_iff.mpr (norm_midpoint_smul_lt hu1 hv1 hr hs hRhalf hm)
  have hmid : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hBM := brunn_minkowski_mul_le_of_subset
    (measurableSet_sphericalSector hAm one_pos) (measurableSet_sphericalSector hBm one_pos)
    (measurableSet_ball (x := (0 : E)) (ε := R)) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by simpa only [hmid] using hsub)
  rw [hmid] at hBM
  have hvol := ENNReal.rpow_le_rpow hBM (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_two] at hvol
  let V := volume (ball (0 : E) 1)
  have hV₀ : V ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [addHaar_sphericalSector volume hAm one_pos, addHaar_sphericalSector volume hBm one_pos,
    volume.addHaar_ball_of_pos 0 hR] at hvol
  have hcancel : (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) * V ^ 2 ≤
      (ENNReal.ofReal (R ^ d)) ^ 2 * V ^ 2 := by
    calc
      _ = (V * sphereProb (volume : Measure E) A) * (V * sphereProb (volume : Measure E) B) := by
        rw [pow_two]
        ac_rfl
      _ ≤ (ENNReal.ofReal (R ^ d) * V) ^ 2 := hvol
      _ = _ := mul_pow _ _ _
  have hp := (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hV₀) (ENNReal.pow_ne_top hVfin)).mp hcancel
  rw [← ENNReal.ofReal_pow (pow_nonneg hR.le _), ← pow_mul] at hp
  have hpow : R ^ (d * 2) = Real.exp (-(d : ℝ) * ε ^ 2 / 4) := by
    dsimp only [R]
    rw [← Real.exp_natCast_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  rwa [hpow] at hp

/-- **Spherical Enlargement Inequality (Metric Thickening Form):**
for any measurable `A ⊆ sphere (0 : E) 1` and `ε > 0`,
$$\sigma(A)\,\sigma\bigl((\mathrm{thickening}\;\varepsilon\;A)^c\bigr)
  \le e^{-d \varepsilon^2 / 4}.$$ -/
theorem spherical_enlargement_thickening [Nontrivial E]
    {A : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    sphereProb (volume : Measure E) A *
      sphereProb (volume : Measure E) (Metric.thickening ε A)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 4)) := by
  refine spherical_enlargement_two_sets hAm Metric.isOpen_thickening.measurableSet.compl hε.le
    fun u hu v hv => ?_
  by_contra hlt
  push Not at hlt
  have hmem : v ∈ Metric.thickening ε A := by
    rw [Metric.mem_thickening_iff]
    exact ⟨u, hu, by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hlt⟩
  exact hv hmem

/-- One-sided concentration for a Lipschitz function on the unit sphere about a median. -/
theorem spherical_lipschitz_upper_tail_of_median [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | f u ≤ m})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (volume : Measure E) {u | m + t < f u} ≤
      ENNReal.ofReal (2 * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (4 * (L : ℝ) ^ 2))) := by
  let σ := sphereProb (volume : Measure E)
  let d : ℝ := Module.finrank ℝ E
  have hL_pos : (0 : ℝ) < L := hL
  have hAm : MeasurableSet {u : sphere (0 : E) 1 | f u ≤ m} :=
    (isClosed_le hf.continuous continuous_const).measurableSet
  have hBm : MeasurableSet {u : sphere (0 : E) 1 | m + t < f u} :=
    (isOpen_lt continuous_const hf.continuous).measurableSet
  have henl := spherical_enlargement_two_sets hAm hBm (div_nonneg ht hL_pos.le) (by
    intro u hu v hv
    have hlip : |f v - f u| ≤ (L : ℝ) * ‖u.val - v.val‖ := by
      have h := hf.dist_le_mul v u
      rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev v.val u.val] at h
    have hgt : t < f v - f u := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
    exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f v - f u)).trans hlip]))
  have hmul := (mul_le_mul_left hm (σ {u | m + t < f u})).trans henl
  calc
    _ = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) * σ {u | m + t < f u}) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-d * (t / (L : ℝ)) ^ 2 / 4)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num), div_pow]
      congr 3
      ring

/-- **Spherical Lipschitz Concentration around a Median:**
if `f : sphere (0 : E) 1 → ℝ` is `L`-Lipschitz (`L > 0`) and `m : ℝ` is a median of `f` under
`sphereProb volume`, then for every `t ≥ 0`:
$$\sigma\bigl\{u : |f(u) - m| > t\bigr\} \le (17/8)\,e^{-d t^2 / (4 L^2)}.$$ -/
theorem spherical_lipschitz_concentration_median [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (volume : Measure E) {u | t < |f u - m|} ≤
      ENNReal.ofReal
        ((17 / 8) * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (4 * (L : ℝ) ^ 2))) := by
  let d : ℝ := Module.finrank ℝ E
  have h := measure_abs_sub_median_lt_le_of_measure_mul_le_exp_sq
    (sphereProb (volume : Measure E)) (a := d / 4)
    (fun {_ _} hA hB {r} hr hsep => by
      rw [show -(d / 4) * r ^ 2 = -d * r ^ 2 / 4 by ring]
      exact spherical_enlargement_two_sets hA hB hr
        (fun x hx y hy => by simpa only [Subtype.dist_eq, dist_eq_norm] using hsep x hx y hy))
    hL hf hm_le hm_ge ht
  have heq : -(d / 4) * (t / (L : ℝ)) ^ 2 = -d * t ^ 2 / (4 * (L : ℝ) ^ 2) := by
    rw [div_pow]
    ring
  rwa [heq] at h

end

end ConvexGeom
