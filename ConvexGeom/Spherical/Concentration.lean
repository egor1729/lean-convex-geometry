/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianConcentration

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Spherical concentration of measure

Gaussian concentration transfers to the Euclidean unit sphere by radial polar factorization.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 8.
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Spherical Enlargement Inequality (Two-Set Form, Ball Lecture 8):**
in dimension `d = finrank ℝ E ≥ 1`, if measurable subsets `A, B ⊆ sphere (0 : E) 1` satisfy
`ε ≤ ‖u.1 - v.1‖` for all `u ∈ A, v ∈ B` (`ε ≥ 0`), then
$$\sigma(A)\,\sigma(B) \le 144\,e^{-d \varepsilon^2 / 8}.$$ -/
theorem spherical_enlargement_two_sets [Nontrivial E]
    {A B : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ u ∈ A, ∀ v ∈ B, ε ≤ ‖u.1 - v.1‖) :
    sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B ≤
      ENNReal.ofReal (144 * Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 8)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set r₀ : ℝ := Real.sqrt (d / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  let R : Set (Ioi (0 : ℝ)) := Ici ⟨r₀, hr₀_pos⟩
  have hRm : MeasurableSet R := measurableSet_Ici
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  let CA : Set E := Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (A ×ˢ R))
  let CB : Set E := Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (B ×ˢ R))
  have hCAm : MeasurableSet CA :=
    hemb.measurableSet_image.mpr
      ((hAm.prod hRm).preimage (homeomorphUnitSphereProd E).continuous.measurable)
  have hCBm : MeasurableSet CB :=
    hemb.measurableSet_image.mpr
      ((hBm.prod hRm).preimage (homeomorphUnitSphereProd E).continuous.measurable)
  -- Distance between points in the truncated radial cones `CA` and `CB` is at least `r₀ * ε`.
  have hsep : ∀ x ∈ CA, ∀ y ∈ CB, r₀ * ε ≤ ‖x - y‖ := by
    rintro x ⟨⟨x', hx'0⟩, ⟨hxA, hxR⟩, rfl⟩ y ⟨⟨y', hy'0⟩, ⟨hyB, hyR⟩, rfl⟩
    set u := (homeomorphUnitSphereProd E ⟨x', hx'0⟩).1
    set v := (homeomorphUnitSphereProd E ⟨y', hy'0⟩).1
    set r : ℝ := ((homeomorphUnitSphereProd E ⟨x', hx'0⟩).2 : ℝ)
    set s : ℝ := ((homeomorphUnitSphereProd E ⟨y', hy'0⟩).2 : ℝ)
    have hx_eq : x' = r • u.1 := by
      simp only [u, r, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx'0), one_smul]
    have hy_eq : y' = s • v.1 := by
      simp only [v, s, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy'0), one_smul]
    have hr_ge : r₀ ≤ r := hxR
    have hs_ge : r₀ ≤ s := hyR
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    -- Euclidean identity: `‖r • u - s • v‖² = (r - s)² + r * s * ‖u - v‖²`.
    have hnorm_sq : ‖x' - y'‖ ^ 2 = (r - s) ^ 2 + r * s * ‖u.1 - v.1‖ ^ 2 := by
      rw [hx_eq, hy_eq, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r),
        abs_of_pos (by linarith : 0 < s), hu1, hv1, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    have huv_sq : ε ^ 2 ≤ ‖u.1 - v.1‖ ^ 2 := pow_le_pow_left₀ hε (hdist u hxA v hyB) 2
    have hsq_ge : (r₀ * ε) ^ 2 ≤ ‖x' - y'‖ ^ 2 := by
      rw [hnorm_sq, mul_pow]
      have hrs : r₀ ^ 2 ≤ r * s := by nlinarith
      have h1 : r₀ ^ 2 * ε ^ 2 ≤ r * s * ‖u.1 - v.1‖ ^ 2 :=
        mul_le_mul hrs huv_sq (sq_nonneg ε) (by nlinarith)
      nlinarith [sq_nonneg (r - s)]
    exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  have henl := gaussian_enlargement_two_sets hCAm hCBm (mul_nonneg hr₀_pos.le hε) hsep
  rw [stdGaussian_polar_cone hAm hRm, stdGaussian_polar_cone hBm hRm] at henl
  have hp_ge : ENNReal.ofReal (1 / 12 : ℝ) ≤ stdGaussianRadial E R := by
    rw [stdGaussianRadial_Ici hr₀_pos]
    exact stdGaussian_norm_ge_sqrt_half_dim
  have hp2_ge : ENNReal.ofReal (1 / 144 : ℝ) ≤ stdGaussianRadial E R * stdGaussianRadial E R := by
    calc
      ENNReal.ofReal (1 / 144 : ℝ) = ENNReal.ofReal (1 / 12 : ℝ) * ENNReal.ofReal (1 / 12 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ stdGaussianRadial E R * stdGaussianRadial E R := mul_le_mul' hp_ge hp_ge
  have hmul : ENNReal.ofReal (1 / 144 : ℝ) *
      (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) ≤
      ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := by
    have hrearr : (sphereProb (volume : Measure E) A * stdGaussianRadial E R) *
        (sphereProb (volume : Measure E) B * stdGaussianRadial E R) =
        (stdGaussianRadial E R * stdGaussianRadial E R) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) := by ring
    have hexp_eq : -((r₀ * ε) ^ 2) / 4 = -d * ε ^ 2 / 8 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hrearr, hexp_eq] at henl
    calc
      ENNReal.ofReal (1 / 144 : ℝ) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B)
        ≤ (stdGaussianRadial E R * stdGaussianRadial E R) *
            (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B) := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := henl
  calc
    sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B
      = ENNReal.ofReal 144 * (ENNReal.ofReal (1 / 144 : ℝ) *
          (sphereProb (volume : Measure E) A * sphereProb (volume : Measure E) B)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (144 : ℝ) * (1 / 144) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal 144 * ENNReal.ofReal (Real.exp (-d * ε ^ 2 / 8)) := by gcongr
    _ = ENNReal.ofReal (144 * Real.exp (-d * ε ^ 2 / 8)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm

/-- **Spherical Enlargement Inequality (Metric Thickening Form):**
for any measurable `A ⊆ sphere (0 : E) 1` and `ε > 0`,
$$\sigma(A)\,\sigma\bigl((\mathrm{thickening}\;\varepsilon\;A)^c\bigr)
  \le 144\,e^{-d \varepsilon^2 / 8}.$$ -/
theorem spherical_enlargement_thickening [Nontrivial E]
    {A : Set (sphere (0 : E) 1)} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    sphereProb (volume : Measure E) A *
      sphereProb (volume : Measure E) (Metric.thickening ε A)ᶜ ≤
      ENNReal.ofReal (144 * Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / 8)) := by
  refine spherical_enlargement_two_sets hAm Metric.isOpen_thickening.measurableSet.compl hε.le
    fun u hu v hv => ?_
  by_contra hlt
  push Not at hlt
  have hmem : v ∈ Metric.thickening ε A := by
    rw [Metric.mem_thickening_iff]
    exact ⟨u, hu, by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hlt⟩
  exact hv hmem

/-- **Spherical Lipschitz Concentration around a Median (Ball, Lecture 8):**
if `f : sphere (0 : E) 1 → ℝ` is `L`-Lipschitz (`L > 0`) and `m : ℝ` is a median of `f` under
`sphereProb volume`, then for every `t ≥ 0`:
$$\sigma\bigl\{u : |f(u) - m| > t\bigr\} \le 576\,e^{-d t^2 / (8 L^2)}.$$ -/
theorem spherical_lipschitz_concentration_median [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (volume : Measure E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (volume : Measure E) {u | t < |f u - m|} ≤
      ENNReal.ofReal (576 * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
  have hL_pos : (0 : ℝ) < L := hL
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hupper : sphereProb (volume : Measure E) {u | m + t < f u} ≤
      ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {u : sphere (0 : E) 1 | f u ≤ m} :=
      (isClosed_le hf.continuous continuous_const).measurableSet
    have hB_m : MeasurableSet {u : sphere (0 : E) 1 | m + t < f u} :=
      (isOpen_lt continuous_const hf.continuous).measurableSet
    have hsep : ∀ u ∈ {u : sphere (0 : E) 1 | f u ≤ m}, ∀ v ∈ {u : sphere (0 : E) 1 | m + t < f u},
        t / (L : ℝ) ≤ ‖u.1 - v.1‖ := fun u hu v hv => by
      have hlip : |f v - f u| ≤ (L : ℝ) * ‖u.1 - v.1‖ := by
        have h := hf.dist_le_mul v u
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
        exact h
      have hgt : t < f v - f u := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f v - f u)).trans hlip])
    have henl := spherical_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | m + t < f u} ≤
        ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | m + t < f u}
          ≤ sphereProb (volume : Measure E) {u | f u ≤ m} *
              sphereProb (volume : Measure E) {u | m + t < f u} := by gcongr
        _ ≤ ENNReal.ofReal (144 * Real.exp (-d * (t / (L : ℝ)) ^ 2 / 8)) := henl
        _ = ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
            congr 3; rw [div_pow]; ring
    calc
      sphereProb (volume : Measure E) {u | m + t < f u}
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) *
            sphereProb (volume : Measure E) {u | m + t < f u}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 *
            ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hlower : sphereProb (volume : Measure E) {u | f u < m - t} ≤
      ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
    have hA_m : MeasurableSet {u : sphere (0 : E) 1 | m ≤ f u} :=
      (isClosed_le continuous_const hf.continuous).measurableSet
    have hB_m : MeasurableSet {u : sphere (0 : E) 1 | f u < m - t} :=
      (isOpen_lt hf.continuous continuous_const).measurableSet
    have hsep : ∀ u ∈ {u : sphere (0 : E) 1 | m ≤ f u}, ∀ v ∈ {u : sphere (0 : E) 1 | f u < m - t},
        t / (L : ℝ) ≤ ‖u.1 - v.1‖ := fun u hu v hv => by
      have hlip : |f u - f v| ≤ (L : ℝ) * ‖u.1 - v.1‖ := by
        simpa [Subtype.dist_eq, dist_eq_norm, Real.dist_eq] using hf.dist_le_mul u v
      have hgt : t < f u - f v := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
      exact (div_le_iff₀ hL_pos).mpr (by linarith [(le_abs_self (f u - f v)).trans hlip])
    have henl := spherical_enlargement_two_sets hA_m hB_m (div_nonneg ht hL_pos.le) hsep
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | f u < m - t} ≤
        ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) * sphereProb (volume : Measure E) {u | f u < m - t}
          ≤ sphereProb (volume : Measure E) {u | m ≤ f u} *
              sphereProb (volume : Measure E) {u | f u < m - t} := by gcongr
        _ ≤ ENNReal.ofReal (144 * Real.exp (-d * (t / (L : ℝ)) ^ 2 / 8)) := henl
        _ = ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
            congr 3; rw [div_pow]; ring
    calc
      sphereProb (volume : Measure E) {u | f u < m - t}
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) *
            sphereProb (volume : Measure E) {u | f u < m - t}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 *
            ENNReal.ofReal (144 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by gcongr
      _ = ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hsub : {u : sphere (0 : E) 1 | t < |f u - m|} ⊆
      {u | m + t < f u} ∪ {u | f u < m - t} := by
    intro u hu
    rw [mem_ofPred_eq, lt_abs] at hu
    rcases hu with h1 | h2
    · exact Or.inl (show m + t < f u by linarith)
    · exact Or.inr (show f u < m - t by linarith)
  calc
    sphereProb (volume : Measure E) {u | t < |f u - m|}
      ≤ sphereProb (volume : Measure E) ({u | m + t < f u} ∪ {u | f u < m - t}) :=
        measure_mono hsub
    _ ≤ sphereProb (volume : Measure E) {u | m + t < f u} +
          sphereProb (volume : Measure E) {u | f u < m - t} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) +
          ENNReal.ofReal (288 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) :=
        add_le_add hupper hlower
    _ = ENNReal.ofReal (576 * Real.exp (-d * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end

end ConvexGeom
