/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.ParaboloidLocal

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex `L¹ → L∞` Stability, Subgradient Bounds, and Grid Averaging on `[0, 1]^m`

This module provides reusable analytic and combinatorial tools on the unit cube `[0, 1]^m`
used by the boundary-gluing construction in `ConvexGeom.Polytope.ParaboloidGluing`:

1. **Convex `L¹ → L∞` stability** (`exists_l1_to_linfty_cube`): small `∫_{[0, 1]^m} |h - q|`
   for a convex function `h` on `[0, 1]^m` implies uniform proximity `|h - q| ≤ η` on any
   shrunken inner cube `innerCube m δ = [δ, 1 - δ]^m`.
2. **Subgradient and cell-diameter bounds** (`norm_subgradient_sub_le`,
   `supporting_lt_of_dist_ge`): supporting affine minorants of `h` at an interior point have
   gradient close to `2 x` and stay strictly below `q` and `h` outside a small ball.
3. **Multilinear Bernoulli interpolation and shifted-grid averaging** (`bernWeight`,
   `shiftedGridPt`, `unshiftedGridPt`, `integral_avg_shiftedGrid`, `card_boundary_grid_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise

namespace ConvexGeom

public section

/-! ### 1. Inner Cubes, Convex `L¹ → L∞` Stability, and Subgradient Bounds -/

section Stability

/-- The shrunken cube `[δ, 1 - δ]^m` inside `ℝ^m`. -/
@[expose]
def innerCube (m : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ r : Fin m, x r ∈ Icc δ (1 - δ)}

lemma mem_innerCube {m : ℕ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ innerCube m δ ↔ ∀ r : Fin m, x r ∈ Icc δ (1 - δ) := Iff.rfl

lemma innerCube_subset_unitCube {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    innerCube m δ ⊆ unitCube m := fun _ hx r =>
  ⟨hδ.trans (hx r).1, (hx r).2.trans (by linarith)⟩

lemma innerCube_mono {m : ℕ} {δ₁ δ₂ : ℝ} (h : δ₂ ≤ δ₁) :
    innerCube m δ₁ ⊆ innerCube m δ₂ := fun _ hx r =>
  ⟨h.trans (hx r).1, (hx r).2.trans (by linarith)⟩

lemma measurableSet_innerCube (m : ℕ) (δ : ℝ) : MeasurableSet (innerCube m δ) := by
  have heq : innerCube m δ =
      ⋂ r : Fin m, (fun x : EuclideanSpace ℝ (Fin m) => x r) ⁻¹' Icc δ (1 - δ) := by
    ext x; simp [innerCube]
  rw [heq]
  exact MeasurableSet.iInter fun r =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ r).measurable

lemma isClosed_innerCube (m : ℕ) (δ : ℝ) : IsClosed (innerCube m δ) := by
  have heq : innerCube m δ =
      ⋂ r : Fin m, (fun x : EuclideanSpace ℝ (Fin m) => x r) ⁻¹' Icc δ (1 - δ) := by
    ext x; simp [innerCube]
  rw [heq]
  exact isClosed_iInter fun r => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ r)

/-- The symmetric box `[-r, r]^m ⊆ ℝ^m`. -/
private def symmBox (m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin m, u i ∈ Icc (-r) r}

private lemma measurableSet_symmBox (m : ℕ) (r : ℝ) : MeasurableSet (symmBox m r) := by
  have heq : symmBox m r =
      ⋂ i : Fin m, (fun u : EuclideanSpace ℝ (Fin m) => u i) ⁻¹' Icc (-r) r := by
    ext u; simp [symmBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma volume_symmBox (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (symmBox m r) = ENNReal.ofReal ((2 * r) ^ m) := by
  have hpre : symmBox m r =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹'
        Icc (fun _ : Fin m => -r) (fun _ : Fin m => r) := by
    ext u; simp [symmBox, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

private lemma norm_sq_le_of_mem_symmBox {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ symmBox m r) :
    ‖u‖ ^ 2 ≤ (m : ℝ) * r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hle : ∀ i : Fin m, ‖u i‖ ^ 2 ≤ r ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    have habs : |u i| ≤ r := abs_le.mpr (hu i)
    nlinarith [abs_nonneg (u i), sq_abs (u i)]
  calc
    ∑ i : Fin m, ‖u i‖ ^ 2 ≤ ∑ _i : Fin m, r ^ 2 := Finset.sum_le_sum fun i _ => hle i
    _ = (m : ℝ) * r ^ 2 := by simp

private lemma setIntegral_comp_add_left {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (s : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ u in s, f (x + u) = ∫ y in (fun u => x + u) '' s, f y :=
  ((measurePreserving_add_left
    (volume : Measure (EuclideanSpace ℝ (Fin m))) x).setIntegral_image_emb
    (measurableEmbedding_addLeft x) f s).symm

private lemma setIntegral_sub_symmBox {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ u in symmBox m r, f (x - u) = ∫ u in symmBox m r, f (x + u) := by
  have himg : Neg.neg '' symmBox m r = symmBox m r := by
    ext u; simp only [mem_image, symmBox, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨v, hv, rfl⟩ i
      have h := hv i
      change -v i ∈ Icc (-r) r
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · intro hu
      refine ⟨-u, fun i => ?_, neg_neg u⟩
      have h := hu i
      change -u i ∈ Icc (-r) r
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmp :=
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin m)))).setIntegral_image_emb
      measurableEmbedding_neg (fun v => f (x + v)) (symmBox m r)
  rw [himg] at hmp
  simpa [sub_eq_add_neg] using hmp.symm

private lemma setIntegral_smul_symmBox {m : ℕ} {t : ℝ} (ht : 0 < t) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ u in symmBox m r, f (t • u) = (t⁻¹ ^ m) * ∫ v in symmBox m (t * r), f v := by
  let S_map : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  have hmap : Measure.map S_map (volume : Measure (EuclideanSpace ℝ (Fin m))) =
      ENNReal.ofReal ((t ^ m)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    ext A hA
    rw [Measure.map_apply S_map.measurable hA, smul_apply, smul_eq_mul]
    have hpre : S_map ⁻¹' A = t⁻¹ • A := by
      ext u; simp only [mem_preimage, Set.mem_smul_set]
      exact ⟨fun hu => ⟨t • u, hu, by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩,
        fun ⟨v, hv, hvu⟩ => by
          change t • u ∈ A; rwa [← hvu, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht.le),
      finrank_euclideanSpace_fin, inv_pow]
  have hmp : MeasurePreserving S_map
      (ENNReal.ofReal (t ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨S_map.measurable, ?_⟩
    rw [Measure.map_smul _ S_map.measurable.aemeasurable, hmap, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg ht.le m), mul_inv_cancel₀ (pow_pos ht m).ne',
      ENNReal.ofReal_one, one_smul]
  have himg : S_map '' symmBox m r = symmBox m (t * r) := by
    ext v; simp only [mem_image, symmBox, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      change t * u i ∈ Icc (-(t * r)) (t * r)
      exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
    · intro hv
      refine ⟨t⁻¹ • v, fun i => ?_, by
        change t • (t⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
      change t⁻¹ * v i ∈ Icc (-r) r
      have h1 := (hv i).1; have h2 := (hv i).2
      have htinv : 0 < t⁻¹ := inv_pos.mpr ht
      exact ⟨by rw [← inv_mul_cancel_left₀ ht.ne' (-r)]; nlinarith,
        by rw [← inv_mul_cancel_left₀ ht.ne' r]; nlinarith⟩
  have hset := hmp.setIntegral_image_emb S_map.measurableEmbedding f (symmBox m r)
  rw [himg, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg ht.le m), smul_eq_mul] at hset
  have hpow_ne : t ^ m ≠ 0 := (pow_pos ht m).ne'
  calc
    ∫ u in symmBox m r, f (t • u)
      = (t⁻¹ ^ m) * ((t ^ m) * ∫ u in symmBox m r, f (t • u)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
    _ = (t⁻¹ ^ m) * ∫ v in symmBox m (t * r), f v := by
          congr 1; exact hset.symm

/-- Upper bound for a convex function `h` on `innerCube m δ` in terms of `∫_I |h - q|`. -/
theorem convex_sub_norm_sq_le_of_setIntegral_abs {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hconv : ConvexOn ℝ (unitCube m) h)
    (hint : IntegrableOn (fun y => |h y - ‖y‖ ^ 2|) (unitCube m))
    {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ innerCube m δ) :
    h x - ‖x‖ ^ 2 ≤
      (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * r) ^ m + (m : ℝ) * r ^ 2 := by
  have hvol_pos : (0 : ℝ) < (2 * r) ^ m := pow_pos (by linarith) m
  have hsub_plus : (fun u => x + u) '' symmBox m r ⊆ unitCube m := by
    rintro _ ⟨u, hu, rfl⟩ i
    simp only [PiLp.add_apply]
    exact ⟨by linarith [(hx i).1, (hu i).1], by linarith [(hx i).2, (hu i).2]⟩
  have hsub_minus : ∀ u ∈ symmBox m r, x - u ∈ unitCube m := fun u hu i => by
    simp only [PiLp.sub_apply]
    exact ⟨by linarith [(hx i).1, (hu i).2], by linarith [(hx i).2, (hu i).1]⟩
  have hpt : ∀ u ∈ symmBox m r,
      h x - ‖x‖ ^ 2 ≤
        |h (x + u) - ‖x + u‖ ^ 2| / 2 + |h (x - u) - ‖x - u‖ ^ 2| / 2 + (m : ℝ) * r ^ 2 := by
    intro u hu
    have hplus : x + u ∈ unitCube m := hsub_plus ⟨u, hu, rfl⟩
    have hminus : x - u ∈ unitCube m := hsub_minus u hu
    have hmid : (2 : ℝ)⁻¹ • (x + u) + (2 : ℝ)⁻¹ • (x - u) = x := by module
    have hc : h x ≤ (2 : ℝ)⁻¹ * h (x + u) + (2 : ℝ)⁻¹ * h (x - u) := by
      have := hconv.2 hplus hminus (by norm_num) (by norm_num) (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
      rwa [hmid] at this
    have hpar : ‖x + u‖ ^ 2 + ‖x - u‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hu_sq := norm_sq_le_of_mem_symmBox hr.le hu
    have h1 := le_abs_self (h (x + u) - ‖x + u‖ ^ 2)
    have h2 := le_abs_self (h (x - u) - ‖x - u‖ ^ 2)
    linarith
  have hint_plus : IntegrableOn (fun u => |h (x + u) - ‖x + u‖ ^ 2|) (symmBox m r) := by
    have h1 := hint.mono_set hsub_plus
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) x
    exact (hmp.integrableOn_image (measurableEmbedding_addLeft x)).mp h1
  have hint_minus : IntegrableOn (fun u => |h (x - u) - ‖x - u‖ ^ 2|) (symmBox m r) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m)))
    have himg : Neg.neg '' symmBox m r = symmBox m r := by
      ext u; simp only [mem_image, symmBox, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨v, hv, hvu⟩ i => by
          subst hvu; change -v i ∈ Icc (-r) r
          exact ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩,
        fun hu => ⟨-u, fun i => by
          change -u i ∈ Icc (-r) r
          exact ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩, neg_neg u⟩⟩
    have h2 := (hmp.integrableOn_image measurableEmbedding_neg (s := symmBox m r)
      (f := fun v => |h (x + v) - ‖x + v‖ ^ 2|)).mp (by rwa [himg])
    simpa [Function.comp_def, sub_eq_add_neg] using h2
  have hfin_box : volume (symmBox m r) < ⊤ := by
    rw [volume_symmBox m hr.le]; exact ENNReal.ofReal_lt_top
  have hvol_real : volume.real (symmBox m r) = (2 * r) ^ m := by
    rw [Measure.real, volume_symmBox m hr.le, ENNReal.toReal_ofReal hvol_pos.le]
  have hint_sum : IntegrableOn
      (fun u => |h (x + u) - ‖x + u‖ ^ 2| / 2 + |h (x - u) - ‖x - u‖ ^ 2| / 2)
      (symmBox m r) :=
    (hint_plus.div_const 2).add (hint_minus.div_const 2)
  have hint_rhs : IntegrableOn
      (fun u => |h (x + u) - ‖x + u‖ ^ 2| / 2 + |h (x - u) - ‖x - u‖ ^ 2| / 2 + (m : ℝ) * r ^ 2)
      (symmBox m r) :=
    hint_sum.add (integrableOn_const hfin_box.ne)
  have hmono := setIntegral_mono_on (integrableOn_const hfin_box.ne) hint_rhs
    (measurableSet_symmBox m r) hpt
  rw [setIntegral_const, smul_eq_mul, hvol_real] at hmono
  have hrhs_eval : ∫ u in symmBox m r,
      (|h (x + u) - ‖x + u‖ ^ 2| / 2 + |h (x - u) - ‖x - u‖ ^ 2| / 2 + (m : ℝ) * r ^ 2) ≤
      (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) + (2 * r) ^ m * ((m : ℝ) * r ^ 2) := by
    rw [integral_add hint_sum (integrableOn_const hfin_box.ne),
      integral_add (hint_plus.div_const 2) (hint_minus.div_const 2),
      integral_div, integral_div,
      setIntegral_sub_symmBox x r (fun y => |h y - ‖y‖ ^ 2|),
      setIntegral_comp_add_left x (symmBox m r) (fun y => |h y - ‖y‖ ^ 2|),
      setIntegral_const, smul_eq_mul, hvol_real]
    have hbound : ∫ y in (fun u => x + u) '' symmBox m r, |h y - ‖y‖ ^ 2| ≤
        ∫ y in unitCube m, |h y - ‖y‖ ^ 2| :=
      setIntegral_mono_set hint (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hsub_plus)
    linarith
  have hcomb := hmono.trans hrhs_eval
  have hdiv := (div_le_iff₀' hvol_pos).mpr (by
    calc
      (2 * r) ^ m * (h x - ‖x‖ ^ 2)
        ≤ (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) + (2 * r) ^ m * ((m : ℝ) * r ^ 2) := hcomb
      _ = (2 * r) ^ m * ((∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * r) ^ m + (m : ℝ) * r ^ 2) := by
          field_simp [hvol_pos.ne'])
  simpa [mul_div_cancel_left₀ _ hvol_pos.ne'] using hdiv

/-- Lower bound for a convex function `h` on `innerCube m δ` given a uniform upper bound `U` on
`innerCube m (δ / 2)`. -/
theorem norm_sq_sub_convex_le_of_setIntegral_abs {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hconv : ConvexOn ℝ (unitCube m) h)
    (hint : IntegrableOn (fun y => |h y - ‖y‖ ^ 2|) (unitCube m))
    {δ R t U : ℝ} (hR : 0 < R) (hRδ : R ≤ δ / 2) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hU : ∀ y ∈ innerCube m (δ / 2), h y - ‖y‖ ^ 2 ≤ U)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ innerCube m δ) :
    ‖x‖ ^ 2 - h x ≤
      2 * ((∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * t * R) ^ m + t * (U + (m : ℝ) * R ^ 2)) := by
  have hvol_pos : (0 : ℝ) < (2 * R) ^ m := pow_pos (by linarith) m
  have htR_pos : (0 : ℝ) < (2 * t * R) ^ m := pow_pos (by positivity) m
  have hδ0 : 0 ≤ δ := by linarith
  have hxI : x ∈ unitCube m := innerCube_subset_unitCube hδ0 hx
  have hsub_t : (fun v => x + v) '' symmBox m (t * R) ⊆ unitCube m := by
    rintro _ ⟨v, hv, rfl⟩ i
    have htR_le : t * R ≤ δ := by nlinarith
    simp only [PiLp.add_apply]
    exact ⟨by linarith [(hx i).1, (hv i).1], by linarith [(hx i).2, (hv i).2]⟩
  have hpt : ∀ u ∈ symmBox m R,
      (1 - t) * (‖x‖ ^ 2 - h x) ≤
        |h (x + t • u) - ‖x + t • u‖ ^ 2| + t * (U + (m : ℝ) * R ^ 2) := by
    intro u hu
    have hxu_half : x + u ∈ innerCube m (δ / 2) := fun i => by
      simp only [PiLp.add_apply]
      exact ⟨by linarith [(hx i).1, (hu i).1], by linarith [(hx i).2, (hu i).2]⟩
    have hxuI : x + u ∈ unitCube m := innerCube_subset_unitCube (by linarith) hxu_half
    have hcomb : (1 - t) • x + t • (x + u) = x + t • u := by module
    have hc : h (x + t • u) ≤ (1 - t) * h x + t * h (x + u) := by
      have := hconv.2 hxI hxuI (by linarith) ht0.le (by ring : (1 - t) + t = 1)
      rwa [hcomb] at this
    have hquad : (1 - t) * ‖x‖ ^ 2 + t * ‖x + u‖ ^ 2 - ‖x + t • u‖ ^ 2 =
        t * (1 - t) * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      ring
    have hu_sq := norm_sq_le_of_mem_symmBox hR.le hu
    have hUxu := hU (x + u) hxu_half
    have habs := neg_abs_le (h (x + t • u) - ‖x + t • u‖ ^ 2)
    have ht1t : t * (1 - t) * ‖u‖ ^ 2 ≤ t * ((m : ℝ) * R ^ 2) := by
      calc t * (1 - t) * ‖u‖ ^ 2
          ≤ t * 1 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) ht0.le) (sq_nonneg _)
        _ = t * ‖u‖ ^ 2 := by ring
        _ ≤ t * ((m : ℝ) * R ^ 2) := mul_le_mul_of_nonneg_left hu_sq ht0.le
    nlinarith
  have hint_shift : IntegrableOn (fun v => |h (x + v) - ‖x + v‖ ^ 2|) (symmBox m (t * R)) := by
    have h1 := hint.mono_set hsub_t
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) x
    exact (hmp.integrableOn_image (measurableEmbedding_addLeft x)).mp h1
  have hint_t : IntegrableOn (fun u => |h (x + t • u) - ‖x + t • u‖ ^ 2|) (symmBox m R) := by
    let S_map : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
      (Homeomorph.smulOfNeZero t ht0.ne').toMeasurableEquiv
    have hmap : Measure.map S_map (volume : Measure (EuclideanSpace ℝ (Fin m))) =
        ENNReal.ofReal ((t ^ m)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
      ext A hA
      rw [Measure.map_apply S_map.measurable hA, smul_apply, smul_eq_mul]
      have hpre : S_map ⁻¹' A = t⁻¹ • A := by
        ext u; simp only [mem_preimage, Set.mem_smul_set]
        exact ⟨fun hu => ⟨t • u, hu, by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]⟩,
          fun ⟨v, hv, hvu⟩ => by
            change t • u ∈ A; rwa [← hvu, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]⟩
      rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht0.le),
        finrank_euclideanSpace_fin, inv_pow]
    have hmp : MeasurePreserving S_map
        (ENNReal.ofReal (t ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
      refine ⟨S_map.measurable, ?_⟩
      rw [Measure.map_smul _ S_map.measurable.aemeasurable, hmap, smul_smul,
        ← ENNReal.ofReal_mul (pow_nonneg ht0.le m), mul_inv_cancel₀ (pow_pos ht0 m).ne',
        ENNReal.ofReal_one, one_smul]
    have himg : S_map '' symmBox m R = symmBox m (t * R) := by
      ext v; simp only [mem_image, symmBox, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨u, hu, rfl⟩ i
        change t * u i ∈ Icc (-(t * R)) (t * R)
        exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
      · intro hv
        refine ⟨t⁻¹ • v, fun i => ?_, by
          change t • (t⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]⟩
        change t⁻¹ * v i ∈ Icc (-R) R
        have h1 := (hv i).1; have h2 := (hv i).2
        have htinv : 0 < t⁻¹ := inv_pos.mpr ht0
        exact ⟨by rw [← inv_mul_cancel_left₀ ht0.ne' (-R)]; nlinarith,
          by rw [← inv_mul_cancel_left₀ ht0.ne' R]; nlinarith⟩
    have hsmul_int : IntegrableOn (fun u => |h (x + t • u) - ‖x + t • u‖ ^ 2|) (symmBox m R)
        (ENNReal.ofReal (t ^ m) • volume) :=
      (hmp.integrableOn_image S_map.measurableEmbedding
        (f := fun v => |h (x + v) - ‖x + v‖ ^ 2|)).mp (by rwa [himg])
    rw [IntegrableOn, Measure.restrict_smul,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos ht0 m)).ne'
        ENNReal.ofReal_ne_top] at hsmul_int
    exact hsmul_int
  have hfin_box : volume (symmBox m R) < ⊤ := by
    rw [volume_symmBox m hR.le]; exact ENNReal.ofReal_lt_top
  have hvol_real : volume.real (symmBox m R) = (2 * R) ^ m := by
    rw [Measure.real, volume_symmBox m hR.le, ENNReal.toReal_ofReal hvol_pos.le]
  have hint_t_rhs : IntegrableOn
      (fun u => |h (x + t • u) - ‖x + t • u‖ ^ 2| + t * (U + (m : ℝ) * R ^ 2)) (symmBox m R) :=
    hint_t.add (integrableOn_const hfin_box.ne)
  have hmono := setIntegral_mono_on (integrableOn_const hfin_box.ne)
    hint_t_rhs (measurableSet_symmBox m R) hpt
  rw [setIntegral_const, smul_eq_mul, hvol_real,
    integral_add hint_t (integrableOn_const hfin_box.ne),
    setIntegral_const, smul_eq_mul, hvol_real,
    setIntegral_smul_symmBox ht0 R (fun v => |h (x + v) - ‖x + v‖ ^ 2|),
    setIntegral_comp_add_left x (symmBox m (t * R)) (fun y => |h y - ‖y‖ ^ 2|)] at hmono
  have hbound : ∫ y in (fun v => x + v) '' symmBox m (t * R), |h y - ‖y‖ ^ 2| ≤
      ∫ y in unitCube m, |h y - ‖y‖ ^ 2| :=
    setIntegral_mono_set hint (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hsub_t)
  have hstep : (1 - t) * (‖x‖ ^ 2 - h x) ≤
      (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * t * R) ^ m + t * (U + (m : ℝ) * R ^ 2) := by
    have hmul : (2 * R) ^ m * ((1 - t) * (‖x‖ ^ 2 - h x)) ≤
        (t⁻¹ ^ m) * (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) +
          (2 * R) ^ m * (t * (U + (m : ℝ) * R ^ 2)) :=
      hmono.trans (add_le_add
        (mul_le_mul_of_nonneg_left hbound (pow_nonneg (inv_nonneg.mpr ht0.le) m)) le_rfl)
    have heq : (t⁻¹ ^ m) * (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * R) ^ m =
        (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * t * R) ^ m := by
      have hpow : (2 * t * R) ^ m = t ^ m * (2 * R) ^ m := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, inv_pow, inv_mul_eq_div, div_div, mul_comm]
    have hdiv := (div_le_iff₀' hvol_pos).mpr (by
      calc
        (2 * R) ^ m * ((1 - t) * (‖x‖ ^ 2 - h x))
          ≤ (t⁻¹ ^ m) * (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) +
              (2 * R) ^ m * (t * (U + (m : ℝ) * R ^ 2)) := hmul
        _ = (2 * R) ^ m * ((t⁻¹ ^ m) * (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * R) ^ m +
              t * (U + (m : ℝ) * R ^ 2)) := by
            field_simp [hvol_pos.ne'])
    rw [mul_div_cancel_left₀ _ hvol_pos.ne', heq] at hdiv
    exact hdiv
  by_cases hsign : 0 ≤ ‖x‖ ^ 2 - h x
  · nlinarith
  · have hUx := hU x (innerCube_mono (by linarith : δ / 2 ≤ δ) hx)
    have hmx : 0 ≤ (m : ℝ) * R ^ 2 := by positivity
    have h0 : 0 ≤ (∫ y in unitCube m, |h y - ‖y‖ ^ 2|) / (2 * t * R) ^ m :=
      div_nonneg (setIntegral_nonneg (measurableSet_unitCube m) fun _ _ => abs_nonneg _)
        htR_pos.le
    nlinarith

/-- **Convex `L¹ → L∞` Stability on `[0, 1]^m`:**
for any `m ≥ 1`, `δ > 0`, and `η > 0`, there exists `ε₀ > 0` such that any convex `h` on
`unitCube m` with `∫_I |h - q| ≤ ε₀` satisfies `|h x - ‖x‖²| ≤ η` everywhere on `innerCube m δ`. -/
theorem exists_l1_to_linfty_cube {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ (unitCube m) h →
        IntegrableOn (fun y => |h y - ‖y‖ ^ 2|) (unitCube m) →
        ∫ y in unitCube m, |h y - ‖y‖ ^ 2| ≤ ε₀ →
        ∀ x ∈ innerCube m δ, |h x - ‖x‖ ^ 2| ≤ η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let r₁ : ℝ := min (δ / 2) (Real.sqrt (η / (2 * m)))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (by positivity))
  have hr₁_le : r₁ ≤ δ / 2 := min_le_left _ _
  have hr₁_sq : (m : ℝ) * r₁ ^ 2 ≤ η / 2 := by
    have h1 : r₁ ≤ Real.sqrt (η / (2 * m)) := min_le_right _ _
    have h2 : r₁ ^ 2 ≤ η / (2 * m) := by
      calc r₁ ^ 2 ≤ (Real.sqrt (η / (2 * m))) ^ 2 := by nlinarith
        _ = η / (2 * m) := Real.sq_sqrt (by positivity)
    calc (m : ℝ) * r₁ ^ 2 ≤ (m : ℝ) * (η / (2 * m)) := mul_le_mul_of_nonneg_left h2 hm_pos.le
      _ = η / 2 := by field_simp [hm_pos.ne']
  let R : ℝ := δ / 2
  have hR_pos : 0 < R := half_pos hδ
  let denom : ℝ := η + (m : ℝ) * R ^ 2
  have hdenom_pos : 0 < denom := by positivity
  let t : ℝ := min (1 / 2) (η / (4 * denom))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_mul : t * denom ≤ η / 4 := by
    have h1 : t ≤ η / (4 * denom) := min_le_right _ _
    calc t * denom ≤ (η / (4 * denom)) * denom := mul_le_mul_of_nonneg_right h1 hdenom_pos.le
      _ = η / 4 := by field_simp [hdenom_pos.ne']
  let ε₀ : ℝ := min ((η / 2) * (2 * r₁) ^ m) ((η / 4) * (2 * t * R) ^ m)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun h hconv hint hε x hx => ?_⟩
  have hε1 : ∫ y in unitCube m, |h y - ‖y‖ ^ 2| ≤ (η / 2) * (2 * r₁) ^ m :=
    hε.trans (min_le_left _ _)
  have hε2 : ∫ y in unitCube m, |h y - ‖y‖ ^ 2| ≤ (η / 4) * (2 * t * R) ^ m :=
    hε.trans (min_le_right _ _)
  have hupper_half : ∀ y ∈ innerCube m (δ / 2), h y - ‖y‖ ^ 2 ≤ η := fun y hy => by
    have h1 := convex_sub_norm_sq_le_of_setIntegral_abs hconv hint hr₁_pos hr₁_le hy
    have h2 : (∫ z in unitCube m, |h z - ‖z‖ ^ 2|) / (2 * r₁) ^ m ≤ η / 2 :=
      (div_le_iff₀ (pow_pos (by linarith) m)).mpr hε1
    linarith
  have hup : h x - ‖x‖ ^ 2 ≤ η := hupper_half x (innerCube_mono (by linarith) hx)
  have hlo : ‖x‖ ^ 2 - h x ≤ η := by
    have h1 := norm_sq_sub_convex_le_of_setIntegral_abs hconv hint hR_pos le_rfl ht_pos ht_le
      hupper_half hx
    have h2 : (∫ z in unitCube m, |h z - ‖z‖ ^ 2|) / (2 * t * R) ^ m ≤ η / 4 :=
      (div_le_iff₀ (pow_pos (by positivity) m)).mpr hε2
    dsimp only [denom] at ht_mul
    linarith
  rw [abs_le]
  exact ⟨by linarith, hup⟩

/-- Algebraic identity for an affine function `L y = ⟪p, y⟫ + b` relative to `‖y‖²`
centered at `x`. -/
private lemma affine_sub_norm_sq_expand {m : ℕ} (p x y : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    (⟪p, y⟫ + b - ‖y‖ ^ 2) - (⟪p, x⟫ + b - ‖x‖ ^ 2) =
      2 * ⟪(2 : ℝ)⁻¹ • p - x, y - x⟫ - ‖y - x‖ ^ 2 := by
  have h1 : ‖y‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖x‖ ^ 2 := by
    have := norm_add_sq_real (y - x) x
    rw [sub_add_cancel] at this
    rw [real_inner_comm] at this
    linarith
  have h2 : ⟪p, y⟫ - ⟪p, x⟫ = 2 * ⟪(2 : ℝ)⁻¹ • p, y - x⟫ := by
    rw [← inner_sub_right, inner_smul_left]; simp
  rw [inner_sub_left]; linarith

/-- **Quantitative Subgradient Bound:** if `|h - q| ≤ η` on `innerCube m δ` and an affine
minorant `L y = ⟪p, y⟫ + b ≤ h y` on `innerCube m δ` touches `h` at `x ∈ innerCube m (δ + ρ)`
with `√(2 η) ≤ ρ`, then `‖p / 2 - x‖ ≤ √(2 η)`. -/
theorem norm_subgradient_sub_le {m : ℕ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {δ ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (hsqrt : Real.sqrt (2 * η) ≤ ρ)
    (hbound : ∀ y ∈ innerCube m δ, |h y - ‖y‖ ^ 2| ≤ η)
    {p : EuclideanSpace ℝ (Fin m)} {b : ℝ}
    (hle : ∀ y ∈ innerCube m δ, ⟪p, y⟫ + b ≤ h y)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ innerCube m (δ + ρ))
    (heq : ⟪p, x⟫ + b = h x) :
    ‖(2 : ℝ)⁻¹ • p - x‖ ≤ Real.sqrt (2 * η) := by
  set a := (2 : ℝ)⁻¹ • p
  have hx_in : x ∈ innerCube m δ := innerCube_mono (by linarith) hx
  have hstep : ∀ s : ℝ, 0 < s → s ≤ ρ → 2 * s * ‖a - x‖ ≤ s ^ 2 + 2 * η := by
    intro s hs0 hsρ
    by_cases hax : a - x = 0
    · rw [hax, norm_zero, mul_zero]; positivity
    · have hnorm_pos : 0 < ‖a - x‖ := norm_pos_iff.mpr hax
      let y := x + (s / ‖a - x‖) • (a - x)
      have hy_dist : ‖y - x‖ = s := by
        dsimp only [y]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hs0 hnorm_pos), div_mul_cancel₀ _ hnorm_pos.ne']
      have hy_in : y ∈ innerCube m δ := fun r => by
        have hcoord : |y r - x r| ≤ s := by
          rw [← hy_dist]
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x) r
        have hab := abs_le.mp hcoord
        exact ⟨by linarith [(hx r).1, hab.1], by linarith [(hx r).2, hab.2]⟩
      have hLy : ⟪p, y⟫ + b - ‖y‖ ^ 2 ≤ η := by
        have h1 := hle y hy_in
        have h2 := (abs_le.mp (hbound y hy_in)).2
        linarith
      have hLx : -η ≤ ⟪p, x⟫ + b - ‖x‖ ^ 2 := by
        have h2 := (abs_le.mp (hbound x hx_in)).1
        linarith
      have hexp := affine_sub_norm_sq_expand p x y b
      have hinner : ⟪a - x, y - x⟫ = s * ‖a - x‖ := by
        dsimp only [y]
        rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hnorm_pos.ne']
      dsimp only [a] at hinner ⊢
      rw [hinner, hy_dist] at hexp
      linarith
  by_cases hη0 : η = 0
  · subst hη0
    rw [mul_zero, Real.sqrt_zero]
    by_contra hpos
    push Not at hpos
    let s := min ρ ‖a - x‖
    have hs0 : 0 < s := lt_min hρ hpos
    have hsρ : s ≤ ρ := min_le_left _ _
    have hs_le : s ≤ ‖a - x‖ := min_le_right _ _
    have h1 := hstep s hs0 hsρ
    nlinarith
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    set s := Real.sqrt (2 * η)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 2 * η := Real.sq_sqrt (by linarith)
    have h1 := hstep s hs_pos hsqrt
    nlinarith

/-- **Strict Supporting Separation Outside Radius `ρ`:** under the hypotheses of
`norm_subgradient_sub_le`, if `3 * √(2 η) < ρ`, then for every `v` with `‖v - x‖ ≥ ρ`:
1. `⟪p, v⟫ + b < ‖v‖² - η`, and
2. if `h` is convex on a convex domain `P₀ ⊇ innerCube m δ` with `L ≤ h` on `P₀`, then
   `⟪p, v⟫ + b < h v` for every `v ∈ P₀` with `‖v - x‖ ≥ ρ`. -/
theorem supporting_lt_of_dist_ge {m : ℕ} {P₀ : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hconv : ConvexOn ℝ P₀ h)
    {δ ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (h3 : 3 * Real.sqrt (2 * η) < ρ)
    (hI_P₀ : innerCube m δ ⊆ P₀)
    (hbound : ∀ y ∈ innerCube m δ, |h y - ‖y‖ ^ 2| ≤ η)
    {p : EuclideanSpace ℝ (Fin m)} {b : ℝ}
    (hle : ∀ y ∈ P₀, ⟪p, y⟫ + b ≤ h y)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ innerCube m (δ + ρ))
    (heq : ⟪p, x⟫ + b = h x) :
    (∀ v : EuclideanSpace ℝ (Fin m), ρ ≤ ‖v - x‖ → ⟪p, v⟫ + b < ‖v‖ ^ 2 - η) ∧
    (∀ v ∈ P₀, ρ ≤ ‖v - x‖ → ⟪p, v⟫ + b < h v) := by
  have hsqrt_le : Real.sqrt (2 * η) ≤ ρ := by linarith [Real.sqrt_nonneg (2 * η)]
  have hsubg := norm_subgradient_sub_le hρ hη hsqrt_le hbound (fun y hy => hle y (hI_P₀ hy)) hx heq
  have hx_in : x ∈ innerCube m δ := innerCube_mono (by linarith) hx
  have hLx_up : ⟪p, x⟫ + b - ‖x‖ ^ 2 ≤ η := by
    rw [heq]; exact (abs_le.mp (hbound x hx_in)).2
  have h1 : ∀ v : EuclideanSpace ℝ (Fin m), ρ ≤ ‖v - x‖ → ⟪p, v⟫ + b < ‖v‖ ^ 2 - η := by
    intro v hv
    set t := ‖v - x‖
    have ht_gt : 3 * Real.sqrt (2 * η) < t := lt_of_lt_of_le h3 hv
    have hexp := affine_sub_norm_sq_expand p x v b
    have hcs : ⟪(2 : ℝ)⁻¹ • p - x, v - x⟫ ≤ ‖(2 : ℝ)⁻¹ • p - x‖ * t :=
      real_inner_le_norm _ _
    have hs_sq : (Real.sqrt (2 * η)) ^ 2 = 2 * η := Real.sq_sqrt (by linarith)
    have ht_pos : 0 < t := lt_of_lt_of_le hρ hv
    have hquad : 2 * η + 2 * Real.sqrt (2 * η) * t < t ^ 2 := by
      have hsq : 9 * (2 * η) < t ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * η)]
      nlinarith [Real.sqrt_nonneg (2 * η)]
    nlinarith [mul_le_mul_of_nonneg_right hsubg ht_pos.le]
  refine ⟨h1, fun v hvP hv => ?_⟩
  set t := ‖v - x‖
  have ht_pos : 0 < t := lt_of_lt_of_le hρ hv
  set lam : ℝ := ρ / t
  have hlam0 : 0 < lam := div_pos hρ ht_pos
  have hlam1 : lam ≤ 1 := (div_le_one ht_pos).mpr hv
  let w : EuclideanSpace ℝ (Fin m) := (1 - lam) • x + lam • v
  have hwx : w - x = lam • (v - x) := by dsimp only [w]; module
  have hwnorm : ‖w - x‖ = ρ := by
    rw [hwx, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
    exact div_mul_cancel₀ ρ ht_pos.ne'
  have hw_in : w ∈ innerCube m δ := fun r => by
    have hcoord : |w r - x r| ≤ ρ := by
      rw [← hwnorm]; simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - x) r
    have hab := abs_le.mp hcoord
    exact ⟨by linarith [(hx r).1, hab.1], by linarith [(hx r).2, hab.2]⟩
  have hLw_lt : ⟪p, w⟫ + b < h w := by
    have hlt := h1 w hwnorm.ge
    have hhw := (abs_le.mp (hbound w hw_in)).1
    linarith
  have hLw_eq : ⟪p, w⟫ + b = (1 - lam) * h x + lam * (⟪p, v⟫ + b) := by
    dsimp only [w]
    rw [inner_add_right, inner_smul_right, inner_smul_right, ← heq]
    ring
  have hhw_le : h w ≤ (1 - lam) * h x + lam * h v :=
    hconv.2 (hI_P₀ hx_in) hvP (by linarith) hlam0.le (by ring)
  nlinarith

end Stability

/-! ### 2. Multilinear Bernoulli Weights and Shifted-Grid Helpers -/

section BoundaryGluing

/-- Multilinear Bernoulli weight `∏ i, (if σ i then t i else 1 - t i)` on `{false, true}^m`. -/
@[expose]
def bernWeight {m : ℕ} (t : Fin m → ℝ) (σ : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if σ i then t i else 1 - t i

lemma bernWeight_nonneg {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (σ : Fin m → Bool) : 0 ≤ bernWeight t σ :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [(ht i).1, (ht i).2]

lemma sum_bernWeight {m : ℕ} (t : Fin m → ℝ) :
    ∑ σ : Fin m → Bool, bernWeight t σ = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin m) (b : Bool) => if b then t i else 1 - t i)
  unfold bernWeight
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- Marginal sum of `bernWeight t σ` weighted by a single coordinate function `f (σ r)`. -/
lemma sum_bernWeight_coord {m : ℕ} (t : Fin m → ℝ) (r : Fin m) (a₀ a₁ : ℝ) :
    ∑ σ : Fin m → Bool, bernWeight t σ * (if σ r then a₁ else a₀) =
      t r * a₁ + (1 - t r) * a₀ := by
  let g : Fin m → Bool → ℝ := fun i b =>
    (if b then t i else 1 - t i) * (if i = r then (if b then a₁ else a₀) else 1)
  have hpt : ∀ σ : Fin m → Bool,
      bernWeight t σ * (if σ r then a₁ else a₀) = ∏ i : Fin m, g i (σ i) := fun σ => by
    dsimp only [bernWeight, g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ r]
    simp
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hterm : ∀ i : Fin m, ∑ b : Bool, g i b =
      if i = r then t r * a₁ + (1 - t r) * a₀ else 1 := fun i => by
    by_cases hir : i = r
    · subst hir; simp [g]
    · simp [g, hir]
  simp_rw [hterm, Finset.prod_ite_eq' Finset.univ r]
  simp

/-- Shifted grid point `((z + u) / M)` in `[0, 1]^m`. -/
@[expose]
noncomputable def shiftedGridPt {m : ℕ} (M : ℕ) (u : EuclideanSpace ℝ (Fin m))
    (z : Fin m → ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ((z i : ℝ) + u i) / (M : ℝ)

/-- Unshifted grid point `(z / M)` in `[0, 1]^m`. -/
@[expose]
noncomputable def unshiftedGridPt {m : ℕ} (M : ℕ) (z : Fin m → ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => (z i : ℝ) / (M : ℝ)

/-- Integral over `unitCube m` of `M^{-m} ∑_{z : Fin m → Fin M} g((z + u)/M)` equals `∫_I g`. -/
lemma integral_avg_shiftedGrid {m M : ℕ} (hM : 1 ≤ M)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IntegrableOn g (unitCube m)) :
    ∫ u in unitCube m, ((M : ℝ)⁻¹ ^ m) *
        ∑ z : Fin m → Fin M, g (shiftedGridPt M u fun i => (z i).val) =
      ∫ y in unitCube m, g y := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- For each `z : Fin m → Fin M`, `u ↦ (z + u)/M` maps `unitCube m` onto `mirrorCube z`
  -- with Jacobian `M^{-m}`.
  let ψ : (Fin m → Fin M) → (EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) := fun z =>
    let lin : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun x => (M : ℝ)⁻¹ • x
        invFun := fun y => (M : ℝ) • y
        left_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
        right_inv := fun y => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun c x => smul_comm (M : ℝ)⁻¹ c x }
    let shift : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => ((z i : ℕ) : ℝ) / (M : ℝ)
    lin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin m)) shift)
  have hψ_apply : ∀ (z : Fin m → Fin M) (u : EuclideanSpace ℝ (Fin m)),
      ψ z u = shiftedGridPt M u (fun i => (z i).val) := fun z u => by
    ext i
    dsimp only [ψ, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
      LinearEquiv.coe_toAffineEquiv, vadd_eq_add, shiftedGridPt]
    change ((z i : ℕ) : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ * u i = (((z i : ℕ) : ℝ) + u i) / (M : ℝ)
    field_simp [hM_pos.ne']
  have hψ_img : ∀ z : Fin m → Fin M, ψ z '' unitCube m = mirrorCube z := fun z => by
    ext y
    simp only [mem_image, mirrorCube, mem_ofPred_eq, mem_unitCube]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      rw [hψ_apply]
      change ((z i : ℕ) : ℝ) / (M : ℝ) ≤ (((z i : ℕ) : ℝ) + u i) / (M : ℝ) ∧
        (((z i : ℕ) : ℝ) + u i) / (M : ℝ) ≤ (((z i : ℕ) : ℝ) + 1) / (M : ℝ)
      constructor <;> rw [div_le_div_iff_of_pos_right hM_pos] <;> linarith [(hu i).1, (hu i).2]
    · intro hy
      refine ⟨(ψ z).symm y, fun i => ?_, (ψ z).apply_symm_apply y⟩
      have hEq := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w i)
        ((hψ_apply z ((ψ z).symm y)).symm.trans ((ψ z).apply_symm_apply y))
      change (((z i : ℕ) : ℝ) + (ψ z).symm y i) / (M : ℝ) = y i at hEq
      have h1 := (hy i).1; have h2 := (hy i).2
      rw [← hEq, div_le_div_iff_of_pos_right hM_pos] at h1 h2
      exact ⟨by linarith, by linarith⟩
  let Φe : (Fin m → Fin M) → (EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m)) := fun z =>
    (ψ z).toContinuousAffineEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_z : ∀ z : Fin m → Fin M,
      MeasurePreserving (Φe z)
        (ENNReal.ofReal ((M : ℝ)⁻¹ ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (volume : Measure (EuclideanSpace ℝ (Fin m))) := fun z => by
    have hmap : Measure.map (ψ z) (volume : Measure (EuclideanSpace ℝ (Fin m))) =
        ENNReal.ofReal ((M : ℝ) ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
      ext A hA
      rw [Measure.map_apply (AffineEquiv.continuous_of_finiteDimensional (ψ z)).measurable hA,
        smul_apply, smul_eq_mul]
      have hpre : (ψ z) ⁻¹' A = (ψ z).symm '' A :=
        (Equiv.image_symm_eq_preimage (ψ z).toEquiv A).symm
      let shift : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => ((z i : ℕ) : ℝ) / (M : ℝ)
      have hsymm_eq : ∀ y, (ψ z).symm y = (M : ℝ) • (y - shift) := fun y => by
        apply (ψ z).injective
        rw [(ψ z).apply_symm_apply]
        ext i; rw [hψ_apply]; symm
        change (((z i : ℕ) : ℝ) + (M : ℝ) * (y i - ((z i : ℕ) : ℝ) / (M : ℝ))) / (M : ℝ) = y i
        field_simp [hM_pos.ne']; ring
      have himgA : (ψ z).symm '' A = (M : ℝ) • ((fun y => -shift + y) '' A) := by
        ext w; simp only [mem_image, Set.mem_smul_set]
        exact ⟨fun ⟨y, hy, hyw⟩ => ⟨-shift + y, ⟨y, hy, rfl⟩, by
            rw [← hyw, hsymm_eq, sub_eq_add_neg, add_comm]⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => ⟨y, hy, by
            rw [← h, hsymm_eq, sub_eq_add_neg, add_comm]⟩⟩
      have htrans : (fun y => -shift + y) '' A = (fun y => shift + y) ⁻¹' A := by
        ext w; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨y, hy, hyw⟩ => by rwa [← hyw, add_neg_cancel_left],
          fun hw => ⟨shift + w, hw, neg_add_cancel_left _ _⟩⟩
      rw [hpre, himgA, Measure.addHaar_smul_of_nonneg volume hM_pos.le,
        finrank_euclideanSpace_fin, htrans, measure_preimage_add]
    refine ⟨(Φe z).measurable, ?_⟩
    rw [Measure.map_smul _ (Φe z).measurable.aemeasurable,
      show Measure.map ((Φe z) : EuclideanSpace ℝ (Fin m) → _) volume =
        Measure.map (ψ z) volume from rfl, hmap, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hM_pos.le) m),
      ← mul_pow, inv_mul_cancel₀ hM_pos.ne', one_pow, ENNReal.ofReal_one, one_smul]
  have hpre_cube : ∀ z : Fin m → Fin M, Φe z ⁻¹' mirrorCube z = unitCube m := fun z => by
    rw [← hψ_img z]; exact Set.preimage_image_eq _ (ψ z).injective
  have hψ_int : ∀ z : Fin m → Fin M,
      ∫ y in mirrorCube z, g y = ((M : ℝ)⁻¹ ^ m) * ∫ u in unitCube m, g (ψ z u) := fun z => by
    have hset := (hmp_z z).setIntegral_preimage_emb (Φe z).measurableEmbedding g (mirrorCube z)
    rw [hpre_cube z, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hM_pos.le) m), smul_eq_mul] at hset
    exact hset.symm
  have hint_z : ∀ z : Fin m → Fin M, IntegrableOn (fun u => g (ψ z u)) (unitCube m) := fun z => by
    have hg_z : IntegrableOn g (mirrorCube z) := hg.mono_set (mirrorCube_subset_unitCube hM z)
    have hi : IntegrableOn (g ∘ Φe z) (unitCube m) (ENNReal.ofReal ((M : ℝ)⁻¹ ^ m) • volume) := by
      rw [← hpre_cube z]
      exact ((hmp_z z).integrableOn_comp_preimage (Φe z).measurableEmbedding).mpr hg_z
    rw [IntegrableOn, Measure.restrict_smul,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hM_pos) m)).ne'
        ENNReal.ofReal_ne_top] at hi
    exact hi
  simp_rw [← hψ_apply]
  rw [integral_const_mul, integral_finsetSum _ fun z _ => hint_z z, Finset.mul_sum,
    setIntegral_unitCube_eq_sum_mirrorCube hM hg]
  exact Finset.sum_congr rfl fun z _ => (hψ_int z).symm

/-- Cardinality of grid points in `Fin m → Fin N` with at least one coordinate in the first or
last `L` values (`z r < L` or `N - L ≤ z r`). -/
lemma card_boundary_grid_le {m N L : ℕ} :
    (Finset.univ.filter fun z : Fin m → Fin N =>
        ∃ r : Fin m, (z r : ℕ) < L ∨ N ≤ (z r : ℕ) + L).card ≤
      2 * m * L * N ^ (m - 1) := by
  classical
  have hsub : (Finset.univ.filter fun z : Fin m → Fin N =>
        ∃ r : Fin m, (z r : ℕ) < L ∨ N ≤ (z r : ℕ) + L) ⊆
      Finset.univ.biUnion fun r : Fin m =>
        (Finset.univ.filter fun z : Fin m → Fin N => (z r : ℕ) < L) ∪
        (Finset.univ.filter fun z : Fin m → Fin N => N ≤ (z r : ℕ) + L) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨r, hr | hr⟩
    · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr⟩)⟩
  have hslice : ∀ (r : Fin m) (P : Fin N → Prop) [DecidablePred P],
      (Finset.univ.filter fun z : Fin m → Fin N => P (z r)).card =
        (Finset.univ.filter P).card * N ^ (m - 1) := by
    intro r P _
    let e : (Fin m → Fin N) ≃ Fin N × ({i : Fin m // i ≠ r} → Fin N) :=
      { toFun := fun z => (z r, fun i => z i.val)
        invFun := fun p i => if h : i = r then p.1 else p.2 ⟨i, h⟩
        left_inv := fun z => funext fun i => by by_cases h : i = r <;> simp [h]
        right_inv := fun ⟨a, f⟩ => Prod.ext (by simp) (funext fun x => by simp [x.property]) }
    have hcard_eq : (Finset.univ.filter fun z : Fin m → Fin N => P (z r)).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset ({i : Fin m // i ≠ r} → Fin N))).card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _⟩
      · intro z₁ _ z₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        simpa [e] using hp1
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hlo : (Finset.univ.filter fun a : Fin N => (a : ℕ) < L).card ≤ L := by
    calc (Finset.univ.filter fun a : Fin N => (a : ℕ) < L).card
        = ((Finset.univ.filter fun a : Fin N => (a : ℕ) < L).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range L).card := Finset.card_le_card fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      _ = L := Finset.card_range L
  have hhi : (Finset.univ.filter fun a : Fin N => N ≤ (a : ℕ) + L).card ≤ L := by
    calc (Finset.univ.filter fun a : Fin N => N ≤ (a : ℕ) + L).card
        = ((Finset.univ.filter fun a : Fin N => N ≤ (a : ℕ) + L).image
            (fun a : Fin N => N - 1 - (a : ℕ))).card :=
          (Finset.card_image_of_injective _ fun a b hab => Fin.ext (by omega)).symm
      _ ≤ (Finset.range L).card := Finset.card_le_card fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
          have haL := (Finset.mem_filter.mp ha).2
          exact Finset.mem_range.mpr (by omega)
      _ = L := Finset.card_range L
  calc
    (Finset.univ.filter fun z : Fin m → Fin N =>
        ∃ r : Fin m, (z r : ℕ) < L ∨ N ≤ (z r : ℕ) + L).card
      ≤ (Finset.univ.biUnion fun r : Fin m =>
          (Finset.univ.filter fun z : Fin m → Fin N => (z r : ℕ) < L) ∪
          (Finset.univ.filter fun z : Fin m → Fin N => N ≤ (z r : ℕ) + L)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r : Fin m, ((Finset.univ.filter fun z : Fin m → Fin N => (z r : ℕ) < L) ∪
          (Finset.univ.filter fun z : Fin m → Fin N => N ≤ (z r : ℕ) + L)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r : Fin m, ((Finset.univ.filter fun z : Fin m → Fin N => (z r : ℕ) < L).card +
          (Finset.univ.filter fun z : Fin m → Fin N => N ≤ (z r : ℕ) + L).card) :=
        Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
    _ ≤ ∑ _r : Fin m, (L * N ^ (m - 1) + L * N ^ (m - 1)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hslice r (fun a : Fin N => (a : ℕ) < L),
          hslice r (fun a : Fin N => N ≤ (a : ℕ) + L)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hlo) (Nat.mul_le_mul_right _ hhi)
    _ = 2 * m * L * N ^ (m - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

end BoundaryGluing

end

end ConvexGeom
