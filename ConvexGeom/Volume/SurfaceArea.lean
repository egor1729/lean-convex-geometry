/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.HausdorffMeasure
public import ConvexGeom.Volume.SurfaceAreaPolytope

import ConvexGeom.Volume.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Outer Minkowski Surface Area and `(d - 1)`-Dimensional Hausdorff Measure

This module completes the measure bridge between outer Minkowski content
`ConvexGeom.minkowskiSurfaceArea` and normalized `(d - 1)`-dimensional Euclidean Hausdorff measure
`μHE[d - 1]` on the boundary `frontier K` of any full-dimensional convex body `K : ConvexBody E`:
$$\mathrm{minkowskiSurfaceArea}(K) = \mu\mathcal{H}_{\mathrm{Eucl}}^{d - 1}(\partial K),$$
building on the polytopal surface-area bridge in `ConvexGeom.Volume.SurfaceAreaPolytope`, and
deduces the exact `(d - 1)`-dimensional Euclidean Hausdorff measure of the unit sphere.

## Main statements

* `ConvexGeom.minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier`:
  `minkowskiSurfaceArea (K : Set E) = (μHE[Module.finrank ℝ E - 1] : Measure E) (frontier K)`
  for every full-dimensional convex body `K`.
* `ConvexGeom.euclideanHausdorffMeasure_sphere_eq`:
  `(μHE[Module.finrank ℝ E - 1] : Measure E) (sphere (0 : E) 1) = d * volume (closedBall 0 1)`.
* `ConvexGeom.euclideanHausdorffMeasure_sphere_eq_toSphere`:
  `(μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) = (volume : Measure E).toSphere`.

## References

* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §4.2
* [H. Federer, *Geometric Measure Theory*][federer1969], §3.2.39
-/

open MeasureTheory Measure Metric Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Circumscribed H-Polytopes and General Full-Dimensional Convex Bodies -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Given a convex body `K` with `0 ∈ interior K` and `ε > 0`, there exists a finite family of
distinct unit vectors `u : Fin m → E` such that the circumscribed H-polytope
`P = ⋂ i, {x | ⟪x, u i⟫ ≤ supportFn K (u i)}` satisfies `K ⊆ P ⊆ (1 + ε) • K`. -/
private lemma exists_circumscribed_hpolytope
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → E),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧
      (K : Set E) ⊆ (⋂ i : Fin m, {x : E | ⟪x, u i⟫ ≤ supportFn K (u i)}) ∧
      (⋂ i : Fin m, {x : E | ⟪x, u i⟫ ≤ supportFn K (u i)}) ⊆ (1 + ε) • (K : Set E) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
  have hball_r : closedBall (0 : E) (r / 2) ⊆ (K : Set E) := fun x hx =>
    interior_subset (hr_sub (by
      rw [mem_ball, dist_zero_right]
      have hx' : ‖x‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hx
      linarith))
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ (r / 2)
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hr_pos) (le_max_right _ _)
  have hK_R : (K : Set E) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set δ : ℝ := min (1 / 2 : ℝ) (ε * (r / 2) / (4 * R))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hcov : sphere (0 : E) 1 ⊆ ⋃ v ∈ sphere (0 : E) 1, ball v δ := fun v hv =>
    mem_iUnion₂.mpr ⟨v, hv, mem_ball_self hδ_pos⟩
  obtain ⟨U_set, hU_sub, hU_fin, hU_cov⟩ :=
    (isCompact_sphere (0 : E) 1).elim_finite_subcover_image (fun v _ => isOpen_ball) hcov
  let U : Finset E := hU_fin.toFinset
  let eFin : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let u : Fin U.card → E := fun i => (eFin i).val
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i =>
    mem_sphere_zero_iff_norm.mp (hU_sub (hU_fin.mem_toFinset.mp (eFin i).property))
  have hu_inj : Function.Injective u := fun i j hij =>
    eFin.injective (Subtype.ext hij)
  set P : Set E := ⋂ i : Fin U.card, {x : E | ⟪x, u i⟫ ≤ supportFn K (u i)}
  have hK_sub : (K : Set E) ⊆ P := fun x hx =>
    mem_iInter.mpr fun i => inner_le_supportFn hx (u i)
  have hsupp_le : ∀ v : E, ‖v‖ = 1 → supportFn K v ≤ R := fun v hv => by
    obtain ⟨y, hyK, hy⟩ := exists_mem_supportFn_eq K v
    rw [← hy]
    calc
      ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm y v
      _ ≤ R * 1 := by
        have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK_R hyK
        rw [hv]; linarith
      _ = R := mul_one R
  have hsupp_ge : ∀ v : E, ‖v‖ = 1 → r / 2 ≤ supportFn K v := fun v hv => by
    have hv_mem : (r / 2) • v ∈ (K : Set E) := hball_r (by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos), hv, mul_one])
    calc
      r / 2 = ⟪(r / 2) • v, v⟫ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      _ ≤ supportFn K v := inner_le_supportFn hv_mem v
  have hsupp_lip : ∀ v w : E, |supportFn K v - supportFn K w| ≤ R * ‖v - w‖ := fun v w => by
    rw [abs_le]
    have hone : ∀ a b : E, supportFn K a - supportFn K b ≤ R * ‖a - b‖ := fun a b => by
      obtain ⟨y, hyK, hy⟩ := exists_mem_supportFn_eq K a
      have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK_R hyK
      have hle : ⟪y, b⟫ ≤ supportFn K b := inner_le_supportFn hyK b
      have hcs : ⟪y, a - b⟫ ≤ R * ‖a - b‖ :=
        (real_inner_le_norm y (a - b)).trans (mul_le_mul_of_nonneg_right hyR (norm_nonneg _))
      rw [inner_sub_right] at hcs
      linarith
    have h2 : supportFn K w - supportFn K v ≤ R * ‖v - w‖ := by
      simpa [norm_sub_rev] using hone w v
    exact ⟨by linarith, hone v w⟩
  have hP_bdd : ∀ x ∈ P, ‖x‖ ≤ 2 * R := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    · let v : E := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hv_mem : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hv
      rcases mem_iUnion₂.mp (hU_cov hv_mem) with ⟨w, hwU, hvw⟩
      let i : Fin U.card := eFin.symm ⟨w, hU_fin.mem_toFinset.mpr hwU⟩
      have hui : u i = w := by simp [u, i]
      have hdist : ‖v - u i‖ < δ := by rwa [hui, ← dist_eq_norm, ← mem_ball]
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hinner_vu : 1 / 2 ≤ ⟪v, u i⟫ := by
        have hsq : ‖v - u i‖ ^ 2 = 2 - 2 * ⟪v, u i⟫ := by
          rw [norm_sub_sq_real, hv, hu_norm i]; ring
        have hlt : ‖v - u i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (v - u i)]
        linarith
      have hxu : ⟪x, u i⟫ ≤ R := (mem_iInter.mp hx i).trans (hsupp_le (u i) (hu_norm i))
      have hxv : ⟪x, u i⟫ = ‖x‖ * ⟪v, u i⟫ := by
        dsimp only [v]
        rw [inner_smul_left, RCLike.conj_to_real]
        have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        field_simp [hne]
      nlinarith [norm_nonneg x]
  have hP_sub : P ⊆ (1 + ε) • (K : Set E) := by
    intro x hxP
    by_contra hxnot
    let L : ConvexBody E := (1 + ε) • K
    set p : E := metricProj L x
    have hxp_ne : x - p ≠ 0 := sub_ne_zero.mpr fun h => hxnot (h ▸ metricProj_mem L x)
    let v : E := ‖x - p‖⁻¹ • (x - p)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxp_ne)]
    have hsupL : supportFn L v = ⟪p, v⟫ := by
      have hnc : x - p ∈ normalCone (L : Set E) p := sub_metricProj_mem_normalCone L x
      have hv_nc : v ∈ normalCone (L : Set E) p :=
        smul_mem_normalCone hnc (inv_nonneg.mpr (norm_nonneg _))
      exact (mem_normalCone_iff_supportFn (metricProj_mem L x)).mp hv_nc
    have hsupL_eq : supportFn L v = (1 + ε) * supportFn K v :=
      supportFn_body_smul K (by positivity : (0 : ℝ) ≤ 1 + ε) v
    have hxv_gt : supportFn L v < ⟪x, v⟫ := by
      have hpos : 0 < ⟪x - p, v⟫ := by
        dsimp only [v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp_ne
        have : ‖x - p‖⁻¹ * ‖x - p‖ ^ 2 = ‖x - p‖ := by field_simp [hn.ne']
        linarith
      rw [hsupL]
      rw [inner_sub_left] at hpos
      linarith
    have hgap : ε * (r / 2) < ⟪x, v⟫ - supportFn K v := by
      have hge := hsupp_ge v hv_norm
      rw [hsupL_eq] at hxv_gt
      nlinarith
    rcases mem_iUnion₂.mp (hU_cov (mem_sphere_zero_iff_norm.mpr hv_norm)) with ⟨w, hwU, hvw⟩
    let i : Fin U.card := eFin.symm ⟨w, hU_fin.mem_toFinset.mpr hwU⟩
    have hui : u i = w := by simp [u, i]
    have hdist : ‖v - u i‖ < δ := by rwa [hui, ← dist_eq_norm, ← mem_ball]
    have h1 : |⟪x, v⟫ - ⟪x, u i⟫| ≤ 2 * R * ‖v - u i‖ := by
      rw [← inner_sub_right]
      calc
        |⟪x, v - u i⟫| ≤ ‖x‖ * ‖v - u i‖ := abs_real_inner_le_norm x (v - u i)
        _ ≤ 2 * R * ‖v - u i‖ := mul_le_mul_of_nonneg_right (hP_bdd x hxP) (norm_nonneg _)
    have h2 : |supportFn K v - supportFn K (u i)| ≤ R * ‖v - u i‖ := hsupp_lip v (u i)
    have hδ_le : δ ≤ ε * (r / 2) / (4 * R) := min_le_right _ _
    have h3R : 3 * R * ‖v - u i‖ ≤ ε * (r / 2) := by
      have hlt : 3 * R * ‖v - u i‖ ≤ 3 * R * δ :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
      have h4 : 3 * R * (ε * (r / 2) / (4 * R)) = (3 / 4) * (ε * (r / 2)) := by
        field_simp [hR_pos.ne']
      have hle4 : 3 * R * δ ≤ 3 * R * (ε * (r / 2) / (4 * R)) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      nlinarith [half_pos hr_pos]
    have hxu_gt : supportFn K (u i) < ⟪x, u i⟫ := by
      have h1' := (abs_le.mp h1).2
      have h2' := (abs_le.mp h2).1
      linarith
    exact not_le_of_gt hxu_gt (mem_iInter.mp hxP i)
  exact ⟨U.card, u, hu_norm, hu_inj, hK_sub, hP_sub⟩

/-- Brunn–Minkowski concavity bound for parallel bodies: for any compact convex set `K` with
nonempty interior (`d = finrank ℝ E ≥ 1`) and any `t > 0`,
`d * vol(K)^((d - 1) / d) * (vol(K + t B₁)^(1/d) - vol(K)^(1/d)) / t ≤ minkowskiSurfaceArea K`. -/
private lemma brunnMinkowski_parallel_slope_le_minkowskiSurfaceArea [Nontrivial E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) *
        (volume (K : Set E)).toReal ^
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (((volume ((K : Set E) + t • closedBall (0 : E) 1)).toReal ^
            (1 / (Module.finrank ℝ E : ℝ)) -
          (volume (K : Set E)).toReal ^ (1 / (Module.finrank ℝ E : ℝ))) / t)) ≤
      minkowskiSurfaceArea (K : Set E) := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  set v0 : ℝ := (volume (K : Set E)).toReal
  have hv0_pos : 0 < v0 := by
    refine ENNReal.toReal_pos ?_ K.isCompact.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume hKint).trans_le (measure_mono interior_subset)).ne'
  let g : ℝ → ℝ := fun s =>
    (volume ((K : Set E) + s • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ))
  have hg_zero : g 0 = v0 ^ (1 / (d : ℝ)) := by simp [g, v0]
  have hg_ge : ∀ s : ℝ, 0 ≤ s → g 0 ≤ g s := fun s _ => by
    rw [hg_zero]
    have hsub : (K : Set E) ⊆ (K : Set E) + s • closedBall (0 : E) 1 := fun x hx =>
      ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
    have hfin : volume ((K : Set E) + s • closedBall (0 : E) 1) ≠ ⊤ :=
      (K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul s)).measure_lt_top.ne
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin (measure_mono hsub))
      (by positivity)
  have hslope_le : ∀ {s : ℝ}, 0 < s → s ≤ t → (g t - g 0) / t ≤ (g s - g 0) / s := by
    intro s hs hst
    set θ : ℝ := s / t
    have hθ_nn : 0 ≤ θ := div_nonneg hs.le ht.le
    have hθ_le : θ ≤ 1 := (div_le_one ht).mpr hst
    have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
    have hcomb : (1 - θ) • (K : Set E) + θ • ((K : Set E) + t • closedBall (0 : E) 1) =
        (K : Set E) + s • closedBall (0 : E) 1 := by
      have h1 : θ • ((K : Set E) + t • closedBall (0 : E) 1) =
          θ • (K : Set E) + s • closedBall (0 : E) 1 := by
        rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne']
      rw [h1, ← add_assoc, ← K.convex.add_smul h1θ_nn hθ_nn, sub_add_cancel, one_smul]
    have hBne : (t • closedBall (0 : E) 1).Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
    have hbm := brunn_minkowski_compact (K.isCompact.smul (1 - θ)) K.nonempty.smul_set
      ((K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).smul θ)
      (K.nonempty.add hBne).smul_set
    rw [hcomb, addHaar_smul_rpow_inv_finrank volume h1θ_nn,
      addHaar_smul_rpow_inv_finrank volume hθ_nn] at hbm
    have hfin_s : volume ((K : Set E) + s • closedBall (0 : E) 1) ≠ ⊤ :=
      (K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul s)).measure_lt_top.ne
    have hfin_t : volume ((K : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
      (K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
    have hfin_0 : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
    have hbm_real : (1 - θ) * g 0 + θ * g t ≤ g s := by
      have hr := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_s) hbm
      rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_0))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_t)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1θ_nn,
        ENNReal.toReal_ofReal hθ_nn, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow] at hr
      simpa [g, v0, hg_zero] using hr
    rw [div_le_div_iff₀ ht hs]
    have hθ_mul : (s / t) * (g t - g 0) ≤ g s - g 0 := by dsimp only [θ] at hbm_real; linarith
    have hmul := mul_le_mul_of_nonneg_right hθ_mul ht.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht.ne'] at hmul
    linarith
  have hpow_diff : ∀ a b : ℝ, 0 ≤ b → b ≤ a → (d : ℝ) * b ^ (d - 1) * (a - b) ≤ a ^ d - b ^ d := by
    intro a b hb hba
    have hfac : a ^ d - b ^ d = (a - b) * ∑ k ∈ Finset.range d, a ^ k * b ^ (d - 1 - k) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hfac, mul_comm (a - b)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hba)
    have hsum : (d : ℝ) * b ^ (d - 1) = ∑ _k ∈ Finset.range d, b ^ (d - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    calc
      b ^ (d - 1) = b ^ k * b ^ (d - 1 - k) := by rw [← pow_add, add_tsub_cancel_of_le hk_le]
      _ ≤ a ^ k * b ^ (d - 1 - k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hba k) (pow_nonneg hb _)
  have hg_pow : ∀ s : ℝ, 0 ≤ s →
      g s ^ d = (volume ((K : Set E) + s • closedBall (0 : E) 1)).toReal := fun s _ => by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hd_rpos.ne', Real.rpow_one]
  have hg0_pow_pred : g 0 ^ (d - 1) = v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    rw [hg_zero, ← Real.rpow_natCast, ← Real.rpow_mul hv0_pos.le, one_div_mul_eq_div]
  unfold minkowskiSurfaceArea minkowskiFirstDiff
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hfin_s : volume ((K : Set E) + s • closedBall (0 : E) 1) ≠ ⊤ :=
    (K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul s)).measure_lt_top.ne
  have hfin_0 : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hquot_real : (volume ((K : Set E) + s • closedBall (0 : E) 1) - volume (K : Set E)) /
      ENNReal.ofReal s =
      ENNReal.ofReal (((volume ((K : Set E) + s • closedBall (0 : E) 1)).toReal - v0) / s) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin_s, ← ENNReal.ofReal_toReal hfin_0]
    rw [← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_div_of_pos hs.1]
  rw [hquot_real]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0_le : 0 ≤ g 0 := by rw [hg_zero]; exact Real.rpow_nonneg hv0_pos.le _
  have h1 := hpow_diff (g s) (g 0) h0_le (hg_ge s hs.1.le)
  rw [hg_pow s hs.1.le, hg_pow 0 le_rfl,
    zero_smul_set (by simp : (closedBall (0 : E) 1).Nonempty), add_zero] at h1
  have h2 : (d : ℝ) * g 0 ^ (d - 1) * ((g s - g 0) / s) ≤
      ((volume ((K : Set E) + s • closedBall (0 : E) 1)).toReal - v0) / s := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hs.1.le
  have h3 := hslope_le hs.1 hs.2.le
  rw [← hg0_pow_pred, ← hg_zero]
  calc
    (d : ℝ) * g 0 ^ (d - 1) * ((g t - g 0) / t)
        ≤ (d : ℝ) * g 0 ^ (d - 1) * ((g s - g 0) / s) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ ((volume ((K : Set E) + s • closedBall (0 : E) 1)).toReal - v0) / s := h2

/-- Volume convergence of parallel bodies for a sequence `P n` sandwiched between `K₀` and
`c n • K₀` with `c n → 1`. -/
private lemma tendsto_volume_parallel_of_sandwiched (K₀ : ConvexBody E)
    {P : ℕ → Set E} {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_ge1 : ∀ n, 1 ≤ c n)
    (hc_tend : Tendsto c atTop (𝓝 1)) (hK_sub : ∀ n, (K₀ : Set E) ⊆ P n)
    (hP_sub : ∀ n, P n ⊆ c n • (K₀ : Set E)) (t : ℝ) :
    Tendsto (fun n => volume (P n + t • closedBall (0 : E) 1)) atTop
      (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1))) := by
  set d := Module.finrank ℝ E
  have hlow : ∀ n, volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≤
      volume (P n + t • closedBall (0 : E) 1) := fun n =>
    measure_mono (add_subset_add_right (hK_sub n))
  have hhigh : ∀ n, volume (P n + t • closedBall (0 : E) 1) ≤
      ENNReal.ofReal (c n ^ d) * volume ((K₀ : Set E) + t • closedBall (0 : E) 1) := fun n => by
    have hsub : P n + t • closedBall (0 : E) 1 ⊆
        c n • ((K₀ : Set E) + t • closedBall (0 : E) 1) := by
      rw [smul_add]
      refine add_subset_add (hP_sub n) ?_
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨(c n)⁻¹ • (t • b), ⟨(c n)⁻¹ • b, ?_, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hc_pos n))]
        have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
        have hinv1 : (c n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hc_ge1 n)
        nlinarith [norm_nonneg b]
      · change t • ((c n)⁻¹ • b) = (c n)⁻¹ • (t • b)
        exact smul_comm t (c n)⁻¹ b
      · change c n • ((c n)⁻¹ • (t • b)) = t • b
        exact smul_inv_smul₀ (hc_pos n).ne' (t • b)
    calc
      volume (P n + t • closedBall (0 : E) 1)
          ≤ volume (c n • ((K₀ : Set E) + t • closedBall (0 : E) 1)) := measure_mono hsub
      _ = ENNReal.ofReal (c n ^ d) * volume ((K₀ : Set E) + t • closedBall (0 : E) 1) := by
            rw [Measure.addHaar_smul, abs_of_pos (pow_pos (hc_pos n) d)]
  have hfin : volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
    (K₀.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
  have htend_hi : Tendsto
      (fun n => ENNReal.ofReal (c n ^ d) * volume ((K₀ : Set E) + t • closedBall (0 : E) 1))
      atTop (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1))) := by
    have hpow : Tendsto (fun n => ENNReal.ofReal (c n ^ d)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => c n ^ d) atTop (𝓝 ((1 : ℝ) ^ d)) := hc_tend.pow d
      rw [one_pow] at h1
      have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
      rwa [ENNReal.ofReal_one] at h2
    simpa using ENNReal.Tendsto.mul_const hpow (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlow hhigh

/-- Right-continuity at `0` of `t ↦ vol(K₀ + t B)^{1/d}` for a convex body with
`0 ∈ interior K₀`. -/
private lemma tendsto_volume_parallel_rpow_right [Nontrivial E]
    (K₀ : ConvexBody E) (h0_int : (0 : E) ∈ interior (K₀ : Set E)) :
    Tendsto
      (fun t : ℝ =>
        (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((volume (K₀ : Set E)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)))) := by
  set d := Module.finrank ℝ E
  set v0 : ℝ := (volume (K₀ : Set E)).toReal
  have hv0_pos : 0 < v0 := by
    refine ENNReal.toReal_pos ?_ K₀.isCompact.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume ⟨0, h0_int⟩).trans_le
      (measure_mono interior_subset)).ne'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0_int
  have hball_r : closedBall (0 : E) (r / 2) ⊆ (K₀ : Set E) := fun x hx =>
    interior_subset (hr_sub (by
      rw [mem_ball, dist_zero_right]
      have hx' : ‖x‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hx
      linarith))
  have hvol_t_tend : Tendsto (fun t : ℝ => volume ((K₀ : Set E) + t • closedBall (0 : E) 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (volume (K₀ : Set E))) := by
    have hlow : ∀ t : ℝ, 0 < t →
        volume (K₀ : Set E) ≤ volume ((K₀ : Set E) + t • closedBall (0 : E) 1) := fun _ _ =>
      measure_mono fun x hx => ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
    have hhigh : ∀ t : ℝ, 0 < t →
        volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≤
          ENNReal.ofReal ((1 + t / (r / 2)) ^ d) * volume (K₀ : Set E) := fun t ht => by
      have hsub : (K₀ : Set E) + t • closedBall (0 : E) 1 ⊆
          (1 + t / (r / 2)) • (K₀ : Set E) := by
        have h1 : t • closedBall (0 : E) 1 ⊆ (t / (r / 2)) • (K₀ : Set E) := by
          rintro _ ⟨b, hb, rfl⟩
          refine ⟨(r / 2) • b, hball_r (by
            rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (half_pos hr_pos)]
            have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
            nlinarith [half_pos hr_pos]), ?_⟩
          change (t / (r / 2)) • ((r / 2) • b) = t • b
          rw [smul_smul, div_mul_cancel₀ t (half_pos hr_pos).ne']
        calc
          (K₀ : Set E) + t • closedBall (0 : E) 1
              ⊆ (1 : ℝ) • (K₀ : Set E) + (t / (r / 2)) • (K₀ : Set E) := by
                rw [one_smul]; exact add_subset_add_left h1
          _ = (1 + t / (r / 2)) • (K₀ : Set E) :=
                (K₀.convex.add_smul zero_le_one (div_nonneg ht.le (half_pos hr_pos).le)).symm
      calc
        volume ((K₀ : Set E) + t • closedBall (0 : E) 1)
            ≤ volume ((1 + t / (r / 2)) • (K₀ : Set E)) := measure_mono hsub
        _ = ENNReal.ofReal ((1 + t / (r / 2)) ^ d) * volume (K₀ : Set E) := by
              rw [Measure.addHaar_smul, abs_of_pos (pow_pos (by positivity) d)]
    have htend_hi : Tendsto
        (fun t : ℝ => ENNReal.ofReal ((1 + t / (r / 2)) ^ d) * volume (K₀ : Set E))
        (𝓝[>] (0 : ℝ)) (𝓝 (volume (K₀ : Set E))) := by
      have h1 : Tendsto (fun t : ℝ => (1 + t / (r / 2)) ^ d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => (1 + t / (r / 2)) ^ d) := by fun_prop
        have h0 : Tendsto (fun t : ℝ => (1 + t / (r / 2)) ^ d) (𝓝[>] (0 : ℝ))
            (𝓝 ((1 + 0 / (r / 2)) ^ d)) :=
          (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h0
      simpa using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 1).comp h1) (Or.inr K₀.isCompact.measure_lt_top.ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
      (eventually_nhdsWithin_of_forall hlow) (eventually_nhdsWithin_of_forall hhigh)
  have hreal := (ENNReal.tendsto_toReal K₀.isCompact.measure_lt_top.ne).comp hvol_t_tend
  exact (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hreal

/-- Deduce an upper bound `minkowskiSurfaceArea K₀ ≤ ENNReal.ofReal H_real` from a uniform upper
bound on the parallel-body Brunn–Minkowski difference quotient. -/
private lemma minkowskiSurfaceArea_le_of_parallel_slope_le [Nontrivial E]
    (K₀ : ConvexBody E) (h0_int : (0 : E) ∈ interior (K₀ : Set E)) {H_real : ℝ}
    (hslope_K : ∀ {t : ℝ}, 0 < t →
      (Module.finrank ℝ E : ℝ) *
        (volume (K₀ : Set E)).toReal ^
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (((volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^
            (1 / (Module.finrank ℝ E : ℝ)) -
          (volume (K₀ : Set E)).toReal ^ (1 / (Module.finrank ℝ E : ℝ))) / t) ≤ H_real) :
    minkowskiSurfaceArea (K₀ : Set E) ≤ ENNReal.ofReal H_real := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos (R := ℝ) (M := E)
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  set v0 : ℝ := (volume (K₀ : Set E)).toReal
  have hv0_pos : 0 < v0 := by
    refine ENNReal.toReal_pos ?_ K₀.isCompact.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume ⟨0, h0_int⟩).trans_le
      (measure_mono interior_subset)).ne'
  let gK : ℝ → ℝ := fun t =>
    (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ))
  have hg0_eq : gK 0 = v0 ^ (1 / (d : ℝ)) := by simp [gK, v0]
  have hgK_tend : Tendsto gK (𝓝[>] (0 : ℝ)) (𝓝 (gK 0)) := by
    rw [hg0_eq]
    exact tendsto_volume_parallel_rpow_right K₀ h0_int
  have hpow_upper : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a ^ d - b ^ d ≤ (d : ℝ) * a ^ (d - 1) * (a - b) := by
    intro a b hb hba
    have hfac : a ^ d - b ^ d = (a - b) * ∑ k ∈ Finset.range d, a ^ k * b ^ (d - 1 - k) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hfac, mul_comm (a - b)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hba)
    have hsum : (d : ℝ) * a ^ (d - 1) = ∑ _k ∈ Finset.range d, a ^ (d - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    calc
      a ^ k * b ^ (d - 1 - k) ≤ a ^ k * a ^ (d - 1 - k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (pow_nonneg (hb.trans hba) _)
      _ = a ^ (d - 1) := by rw [← pow_add, add_tsub_cancel_of_le hk_le]
  have hgK_pow : ∀ t : ℝ,
      gK t ^ d = (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal := fun t => by
    dsimp only [gK]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hd_rpos.ne', Real.rpow_one]
  have hgK0_pos : 0 < gK 0 := by rw [hg0_eq]; exact Real.rpow_pos_of_pos hv0_pos _
  have hquot_le : ∀ {t : ℝ}, 0 < t →
      (volume ((K₀ : Set E) + t • closedBall (0 : E) 1) - volume (K₀ : Set E)) /
          ENNReal.ofReal t ≤
        ENNReal.ofReal ((gK t / gK 0) ^ (d - 1) * H_real) := by
    intro t ht
    have hfin_t : volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
      (K₀.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
    have hfin_0 : volume (K₀ : Set E) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin_t, ← ENNReal.ofReal_toReal hfin_0,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_div_of_pos ht]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg_ge : gK 0 ≤ gK t := by
      have hsub : (K₀ : Set E) ⊆ (K₀ : Set E) + t • closedBall (0 : E) 1 := fun x hx =>
        ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
      rw [hg0_eq]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hfin_t (measure_mono hsub)) (by positivity)
    have h1 := hpow_upper (gK t) (gK 0) hgK0_pos.le hg_ge
    rw [hgK_pow t, hgK_pow 0,
      zero_smul_set (by simp : (closedBall (0 : E) 1).Nonempty), add_zero] at h1
    have h2 : ((volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal - v0) / t ≤
        (gK t / gK 0) ^ (d - 1) *
          ((d : ℝ) * gK 0 ^ (d - 1) * ((gK t - gK 0) / t)) := by
      have hid : (gK t / gK 0) ^ (d - 1) * ((d : ℝ) * gK 0 ^ (d - 1) * ((gK t - gK 0) / t)) =
          (d : ℝ) * gK t ^ (d - 1) * (gK t - gK 0) / t := by
        rw [div_pow]
        have hne : gK 0 ^ (d - 1) ≠ 0 := pow_ne_zero _ hgK0_pos.ne'
        field_simp [hne, ht.ne']
      rw [hid]
      exact div_le_div_of_nonneg_right h1 ht.le
    have hg0_pred : gK 0 ^ (d - 1) = v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
      rw [hg0_eq, ← Real.rpow_natCast, ← Real.rpow_mul hv0_pos.le, one_div_mul_eq_div]
    rw [hg0_pred] at h2
    have hsl : (d : ℝ) * v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * ((gK t - gK 0) / t) ≤ H_real := by
      rw [hg0_eq]; exact hslope_K ht
    exact h2.trans (mul_le_mul_of_nonneg_left hsl (by positivity))
  have htend_rhs : Tendsto
      (fun t : ℝ => ENNReal.ofReal ((gK t / gK 0) ^ (d - 1) * H_real))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal H_real)) := by
    have h1 : Tendsto (fun t : ℝ => (gK t / gK 0) ^ (d - 1) * H_real) (𝓝[>] (0 : ℝ))
        (𝓝 H_real) := by
      have hdiv : Tendsto (fun t : ℝ => gK t / gK 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [div_self hgK0_pos.ne'] using hgK_tend.div_const (gK 0)
      simpa using (hdiv.pow (d - 1)).mul_const H_real
    exact (ENNReal.continuous_ofReal.tendsto H_real).comp h1
  calc
    minkowskiSurfaceArea (K₀ : Set E)
        ≤ Filter.liminf (fun t : ℝ => ENNReal.ofReal ((gK t / gK 0) ^ (d - 1) * H_real))
            (𝓝[>] (0 : ℝ)) := by
          refine liminf_le_liminf ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hquot_le ht
    _ = ENNReal.ofReal H_real := htend_rhs.liminf_eq

/-- **Surface Area Measure Bridge (Schneider §4.2):**
for any full-dimensional convex body `K : ConvexBody E` (`(interior K).Nonempty`) in a nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, the outer
Minkowski surface area `minkowskiSurfaceArea K` coincides with the `(d - 1)`-dimensional Euclidean
Hausdorff measure of `frontier K`:
$$\mathrm{minkowskiSurfaceArea}(K) = \mu\mathcal{H}_{\mathrm{Eucl}}^{d - 1}(\partial K).$$ -/
theorem minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier [Nontrivial E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (μHE[Module.finrank ℝ E - 1] : Measure E) (frontier (K : Set E)) := by
  set d := Module.finrank ℝ E
  by_cases hd1 : d = 1
  · exact minkowskiSurfaceArea_eq_hausdorff_dim_one hd1 K hKint
  have hd2 : 2 ≤ d := by have := Module.finrank_pos (R := ℝ) (M := E); omega
  obtain ⟨x₀, hx₀⟩ := hKint
  let K₀ : ConvexBody E := ⟨(-x₀) +ᵥ (K : Set E), K.convex.vadd (-x₀),
    K.isCompact.vadd (-x₀), K.nonempty.vadd_set⟩
  have h0_int : (0 : E) ∈ interior (K₀ : Set E) := by
    change (0 : E) ∈ interior ((-x₀) +ᵥ (K : Set E))
    have htr : (-x₀) +ᵥ (K : Set E) = Homeomorph.addLeft (-x₀) '' (K : Set E) := by ext x; rfl
    rw [htr, ← (Homeomorph.addLeft (-x₀)).image_interior]
    exact ⟨x₀, hx₀, by simp⟩
  have htr_eq : minkowskiSurfaceArea (K : Set E) = minkowskiSurfaceArea (K₀ : Set E) ∧
      (μHE[d - 1] : Measure E) (frontier (K : Set E)) =
        (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) := by
    refine ⟨(minkowskiSurfaceArea_vadd (-x₀) (K : Set E)).symm, ?_⟩
    change _ = (μHE[d - 1] : Measure E) (frontier ((-x₀) +ᵥ (K : Set E)))
    rw [frontier_vadd_eq, euclideanHausdorffMeasure_vadd]
  rw [htr_eq.1, htr_eq.2]
  have hpoly : ∀ n : ℕ, ∃ (m : ℕ) (u : Fin m → E),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧
      (K₀ : Set E) ⊆ (⋂ i : Fin m, {x : E | ⟪x, u i⟫ ≤ supportFn K₀ (u i)}) ∧
      (⋂ i : Fin m, {x : E | ⟪x, u i⟫ ≤ supportFn K₀ (u i)}) ⊆
        (1 + 1 / ((n : ℝ) + 1)) • (K₀ : Set E) := fun n =>
    exists_circumscribed_hpolytope K₀ h0_int (by positivity)
  choose m u hu_norm hu_inj hK_sub_P hP_sub_K using hpoly
  let P : ℕ → Set E := fun n => ⋂ i : Fin (m n), {x : E | ⟪x, u n i⟫ ≤ supportFn K₀ (u n i)}
  have hP_closed : ∀ n, IsClosed (P n) := fun n =>
    isClosed_iInter fun i => isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hP_comp : ∀ n, IsCompact (P n) := fun n =>
    (K₀.isCompact.smul (1 + 1 / ((n : ℝ) + 1))).of_isClosed_subset (hP_closed n) (hP_sub_K n)
  have hP_conv : ∀ n, Convex ℝ (P n) := fun n => convex_iInter fun i => by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : a * ⟪x, u n i⟫ ≤ a * supportFn K₀ (u n i) := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * ⟪y, u n i⟫ ≤ b * supportFn K₀ (u n i) := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * supportFn K₀ (u n i) + b * supportFn K₀ (u n i) = supportFn K₀ (u n i) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hP_int : ∀ n, (interior (P n)).Nonempty := fun n =>
    ⟨0, interior_mono (hK_sub_P n) h0_int⟩
  let PB : ℕ → ConvexBody E :=
    fun n => ⟨P n, hP_conv n, hP_comp n, (hP_int n).mono interior_subset⟩
  have hP_prop : ∀ n,
      (∀ {t : ℝ}, 0 < t →
        ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier (P n)) ≤
          volume (P n + t • closedBall (0 : E) 1) - volume (P n)) ∧
      minkowskiSurfaceArea (P n) = (μHE[d - 1] : Measure E) (frontier (P n)) := fun n =>
    hpolytope_surfaceArea_eq hd2 (hu_norm n) (hu_inj n) (fun i => supportFn K₀ (u n i))
      (hP_comp n) (hP_int n)
  let c : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n => by dsimp only [c]; positivity
  have hc_ge1 : ∀ n, 1 ≤ c n := fun n => by
    dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h1
  have hvol_sand : ∀ (t : ℝ),
      Tendsto (fun n => volume (P n + t • closedBall (0 : E) 1)) atTop
        (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1))) :=
    tendsto_volume_parallel_of_sandwiched K₀ hc_pos hc_ge1 hc_tend hK_sub_P hP_sub_K
  have hvol_P_tend : Tendsto (fun n => volume (P n)) atTop (𝓝 (volume (K₀ : Set E))) := by
    simpa using hvol_sand 0
  -- Part 1: Lower bound `μHE[d - 1] (frontier K₀) ≤ minkowskiSurfaceArea K₀`.
  have hlower_K : (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) ≤
      minkowskiSurfaceArea (K₀ : Set E) := by
    have hfin_t : ∀ {t : ℝ}, 0 < t →
        ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) ≤
          volume ((K₀ : Set E) + t • closedBall (0 : E) 1) - volume (K₀ : Set E) := by
      intro t ht
      have hle_n : ∀ n, ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) ≤
          volume (P n + t • closedBall (0 : E) 1) - volume (K₀ : Set E) := fun n => by
        have hmono : (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) ≤
            (μHE[d - 1] : Measure E) (frontier (P n)) :=
          euclideanHausdorffMeasure_frontier_mono (d - 1) (K₁ := K₀) (K₂ := PB n) (hK_sub_P n)
        calc
          ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier (K₀ : Set E))
              ≤ ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier (P n)) := by gcongr
          _ ≤ volume (P n + t • closedBall (0 : E) 1) - volume (P n) := (hP_prop n).1 ht
          _ ≤ volume (P n + t • closedBall (0 : E) 1) - volume (K₀ : Set E) :=
                tsub_le_tsub_left (measure_mono (hK_sub_P n)) _
      have htend_sub : Tendsto
          (fun n => volume (P n + t • closedBall (0 : E) 1) - volume (K₀ : Set E))
          atTop (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1) - volume (K₀ : Set E))) :=
        ENNReal.Tendsto.sub (hvol_sand t) tendsto_const_nhds
          (Or.inr K₀.isCompact.measure_lt_top.ne)
      exact ge_of_tendsto htend_sub (Eventually.of_forall hle_n)
    unfold minkowskiSurfaceArea minkowskiFirstDiff
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hfin_t ht
  -- Part 2: Upper bound `minkowskiSurfaceArea K₀ ≤ μHE[d - 1] (frontier K₀)`.
  have hupper_K : minkowskiSurfaceArea (K₀ : Set E) ≤
      (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) := by
    by_cases hH_top : (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) = ⊤
    · rw [hH_top]; exact le_top
    set H_real : ℝ := ((μHE[d - 1] : Measure E) (frontier (K₀ : Set E))).toReal
    have hH_eq : ENNReal.ofReal H_real = (μHE[d - 1] : Measure E) (frontier (K₀ : Set E)) :=
      ENNReal.ofReal_toReal hH_top
    set v0 : ℝ := (volume (K₀ : Set E)).toReal
    have hv0_pos : 0 < v0 := by
      refine ENNReal.toReal_pos ?_ K₀.isCompact.measure_lt_top.ne
      exact ((isOpen_interior.measure_pos volume ⟨0, h0_int⟩).trans_le
        (measure_mono interior_subset)).ne'
    rw [← hH_eq]
    refine minkowskiSurfaceArea_le_of_parallel_slope_le K₀ h0_int fun {t} ht => ?_
    let lhs_n : ℕ → ℝ := fun n =>
      (d : ℝ) * (volume (P n)).toReal ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        (((volume (P n + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ)) -
          (volume (P n)).toReal ^ (1 / (d : ℝ))) / t)
    have hle_n : ∀ n, lhs_n n ≤ c n ^ (d - 1) * H_real := fun n => by
      have hbm := brunnMinkowski_parallel_slope_le_minkowskiSurfaceArea (PB n) (hP_int n) ht
      have hms_eq : minkowskiSurfaceArea (P n) = (μHE[d - 1] : Measure E) (frontier (P n)) :=
        (hP_prop n).2
      have hH_le : (μHE[d - 1] : Measure E) (frontier (P n)) ≤
          ENNReal.ofReal (c n ^ (d - 1) * H_real) := by
        have hmono := euclideanHausdorffMeasure_frontier_mono (d - 1)
          (K₁ := PB n) (K₂ := c n • K₀) (hP_sub_K n)
        have hsmul := euclideanHausdorffMeasure_frontier_smul (d - 1) (hc_pos n) (K₀ : Set E)
        have hcoe : ((c n • K₀ : ConvexBody E) : Set E) = c n • (K₀ : Set E) := rfl
        rw [hcoe, hsmul, ← hH_eq, ← ENNReal.ofReal_mul (pow_nonneg (hc_pos n).le _)] at hmono
        exact hmono
      have hcomp_le : ENNReal.ofReal (lhs_n n) ≤ ENNReal.ofReal (c n ^ (d - 1) * H_real) :=
        hbm.trans (hms_eq ▸ hH_le)
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (hc_pos n).le _)
        ENNReal.toReal_nonneg)).mp hcomp_le
    have hvol_real_0 : Tendsto (fun n => (volume (P n)).toReal) atTop (𝓝 v0) :=
      (ENNReal.tendsto_toReal K₀.isCompact.measure_lt_top.ne).comp hvol_P_tend
    have hvol_real_t : Tendsto (fun n => (volume (P n + t • closedBall (0 : E) 1)).toReal) atTop
        (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal) :=
      (ENNReal.tendsto_toReal
        (K₀.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne).comp
        (hvol_sand t)
    have hlhs_tend : Tendsto lhs_n atTop
        (𝓝 ((d : ℝ) * v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
          (((volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ)) -
            v0 ^ (1 / (d : ℝ))) / t))) := by
      have h1 : Tendsto (fun n => (volume (P n)).toReal ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) atTop
          (𝓝 (v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) :=
        (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hvol_real_0
      have h2 : Tendsto
          (fun n => (volume (P n + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ))) atTop
          (𝓝 ((volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ)))) := by
        have hv_pos : 0 < (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal := by
          have hle : volume (K₀ : Set E) ≤ volume ((K₀ : Set E) + t • closedBall (0 : E) 1) :=
            measure_mono fun x hx => ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
          have hfin : volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
            (K₀.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
          exact lt_of_lt_of_le hv0_pos (ENNReal.toReal_mono hfin hle)
        exact (Real.continuousAt_rpow_const _ _ (Or.inl hv_pos.ne')).tendsto.comp hvol_real_t
      have h3 : Tendsto (fun n => (volume (P n)).toReal ^ (1 / (d : ℝ))) atTop
          (𝓝 (v0 ^ (1 / (d : ℝ)))) :=
        (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hvol_real_0
      exact (tendsto_const_nhds.mul h1).mul ((h2.sub h3).div_const t)
    have hrhs_tend : Tendsto (fun n => c n ^ (d - 1) * H_real) atTop (𝓝 H_real) := by
      simpa using (hc_tend.pow (d - 1)).mul_const H_real
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hle_n)
  exact le_antisymm hupper_K hlower_K

/-! ### 2. Exact Surface Area of the Unit Sphere -/

/-- **Exact `(d - 1)`-Dimensional Euclidean Hausdorff Measure of the Unit Sphere:**
`(μHE[d - 1] : Measure E) (sphere (0 : E) 1) = d * volume (closedBall (0 : E) 1)`. -/
theorem euclideanHausdorffMeasure_sphere_eq [Nontrivial E] :
    (μHE[Module.finrank ℝ E - 1] : Measure E) (sphere (0 : E) 1) =
      (Module.finrank ℝ E : ℝ≥0∞) * volume (closedBall (0 : E) 1) := by
  let B : ConvexBody E := bodyClosedBall (0 : E) zero_le_one
  have hBint : (interior (B : Set E)).Nonempty :=
    ⟨0, by
      rw [coe_bodyClosedBall]
      exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)⟩
  have hfr : frontier (B : Set E) = sphere (0 : E) 1 := by
    rw [coe_bodyClosedBall, frontier_closedBall (0 : E) one_ne_zero]
  have h := minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier B hBint
  rw [hfr, coe_bodyClosedBall, minkowskiSurfaceArea_closedBall 0 zero_lt_one, one_pow,
    ENNReal.ofReal_one, mul_one] at h
  exact h.symm

/-- **Unnormalized Spherical Measure Bridge:**
on `Metric.sphere (0 : E) 1`, `(d - 1)`-dimensional Euclidean Hausdorff measure `μHE[d - 1]`
coincides with Mathlib's polar-coordinate surface measure `(volume : Measure E).toSphere`. -/
theorem euclideanHausdorffMeasure_sphere_eq_toSphere [Nontrivial E] :
    (μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) =
      (volume : Measure E).toSphere := by
  set k := Module.finrank ℝ E - 1
  have htot : (μHE[k] : Measure (sphere (0 : E) 1)) Set.univ =
      (volume : Measure E).toSphere Set.univ := by
    have himg := isometry_subtypeVal.euclideanHausdorffMeasure_image (d := k)
      (Set.univ : Set (sphere (0 : E) 1))
    rw [Set.image_univ, Subtype.range_coe] at himg
    rw [← himg, euclideanHausdorffMeasure_sphere_eq, Measure.toSphere_apply_univ,
      Measure.addHaar_closedBall_eq_addHaar_ball]
  have hpos : (μHE[k] : Measure (sphere (0 : E) 1)) Set.univ ≠ 0 := by
    rw [htot, Measure.toSphere_apply_univ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
  have hlt : (μHE[k] : Measure (sphere (0 : E) 1)) Set.univ ≠ ⊤ := by
    rw [htot]
    exact measure_ne_top _ Set.univ
  have hnorm : ((μHE[k] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μHE[k] : Measure (sphere (0 : E) 1)) = sphereProb (volume : Measure E) :=
    normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb (E := E)
  rw [sphereProb, ← htot] at hnorm
  have hmul := congrArg (fun m : Measure (sphere (0 : E) 1) =>
    ((μHE[k] : Measure (sphere (0 : E) 1)) Set.univ) • m) hnorm
  simp only [smul_smul, ENNReal.mul_inv_cancel hpos hlt, one_smul] at hmul
  exact hmul

end

end ConvexGeom
