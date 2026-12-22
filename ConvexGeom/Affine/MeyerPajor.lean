/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.SantaloPoint
public import ConvexGeom.Volume.BrunnConcavity
public import ConvexGeom.Volume.MonotoneTransport

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Meyer–Pajor Steiner Symmetrization Inequality

This module proves the Meyer–Pajor (1990) inequality asserting that the Santaló Mahler volume
`𝒫*(K)` is nondecreasing under arbitrary-direction Steiner symmetrization `bodySteinerSymmDir`,
using balanced hyperplane shifts, 1D quantile transport (`ConvexGeom.Volume.MonotoneTransport`),
and Brunn–Minkowski on parallel slices.

## Main statements

* `ConvexGeom.santaloMahlerVolume_le_bodySteinerSymmDir`: `𝒫*(K) ≤ 𝒫*(S_u K)`.

## References

* [M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*][meyerpajor1990].
* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 2 & 5.
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 1. Meyer–Pajor (1990) Steiner Symmetrization Inequality -/

section MeyerPajor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `0 ∈ interior (bodySteinerSymmDir hu K)`, then `a₀ < b₀` on the vertical fiber of `K` over
`0 ∈ u⊥`, and EVERY point `t • u` with `a₀ < t < b₀` lies in `interior K`. -/
lemma mem_interior_along_fiber_of_zero_mem_interior_steinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E)
    (h0S : (0 : E) ∈ interior (bodySteinerSymmDir hu K : Set E)) :
    let K' : Set (ℝ × orthoHyperplane u) := orthoSplitProd hu '' (K : Set E)
    steinerLower K' 0 < steinerUpper K' 0 ∧
      ∀ t : ℝ, steinerLower K' 0 < t → t < steinerUpper K' 0 → t • u ∈ interior (K : Set E) := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  let K' : Set (ℝ × H) := Φ '' (K : Set E)
  have hK'c : IsCompact K' := K.isCompact.image (continuous_orthoSplitProd hu)
  have hK'conv : Convex ℝ K' := K.convex.linear_image Φ.toLinearMap
  have h0S' : ((0 : ℝ), (0 : H)) ∈ interior (steinerSymm K') := by
    have himg : (orthoSplitHomeomorph hu) '' (bodySteinerSymmDir hu K : Set E) =
      steinerSymm K' := by
      have h1 : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ := funext (orthoSplitHomeomorph_coe hu)
      rw [h1, coe_bodySteinerSymmDir]
      exact image_steinerSymmDir hu (K : Set E)
    rw [← himg, ← (orthoSplitHomeomorph hu).image_interior]
    exact ⟨0, h0S, by rw [orthoSplitHomeomorph_coe, map_zero]; rfl⟩
  obtain ⟨r₀, hr₀_pos, hballS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0S')
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hboxS : ∀ s : ℝ, ∀ y : H, |s| ≤ r → ‖y‖ ≤ r → (s, y) ∈ steinerSymm K' := fun s y hs hy =>
    hballS (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
      exact max_lt (hs.trans_lt (half_lt_self hr₀_pos)) (hy.trans_lt (half_lt_self hr₀_pos)))
  have hne0 : (steinerFiber K' 0).Nonempty :=
    (hboxS 0 0 (by simp [hr_pos.le]) (by simp [hr_pos.le])).1
  have hlen0 : r ≤ (steinerUpper K' 0 - steinerLower K' 0) / 2 := by
    have h := (hboxS r 0 (by rw [abs_of_pos hr_pos]) (by simp [hr_pos.le])).2
    rwa [abs_of_pos hr_pos] at h
  have hab : steinerLower K' 0 < steinerUpper K' 0 := by linarith
  refine ⟨hab, fun t ht_lo ht_hi => ?_⟩
  -- Prove `(t, 0) ∈ interior K'` by building an explicit box around `(t, 0)` inside `K'`.
  obtain ⟨R₀, hK'R₀⟩ := hK'c.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfib_bdd : ∀ s : ℝ, ∀ y : H, (s, y) ∈ K' → |s| ≤ R := fun s y hsy => by
    have h := hK'R₀ hsy
    rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h
    exact ((le_max_left _ _).trans h).trans (le_max_left _ _)
  set ρ : ℝ := min (t - steinerLower K' 0) (steinerUpper K' 0 - t)
  have hρ_pos : 0 < ρ := lt_min (sub_pos.mpr ht_lo) (sub_pos.mpr ht_hi)
  set η : ℝ := ρ / 4
  set δ : ℝ := min (r / 2) (r * ρ / (8 * (R + |t| + 1)))
  have hη_pos : 0 < η := by positivity
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
  have hball_in : ball ((t, (0 : H)) : ℝ × H) (min η δ) ⊆ K' := by
    rintro ⟨s, y⟩ hsy
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right] at hsy
    have hs_lt : |s - t| < η := (le_max_left _ _).trans_lt (hsy.trans_le (min_le_left _ _))
    have hy_lt : ‖y‖ < δ := (le_max_right _ _).trans_lt (hsy.trans_le (min_le_right _ _))
    have hfib0 := steinerFiber_eq_Icc hK'conv hK'c hne0
    by_cases hy0 : y = 0
    · subst hy0
      have hs_Icc : s ∈ Icc (steinerLower K' 0) (steinerUpper K' 0) := by
        have habs := abs_lt.mp hs_lt
        have h1 : ρ ≤ t - steinerLower K' 0 := min_le_left _ _
        have h2 : ρ ≤ steinerUpper K' 0 - t := min_le_right _ _
        dsimp only [η] at habs
        exact ⟨by linarith, by linarith⟩
      exact show s ∈ steinerFiber K' 0 from hfib0.symm ▸ hs_Icc
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set lam : ℝ := ‖y‖ / r
      have hlam_pos : 0 < lam := div_pos hy_pos hr_pos
      have hlam_lt : lam < 1 / 2 := by
        dsimp only [lam]
        rw [div_lt_iff₀ hr_pos]
        exact hy_lt.trans_le ((min_le_left _ _).trans_eq (by ring))
      set y' : H := (r / ‖y‖) • y
      have hy'_norm : ‖y'‖ = r := by
        dsimp only [y']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hy_pos),
          div_mul_cancel₀ r hy_pos.ne']
      have hne_y' : (steinerFiber K' y').Nonempty :=
        (hboxS 0 y' (by simp [hr_pos.le]) hy'_norm.le).1
      obtain ⟨t', ht'⟩ := hne_y'
      have ht'_R : |t'| ≤ R := hfib_bdd t' y' ht'
      set s' : ℝ := (s - lam * t') / (1 - lam)
      have h1lam_pos : 0 < 1 - lam := by linarith
      have h1lam_ge : (1 / 2 : ℝ) ≤ 1 - lam := by linarith
      have hs'_diff : |s' - t| < ρ := by
        have heq : s' - t = ((s - t) + lam * (t - t')) / (1 - lam) := by
          dsimp only [s']; field_simp [h1lam_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos h1lam_pos]
        have hlam_bd : lam * |t - t'| ≤ ρ / 8 := by
          have hlam_le : lam ≤ ρ / (8 * (R + |t| + 1)) := by
            dsimp only [lam]
            rw [div_le_iff₀ hr_pos]
            calc
              ‖y‖ ≤ δ := hy_lt.le
              _ ≤ r * ρ / (8 * (R + |t| + 1)) := min_le_right _ _
              _ = ρ / (8 * (R + |t| + 1)) * r := by ring
          have htdiff : |t - t'| ≤ R + |t| + 1 := by
            have := abs_sub t t'
            linarith
          calc
            lam * |t - t'| ≤ (ρ / (8 * (R + |t| + 1))) * (R + |t| + 1) :=
              mul_le_mul hlam_le htdiff (abs_nonneg _) (by positivity)
            _ = ρ / 8 := by field_simp [show R + |t| + 1 ≠ 0 by positivity]
        have hnum : |(s - t) + lam * (t - t')| < 3 * ρ / 8 := by
          calc
            |(s - t) + lam * (t - t')| ≤ |s - t| + |lam * (t - t')| := abs_add_le _ _
            _ = |s - t| + lam * |t - t'| := by rw [abs_mul, abs_of_pos hlam_pos]
            _ < η + ρ / 8 := by linarith
            _ = 3 * ρ / 8 := by dsimp only [η]; ring
        rw [div_lt_iff₀ h1lam_pos]
        nlinarith
      have hs'_mem : (s', (0 : H)) ∈ K' := by
        have habs := abs_lt.mp hs'_diff
        have h1 : ρ ≤ t - steinerLower K' 0 := min_le_left _ _
        have h2 : ρ ≤ steinerUpper K' 0 - t := min_le_right _ _
        exact show s' ∈ steinerFiber K' 0 from
          hfib0.symm ▸ (⟨by linarith,
            by linarith⟩ : s' ∈ Icc (steinerLower K' 0) (steinerUpper K' 0))
      have hconv := hK'conv ht' hs'_mem hlam_pos.le h1lam_pos.le (by ring)
      have heq : lam • (t', y') + (1 - lam) • (s', (0 : H)) = (s, y) := by
        apply Prod.ext
        · change lam * t' + (1 - lam) * s' = s
          dsimp only [s']; field_simp [h1lam_pos.ne']; ring
        · change (lam • y' + (1 - lam) • (0 : H) : H) = y
          simp only [smul_zero, add_zero, y', lam, smul_smul]
          rw [show (‖y‖ / r) * (r / ‖y‖) = 1 by field_simp [hr_pos.ne', hy_pos.ne'], one_smul]
      rwa [heq] at hconv
  have hmem_int' : ((t, (0 : H)) : ℝ × H) ∈ interior K' :=
    mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨min η δ, lt_min hη_pos hδ_pos,
      hball_in⟩)
  have hpre_eq : (orthoSplitHomeomorph hu).symm '' interior K' = interior (K : Set E) := by
    rw [(orthoSplitHomeomorph hu).symm.image_interior]
    congr 1
    ext x
    simp only [mem_image, orthoSplitHomeomorph_symm_coe, K']
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ => by rw [← hzx, Φ.symm_apply_apply]; exact hz,
      fun hx => ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩⟩
  rw [← hpre_eq]
  refine ⟨(t, 0), hmem_int', ?_⟩
  rw [orthoSplitHomeomorph_symm_coe, orthoSplitProd_symm_apply]
  simp

/-- **Balanced Half-Volume Shift (Meyer–Pajor IVT Step):**
under the hypotheses of `mem_interior_along_fiber_of_zero_mem_interior_steinerSymmDir`, there
exists `t₀ ∈ Ioo a₀ b₀` such that the positive and negative half-volumes of `(K - t₀ • u)°` across
`u⊥` are equal. -/
lemma exists_balanced_polar_slice_shift
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E)
    (h0S : (0 : E) ∈ interior (bodySteinerSymmDir hu K : Set E)) :
    let K' : Set (ℝ × orthoHyperplane u) := orthoSplitProd hu '' (K : Set E)
    ∃ t₀ : ℝ, steinerLower K' 0 < t₀ ∧ t₀ < steinerUpper K' 0 ∧
      volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K : Set E)) ∩ {y : E | 0 < ⟪y, u⟫}) =
        volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K : Set E)) ∩ {y : E | ⟪y,
          u⟫ < 0}) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  let K' : Set (ℝ × H) := Φ '' (K : Set E)
  have hK'c : IsCompact K' := K.isCompact.image (continuous_orthoSplitProd hu)
  have hfib := mem_interior_along_fiber_of_zero_mem_interior_steinerSymmDir hu K h0S
  set a₀ : ℝ := steinerLower K' 0
  set b₀ : ℝ := steinerUpper K' 0
  have hab : a₀ < b₀ := hfib.1
  have hint_t : ∀ t ∈ Ioo a₀ b₀, t • u ∈ interior (K : Set E) := fun t ht => hfib.2 t ht.1 ht.2
  let P_of : ℝ → Set E := fun t => polarBody ((fun x : E => x - t • u) '' (K : Set E))
  let volPos : ℝ → ℝ := fun t => volume.real (P_of t ∩ {y : E | 0 < ⟪y, u⟫})
  let volNeg : ℝ → ℝ := fun t => volume.real (P_of t ∩ {y : E | ⟪y, u⟫ < 0})
  let D : ℝ → ℝ := fun t => volPos t - volNeg t
  -- Step 1: Continuity of `D = volPos - volNeg` on `Ioo a₀ b₀`.
  let Spos : Set (sphere (0 : E) 1) := {w | 0 < ⟪w.val, u⟫}
  let Sneg : Set (sphere (0 : E) 1) := {w | ⟪w.val, u⟫ < 0}
  have hSpos_m : MeasurableSet Spos :=
    (isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
  have hSneg_m : MeasurableSet Sneg :=
    (isOpen_lt (continuous_subtypeVal.inner continuous_const) continuous_const).measurableSet
  have hcone_half : ∀ (v : E), {y : E | 0 < ⟪y, v⟫} =
      {y : E | ∃ (r : ℝ) (w : sphere (0 : E) 1), 0 < r ∧ w ∈ {w : sphere (0 : E) 1 | 0 < ⟪w.val,
        v⟫} ∧
        y = r • w.val} := fun v => by
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · intro hy
      have hy0 : y ≠ 0 := by intro h; simp [h] at hy
      have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine ⟨‖y‖, ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          inv_mul_cancel₀ hr.ne']⟩, hr, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_pos (inv_pos.mpr hr) hy
    · rintro ⟨r, w, hr, hw, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_pos hr hw
  have hD_cont : ContinuousOn D (Ioo a₀ b₀) := by
    have hpos_eq : Set.EqOn volPos
        (fun t : ℝ => volume.real (closedBall (0 : E) 1) *
          ∫ w in Spos, (supportFn K w.val - t * ⟪u, w.val⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E))) (Ioo a₀ b₀) := fun t ht => by
      dsimp only [volPos]
      rw [hcone_half u, polarBody_cone_volumeReal K (hint_t t ht) hSpos_m]
      simp_rw [inner_smul_left, RCLike.conj_to_real]
    have hneg_eq : Set.EqOn volNeg
        (fun t : ℝ => volume.real (closedBall (0 : E) 1) *
          ∫ w in Sneg, (supportFn K w.val - t * ⟪u, w.val⟫)⁻¹ ^ Module.finrank ℝ E
            ∂(sphereProb (volume : Measure E))) (Ioo a₀ b₀) := fun t ht => by
      have hneg_set : {y : E | ⟪y, u⟫ < 0} = {y : E | 0 < ⟪y, -u⟫} := by
        ext y; simp [inner_neg_right]
      have hSneg_eq : {w : sphere (0 : E) 1 | 0 < ⟪w.val, -u⟫} = Sneg := by
        ext w; simp [Sneg, inner_neg_right]
      dsimp only [volNeg]
      rw [hneg_set, hcone_half (-u), hSneg_eq, polarBody_cone_volumeReal K (hint_t t ht) hSneg_m]
      simp_rw [inner_smul_left, RCLike.conj_to_real]
    exact ((continuousOn_polarBody_cone_volumeReal hu K hint_t).congr hpos_eq).sub
      ((continuousOn_polarBody_cone_volumeReal hu K hint_t).congr hneg_eq)
  -- Step 2: Uniform bound on opposite half-volumes from an interior ball around `c • u`.
  set c : ℝ := (a₀ + b₀) / 2
  have hc_mem : c ∈ Ioo a₀ b₀ := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  obtain ⟨r_c, hr_c_pos, hball_c⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hint_t c hc_mem))
  set r₁ : ℝ := r_c / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_c_pos
  have hcb_c : closedBall (c • u) r₁ ⊆ (K : Set E) :=
    (closedBall_subset_ball (half_lt_self hr_c_pos)).trans hball_c
  set B_opp : ℝ := volume.real (closedBall (0 : E) r₁⁻¹)
  have hne0 : (steinerFiber K' 0).Nonempty := by
    have h0S' : ((0 : ℝ), (0 : H)) ∈ steinerSymm K' :=
      image_steinerSymmDir hu (K : Set E) ▸
        ⟨0, coe_bodySteinerSymmDir hu K ▸ interior_subset h0S, map_zero Φ⟩
    exact h0S'.1
  -- Step 3: Endpoint frontier checks at `b₀ • u` and `a₀ • u` + cylinder blow-up in `±u`.
  have hb_fr : b₀ • u ∈ frontier (K : Set E) := by
    have hb_mem : b₀ • u ∈ (K : Set E) := by
      have hbK' : (b₀, (0 : H)) ∈ K' := (isCompact_steinerFiber hK'c 0).sSup_mem hne0
      rcases hbK' with ⟨x, hxK, hxp⟩
      have hx_eq : x = b₀ • u := by
        have := congrArg Φ.symm hxp
        rw [Φ.symm_apply_apply] at this; dsimp only [Φ] at this
        rw [orthoSplitProd_symm_apply] at this; simpa using this
      rwa [← hx_eq]
    refine ⟨K.isClosed.closure_eq.symm ▸ hb_mem, fun hb_int => ?_⟩
    obtain ⟨δ, hδ_pos, hball_b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb_int)
    have hmem' : (b₀ + δ / 2) • u ∈ (K : Set E) := hball_b (by
      rw [mem_ball, dist_eq_norm,
        show (b₀ + δ / 2) • u - b₀ • u = (δ / 2) • u by rw [add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos), hu, mul_one]
      exact half_lt_self hδ_pos)
    have hfib_mem : b₀ + δ / 2 ∈ steinerFiber K' 0 := by
      refine ⟨(b₀ + δ / 2) • u, hmem', ?_⟩
      ext
      · simp [Φ, orthoSplitProd_apply, hu]
      · simp [Φ, orthoSplitProd_apply, hu]
    have hle : b₀ + δ / 2 ≤ b₀ := le_csSup (isCompact_steinerFiber hK'c 0).bddAbove hfib_mem
    linarith
  have ha_fr : a₀ • u ∈ frontier (K : Set E) := by
    have ha_mem : a₀ • u ∈ (K : Set E) := by
      have haK' : (a₀, (0 : H)) ∈ K' := (isCompact_steinerFiber hK'c 0).sInf_mem hne0
      rcases haK' with ⟨x, hxK, hxp⟩
      have hx_eq : x = a₀ • u := by
        have := congrArg Φ.symm hxp
        rw [Φ.symm_apply_apply] at this; dsimp only [Φ] at this
        rw [orthoSplitProd_symm_apply] at this; simpa using this
      rwa [← hx_eq]
    refine ⟨K.isClosed.closure_eq.symm ▸ ha_mem, fun ha_int => ?_⟩
    obtain ⟨δ, hδ_pos, hball_a⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int)
    have hmem' : (a₀ - δ / 2) • u ∈ (K : Set E) := hball_a (by
      rw [mem_ball, dist_eq_norm,
        show (a₀ - δ / 2) • u - a₀ • u = (-(δ / 2)) • u by rw [sub_smul, neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ_pos), hu, mul_one]
      exact half_lt_self hδ_pos)
    have hfib_mem : a₀ - δ / 2 ∈ steinerFiber K' 0 := by
      refine ⟨(a₀ - δ / 2) • u, hmem', ?_⟩
      ext
      · simp [Φ, orthoSplitProd_apply, hu]
      · simp [Φ, orthoSplitProd_apply, hu]
    have hge : a₀ ≤ a₀ - δ / 2 := csInf_le (isCompact_steinerFiber hK'c 0).bddBelow hfib_mem
    linarith
  obtain ⟨t₂, ht₂_cb, ht₂_ge⟩ :=
    exists_polar_halfVol_ge_of_dir hu K hc_mem hr₁_pos hcb_c hint_t hb_fr (B := B_opp)
      measureReal_nonneg
  have ht₂_mem : t₂ ∈ Ioo a₀ b₀ := ⟨hc_mem.1.trans ht₂_cb.1, ht₂_cb.2⟩
  have hDt₂ : 0 ≤ D t₂ := by
    have hneg_le : volNeg t₂ ≤ B_opp := by
      have hcb_neg : closedBall ((-c) • (-u)) r₁ ⊆ (K : Set E) := by
        simpa [neg_smul, smul_neg] using hcb_c
      have hle := polarBody_half_le_closedBall_of_ball_subset hr₁_pos hcb_neg (t :=
        -t₂) (by linarith [ht₂_cb.1])
      simpa [volNeg, P_of, neg_smul, smul_neg, inner_neg_right] using hle
    dsimp only [D, volPos, P_of] at ht₂_ge ⊢
    linarith
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hint_neg : ∀ s ∈ Ioo (-b₀) (-a₀), s • (-u) ∈ interior (K : Set E) := fun s hs => by
    rw [smul_neg, ← neg_smul]
    exact hint_t (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨s₁, hs₁_ca, hs₁_ge⟩ :=
    exists_polar_halfVol_ge_of_dir hnu K (a := -b₀) (b := -a₀) (c := -c)
      ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩ hr₁_pos
      (by simpa [neg_smul, smul_neg] using hcb_c) hint_neg
      (by simpa [neg_smul, smul_neg] using ha_fr) (B := B_opp) measureReal_nonneg
  set t₁ : ℝ := -s₁
  have ht₁_mem : t₁ ∈ Ioo a₀ b₀ := ⟨by dsimp only [t₁]; linarith [hs₁_ca.2],
    by dsimp only [t₁]; linarith [hs₁_ca.1, hc_mem.2]⟩
  have hDt₁ : D t₁ ≤ 0 := by
    have hpos_le : volPos t₁ ≤ B_opp :=
      polarBody_half_le_closedBall_of_ball_subset hr₁_pos hcb_c (by
        dsimp only [t₁]
        linarith [hs₁_ca.1])
    have hneg_ge : B_opp + 1 ≤ volNeg t₁ := by
      simpa [volNeg, P_of, t₁, neg_smul, smul_neg, inner_neg_right] using hs₁_ge
    dsimp only [D]; linarith
  -- Step 4: Apply the Intermediate Value Theorem to `D` on `[min t₁ t₂, max t₁ t₂] ⊆ Ioo a₀ b₀`.
  rcases le_total t₁ t₂ with h12 | h21
  · have hsub : Icc t₁ t₂ ⊆ Ioo a₀ b₀ :=
      fun t ht => ⟨ht₁_mem.1.trans_le ht.1, ht.2.trans_lt ht₂_mem.2⟩
    obtain ⟨t₀, ht₀_Icc, hDt₀⟩ := intermediate_value_Icc h12 (hD_cont.mono hsub) ⟨hDt₁, hDt₂⟩
    exact ⟨t₀, (hsub ht₀_Icc).1, (hsub ht₀_Icc).2, sub_eq_zero.mp hDt₀⟩
  · have hsub : Icc t₂ t₁ ⊆ Ioo a₀ b₀ :=
      fun t ht => ⟨ht₂_mem.1.trans_le ht.1, ht.2.trans_lt ht₁_mem.2⟩
    obtain ⟨t₀, ht₀_Icc, hDt₀⟩ := intermediate_value_Icc' h21 (hD_cont.mono hsub) ⟨hDt₁, hDt₂⟩
    exact ⟨t₀, (hsub ht₀_Icc).1, (hsub ht₀_Icc).2, sub_eq_zero.mp hDt₀⟩


/-- Helper: `1 ≤ 2 * λ^λ * (1 - λ)^(1 - λ)` for all `λ ∈ (0, 1)`. -/
lemma one_le_two_mul_rpow_self {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 ≤ 2 * (lam ^ lam * (1 - lam) ^ (1 - lam)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr h1
  have hlog1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * lam) by positivity)
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - lam)) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero h0.ne'] at hlog1
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero h1lam.ne'] at hlog2
  have hm1 : lam * -(Real.log 2 + Real.log lam) ≤ lam * ((2 * lam)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left (by simpa [one_div] using hlog1) h0.le
  have hm2 : (1 - lam) * -(Real.log 2 + Real.log (1 - lam)) ≤ (1 - lam) * ((2 * (1 - lam))⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left (by simpa [one_div] using hlog2) h1lam.le
  have hr1 : lam * ((2 * lam)⁻¹ - 1) = 1 / 2 - lam := by field_simp [h0.ne']
  have hr2 : (1 - lam) * ((2 * (1 - lam))⁻¹ - 1) = 1 / 2 - (1 - lam) := by
    field_simp [h1lam.ne']
  rw [hr1] at hm1
  rw [hr2] at hm2
  have hsum : 0 ≤ Real.log 2 + (Real.log lam * lam + Real.log (1 - lam) * (1 - lam)) := by linarith
  have hexp := Real.exp_le_exp.mpr hsum
  rw [Real.exp_zero, Real.exp_add, Real.exp_log two_pos, Real.exp_add,
    ← Real.rpow_def_of_pos h0, ← Real.rpow_def_of_pos h1lam] at hexp
  exact hexp

/-- If `K` is reflection-symmetric across `u⊥`, then `K` admits a Santaló point lying on `u⊥`. -/
lemma exists_santaloPoint_orth [Nontrivial E]
    {u : E} (hu : ‖u‖ = 1) (KS : ConvexBody E) (hKS_ne : (interior (KS : Set E)).Nonempty)
    (hrefl : reflectBody hu KS = KS) :
    ∃ z₀ ∈ interior (KS : Set E), ⟪z₀, u⟫ = 0 ∧
      mahlerVolumeAt (volume : Measure E) (KS : Set E) z₀ =
        santaloMahlerVolume (volume : Measure E) (KS : Set E) := by
  obtain ⟨zS, hzS_int, hzS_min⟩ := exists_santaloPoint KS hKS_ne
  set z₀ : E := (1 / 2 : ℝ) • zS + (1 / 2 : ℝ) • reflectHyperplane hu zS
  have hz₀_orth : ⟪z₀, u⟫ = 0 := by
    simp only [z₀, inner_add_left, inner_smul_left, RCLike.conj_to_real, reflectHyperplane_apply,
      inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    ring
  have hzS_refl_int : reflectHyperplane hu zS ∈ interior (KS : Set E) := by
    have himg : (reflectHyperplane hu).toHomeomorph '' (KS : Set E) = (KS : Set E) := by
      have h1 : (reflectBody hu KS : Set E) = (KS : Set E) := congrArg SetLike.coe hrefl
      simpa [coe_reflectBody] using h1
    have hmem :
        reflectHyperplane hu zS ∈ (reflectHyperplane hu).toHomeomorph '' interior (KS : Set E) :=
      ⟨zS, hzS_int, rfl⟩
    rwa [(reflectHyperplane hu).toHomeomorph.image_interior, himg] at hmem
  have hz₀_int : z₀ ∈ interior (KS : Set E) :=
    KS.convex.interior hzS_int hzS_refl_int (by norm_num) (by norm_num) (by norm_num)
  have hpol_refl : polarVolAt KS (reflectHyperplane hu zS) = polarVolAt KS zS := by
    have hpre : polarBody ((fun x : E => x - reflectHyperplane hu zS) '' (KS : Set E)) =
        (reflectHyperplane hu) ⁻¹' polarBody ((fun x : E => x - zS) '' (KS : Set E)) := by
      have hKS_img : ∀ x : E, x ∈ (KS : Set E) ↔ reflectHyperplane hu x ∈ (KS : Set E) :=
        fun x => by
          have h1 : (reflectBody hu KS : Set E) = (KS : Set E) := congrArg SetLike.coe hrefl
          constructor
          · intro hx; rw [← h1, coe_reflectBody]; exact ⟨x, hx, rfl⟩
          · intro hrx
            have : reflectHyperplane hu (reflectHyperplane hu x) ∈ (KS : Set E) := by
              rw [← h1, coe_reflectBody]; exact ⟨reflectHyperplane hu x, hrx, rfl⟩
            rwa [reflectHyperplane_involutive] at this
      ext y
      simp only [mem_polarBody, mem_image, mem_preimage, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor
      · intro h x hx
        have h1 := h (reflectHyperplane hu x) ((hKS_img x).mp hx)
        rwa [← map_sub, inner_reflectHyperplane] at h1
      · intro h x hx
        have h1 := h (reflectHyperplane hu x) ((hKS_img x).mp hx)
        rwa [← inner_reflectHyperplane, map_sub, reflectHyperplane_involutive] at h1
    rw [polarVolAt, polarVolAt, Measure.real, Measure.real, hpre,
      (reflectHyperplane hu).measurePreserving.measure_preimage
        (isClosed_polarBody _).measurableSet.nullMeasurableSet]
  have hz₀_pol_le : polarVolAt KS z₀ ≤ polarVolAt KS zS := by
    have hconv := (convexOn_polarVolAt KS).2 hzS_int hzS_refl_int
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, hpol_refl] at hconv
    linarith
  refine ⟨z₀, hz₀_int, hz₀_orth,
    le_antisymm ?_ (santaloMahlerVolume_le_mahlerVolumeAt volume hz₀_int)⟩
  rw [← hzS_min]
  have hvol_eq : ∀ z : E, volume ((fun x : E => x - z) '' (KS : Set E)) = volume (KS : Set E) :=
    fun z => by
      have hpre : (fun x : E => x - z) '' (KS : Set E) = (fun x : E => z + x) ⁻¹' (KS : Set E) := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
          fun hy => ⟨z + y, hy, by abel⟩⟩
      rw [hpre, measure_preimage_add]
  unfold mahlerVolumeAt mahlerVolume
  rw [hvol_eq z₀, hvol_eq zS]
  refine mul_le_mul' le_rfl ?_
  have hfin0 : volume (polarBody ((fun x : E => x - z₀) '' (KS : Set E))) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior
      (zero_mem_interior_translate_neg hz₀_int)).measure_lt_top.ne
  have hfinS : volume (polarBody ((fun x : E => x - zS) '' (KS : Set E))) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior
      (zero_mem_interior_translate_neg hzS_int)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin0, ← ENNReal.ofReal_toReal hfinS]
  exact ENNReal.ofReal_le_ofReal hz₀_pol_le

/-- Fubini formula expressing the measure of the positive half-space `{p ∈ Q | 0 < p.1}` of a
compact set `Q ⊆ ℝ × H` as the Lebesgue integral of its slice volumes over `(0, ∞)`. -/
lemma lintegral_Ioi_slice_eq_volume_pos_halfspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Set (ℝ × H)} (hQc : IsCompact Q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (volume.real (slice Q t)) =
      volume (Q ∩ {p : ℝ × H | 0 < p.1}) := by
  have hm_set : MeasurableSet (Q ∩ {p : ℝ × H | 0 < p.1}) :=
    hQc.isClosed.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm_set]
  have hfib : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (Q ∩ {p : ℝ × H | 0 < p.1})) =
      (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (volume.real (slice Q s))) t := fun t => by
    by_cases ht : 0 < t
    · rw [indicator_of_mem ht]
      have hpre : Prod.mk t ⁻¹' (Q ∩ {p : ℝ × H | 0 < p.1}) = slice Q t := by
        ext y; simp [slice, ht]
      rw [hpre, Measure.real, ENNReal.ofReal_toReal (isCompact_slice hQc t).measure_lt_top.ne]
    · rw [indicator_of_notMem ht]
      have hpre : Prod.mk t ⁻¹' (Q ∩ {p : ℝ × H | 0 < p.1}) = ∅ := by ext y; simp [ht]
      rw [hpre, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator measurableSet_Ioi]

/-- Slice-volume regularity for a compact convex set `P ⊆ ℝ × H` containing `(0, 0)` in its
interior: positive extent `M = sSup (Prod.fst '' P)`, uniform bound, measurability, strict
positivity and Brunn-concavity continuity on `Ioo 0 M`, and Fubini half-volume identity. -/
lemma convex_prod_posSlice_properties {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Set (ℝ × H)} (hPc : IsCompact P) (hPconv : Convex ℝ P)
    (h0P : ((0 : ℝ), (0 : H)) ∈ interior P) :
    let f : ℝ → ℝ := fun s => volume.real {y : H | (s, y) ∈ P}
    let M : ℝ := sSup (Prod.fst '' P)
    0 < M ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ f s ∧ f s ≤ C) ∧ Measurable f ∧
      (∀ s ∈ Ioo 0 M, 0 < f s) ∧ ContinuousOn f (Ioo 0 M) ∧
      ∫ t in Ioo 0 M, f t = volume.real (P ∩ {p : ℝ × H | 0 < p.1}) := by
  let sliceP : ℝ → Set H := fun s => {y : H | (s, y) ∈ P}
  let f : ℝ → ℝ := fun s => volume.real (sliceP s)
  set M : ℝ := sSup (Prod.fst '' P)
  obtain ⟨RP, hPR⟩ := hPc.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
  set C_H : ℝ := volume.real (closedBall (0 : H) (max RP 1))
  have hsliceP_sub : ∀ s : ℝ, sliceP s ⊆ closedBall (0 : H) (max RP 1) := fun s y hy => by
    have h1 := hPR hy
    rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
    exact mem_closedBall_zero_iff.mpr (((le_max_right _ _).trans h1).trans (le_max_left _ _))
  have hsliceP_compact : ∀ s : ℝ, IsCompact (sliceP s) := fun s =>
    (isCompact_closedBall (0 : H) (max RP 1)).of_isClosed_subset
      (hPc.isClosed.preimage (continuous_const.prodMk continuous_id)) (hsliceP_sub s)
  have hf_bdd : ∀ s : ℝ, 0 ≤ f s ∧ f s ≤ C_H := fun s =>
    ⟨measureReal_nonneg,
      measureReal_mono (hsliceP_sub s) (isCompact_closedBall _ _).measure_lt_top.ne⟩
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (ν := (volume : Measure H)) hPc.isClosed.measurableSet)
  obtain ⟨δ₀, hδ₀_pos, hball0P⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0P)
  have hM_pos : 0 < M := by
    have hmem : δ₀ / 2 ∈ Prod.fst '' P :=
      ⟨(δ₀ / 2, 0), hball0P (by
        rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ₀_pos), norm_zero]
        exact max_lt (half_lt_self hδ₀_pos) hδ₀_pos), rfl⟩
    exact (half_pos hδ₀_pos).trans_le (le_csSup (hPc.image continuous_fst).bddAbove hmem)
  have hf_pos : ∀ s ∈ Ioo 0 M, 0 < f s := fun s hs => by
    have hex : ∃ s₁ ∈ Prod.fst '' P, s < s₁ :=
      exists_lt_of_lt_csSup ⟨0, ⟨(0, 0), interior_subset h0P, rfl⟩⟩ hs.2
    rcases hex with ⟨s₁, ⟨⟨t₁, y₁⟩, hp₁, ht₁⟩, hs_lt⟩
    dsimp only at ht₁; subst t₁
    have hs₁_pos : 0 < s₁ := hs.1.trans hs_lt
    set lam : ℝ := s / s₁
    have hlam0 : 0 < lam := div_pos hs.1 hs₁_pos
    have hlam1 : lam < 1 := (div_lt_one hs₁_pos).mpr hs_lt
    have hball_sub : ball (lam • y₁) ((1 - lam) * (δ₀ / 2)) ⊆ sliceP s := fun w hw => by
      set z : H := (1 - lam)⁻¹ • (w - lam • y₁)
      have hz_lt : ‖z‖ < δ₀ / 2 := by
        dsimp only [z]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr hlam1))]
        rw [mem_ball, dist_eq_norm] at hw
        exact (inv_mul_lt_iff₀ (sub_pos.mpr hlam1)).mpr (by linarith)
      have h0z : ((0 : ℝ), z) ∈ P := hball0P (by
        rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, abs_zero]
        exact max_lt hδ₀_pos (hz_lt.trans (half_lt_self hδ₀_pos)))
      have hcomb := hPconv h0z hp₁ (sub_pos.mpr hlam1).le hlam0.le (by ring)
      have heq : (1 - lam) • ((0 : ℝ), z) + lam • (s₁, y₁) = (s, w) := by
        apply Prod.ext
        · change (1 - lam) * 0 + lam * s₁ = s
          dsimp only [lam]; field_simp [hs₁_pos.ne']; ring
        · change (1 - lam) • z + lam • y₁ = w
          dsimp only [z]
          rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hlam1).ne', one_smul, sub_add_cancel]
      rwa [heq] at hcomb
    have hpos_ball : 0 < volume.real (ball (lam • y₁) ((1 - lam) * (δ₀ / 2))) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨isOpen_ball.measure_pos volume
          ⟨_, mem_ball_self (mul_pos (sub_pos.mpr hlam1) (half_pos hδ₀_pos))⟩,
        (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
    exact hpos_ball.trans_le (measureReal_mono hball_sub (hsliceP_compact s).measure_lt_top.ne)
  set m : ℕ := Module.finrank ℝ H
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hf_concave : ConcaveOn ℝ (Ioo 0 M) (fun s : ℝ => f s ^ ((1 : ℝ) / (m : ℝ))) := by
    refine ⟨convex_Ioo 0 M, fun s₁ hs₁ s₂ hs₂ a b ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hne1 : (sliceP s₁).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have : f s₁ = 0 := by simp [f, hemp]
      linarith [hf_pos s₁ hs₁]
    have hne2 : (sliceP s₂).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have : f s₂ = 0 := by simp [f, hemp]
      linarith [hf_pos s₂ hs₂]
    have hsub_add : a • sliceP s₁ + b • sliceP s₂ ⊆ sliceP (a * s₁ + b * s₂) := by
      rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      change (a * s₁ + b * s₂, a • y₁ + b • y₂) ∈ P
      simpa [Prod.smul_mk, Prod.mk_add_mk] using hPconv hy₁ hy₂ ha hb hab
    have hbm := (brunn_minkowski_compact (E := H) ((hsliceP_compact s₁).smul a)
      (hne1.smul_set) ((hsliceP_compact s₂).smul b) (hne2.smul_set)).trans
      (ENNReal.rpow_le_rpow (measure_mono hsub_add) (by positivity))
    rw [addHaar_smul_rpow_inv_finrank volume ha (sliceP s₁),
      addHaar_smul_rpow_inv_finrank volume hb (sliceP s₂)] at hbm
    have hconv_enn : ∀ s : ℝ, volume (sliceP s) ^ ((1 : ℝ) / (m : ℝ)) =
        ENNReal.ofReal (f s ^ ((1 : ℝ) / (m : ℝ))) := fun s => by
      rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
        Measure.real, ENNReal.ofReal_toReal (hsliceP_compact s).measure_lt_top.ne]
    rw [hconv_enn s₁, hconv_enn s₂, hconv_enn _, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbm
    simpa [smul_eq_mul] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbm
  have hf_cont : ContinuousOn f (Ioo 0 M) := by
    have hcont_rpow : ContinuousOn (fun s : ℝ => f s ^ ((1 : ℝ) / (m : ℝ))) (Ioo 0 M) := by
      simpa using (hf_concave.neg.continuousOn isOpen_Ioo).neg
    refine (hcont_rpow.pow m).congr fun s _ => ?_
    dsimp only [Pi.pow_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_bdd s).1, one_div_mul_cancel hm_rpos.ne',
      Real.rpow_one]
  have hf_int : ∫ t in Ioo 0 M, f t = volume.real (P ∩ {p : ℝ × H | 0 < p.1}) := by
    have hvol_enn : volume (P ∩ {p : ℝ × H | 0 < p.1}) = ∫⁻ t in Ioo 0 M, ENNReal.ofReal (f t) := by
      rw [← lintegral_Ioi_slice_eq_volume_pos_halfspace hPc]
      change ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) = _
      have hzero_gt : ∀ t : ℝ, M < t → ENNReal.ofReal (f t) = 0 := fun t ht => by
        have hemp : sliceP t = ∅ := by
          ext y; simp only [sliceP, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hp
          linarith [le_csSup (hPc.image continuous_fst).bddAbove ⟨(t, y), hp, rfl⟩]
        simp [f, hemp]
      have hsplit : Ioi (0 : ℝ) = Ioo 0 M ∪ {M} ∪ Ioi M := by
        ext t; simp only [mem_union, mem_Ioi, mem_Ioo, mem_singleton_iff]
        constructor
        · intro ht
          rcases lt_trichotomy t M with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨ht, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hgt
        · rintro ((⟨h1, _⟩ | rfl) | hgt)
          · exact h1
          · exact hM_pos
          · exact hM_pos.trans hgt
      rw [hsplit]
      have h1 : ∫⁻ t in (Ioo 0 M ∪ {M}) ∪ Ioi M, ENNReal.ofReal (f t) =
          ∫⁻ t in Ioo 0 M ∪ {M}, ENNReal.ofReal (f t) := by
        rw [lintegral_union measurableSet_Ioi (by
          rw [Set.disjoint_left]; rintro t (⟨_, h2⟩ | rfl) hgt <;> linarith [mem_Ioi.mp hgt])]
        rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => hzero_gt t ht, lintegral_zero,
          add_zero]
      rw [h1, lintegral_union (measurableSet_singleton M) (by
        rw [Set.disjoint_left]; intro t ht htm; simp only [mem_singleton_iff] at htm;
        linarith [ht.2]),
        lintegral_singleton, Real.volume_singleton, mul_zero, add_zero]
    have hint_f : IntegrableOn f (Ioo 0 M) volume :=
      (integrableOn_const (C := C_H) (by simp : volume (Ioo 0 M) ≠ ⊤)).mono'
        hf_meas.aestronglyMeasurable (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd t).1]; exact (hf_bdd t).2)
    rw [Measure.real, hvol_enn,
      ← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun t => (hf_bdd t).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t _ => (hf_bdd t).1)]
  exact ⟨hM_pos, ⟨C_H, measureReal_nonneg, hf_bdd⟩, hf_meas, hf_pos, hf_cont, hf_int⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Meyer–Pajor Geometric Slice Inclusion:** for `s₁, s₂ > 0`, `λ = s₂ / (s₁ + s₂)`, and harmonic
mean `τ = 2 s₁ s₂ / (s₁ + s₂)` , the weighted Minkowski combination of the `s₁` -slice and `(-s₂)`
-slice
of `(K₁ - t₀ • u)°` lies inside the `τ`-slice of `(S_u K₁)°`. -/
lemma meyer_pajor_slice_subset {u : E} (hu : ‖u‖ = 1) (K₁ : ConvexBody E) (t₀ : ℝ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    let Φ := orthoSplitProd hu
    let K₀ : Set E := (fun x : E => x - t₀ • u) '' (K₁ : Set E)
    let lam : ℝ := s₂ / (s₁ + s₂)
    let τ : ℝ := 2 * s₁ * s₂ / (s₁ + s₂)
    lam • {y : orthoHyperplane u | (s₁, y) ∈ Φ '' polarBody K₀} +
      (1 - lam) • {y : orthoHyperplane u | (-s₂, y) ∈ Φ '' polarBody K₀} ⊆
        {y : orthoHyperplane u | (τ, y) ∈ Φ '' polarBody (bodySteinerSymmDir hu K₁ : Set E)} := by
  intro Φ K₀ lam τ
  have hsum : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  have hlam0 : 0 < lam := div_pos hs₂ hsum
  have hlam1 : lam < 1 := (div_lt_one hsum).mpr (by linarith)
  have h1lam : 1 - lam = s₁ / (s₁ + s₂) := by dsimp only [lam]; field_simp [hsum.ne']; ring
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  rcases hy₁ with ⟨z₁, hz₁, hz₁_eq⟩
  rcases hy₂ with ⟨z₂, hz₂, hz₂_eq⟩
  refine ⟨Φ.symm (τ, lam • y₁ + (1 - lam) • y₂), ?_, Φ.apply_symm_apply _⟩
  intro x hxKS₁
  let K₁' : Set (ℝ × orthoHyperplane u) := Φ '' (K₁ : Set E)
  have hK₁'c : IsCompact K₁' := K₁.isCompact.image (continuous_orthoSplitProd hu)
  have hxS' : Φ x ∈ steinerSymm K₁' :=
    image_steinerSymmDir hu (K₁ : Set E) ▸ ⟨x, coe_bodySteinerSymmDir hu K₁ ▸ hxKS₁, rfl⟩
  set t : ℝ := (Φ x).1
  set w : orthoHyperplane u := (Φ x).2
  have hne_w : (steinerFiber K₁' w).Nonempty := hxS'.1
  set a : ℝ := steinerLower K₁' w
  set b : ℝ := steinerUpper K₁' w
  rcases (isCompact_steinerFiber hK₁'c w).sInf_mem hne_w with ⟨xa, hxaK₁, hxa_eq⟩
  rcases (isCompact_steinerFiber hK₁'c w).sSup_mem hne_w with ⟨xb, hxbK₁, hxb_eq⟩
  have hshift_Φ : ∀ {z : E} {r : ℝ}, Φ z = (r, w) → Φ (z - t₀ • u) = (r - t₀, w) := by
    intro z r hzeq
    rw [map_sub, hzeq]
    apply Prod.ext
    · dsimp only [Φ]; rw [orthoSplitProd_apply]
      simp only [Prod.fst_sub, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    · apply Subtype.ext
      dsimp only [Φ]; rw [orthoSplitProd_apply]
      simp only [Prod.snd_sub, AddSubgroupClass.coe_sub, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, sub_zero]
  have h1 : (b - t₀) * s₁ + ⟪w, y₁⟫ ≤ 1 := by
    have hpol := hz₁ (xb - t₀ • u) ⟨xb, hxbK₁, rfl⟩
    rw [orthoSplitProd_inner hu (xb - t₀ • u) z₁, hshift_Φ hxb_eq, hz₁_eq] at hpol
    exact hpol
  have h2 : (t₀ - a) * s₂ + ⟪w, y₂⟫ ≤ 1 := by
    have hpol := hz₂ (xa - t₀ • u) ⟨xa, hxaK₁, rfl⟩
    rw [orthoSplitProd_inner hu (xa - t₀ • u) z₂, hshift_Φ hxa_eq, hz₂_eq] at hpol
    change (a - t₀) * (-s₂) + ⟪w, y₂⟫ ≤ 1 at hpol
    linarith
  have hcomb : ((b - a) / 2) * τ + ⟪w, lam • y₁ + (1 - lam) • y₂⟫ ≤ 1 := by
    have hm1 : lam * ((b - t₀) * s₁ + ⟪w, y₁⟫) ≤ lam := by nlinarith
    have hm2 : (1 - lam) * ((t₀ - a) * s₂ + ⟪w, y₂⟫) ≤ 1 - lam := by nlinarith
    have hlam_s1 : lam * s₁ = τ / 2 := by dsimp only [lam, τ]; field_simp [hsum.ne']
    have h1lam_s2 : (1 - lam) * s₂ = τ / 2 := by rw [h1lam]; dsimp only [τ]; field_simp [hsum.ne']
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have halg : lam * ((b - t₀) * s₁) + (1 - lam) * ((t₀ - a) * s₂) = ((b - a) / 2) * τ := by
      calc
        lam * ((b - t₀) * s₁) + (1 - lam) * ((t₀ - a) * s₂)
          = (b - t₀) * (lam * s₁) + (t₀ - a) * ((1 - lam) * s₂) := by ring
        _ = (b - t₀) * (τ / 2) + (t₀ - a) * (τ / 2) := by rw [hlam_s1, h1lam_s2]
        _ = ((b - a) / 2) * τ := by ring
    linarith
  rw [orthoSplitProd_inner hu x (Φ.symm (τ, lam • y₁ + (1 - lam) • y₂)), Φ.apply_symm_apply]
  have ht_le : t ≤ (b - a) / 2 := (le_abs_self t).trans hxS'.2
  linarith [mul_le_mul_of_nonneg_right ht_le hτ_pos.le]

/-- For positive quantile functions `s₁, s₂` on `(0, V)` with derivatives `1 / f(s₁ r)` and
`1 / g(s₂ r)`, the harmonic-mean transport `τ(r) = 2 s₁(r) s₂(r) / (s₁(r) + s₂(r))` has positive
derivative `τ'(r)` and is strictly increasing on `(0, V)`. -/
lemma harmonicTransport_hasDerivAt_and_strictMono
    {s₁ s₂ f g : ℝ → ℝ} {V : ℝ}
    (hs₁_pos : ∀ r ∈ Ioo 0 V, 0 < s₁ r)
    (hs₂_pos : ∀ r ∈ Ioo 0 V, 0 < s₂ r)
    (hf_pos : ∀ r ∈ Ioo 0 V, 0 < f (s₁ r))
    (hg_pos : ∀ r ∈ Ioo 0 V, 0 < g (s₂ r))
    (hs₁_deriv : ∀ r ∈ Ioo 0 V, HasDerivAt s₁ (f (s₁ r))⁻¹ r)
    (hs₂_deriv : ∀ r ∈ Ioo 0 V, HasDerivAt s₂ (g (s₂ r))⁻¹ r) :
    let τ : ℝ → ℝ := fun r => 2 * s₁ r * s₂ r / (s₁ r + s₂ r)
    let τ' : ℝ → ℝ := fun r =>
      2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
        (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹)
    (∀ r ∈ Ioo 0 V, HasDerivAt τ (τ' r) r) ∧
      (∀ r ∈ Ioo 0 V, 0 < τ' r) ∧
      StrictMonoOn τ (Ioo 0 V) := by
  intro τ τ'
  have hτ_deriv : ∀ r ∈ Ioo 0 V, HasDerivAt τ (τ' r) r := fun r hr => by
    have hsum : 0 < s₁ r + s₂ r := add_pos (hs₁_pos r hr) (hs₂_pos r hr)
    have hnum : HasDerivAt (fun x => 2 * s₁ x * s₂ x)
        (2 * (f (s₁ r))⁻¹ * s₂ r + 2 * s₁ r * (g (s₂ r))⁻¹) r :=
      ((hs₁_deriv r hr).const_mul 2).mul (hs₂_deriv r hr)
    have hden : HasDerivAt (fun x => s₁ x + s₂ x) ((f (s₁ r))⁻¹ + (g (s₂ r))⁻¹) r :=
      (hs₁_deriv r hr).add (hs₂_deriv r hr)
    convert hnum.div hden hsum.ne' using 1
    dsimp only [τ']; field_simp [hsum.ne']; ring
  have hτ'_pos : ∀ r ∈ Ioo 0 V, 0 < τ' r := fun r hr => by
    have hs1 : 0 < s₁ r := hs₁_pos r hr
    have hs2 : 0 < s₂ r := hs₂_pos r hr
    have hf1 : 0 < f (s₁ r) := hf_pos r hr
    have hg2 : 0 < g (s₂ r) := hg_pos r hr
    dsimp only [τ']; positivity
  have hτ_mono : StrictMonoOn τ (Ioo 0 V) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 V)
      (fun r hr => (hτ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by
        rw [isOpen_Ioo.interior_eq] at hr
        rw [(hτ_deriv r hr).deriv]
        exact hτ'_pos r hr)
  exact ⟨hτ_deriv, hτ'_pos, hτ_mono⟩

/-- Real-valued multiplicative Brunn–Minkowski bound for a convex combination of compact sets
contained in a third compact set. -/
lemma brunn_minkowski_slice_real_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {A B C : Set H} {lam : ℝ}
    (hAc : IsCompact A) (hBc : IsCompact B) (hCc : IsCompact C)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsub : lam • A + (1 - lam) • B ⊆ C) :
    (volume.real A) ^ lam * (volume.real B) ^ (1 - lam) ≤ volume.real C := by
  have hbm := brunn_minkowski_mul_compact (E := H) hAc hBc (t := 1 - lam)
    (sub_pos.mpr hlam1) (by linarith)
  rw [show (1 : ℝ) - (1 - lam) = lam by ring] at hbm
  have hbm' := hbm.trans (measure_mono hsub)
  have hfin1 : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  have hfin2 : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  have hfin3 : volume C ≠ ⊤ := hCc.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
    ← ENNReal.ofReal_toReal hfin3,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hlam0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hlam1).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hbm'
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbm'

/-- Pointwise AM–GM and entropy lower bound used in the Meyer–Pajor transport inequality:
`(a ^ lam * b ^ (1 - lam))⁻¹ ≤ 2 * (lam ^ 2 * a⁻¹ + (1 - lam) ^ 2 * b⁻¹)` for `a, b > 0`
and `lam ∈ (0, 1)`. -/
lemma harmonicTransport_deriv_ge_inv_geomMean
    {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (a ^ lam * b ^ (1 - lam))⁻¹ ≤ 2 * (lam ^ 2 * a⁻¹ + (1 - lam) ^ 2 * b⁻¹) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hlam0.le (sub_pos.mpr hlam1).le
    (by positivity : (0 : ℝ) ≤ lam * a⁻¹)
    (by positivity : (0 : ℝ) ≤ (1 - lam) * b⁻¹) (by ring)
  rw [Real.mul_rpow hlam0.le (inv_nonneg.mpr ha.le),
    Real.mul_rpow (sub_pos.mpr hlam1).le (inv_nonneg.mpr hb.le),
    Real.inv_rpow ha.le, Real.inv_rpow hb.le] at hgm
  have h2lam := one_le_two_mul_rpow_self hlam0 hlam1
  have hinv_nn : 0 ≤ (a ^ lam)⁻¹ * (b ^ (1 - lam))⁻¹ := by positivity
  calc
    (a ^ lam * b ^ (1 - lam))⁻¹
      = 1 * ((a ^ lam)⁻¹ * (b ^ (1 - lam))⁻¹) := by rw [mul_inv, one_mul]
    _ ≤ (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) *
          ((a ^ lam)⁻¹ * (b ^ (1 - lam))⁻¹) :=
        mul_le_mul_of_nonneg_right h2lam hinv_nn
    _ = 2 * ((lam ^ lam * (a ^ lam)⁻¹) *
          ((1 - lam) ^ (1 - lam) * (b ^ (1 - lam))⁻¹)) := by ring
    _ ≤ 2 * (lam * (lam * a⁻¹) + (1 - lam) * ((1 - lam) * b⁻¹)) :=
        mul_le_mul_of_nonneg_left hgm (by norm_num)
    _ = 2 * (lam ^ 2 * a⁻¹ + (1 - lam) ^ 2 * b⁻¹) := by ring

/-- Halfspace volumes of `P = Φ '' polarBody K₀` and its reflection `swapH '' P` match the
positive and negative halfspace volumes of `polarBody K₀` across `u⊥`. -/
private lemma volume_real_orthoSplitProd_halfspaces
    {u : E} (hu : ‖u‖ = 1) {K₀ : Set E} (h0K₀ : (0 : E) ∈ interior K₀) :
    let H := orthoHyperplane u
    let Φ := orthoSplitProd hu
    let P : Set (ℝ × H) := Φ '' polarBody K₀
    let swapH : ℝ × H ≃ₜ ℝ × H := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
    volume.real (P ∩ {p : ℝ × H | 0 < p.1}) =
        volume.real (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}) ∧
      volume.real ((swapH '' P) ∩ {p : ℝ × H | 0 < p.1}) =
        volume.real (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0}) := by
  intro H Φ P swapH
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × H)) :=
    measurePreserving_orthoSplitProd hu
  have hPc : IsCompact P :=
    (isCompact_polarBody_of_zero_mem_interior h0K₀).image (continuous_orthoSplitProd hu)
  have hPneg_c : IsCompact (swapH '' P) := hPc.image swapH.continuous
  have hmp_swap : MeasurePreserving (swapH : ℝ × H → ℝ × H)
      (volume : Measure (ℝ × H)) (volume : Measure (ℝ × H)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure H))
  constructor
  · have hset_eq : polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫} = Φ ⁻¹' (P ∩ {p : ℝ × H | 0 < p.1}) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, P, mem_image]
      constructor
      · rintro ⟨hy, hyu⟩
        exact ⟨⟨y, hy, rfl⟩, by dsimp only [Φ]; rw [orthoSplitProd_apply]; exact hyu⟩
      · rintro ⟨⟨z, hz, hzy⟩, hyu⟩
        refine ⟨Φ.injective hzy ▸ hz, ?_⟩
        dsimp only [Φ] at hyu; rw [orthoSplitProd_apply] at hyu; exact hyu
    have hm_set : MeasurableSet (P ∩ {p : ℝ × H | 0 < p.1}) :=
      hPc.isClosed.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
    rw [Measure.real, Measure.real, hset_eq, hmp.measure_preimage hm_set.nullMeasurableSet]
  · have hswap_app : ∀ p : ℝ × H, swapH p = (-p.1, p.2) := fun _ => rfl
    have hpre1 : swapH ⁻¹' ((swapH '' P) ∩ {p : ℝ × H | 0 < p.1}) =
        P ∩ {p : ℝ × H | p.1 < 0} := by
      ext ⟨s, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq, hswap_app,
        Left.neg_pos_iff]
      exact ⟨fun ⟨⟨p, hp, hpeq⟩, hs⟩ => ⟨by
          have h1 := Prod.mk.inj hpeq
          have : p = (s, y) := Prod.ext (by linarith [h1.1]) h1.2
          rwa [← this], hs⟩,
        fun ⟨hp, hs⟩ => ⟨⟨(s, y), hp, rfl⟩, hs⟩⟩
    have hset_eq : polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0} = Φ ⁻¹' (P ∩ {p : ℝ × H | p.1 < 0}) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, P, mem_image]
      constructor
      · rintro ⟨hy, hyu⟩
        exact ⟨⟨y, hy, rfl⟩, by dsimp only [Φ]; rw [orthoSplitProd_apply]; exact hyu⟩
      · rintro ⟨⟨z, hz, hzy⟩, hyu⟩
        refine ⟨Φ.injective hzy ▸ hz, ?_⟩
        dsimp only [Φ] at hyu; rw [orthoSplitProd_apply] at hyu; exact hyu
    have hm_pneg : MeasurableSet ((swapH '' P) ∩ {p : ℝ × H | 0 < p.1}) :=
      hPneg_c.isClosed.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
    have hm_neg : MeasurableSet (P ∩ {p : ℝ × H | p.1 < 0}) :=
      hPc.isClosed.measurableSet.inter (isOpen_lt continuous_fst continuous_const).measurableSet
    rw [Measure.real, Measure.real, ← hmp_swap.measure_preimage hm_pneg.nullMeasurableSet, hpre1,
      hset_eq, hmp.measure_preimage hm_neg.nullMeasurableSet]

/-- If `polarBody K₀` has equal positive and negative halfspace volumes across `u⊥`, then its
total volume is twice the positive halfspace volume. -/
private lemma volume_polarBody_eq_two_mul_pos_halfspace
    {u : E} (hu : ‖u‖ = 1) {K₀ : Set E} (h0K₀ : (0 : E) ∈ interior K₀)
    (hbal : volume.real (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}) =
      volume.real (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0})) :
    volume (polarBody K₀) =
      ENNReal.ofReal (2 * volume.real (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫})) := by
  have hhyper_zero : volume ({y : E | ⟪y, u⟫ = 0}) = 0 := by
    have heq : {y : E | ⟪y, u⟫ = 0} = (orthoHyperplane u : Set E) := by
      ext y; exact mem_orthoHyperplane_iff.symm
    have hne_top : orthoHyperplane u ≠ ⊤ := by
      intro htop
      have := mem_orthoHyperplane_iff.mp (htop.symm ▸ Submodule.mem_top : u ∈ orthoHyperplane u)
      rw [real_inner_self_eq_norm_sq, hu, one_pow] at this
      exact one_ne_zero this
    rw [heq]; exact Measure.addHaar_submodule volume _ hne_top
  have hpart : polarBody K₀ =
      (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}) ∪ (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0}) ∪
        (polarBody K₀ ∩ {y : E | ⟪y, u⟫ = 0}) := by
    ext y; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hy
      rcases lt_trichotomy ⟪y, u⟫ 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hy, hlt⟩)
      · exact Or.inr ⟨hy, heq⟩
      · exact Or.inl (Or.inl ⟨hy, hgt⟩)
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  have hm_neg : MeasurableSet (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0}) :=
    (isClosed_polarBody K₀).measurableSet.inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hm_eq0 : MeasurableSet (polarBody K₀ ∩ {y : E | ⟪y, u⟫ = 0}) :=
    (isClosed_polarBody K₀).measurableSet.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hdisj1 : Disjoint (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫})
      (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0}) := by
    rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; simp only [mem_ofPred_eq] at h1 h2; linarith
  have hdisj2 : Disjoint ((polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}) ∪
      (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0})) (polarBody K₀ ∩ {y : E | ⟪y, u⟫ = 0}) := by
    rw [Set.disjoint_left]; rintro y (⟨_, h1⟩ | ⟨_, h1⟩) ⟨_, h2⟩ <;>
      (simp only [mem_ofPred_eq] at h1 h2; linarith)
  conv_lhs => rw [hpart]
  rw [measure_union hdisj2 hm_eq0, measure_mono_null inter_subset_right hhyper_zero,
    add_zero, measure_union hdisj1 hm_neg]
  have hfinP : volume (polarBody K₀) ≠ ⊤ :=
    (isCompact_polarBody_of_zero_mem_interior h0K₀).measure_lt_top.ne
  have hfin1 : volume (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinP)).ne
  have hfin2 : volume (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0}) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinP)).ne
  rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
  change ENNReal.ofReal (volume.real (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫})) +
    ENNReal.ofReal (volume.real (polarBody K₀ ∩ {y : E | ⟪y, u⟫ < 0})) =
    ENNReal.ofReal (2 * volume.real (polarBody K₀ ∩ {y : E | 0 < ⟪y, u⟫}))
  rw [← hbal, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, two_mul]

/-- By reflection symmetry of the Steiner symmetral `S_u K₁`, twice the positive halfspace
volume of `(S_u K₁)°` is at most its total volume. -/
private lemma two_mul_pos_halfspace_le_volume_polarBody_steinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (K₁ : ConvexBody E)
    (h0S₁ : (0 : E) ∈ interior (bodySteinerSymmDir hu K₁ : Set E)) :
    let H := orthoHyperplane u
    let Q : Set (ℝ × H) := orthoSplitProd hu '' polarBody (bodySteinerSymmDir hu K₁ : Set E)
    2 * volume (Q ∩ {p : ℝ × H | 0 < p.1}) ≤
      volume (polarBody (bodySteinerSymmDir hu K₁ : Set E)) := by
  intro H Q
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  let Φ := orthoSplitProd hu
  have hmp : MeasurePreserving Φ (volume : Measure E) (volume : Measure (ℝ × H)) :=
    measurePreserving_orthoSplitProd hu
  have hQc : IsCompact Q :=
    (isCompact_polarBody_of_zero_mem_interior h0S₁).image (continuous_orthoSplitProd hu)
  let swapH : ℝ × H ≃ₜ ℝ × H := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
  have hmp_swap : MeasurePreserving (swapH : ℝ × H → ℝ × H)
      (volume : Measure (ℝ × H)) (volume : Measure (ℝ × H)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure H))
  have hQ_sym : ∀ s : ℝ, ∀ y : H, (-s, y) ∈ Q ↔ (s, y) ∈ Q := fun s y => by
    have hKS₁_refl : (reflectBody hu KS₁ : Set E) = (KS₁ : Set E) :=
      congrArg SetLike.coe (reflectBody_bodySteinerSymmDir hu K₁)
    have hpol_refl' : ∀ z : E, z ∈ polarBody (KS₁ : Set E) ↔
        reflectHyperplane hu z ∈ polarBody (KS₁ : Set E) := fun z => by
      constructor
      · intro hz x hx
        have hrx : reflectHyperplane hu x ∈ (KS₁ : Set E) := by
          rw [← hKS₁_refl, coe_reflectBody]; exact ⟨x, hx, rfl⟩
        rw [← inner_reflectHyperplane]; exact hz _ hrx
      · intro hrz x hx
        have hrx : reflectHyperplane hu x ∈ (KS₁ : Set E) := by
          rw [← hKS₁_refl, coe_reflectBody]; exact ⟨x, hx, rfl⟩
        have := hrz (reflectHyperplane hu x) hrx
        rwa [inner_reflectHyperplane, reflectHyperplane_involutive] at this
    constructor
    · rintro ⟨z, hz, hzp⟩
      refine ⟨reflectHyperplane hu z, (hpol_refl' z).mp hz, ?_⟩
      rw [orthoSplitProd_reflectHyperplane, hzp]; simp
    · rintro ⟨z, hz, hzp⟩
      refine ⟨reflectHyperplane hu z, (hpol_refl' z).mp hz, ?_⟩
      rw [orthoSplitProd_reflectHyperplane, hzp]
  have hQ_neg_eq : volume (Q ∩ {p : ℝ × H | p.1 < 0}) = volume (Q ∩ {p : ℝ × H | 0 < p.1}) := by
    have hpre : swapH ⁻¹' (Q ∩ {p : ℝ × H | 0 < p.1}) = Q ∩ {p : ℝ × H | p.1 < 0} := by
      ext ⟨s, y⟩; simp [swapH, hQ_sym]
    have hm_pos : MeasurableSet (Q ∩ {p : ℝ × H | 0 < p.1}) :=
      hQc.isClosed.measurableSet.inter (isOpen_lt continuous_const continuous_fst).measurableSet
    rw [← hpre, hmp_swap.measure_preimage hm_pos.nullMeasurableSet]
  have hdisj : Disjoint (Q ∩ {p : ℝ × H | 0 < p.1}) (Q ∩ {p : ℝ × H | p.1 < 0}) := by
    rw [Set.disjoint_left]; rintro p ⟨_, h1⟩ ⟨_, h2⟩; simp only [mem_ofPred_eq] at h1 h2; linarith
  have hm_neg : MeasurableSet (Q ∩ {p : ℝ × H | p.1 < 0}) :=
    hQc.isClosed.measurableSet.inter (isOpen_lt continuous_fst continuous_const).measurableSet
  have hpreQ : Φ ⁻¹' Q = polarBody (KS₁ : Set E) := Set.preimage_image_eq _ Φ.injective
  calc
    2 * volume (Q ∩ {p : ℝ × H | 0 < p.1})
      = volume (Q ∩ {p : ℝ × H | 0 < p.1}) + volume (Q ∩ {p : ℝ × H | p.1 < 0}) := by
          rw [hQ_neg_eq, two_mul]
    _ = volume ((Q ∩ {p : ℝ × H | 0 < p.1}) ∪ (Q ∩ {p : ℝ × H | p.1 < 0})) :=
          (measure_union hdisj hm_neg).symm
    _ ≤ volume Q := measure_mono (union_subset inter_subset_left inter_subset_left)
    _ = volume (polarBody (KS₁ : Set E)) := by
          rw [← hpreQ, hmp.measure_preimage hQc.isClosed.measurableSet.nullMeasurableSet]

/-- **Meyer–Pajor Polar Volume Inequality (Balanced Shift):** given `t₀ • u ∈ interior K₁` whose
shifted polar `K₀°` has equal positive and negative half-volumes across `u⊥`, and
`0 ∈ interior (S_u K₁)`, we have `volume (K₀°) ≤ volume ((S_u K₁)°)`. -/
lemma meyer_pajor_polar_volume_le
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E)
    (K₁ : ConvexBody E) {t₀ : ℝ}
    (ht₀_int : t₀ • u ∈ interior (K₁ : Set E))
    (h0S₁ : (0 : E) ∈ interior (bodySteinerSymmDir hu K₁ : Set E))
    (hbal : volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) ∩
        {y : E | 0 < ⟪y, u⟫}) =
      volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) ∩
        {y : E | ⟪y, u⟫ < 0})) :
    volume (polarBody ((fun x : E => x - t₀ • u) '' (K₁ : Set E))) ≤
      volume (polarBody (bodySteinerSymmDir hu K₁ : Set E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let H := orthoHyperplane u
  have hH_dim : Module.finrank ℝ H = Module.finrank ℝ E - 1 := by
    have hsplit := (orthoSplitProd hu).finrank_eq
    rw [Module.finrank_prod, Module.finrank_self] at hsplit
    change Module.finrank ℝ E = 1 + Module.finrank ℝ H at hsplit
    omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (R := ℝ) (M := H) (by omega)
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  let K₀ : Set E := (fun x : E => x - t₀ • u) '' (K₁ : Set E)
  have h0K₀ : (0 : E) ∈ interior K₀ := zero_mem_interior_translate_neg ht₀_int
  let Φ := orthoSplitProd hu
  let P : Set (ℝ × H) := Φ '' polarBody K₀
  let Q : Set (ℝ × H) := Φ '' polarBody (KS₁ : Set E)
  have hPc : IsCompact P :=
    (isCompact_polarBody_of_zero_mem_interior h0K₀).image (continuous_orthoSplitProd hu)
  have hPconv : Convex ℝ P := (convex_polarBody K₀).linear_image Φ.toLinearMap
  have hQc : IsCompact Q :=
    (isCompact_polarBody_of_zero_mem_interior h0S₁).image (continuous_orthoSplitProd hu)
  have h0P : ((0 : ℝ), (0 : H)) ∈ interior P := by
    have hK₀_bdd : Bornology.IsBounded K₀ := by
      obtain ⟨R, hR⟩ := K₁.isBounded.subset_closedBall (0 : E)
      rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
      refine ⟨R + ‖t₀ • u‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff]
      linarith [norm_sub_le x (t₀ • u), mem_closedBall_zero_iff.mp (hR hx)]
    have h0pol : (0 : E) ∈ interior (polarBody K₀) :=
      zero_mem_interior_polarBody_of_isBounded hK₀_bdd
    have h1 : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ := funext (orthoSplitHomeomorph_coe hu)
    have himg : Φ '' interior (polarBody K₀) = interior P := by
      change Φ '' interior (polarBody K₀) = interior (Φ '' polarBody K₀)
      rw [← h1]; exact (orthoSplitHomeomorph hu).image_interior (polarBody K₀)
    rw [← himg]; exact ⟨0, h0pol, map_zero Φ⟩
  -- Apply `convex_prod_posSlice_properties` once to `P` and once to its reflection `Pneg`.
  let swapH : ℝ × H ≃ₜ ℝ × H := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
  let swapL : ℝ × H →ₗ[ℝ] ℝ × H := LinearMap.prod (-LinearMap.fst ℝ ℝ H) (LinearMap.snd ℝ ℝ H)
  have hswap_eq : (swapH : ℝ × H → ℝ × H) = swapL := by ext ⟨s, y⟩ <;> rfl
  let Pneg : Set (ℝ × H) := swapH '' P
  have hPneg_c : IsCompact Pneg := hPc.image swapH.continuous
  have hPneg_conv : Convex ℝ Pneg := by
    rw [show Pneg = swapL '' P by rw [← hswap_eq]]; exact hPconv.linear_image swapL
  have h0Pneg : ((0 : ℝ), (0 : H)) ∈ interior Pneg := by
    rw [show Pneg = swapH '' P from rfl, ← swapH.image_interior]
    exact ⟨(0, 0), h0P, by simp [swapH]⟩
  let sliceP : ℝ → Set H := fun s => {y : H | (s, y) ∈ P}
  let sliceQ : ℝ → Set H := fun s => {y : H | (s, y) ∈ Q}
  let f : ℝ → ℝ := fun s => volume.real (sliceP s)
  let g : ℝ → ℝ := fun s => volume.real (sliceP (-s))
  let h : ℝ → ℝ := fun τ => volume.real (sliceQ τ)
  have hsliceP_compact : ∀ s : ℝ, IsCompact (sliceP s) := fun s => isCompact_slice hPc s
  have hslice_neg : ∀ s : ℝ, {y : H | (s, y) ∈ Pneg} = sliceP (-s) := fun s => by
    ext y
    simp only [mem_ofPred_eq, Pneg, mem_image, sliceP]
    constructor
    · rintro ⟨⟨t, z⟩, hp, htz⟩
      have h1 : -t = s ∧ z = y := Prod.mk.inj htz
      simpa [← h1.1, ← h1.2] using hp
    · intro hp; exact ⟨(-s, y), hp, by simp [swapH]⟩
  obtain ⟨hM_f_pos, ⟨C_f, _, hf_bdd⟩, hf_meas, hf_pos, hf_cont, hPos_int⟩ :=
    convex_prod_posSlice_properties hPc hPconv h0P
  obtain ⟨hM_g_pos, ⟨C_g, _, hg_bdd'⟩, hg_meas', hg_pos', hg_cont', hNeg_int'⟩ :=
    convex_prod_posSlice_properties hPneg_c hPneg_conv h0Pneg
  have hg_eq_fn : (fun s : ℝ => volume.real {y : H | (s, y) ∈ Pneg}) = g :=
    funext fun s => by dsimp only [g]; rw [hslice_neg s]
  rw [hg_eq_fn] at hg_bdd' hg_meas' hg_pos' hg_cont' hNeg_int'
  set M_f : ℝ := sSup (Prod.fst '' P)
  set M_g : ℝ := sSup (Prod.fst '' Pneg)
  obtain ⟨hP_pos_vol, hPneg_pos_vol⟩ := volume_real_orthoSplitProd_halfspaces hu h0K₀
  set V2 : ℝ := ∫ t in Ioo 0 M_f, f t
  have hVg_eq : ∫ t in Ioo 0 M_g, g t = V2 := by
    rw [hNeg_int', hPneg_pos_vol, ← hbal, ← hP_pos_vol, ← hPos_int]
  -- Extract quantile inverses `s₁` (for `f`) and `s₂` (for `g`) on `Ioo 0 V2`.
  obtain ⟨_, s₁, hs₁_mem, _, hs₁_deriv⟩ :=
    exists_cdf_quantile_inverse hM_f_pos hf_meas hf_bdd hf_cont hf_pos
  obtain ⟨_, s₂, hs₂_mem, _, hs₂_deriv⟩ :=
    exists_cdf_quantile_inverse hM_g_pos hg_meas' hg_bdd' hg_cont' hg_pos'
  rw [hVg_eq] at hs₂_mem hs₂_deriv
  -- Harmonic-mean transport `τ(r) = 2 * s₁(r) * s₂(r) / (s₁(r) + s₂(r))` and its derivative `τ'`.
  let τ : ℝ → ℝ := fun r => 2 * s₁ r * s₂ r / (s₁ r + s₂ r)
  let τ' : ℝ → ℝ := fun r =>
    2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
      (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹)
  obtain ⟨hτ_deriv, hτ'_pos, hτ_mono⟩ := harmonicTransport_hasDerivAt_and_strictMono
    (f := f) (g := g)
    (fun r hr => (hs₁_mem r hr).1) (fun r hr => (hs₂_mem r hr).1)
    (fun r hr => hf_pos _ (hs₁_mem r hr)) (fun r hr => hg_pos' _ (hs₂_mem r hr))
    hs₁_deriv hs₂_deriv
  -- Pointwise inequality `1 ≤ τ'(r) * h(τ(r))` via slice inclusion + Brunn–Minkowski + AM–GM.
  have hkey_pt : ∀ r ∈ Ioo 0 V2, 1 ≤ τ' r * h (τ r) := fun r hr => by
    have hs1 : 0 < s₁ r := (hs₁_mem r hr).1
    have hs2 : 0 < s₂ r := (hs₂_mem r hr).1
    have hsum : 0 < s₁ r + s₂ r := add_pos hs1 hs2
    set lam : ℝ := s₂ r / (s₁ r + s₂ r)
    have hlam0 : 0 < lam := div_pos hs2 hsum
    have hlam1 : lam < 1 := (div_lt_one hsum).mpr (by linarith)
    have h1lam : 1 - lam = s₁ r / (s₁ r + s₂ r) := by dsimp only [lam]; field_simp [hsum.ne']; ring
    have hslice_sub : lam • sliceP (s₁ r) + (1 - lam) • sliceP (-s₂ r) ⊆ sliceQ (τ r) :=
      meyer_pajor_slice_subset hu K₁ t₀ hs1 hs2
    have hf1_pos : 0 < f (s₁ r) := hf_pos _ (hs₁_mem r hr)
    have hg2_pos : 0 < g (s₂ r) := hg_pos' _ (hs₂_mem r hr)
    have hbm_real : f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam) ≤ h (τ r) :=
      brunn_minkowski_slice_real_le (hsliceP_compact (s₁ r)) (hsliceP_compact (-s₂ r))
        (isCompact_slice hQc (τ r)) hlam0 hlam1 hslice_sub
    have hderiv_lb : (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam))⁻¹ ≤ τ' r := by
      have h1 := harmonicTransport_deriv_ge_inv_geomMean hf1_pos hg2_pos hlam0 hlam1
      rwa [show 2 * (lam ^ 2 * (f (s₁ r))⁻¹ + (1 - lam) ^ 2 * (g (s₂ r))⁻¹) = τ' r by
        dsimp only [τ']; rw [← h1lam]] at h1
    have hprod_pos : 0 < f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam) := by positivity
    calc
      (1 : ℝ) = (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam))⁻¹ *
        (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam)) :=
        (inv_mul_cancel₀ hprod_pos.ne').symm
      _ ≤ τ' r * h (τ r) := mul_le_mul hderiv_lb hbm_real hprod_pos.le (hτ'_pos r hr).le
  -- 1D change of variables gives `V2 ≤ volume (Q ∩ {p.1 > 0})`, then double both sides.
  have hcov_ineq : ENNReal.ofReal V2 ≤ volume (Q ∩ {p : ℝ × H | 0 < p.1}) := by
    have hhalf_Q : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (h t) = volume (Q ∩ {p : ℝ × H | 0 < p.1}) :=
      lintegral_Ioi_slice_eq_volume_pos_halfspace hQc
    have himg_sub : τ '' Ioo 0 V2 ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨r, hr, rfl⟩
      have hs1 : 0 < s₁ r := (hs₁_mem r hr).1
      have hs2 : 0 < s₂ r := (hs₂_mem r hr).1
      change 0 < τ r; dsimp only [τ]; positivity
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun r hr => (hτ_deriv r hr).hasDerivWithinAt) hτ_mono.injOn
      (fun t : ℝ => ENNReal.ofReal (h t))
    calc
      ENNReal.ofReal V2 = ∫⁻ _r in Ioo 0 V2, (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
      _ ≤ ∫⁻ r in Ioo 0 V2, ENNReal.ofReal |τ' r| * ENNReal.ofReal (h (τ r)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
          rw [abs_of_pos (hτ'_pos r hr), ← ENNReal.ofReal_mul (hτ'_pos r hr).le,
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hkey_pt r hr)
      _ = ∫⁻ t in τ '' Ioo 0 V2, ENNReal.ofReal (h t) := hcov.symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) := lintegral_mono_set himg_sub
      _ = volume (Q ∩ {p : ℝ × H | 0 < p.1}) := hhalf_Q
  have hvol_P_eq : volume (polarBody K₀) = ENNReal.ofReal (2 * V2) := by
    rw [volume_polarBody_eq_two_mul_pos_halfspace hu h0K₀ hbal, ← hP_pos_vol, ← hPos_int]
  have hvol_Q_ge : 2 * volume (Q ∩ {p : ℝ × H | 0 < p.1}) ≤ volume (polarBody (KS₁ : Set E)) :=
    two_mul_pos_halfspace_le_volume_polarBody_steinerSymmDir hu K₁ h0S₁
  calc
    volume (polarBody K₀) = ENNReal.ofReal (2 * V2) := hvol_P_eq
    _ = 2 * ENNReal.ofReal V2 := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ 2 * volume (Q ∩ {p : ℝ × H | 0 < p.1}) := by gcongr
    _ ≤ volume (polarBody (KS₁ : Set E)) := hvol_Q_ge

/-- For a convex body `K` with nonempty interior in dimension `d ≥ 2`, there exist an orthogonal
shift `z₀ ∈ u⊥` (the Santaló point of `S_u K`) and a height `t₀ : ℝ` such that, setting
`K₁ = K + {-z₀}` and `KS₁ = S_u K₁`, `KS₁ = S_u K + {-z₀}`, `0 ∈ interior KS₁`,
`t₀ • u ∈ interior K₁`, the polar `(K₁ - t₀ • u)°` is balanced across `u⊥`,
`𝒫*(K₁) = 𝒫*(K)`, `ℳ(KS₁) = 𝒫*(S_u K)`, and `volume (K₁ - t₀ • u) = volume KS₁`. -/
lemma steinerSymmDir_santalo_shift
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    ∃ (z₀ : E) (t₀ : ℝ),
      ⟪z₀, u⟫ = 0 ∧
      let K₁ : ConvexBody E := K + bodySingleton (-z₀)
      let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
      KS₁ = bodySteinerSymmDir hu K + bodySingleton (-z₀) ∧
      (0 : E) ∈ interior (KS₁ : Set E) ∧
      santaloMahlerVolume (volume : Measure E) (K₁ : Set E) =
        santaloMahlerVolume (volume : Measure E) (K : Set E) ∧
      mahlerVolume (volume : Measure E) (KS₁ : Set E) =
        santaloMahlerVolume (volume : Measure E) (bodySteinerSymmDir hu K : Set E) ∧
      t₀ • u ∈ interior (K₁ : Set E) ∧
      volume ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) = volume (KS₁ : Set E) ∧
      volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) ∩
          {y : E | 0 < ⟪y, u⟫}) =
        volume.real (polarBody ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) ∩
          {y : E | ⟪y, u⟫ < 0}) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let KS : ConvexBody E := bodySteinerSymmDir hu K
  have hKS_ne : (interior (KS : Set E)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvol0 : volume (KS : Set E) = 0 := by
      have hfr : (KS : Set E) = frontier (KS : Set E) := by
        rw [frontier, KS.isClosed.closure_eq, hemp, sdiff_empty]
      rw [hfr]; exact KS.convex.addHaar_frontier volume
    have hvol_pos : 0 < volume (K : Set E) :=
      (isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)
    rw [show KS = bodySteinerSymmDir hu K from rfl, volume_bodySteinerSymmDir] at hvol0
    exact hvol_pos.ne' hvol0
  obtain ⟨z₀, hz₀_int, hz₀_orth, hz₀_mahler_eq⟩ :=
    exists_santaloPoint_orth hu KS hKS_ne (reflectBody_bodySteinerSymmDir hu K)
  let K₁ : ConvexBody E := K + bodySingleton (-z₀)
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  have hKS₁_eq : KS₁ = KS + bodySingleton (-z₀) :=
    bodySteinerSymmDir_translate_orth hu K (by rw [inner_neg_left, hz₀_orth, neg_zero])
  have h0S₁ : (0 : E) ∈ interior (KS₁ : Set E) := by
    rw [hKS₁_eq, coe_translate_neg]; exact zero_mem_interior_translate_neg hz₀_int
  have hK₁_sant : santaloMahlerVolume (volume : Measure E) (K₁ : Set E) =
      santaloMahlerVolume (volume : Measure E) (K : Set E) := by
    have hcoe : (K₁ : Set E) = (fun x : E => x + (-z₀)) '' (K : Set E) := by
      rw [coe_translate_neg]; ext y; simp [sub_eq_add_neg]
    rw [hcoe, santaloMahlerVolume_translate]
  have hKS₁_mahler : mahlerVolume (volume : Measure E) (KS₁ : Set E) =
      santaloMahlerVolume (volume : Measure E) (KS : Set E) := by
    rw [← hz₀_mahler_eq, mahlerVolumeAt, ← coe_translate_neg, ← hKS₁_eq]
  obtain ⟨t₀, ht₀_lo, ht₀_hi, hbal⟩ := exists_balanced_polar_slice_shift hu hd2 K₁ h0S₁
  have hfib₁ := mem_interior_along_fiber_of_zero_mem_interior_steinerSymmDir hu K₁ h0S₁
  have ht₀_int : t₀ • u ∈ interior (K₁ : Set E) := hfib₁.2 t₀ ht₀_lo ht₀_hi
  have hvol_K₀ : volume ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) = volume (KS₁ : Set E) := by
    have h1 : volume ((fun x : E => x - t₀ • u) '' (K₁ : Set E)) = volume (K₁ : Set E) := by
      have hpre : (fun x : E => x - t₀ • u) '' (K₁ : Set E) =
          (fun x : E => t₀ • u + x) ⁻¹' (K₁ : Set E) := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
          fun hy => ⟨t₀ • u + y, hy, by abel⟩⟩
      rw [hpre, measure_preimage_add]
    rw [h1, show KS₁ = bodySteinerSymmDir hu K₁ from rfl, volume_bodySteinerSymmDir]
  exact ⟨z₀, t₀, hz₀_orth, hKS₁_eq, h0S₁, hK₁_sant, hKS₁_mahler, ht₀_int, hvol_K₀, hbal⟩

/-- **Meyer–Pajor (1990) Steiner Symmetrization Inequality:**
in dimension `d ≥ 2`, Steiner symmetrization in any unit direction `u` does not decrease the
Santaló Mahler volume:
$$\mathcal{P}^*(K) \le \mathcal{P}^*(S_u K).$$ -/
theorem santaloMahlerVolume_le_bodySteinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    santaloMahlerVolume (volume : Measure E) (K : Set E) ≤
      santaloMahlerVolume (volume : Measure E) (bodySteinerSymmDir hu K : Set E) := by
  obtain ⟨z₀, t₀, _, _, h0S₁, hK₁_sant, hKS₁_mahler, ht₀_int, hvol_K₀, hbal⟩ :=
    steinerSymmDir_santalo_shift hu hd2 K hne
  let K₁ : ConvexBody E := K + bodySingleton (-z₀)
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  let K₀ : Set E := (fun x : E => x - t₀ • u) '' (K₁ : Set E)
  have hpol_le : volume (polarBody K₀) ≤ volume (polarBody (KS₁ : Set E)) :=
    meyer_pajor_polar_volume_le hu hd2 K₁ ht₀_int h0S₁ hbal
  rw [← hK₁_sant, ← hKS₁_mahler]
  calc
    santaloMahlerVolume (volume : Measure E) (K₁ : Set E)
      ≤ mahlerVolumeAt (volume : Measure E) (K₁ : Set E) (t₀ • u) :=
          santaloMahlerVolume_le_mahlerVolumeAt volume ht₀_int
    _ = volume K₀ * volume (polarBody K₀) := rfl
    _ ≤ volume (KS₁ : Set E) * volume (polarBody (KS₁ : Set E)) := by
          rw [hvol_K₀]; exact mul_le_mul' le_rfl hpol_le

end MeyerPajor

end

end ConvexGeom
