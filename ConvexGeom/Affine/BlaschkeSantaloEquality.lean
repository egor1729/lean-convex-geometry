/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.BlaschkeSantalo
public import ConvexGeom.Affine.MeyerPajorReflection
public import ConvexGeom.Spherical.Integration

import Mathlib.Analysis.Convex.Measure

/-!
# Equality Cases in Blaschke–Santaló and Urysohn's Inequalities

This module characterizes equality in the Blaschke–Santaló inequality (affine ellipsoids in
general, centered ellipsoids for origin-symmetric bodies) and in Urysohn's inequality (Euclidean
balls).

## Main statements

* `ConvexGeom.santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid` (and `*_addHaar`).
* `ConvexGeom.mahlerVolume_eq_iff_exists_eq_ellipsoid`.
* `ConvexGeom.urysohn_inequality_eq_iff_exists_eq_closedBall` (and `*_addHaar`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 4. Blaschke–Santaló and Urysohn Equality Characterizations -/

section EqualityTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Blaschke–Santaló Equality Characterization:**
for a convex body `K : ConvexBody E` with nonempty interior in a nontrivial finite-dimensional
real inner product space `E`,
$$\mathcal{P}^*(K) = \mathrm{vol}(\overline{B}(0, 1))^2 \iff K \text{ is an affine ellipsoid}.$$ -/
theorem santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid [Nontrivial E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    santaloMahlerVolume (volume : Measure E) (K : Set E) =
        volume (closedBall (0 : E) 1) ^ 2 ↔
      IsAffineEllipsoid (K : Set E) := by
  constructor
  · intro heq
    by_cases hd2 : 2 ≤ Module.finrank ℝ E
    · refine exists_eq_affine_ellipsoid_of_oblique_reflections K hne fun u hu => ?_
      have hmp := santaloMahlerVolume_le_bodySteinerSymmDir hu hd2 K hne
      have hKS_ne : (interior (bodySteinerSymmDir hu K : Set E)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hvol0 : volume (bodySteinerSymmDir hu K : Set E) = 0 := by
          have hfr : (bodySteinerSymmDir hu K : Set E) =
              frontier (bodySteinerSymmDir hu K : Set E) := by
            rw [frontier, (bodySteinerSymmDir hu K).isClosed.closure_eq, hemp, sdiff_empty]
          rw [hfr]; exact (bodySteinerSymmDir hu K).convex.addHaar_frontier volume
        have hvol_pos : 0 < volume (K : Set E) :=
          (isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)
        rw [volume_bodySteinerSymmDir] at hvol0
        exact hvol_pos.ne' hvol0
      have hbs := blaschke_santalo (bodySteinerSymmDir hu K) hKS_ne
      have heq_u : santaloMahlerVolume (volume : Measure E) (K : Set E) =
          santaloMahlerVolume (volume : Measure E) (bodySteinerSymmDir hu K : Set E) :=
        le_antisymm hmp (hbs.trans_eq heq.symm)
      exact exists_oblique_reflection_of_santaloMahlerVolume_eq_bodySteinerSymmDir
        hu hd2 K hne heq_u
    · -- Dimension 1: every compact convex set with nonempty interior is a closed interval `[a, b]`.
      have hd1 : Module.finrank ℝ E = 1 := by
        have := Module.finrank_pos (R := ℝ) (M := E); omega
      let bE := stdOrthonormalBasis ℝ E
      let e0 : E := bE ⟨0, by omega⟩
      have he0_norm : ‖e0‖ = 1 := bE.orthonormal.1 _
      have he0_span : ∀ x : E, x = ⟪x, e0⟫ • e0 := fun x => by
        have hsum := bE.sum_repr' x
        have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext; omega
        rw [hfin, Finset.sum_singleton] at hsum
        simpa [e0, real_inner_comm] using hsum.symm
      let I : Set ℝ := (fun x => ⟪x, e0⟫) '' (K : Set E)
      have hIc : IsCompact I := K.isCompact.image (continuous_id.inner continuous_const)
      have hIne : I.Nonempty := K.nonempty.image _
      set a : ℝ := sInf I
      set b : ℝ := sSup I
      have ha_lt_b : a < b := by
        rcases hne with ⟨x, hx⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        have hp : x + (ε / 2) • e0 ∈ (K : Set E) := hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hε), he0_norm, mul_one]
          exact half_lt_self hε)
        have hm : x - (ε / 2) • e0 ∈ (K : Set E) := hball (by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hε), he0_norm, mul_one]
          exact half_lt_self hε)
        have h1 : ⟪x, e0⟫ + ε / 2 ≤ b := le_csSup hIc.bddAbove ⟨_, hp, by
          dsimp only
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            he0_norm, one_pow, mul_one]⟩
        have h2 : a ≤ ⟪x, e0⟫ - ε / 2 := csInf_le hIc.bddBelow ⟨_, hm, by
          dsimp only
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            he0_norm, one_pow, mul_one]⟩
        linarith
      set r : ℝ := (b - a) / 2
      have hr_pos : 0 < r := half_pos (sub_pos.mpr ha_lt_b)
      let c : E := ((a + b) / 2) • e0
      let A : E ≃ᵃ[ℝ] E :=
        ((LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne').toAffineEquiv).trans
          (AffineEquiv.constVAdd ℝ E c)
      refine ⟨A, ?_⟩
      ext x
      have hK_iff : x ∈ (K : Set E) ↔ a ≤ ⟪x, e0⟫ ∧ ⟪x, e0⟫ ≤ b := by
        constructor
        · intro hx; exact ⟨csInf_le hIc.bddBelow ⟨x, hx, rfl⟩, le_csSup hIc.bddAbove ⟨x, hx, rfl⟩⟩
        · rintro ⟨hlo, hhi⟩
          obtain ⟨xa, hxa, ha_eq⟩ := hIc.sInf_mem hIne
          obtain ⟨xb, hxb, hb_eq⟩ := hIc.sSup_mem hIne
          have hI_conv : Convex ℝ I := by
            convert K.convex.linear_image (innerSL ℝ e0).toLinearMap using 1
            ext t; simp [I, real_inner_comm]
          have hxI : ⟪x, e0⟫ ∈ I :=
            hI_conv.ordConnected.out (hIc.sInf_mem hIne) (hIc.sSup_mem hIne) ⟨hlo, hhi⟩
          rcases hxI with ⟨y, hy, hyx⟩
          dsimp only at hyx
          have : y = x := by rw [he0_span y, he0_span x, hyx]
          exact this ▸ hy
      rw [hK_iff]
      simp only [mem_image, mem_closedBall_zero_iff, A, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply,
        AffineEquiv.constVAdd_apply, vadd_eq_add]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨r⁻¹ • (x - c), ?_, by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          inv_mul_le_iff₀ hr_pos, mul_one]
        have hxc : x - c = (⟪x, e0⟫ - (a + b) / 2) • e0 := by
          conv_lhs => rw [he0_span x]
          dsimp only [c]; module
        rw [hxc, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, abs_le]
        dsimp only [r]; constructor <;> linarith
      · rintro ⟨y, hy, rfl⟩
        have hy_abs : |⟪y, e0⟫| ≤ 1 := by
          calc
            |⟪y, e0⟫| ≤ ‖y‖ * ‖e0‖ := abs_real_inner_le_norm y e0
            _ ≤ 1 * 1 := mul_le_mul hy (by rw [he0_norm]) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hip : ⟪c + r • y, e0⟫ = (a + b) / 2 + r * ⟪y, e0⟫ := by
          dsimp only [c]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one]
        rw [hip]
        have h1 := abs_le.mp hy_abs
        dsimp only [r]; constructor <;> nlinarith
  · rintro ⟨A, hKA⟩
    rw [hKA, santaloMahlerVolume_affineEquiv volume A (closedBall (0 : E) 1)]
    have h0B : (0 : E) ∈ interior (closedBall (0 : E) 1) :=
      mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)
    have hsymB : IsOriginSymmetric (closedBall (0 : E) 1) := fun x hx => by
      simpa [mem_closedBall_zero_iff] using hx
    have h1 := mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric
      (bodyClosedBall (0 : E) zero_le_one)
      (by simpa [coe_bodyClosedBall] using hsymB)
      (by simpa [coe_bodyClosedBall] using h0B)
    rw [coe_bodyClosedBall] at h1
    rw [← h1, mahlerVolume, polarBody_closedBall one_pos, inv_one, sq]

/-- **Blaschke–Santaló Equality Characterization (arbitrary additive Haar measure `μ`):**
`santaloMahlerVolume μ K = μ (closedBall 0 1) ^ 2 ↔ IsAffineEllipsoid K`. -/
theorem santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    santaloMahlerVolume μ (K : Set E) = μ (closedBall (0 : E) 1) ^ 2 ↔
      IsAffineEllipsoid (K : Set E) := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have hc2_0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hc2_top : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hc_top
  have hsant : santaloMahlerVolume (c • (volume : Measure E)) (K : Set E) =
      c ^ 2 * santaloMahlerVolume (volume : Measure E) (K : Set E) := by
    unfold santaloMahlerVolume mahlerVolumeAt mahlerVolume
    have hfun : ∀ z : E,
        (c • (volume : Measure E)) ((fun x => x - z) '' (K : Set E)) *
          (c • (volume : Measure E)) (polarBody ((fun x => x - z) '' (K : Set E))) =
        c ^ 2 * (volume ((fun x => x - z) '' (K : Set E)) *
          volume (polarBody ((fun x => x - z) '' (K : Set E)))) := fun z => by
      simp only [smul_apply, smul_eq_mul]; ring
    simp_rw [hfun]
    rw [← ENNReal.mul_iInf_of_ne hc2_0 hc2_top]
  rw [hμ, hsant]
  simp only [smul_apply, smul_eq_mul, mul_pow]
  rw [ENNReal.mul_right_inj hc2_0 hc2_top]
  exact santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid K hne

/-- **Blaschke–Santaló Equality Characterization (origin-symmetric bodies):**
an origin-symmetric convex body `K` with `0 ∈ interior K` achieves
`mahlerVolume μ K = μ (closedBall 0 1) ^ 2` iff `K` is a centered ellipsoid. -/
theorem mahlerVolume_eq_iff_exists_eq_ellipsoid
    (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    mahlerVolume μ (K : Set E) = μ (closedBall (0 : E) 1) ^ 2 ↔
      IsEllipsoid (K : Set E) := by
  constructor
  · intro heq
    obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
    have hc2_0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    have hc2_top : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hc_top
    have heq_vol : mahlerVolume (volume : Measure E) (K : Set E) =
        volume (closedBall (0 : E) 1) ^ 2 := by
      rw [hμ] at heq
      unfold mahlerVolume at heq ⊢
      simp only [smul_apply, smul_eq_mul, mul_pow] at heq
      have h1 : c ^ 2 * (volume (K : Set E) * volume (polarBody (K : Set E))) =
          c ^ 2 * volume (closedBall (0 : E) 1) ^ 2 := by
        calc
          c ^ 2 * (volume (K : Set E) * volume (polarBody (K : Set E)))
            = c * volume (K : Set E) * (c * volume (polarBody (K : Set E))) := by ring
          _ = c ^ 2 * volume (closedBall (0 : E) 1) ^ 2 := heq
      exact (ENNReal.mul_right_inj hc2_0 hc2_top).mp h1
    rw [mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric K hsym h0] at heq_vol
    obtain ⟨A, hKA⟩ := (santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid K ⟨0, h0⟩).mp heq_vol
    -- Show `A 0 = 0` using origin-symmetry of `K = A '' closedBall 0 1`.
    have hA0 : A 0 = 0 := by
      have hsym_ball : ∀ x : E, x ∈ A '' closedBall (0 : E) 1 ↔ -x ∈ A '' closedBall (0 : E) 1 :=
        fun x => by rw [← hKA]; exact ⟨fun hx => hsym x hx, fun hx => by simpa using hsym (-x) hx⟩
      -- Every `y ∈ B₁` has `A y = A.linear y + A 0` and `-A y = A z = A.linear z + A 0`,
      -- so `A.linear (y + z) = -2 • A 0`. Picking `y = ‖v‖⁻¹ • v` for `v = A.linear.symm (A 0)`
      -- when `A 0 ≠ 0` yields `‖z‖ = 1 + 2‖v‖ > 1`, contradicting `z ∈ B₁`.
      by_contra hne0
      let v : E := A.linear.symm (A 0)
      have hv_ne : v ≠ 0 := fun h => hne0 (by simpa [v] using congrArg A.linear h)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let y : E := ‖v‖⁻¹ • v
      have hy_mem : y ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hneg_mem : -(A y) ∈ A '' closedBall (0 : E) 1 := (hsym_ball (A y)).mp ⟨y, hy_mem, rfl⟩
      rcases hneg_mem with ⟨z, hz, hz_eq⟩
      have hA_eq : ∀ w : E, A w = A.linear w + A 0 := fun w => by
        simpa [vadd_eq_add] using A.map_vadd 0 w
      rw [hA_eq y, hA_eq z] at hz_eq
      have hlin : A.linear (z + y) = (-2 : ℝ) • A 0 := by
        have h1 : A.linear z = -(A.linear y + A 0) - A 0 := eq_sub_of_add_eq hz_eq
        rw [map_add, h1]; module
      have hzy : z + y = (-2 : ℝ) • v := by
        have := congrArg A.linear.symm hlin
        rw [LinearEquiv.symm_apply_apply, map_smul] at this
        exact this
      have hz_val : z = (-(2 + ‖v‖⁻¹)) • v := by
        have : z = (-2 : ℝ) • v - y := eq_sub_of_add_eq hzy
        rw [this]; dsimp only [y]; module
      have hz_norm : ‖z‖ = 1 + 2 * ‖v‖ := by
        rw [hz_val, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 + ‖v‖⁻¹)]
        field_simp [hv_pos.ne']; ring
      have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      linarith
    refine ⟨A.linear, ?_⟩
    rw [hKA]
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa [vadd_eq_add, hA0] using (A.map_vadd 0 y).symm
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa [vadd_eq_add, hA0] using A.map_vadd 0 y
  · rintro ⟨L, hKL⟩
    have hK_aff : IsAffineEllipsoid (K : Set E) := ⟨L.toAffineEquiv, by simpa using hKL⟩
    have hsant :=
      (santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid_addHaar μ K ⟨0, h0⟩).mpr hK_aff
    obtain ⟨c, _, _, hμ⟩ := addHaar_eq_smul_volume μ
    have h1 := mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric K hsym h0
    rw [hμ]
    unfold mahlerVolume
    simp only [smul_apply, smul_eq_mul, mul_pow]
    have h2 : c * volume (K : Set E) * (c * volume (polarBody (K : Set E))) =
        c ^ 2 * mahlerVolume (volume : Measure E) (K : Set E) := by
      unfold mahlerVolume; ring
    rw [h2, h1, (santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid K ⟨0, h0⟩).mpr hK_aff]

/-- Helper: `sphereProb volume` assigns positive measure to every nonempty open subset of
`Metric.sphere 0 1`. -/
private lemma sphereProb_pos_of_open_nonempty [Nontrivial E]
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < sphereProb (volume : Measure E) U := by
  rw [sphereProb, smul_apply, smul_eq_mul]
  have hfin : (volume : Measure E).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top (volume : Measure E).toSphere Set.univ
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) ?_
  rw [Measure.toSphere_apply' (volume : Measure E) hU.measurableSet]
  refine (ENNReal.mul_pos (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne') ?_).ne'
  rcases hne with ⟨u₀, hu₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  set δ : ℝ := min (r / 9) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le14 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_ler9 : δ ≤ r / 9 := min_le_left _ _
  have hu₀_norm : ‖(u₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have hnorm12 : ‖(1 / 2 : ℝ) • (u₀ : E)‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu₀_norm, mul_one]
  have hcone_sub : ball ((1 / 2 : ℝ) • (u₀ : E)) δ ⊆ Ioo (0 : ℝ) 1 • ((↑) '' U) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hx_norm_lo : 1 / 4 < ‖x‖ := by
      have h1 := norm_sub_norm_le ((1 / 2 : ℝ) • (u₀ : E)) x
      rw [norm_sub_rev, hnorm12] at h1
      linarith
    have hx_norm_hi : ‖x‖ < 1 := by
      have h1 : ‖x‖ ≤ ‖x - (1 / 2 : ℝ) • (u₀ : E)‖ + ‖(1 / 2 : ℝ) • (u₀ : E)‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (x - (1 / 2 : ℝ) • (u₀ : E)) ((1 / 2 : ℝ) • (u₀ : E))
      rw [hnorm12] at h1
      linarith
    have hx_pos : 0 < ‖x‖ := by linarith
    let u : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']⟩
    have huU : u ∈ U := by
      refine hball ?_
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖‖x‖⁻¹ • x - (u₀ : E)‖ < r
      have hdiff : ‖x‖⁻¹ • x - (u₀ : E) =
          ‖x‖⁻¹ • (x - (1 / 2 : ℝ) • (u₀ : E)) + (‖x‖⁻¹ * (1 / 2) - 1) • (u₀ : E) := by
        rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
      have hinv : ‖x‖⁻¹ < 4 := (inv_lt_iff_one_lt_mul₀ hx_pos).mpr (by linarith)
      have h1 : ‖‖x‖⁻¹ • (x - (1 / 2 : ℝ) • (u₀ : E))‖ < 4 * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
        nlinarith [norm_nonneg (x - (1 / 2 : ℝ) • (u₀ : E))]
      have h2 : |‖x‖⁻¹ * (1 / 2) - 1| < 4 * δ := by
        have h12 : |‖x‖ - 1 / 2| < δ := by
          rw [← hnorm12]
          exact (abs_norm_sub_norm_le x ((1 / 2 : ℝ) • (u₀ : E))).trans_lt hx
        have heq : ‖x‖⁻¹ * (1 / 2) - 1 = -‖x‖⁻¹ * (‖x‖ - 1 / 2) := by
          field_simp [hx_pos.ne']; ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hx_pos)]
        nlinarith [abs_nonneg (‖x‖ - 1 / 2)]
      calc
        ‖‖x‖⁻¹ • x - (u₀ : E)‖
          ≤ ‖‖x‖⁻¹ • (x - (1 / 2 : ℝ) • (u₀ : E))‖ + ‖(‖x‖⁻¹ * (1 / 2) - 1) • (u₀ : E)‖ := by
              rw [hdiff]; exact norm_add_le _ _
        _ < 4 * δ + 4 * δ := by
              have h2' : ‖(‖x‖⁻¹ * (1 / 2) - 1) • (u₀ : E)‖ < 4 * δ := by
                rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]; exact h2
              linarith
        _ < r := by linarith
    exact ⟨‖x‖, ⟨hx_pos, hx_norm_hi⟩, (u : E), ⟨u, huU, rfl⟩,
      by simp only [u, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]⟩
  exact ((isOpen_ball.measure_pos volume ⟨(1 / 2 : ℝ) • (u₀ : E), mem_ball_self hδ_pos⟩).trans_le
    (measure_mono hcone_sub)).ne'

/-- Elementary strict AM-GM inequality: for `d ≥ 1` and `x > 0`, `d + 1 ≤ x ^ d + d * x⁻¹`, with
strict inequality whenever `x ≠ 1`. -/
private lemma add_one_le_pow_add_mul_inv {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    (d : ℝ) + 1 ≤ x ^ d + (d : ℝ) * x⁻¹ ∧ (x ≠ 1 → (d : ℝ) + 1 < x ^ d + (d : ℝ) * x⁻¹) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hsq : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
    refine ⟨by have : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le; linarith,
      fun hne => ?_⟩
    have hpos : 0 < (x - 1) ^ 2 / x := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hx
    linarith
  | succ k hk ih =>
    have hstep : x ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * x⁻¹ - (((k + 1 : ℕ) : ℝ) + 1) =
        x * (x ^ k + (k : ℝ) * x⁻¹ - ((k : ℝ) + 1)) +
        ((k : ℝ) + 1) * (x + x⁻¹ - 2) := by
      push_cast; field_simp [hx.ne']; ring
    have h1 : 0 ≤ x + x⁻¹ - 2 := by
      have : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
      rw [this]; exact div_nonneg (sq_nonneg _) hx.le
    refine ⟨by nlinarith [ih.1], fun hne => ?_⟩
    have h1_pos : 0 < x + x⁻¹ - 2 := by
      have : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
      rw [this]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hx
    nlinarith [ih.2 hne]

/-- **Urysohn's Inequality Equality Characterization:**
for every convex body `K : ConvexBody E` in a nontrivial finite-dimensional real inner product
space `E` of dimension `d = finrank ℝ E ≥ 1`,
$$\left(\frac{\mathrm{vol}(K)}{\mathrm{vol}(\overline{B}(0, 1))}\right)^{1/d} = w(K)
  \iff \exists\, c \in E,\ r \ge 0,\ K = \overline{B}(c, r).$$ -/
theorem urysohn_inequality_eq_iff_exists_eq_closedBall [Nontrivial E] (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) =
      meanWidth K ↔
    ∃ (c : E) (r : ℝ), 0 ≤ r ∧ (K : Set E) = closedBall c r := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hvB_pos : 0 < volume.real (closedBall (0 : E) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨by rw [Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1]
              exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩,
           (isCompact_closedBall (0 : E) 1).measure_lt_top⟩
  constructor
  · intro heq
    by_cases hne : (interior (K : Set E)).Nonempty
    · -- Full-dimensional case: equality in Urysohn forces equality in Dual Urysohn.
      obtain ⟨z, hz, hsant⟩ := blaschke_santalo_real K hne
      let K' : ConvexBody E := K + bodySingleton (-z)
      have hK'_coe : (K' : Set E) = (fun x : E => x - z) '' (K : Set E) := by
        ext y
        rw [ConvexBody.coe_add, coe_bodySingleton]
        simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro ⟨x, hx, _, rfl, rfl⟩; exact ⟨x, hx, by abel⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, -z, rfl, by abel⟩
      have h0' : (0 : E) ∈ interior (K' : Set E) := by
        rw [hK'_coe]; exact zero_mem_interior_translate_neg hz
      have hvol' : volume.real (K' : Set E) = volume.real (K : Set E) := by
        have hpre : (K' : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
          rw [hK'_coe]; ext y; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
            fun hy => ⟨z + y, hy, by abel⟩⟩
        rw [Measure.real, Measure.real, hpre, measure_preimage_add]
      have hmw' : meanWidth K' = meanWidth K := meanWidth_translate K (-z)
      have hdual := dual_urysohn_inequality K' h0'
      have hvpol_pos : 0 < volume.real (polarBody (K' : Set E)) := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        refine ⟨?_, (isCompact_polarBody_of_zero_mem_interior h0').measure_lt_top⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
          (mem_interior_iff_mem_nhds.mp (zero_mem_interior_polarBody_of_isBounded K'.isBounded))
        exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).trans_le (measure_mono hball)
      have hratio : volume.real (K' : Set E) / volume.real (closedBall (0 : E) 1) ≤
          volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K' : Set E)) := by
        rw [div_le_div_iff₀ hvB_pos hvpol_pos, hvol', hK'_coe]
        simpa [sq] using hsant
      have hdual_eq : (volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K' : Set E))) ^
          (1 / (d : ℝ)) = meanWidth K' := by
        have h1 : meanWidth K' ≤
            (volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K' : Set E))) ^
              (1 / (d : ℝ)) := by
          rw [hmw', ← heq, ← hvol']
          exact Real.rpow_le_rpow (div_nonneg measureReal_nonneg hvB_pos.le) hratio
            (one_div_nonneg.mpr hd_rpos.le)
        exact le_antisymm hdual h1
      set m : ℝ := meanWidth K'
      have hm_pos : 0 < m := by
        have hpos : 0 < (volume.real (closedBall (0 : E) 1) /
            volume.real (polarBody (K' : Set E))) ^ (1 / (d : ℝ)) :=
          Real.rpow_pos_of_pos (div_pos hvB_pos hvpol_pos) _
        linarith
      have hpol_eq : volume.real (polarBody (K' : Set E)) / volume.real (closedBall (0 : E) 1) =
          (m ^ d)⁻¹ := by
        have hpow : (volume.real (closedBall (0 : E) 1) / volume.real (polarBody (K' : Set E))) =
            m ^ d := by
          have := congrArg (fun x => x ^ (d : ℝ)) hdual_eq
          rw [← Real.rpow_mul (div_nonneg hvB_pos.le hvpol_pos.le),
            one_div_mul_cancel hd_rpos.ne', Real.rpow_one, Real.rpow_natCast] at this
          exact this
        have := congrArg Inv.inv hpow
        simpa [inv_div] using this
      have hint_pol := addHaar_real_polarBody_eq_integral_supportFn_inv_pow volume K' h0'
      have hint_eq : ∫ u : Metric.sphere (0 : E) 1,
          (supportFn K' u.1)⁻¹ ^ d ∂(sphereProb (volume : Measure E)) = (m ^ d)⁻¹ := by
        rw [← hpol_eq, hint_pol, mul_div_cancel_left₀ _ hvB_pos.ne']
      let φ : Metric.sphere (0 : E) 1 → ℝ := fun u =>
        (supportFn K' u.1)⁻¹ ^ d - ((m ^ d)⁻¹ - (d : ℝ) * (m ^ (d + 1))⁻¹ * (supportFn K' u.1 - m))
      have hsup_pos : ∀ u : Metric.sphere (0 : E) 1, 0 < supportFn K' u.1 := fun u => by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0')
        have hmem : (r / 2) • u.1 ∈ (K' : Set E) := hball (by
          rw [mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hr), mem_sphere_zero_iff_norm.mp u.2, mul_one]
          exact half_lt_self hr)
        have hle := inner_le_supportFn hmem u.1
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one] at hle
        linarith
      have hφ_nn : ∀ u : Metric.sphere (0 : E) 1, 0 ≤ φ u := fun u => by
        have ht := hsup_pos u
        have h1 := (add_one_le_pow_add_mul_inv hd_pos (div_pos hm_pos ht)).1
        have hmul : φ u = (m ^ d)⁻¹ * ((m / supportFn K' u.1) ^ d +
            (d : ℝ) * (m / supportFn K' u.1)⁻¹ - ((d : ℝ) + 1)) := by
          dsimp only [φ]
          rw [div_pow, inv_div, inv_pow]
          field_simp [hm_pos.ne', ht.ne']
          ring
        rw [hmul]
        exact mul_nonneg (inv_nonneg.mpr (pow_pos hm_pos d).le) (by linarith)
      have hφ_cont : Continuous φ := by
        have hsup_cont : Continuous (fun u : Metric.sphere (0 : E) 1 => supportFn K' u.1) :=
          (continuous_supportFn K').comp continuous_subtype_val
        have hinv_cont : Continuous (fun u : Metric.sphere (0 : E) 1 => (supportFn K' u.1)⁻¹ ^ d) :=
          (hsup_cont.inv₀ fun u => (hsup_pos u).ne').pow d
        exact hinv_cont.sub
          (continuous_const.sub (continuous_const.mul (hsup_cont.sub continuous_const)))
      have hφ_int : ∫ u : Metric.sphere (0 : E) 1, φ u ∂(sphereProb (volume : Measure E)) = 0 := by
        have hsup_int : Integrable (fun u : Metric.sphere (0 : E) 1 => supportFn K' u.1)
            (sphereProb (volume : Measure E)) := integrable_supportFn_sphereProb K'
        have hinv_int : Integrable (fun u : Metric.sphere (0 : E) 1 => (supportFn K' u.1)⁻¹ ^ d)
            (sphereProb (volume : Measure E)) :=
          ((continuous_supportFn K').comp continuous_subtype_val
            |>.inv₀ (fun u => (hsup_pos u).ne') |>.pow d).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hlin_int : Integrable (fun u : Metric.sphere (0 : E) 1 =>
            (m ^ d)⁻¹ - (d : ℝ) * (m ^ (d + 1))⁻¹ * (supportFn K' u.1 - m))
            (sphereProb (volume : Measure E)) :=
          (integrable_const _).sub ((hsup_int.sub (integrable_const _)).const_mul _)
        have hconst_int : Integrable (fun _ : Metric.sphere (0 : E) 1 => (m ^ d)⁻¹)
            (sphereProb (volume : Measure E)) := integrable_const _
        have hmul_int : Integrable (fun u : Metric.sphere (0 : E) 1 =>
            (d : ℝ) * (m ^ (d + 1))⁻¹ * (supportFn K' u.1 - m))
            (sphereProb (volume : Measure E)) :=
          (hsup_int.sub (integrable_const _)).const_mul _
        dsimp only [φ]
        rw [integral_sub hinv_int hlin_int, hint_eq,
          integral_sub hconst_int hmul_int,
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_sub hsup_int (integrable_const _), integral_const, probReal_univ, one_smul]
        have hmw_def :
            ∫ u : Metric.sphere (0 : E) 1, supportFn K' u.1 ∂(sphereProb (volume : Measure E)) =
              m := rfl
        rw [hmw_def]; ring
      have hφ_zero : ∀ u : Metric.sphere (0 : E) 1, φ u = 0 := by
        intro u₀
        by_contra hne0
        have hpos0 : 0 < φ u₀ := lt_of_le_of_ne (hφ_nn u₀) (Ne.symm hne0)
        let U : Set (Metric.sphere (0 : E) 1) := {u | φ u₀ / 2 < φ u}
        have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
        have hU_ne : U.Nonempty := ⟨u₀, half_lt_self hpos0⟩
        have hU_pos : 0 < (sphereProb (volume : Measure E)).real U := by
          rw [Measure.real, ENNReal.toReal_pos_iff]
          exact ⟨sphereProb_pos_of_open_nonempty hU_open hU_ne, measure_lt_top _ _⟩
        have hle_int : (φ u₀ / 2) * (sphereProb (volume : Measure E)).real U ≤
            ∫ u : Metric.sphere (0 : E) 1, φ u ∂(sphereProb (volume : Measure E)) := by
          have hφ_int' : Integrable φ (sphereProb (volume : Measure E)) :=
            hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have h1 : ∫ u in U, (φ u₀ / 2) ∂(sphereProb (volume : Measure E)) ≤
              ∫ u in U, φ u ∂(sphereProb (volume : Measure E)) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hφ_int'.integrableOn hU_open.measurableSet (fun u hu => le_of_lt hu)
          rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
          exact h1.trans (setIntegral_le_integral hφ_int' (ae_of_all _ hφ_nn))
        nlinarith [half_pos hpos0]
      have hsup_eq_m : ∀ u : Metric.sphere (0 : E) 1, supportFn K' u.1 = m := by
        intro u
        by_contra hne_m
        have ht := hsup_pos u
        have hx_ne : m / supportFn K' u.1 ≠ 1 :=
          fun h => hne_m ((div_eq_one_iff_eq ht.ne').mp h).symm
        have hstrict := (add_one_le_pow_add_mul_inv hd_pos (div_pos hm_pos ht)).2 hx_ne
        have hmul : φ u = (m ^ d)⁻¹ * ((m / supportFn K' u.1) ^ d +
            (d : ℝ) * (m / supportFn K' u.1)⁻¹ - ((d : ℝ) + 1)) := by
          dsimp only [φ]; rw [div_pow, inv_div, inv_pow]; field_simp [hm_pos.ne', ht.ne']; ring
        have hpos : 0 < φ u := by
          rw [hmul]; exact mul_pos (inv_pos.mpr (pow_pos hm_pos d)) (by linarith)
        linarith [hφ_zero u]
      have hK'_ball : K' = bodyClosedBall (0 : E) hm_pos.le := by
        refine supportFn_injective (funext fun v => ?_)
        rw [supportFn_bodyClosedBall 0 hm_pos.le, inner_zero_left, zero_add]
        by_cases hv : v = 0
        · simp [hv, supportFn_zero]
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
        have hv_eq : v = ‖v‖ • u.1 := by
          simp only [u, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        rw [hv_eq, supportFn_smul K' hv_pos.le, hsup_eq_m u, norm_smul, Real.norm_eq_abs,
          abs_of_pos hv_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one, mul_comm]
      refine ⟨z, m, hm_pos.le, ?_⟩
      ext x
      have hx_iff : x ∈ (K : Set E) ↔ x - z ∈ (K' : Set E) := by
        rw [hK'_coe]; simp only [mem_image]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by
          have : y = x := sub_left_inj.mp hyx; exact this ▸ hy⟩
      rw [hx_iff, hK'_ball, coe_bodyClosedBall, mem_closedBall_zero_iff, mem_closedBall,
        dist_eq_norm]
    · -- Degenerate case `interior K = ∅`: `volume K = 0 ⇒ meanWidth K = 0 ⇒ K` is a singleton.
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hvol0 : volume (K : Set E) = 0 := by
        have hfr : (K : Set E) = frontier (K : Set E) := by
          rw [frontier, K.isClosed.closure_eq, hne, sdiff_empty]
        rw [hfr]; exact K.convex.addHaar_frontier volume
      have hmw0 : meanWidth K = 0 := by
        rw [← heq, Measure.real, hvol0, ENNReal.toReal_zero, zero_div,
          Real.zero_rpow (one_div_ne_zero hd_rpos.ne')]
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      let K' : ConvexBody E := K + bodySingleton (-x₀)
      have h0K' : (0 : E) ∈ (K' : Set E) := by
        rw [ConvexBody.coe_add, coe_bodySingleton]
        exact ⟨x₀, hx₀, -x₀, rfl, add_neg_cancel x₀⟩
      have hmw'0 : meanWidth K' = 0 := by rw [meanWidth_translate, hmw0]
      have hsup_nn : ∀ u : Metric.sphere (0 : E) 1, 0 ≤ supportFn K' u.1 := fun u => by
        have := inner_le_supportFn h0K' u.1
        simpa using this
      have hsup_cont : Continuous (fun u : Metric.sphere (0 : E) 1 => supportFn K' u.1) :=
        (continuous_supportFn K').comp continuous_subtype_val
      have hsup_zero : ∀ u : Metric.sphere (0 : E) 1, supportFn K' u.1 = 0 := by
        intro u₀
        by_contra hne0
        have hpos0 : 0 < supportFn K' u₀.1 := lt_of_le_of_ne (hsup_nn u₀) (Ne.symm hne0)
        let U : Set (Metric.sphere (0 : E) 1) := {u | supportFn K' u₀.1 / 2 < supportFn K' u.1}
        have hU_open : IsOpen U := isOpen_lt continuous_const hsup_cont
        have hU_pos : 0 < (sphereProb (volume : Measure E)).real U := by
          rw [Measure.real, ENNReal.toReal_pos_iff]
          exact ⟨sphereProb_pos_of_open_nonempty hU_open ⟨u₀, half_lt_self hpos0⟩,
            measure_lt_top _ _⟩
        have hle_int : (supportFn K' u₀.1 / 2) * (sphereProb (volume : Measure E)).real U ≤
            meanWidth K' := by
          have h1 : ∫ u in U, (supportFn K' u₀.1 / 2) ∂(sphereProb (volume : Measure E)) ≤
              ∫ u in U, supportFn K' u.1 ∂(sphereProb (volume : Measure E)) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (integrable_supportFn_sphereProb K').integrableOn
              hU_open.measurableSet (fun u hu => le_of_lt hu)
          rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
          exact h1.trans (setIntegral_le_integral (integrable_supportFn_sphereProb K')
            (ae_of_all _ hsup_nn))
        nlinarith [half_pos hpos0]
      refine ⟨x₀, 0, le_rfl, ?_⟩
      ext x
      rw [Metric.closedBall_zero, mem_singleton_iff]
      constructor
      · intro hx
        have hx' : x - x₀ ∈ (K' : Set E) := by
          rw [ConvexBody.coe_add, coe_bodySingleton]
          exact ⟨x, hx, -x₀, rfl, (sub_eq_add_neg x x₀).symm⟩
        by_contra hne_x
        have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)
        let u : Metric.sphere (0 : E) 1 := ⟨‖x - x₀‖⁻¹ • (x - x₀), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
        have hle := inner_le_supportFn hx' u.1
        rw [hsup_zero u] at hle
        have hip : ⟪x - x₀, u.1⟫ = ‖x - x₀‖ := by
          dsimp only [u]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul]
        linarith
      · rintro rfl; exact hx₀
  · rintro ⟨c, r, hr, hK⟩
    have hK_eq : K = bodyClosedBall c hr := ConvexBody.ext (by rw [hK, coe_bodyClosedBall])
    rw [hK_eq, meanWidth_bodyClosedBall c hr, coe_bodyClosedBall]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [Metric.closedBall_zero, Measure.real, measure_singleton, ENNReal.toReal_zero, zero_div,
        Real.zero_rpow (one_div_ne_zero hd_rpos.ne')]
    · have hvol : volume.real (closedBall c r) = r ^ d * volume.real (closedBall (0 : E) 1) := by
        rw [Measure.real, Measure.real, Measure.addHaar_closedBall volume c hr_pos.le,
          ← Measure.addHaar_closedBall_eq_addHaar_ball, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _)]
      rw [hvol, mul_div_cancel_right₀ _ hvB_pos.ne', ← Real.rpow_natCast,
        ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hd_rpos.ne', Real.rpow_one]

/-- **Urysohn's Inequality Equality Characterization (arbitrary additive Haar measure `μ`):**
`(μ.real K / μ.real (closedBall 0 1)) ^ (1 / d) = meanWidth K` iff `K = closedBall c r`. -/
theorem urysohn_inequality_eq_iff_exists_eq_closedBall_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] (K : ConvexBody E) :
    (μ.real (K : Set E) / μ.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) =
      meanWidth K ↔
    ∃ (c : E) (r : ℝ), 0 ≤ r ∧ (K : Set E) = closedBall c r := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have hc_pos : (0 : ℝ) < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hratio : μ.real (K : Set E) / μ.real (closedBall (0 : E) 1) =
      volume.real (K : Set E) / volume.real (closedBall (0 : E) 1) := by
    rw [hμ]
    simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hc_pos.ne'
  rw [hratio]
  exact urysohn_inequality_eq_iff_exists_eq_closedBall K

end EqualityTheorems

end

end ConvexGeom
