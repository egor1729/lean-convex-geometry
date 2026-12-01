/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.EllipsoidCharacterization
public import ConvexGeom.Affine.MeyerPajorEquality

import Mathlib.Analysis.Convex.Continuous

/-!
# From Meyer–Pajor Equality to Oblique Reflection Invariance

This module proves that if a convex body `K` with nonempty interior in dimension `d ≥ 2` achieves
equality in the Meyer–Pajor inequality `𝒫*(K) = 𝒫*(S_u K)` for a unit direction `u`, then `K` is
invariant under an affine oblique reflection along `u`.

## Main statements

* `ConvexGeom.exists_oblique_reflection_of_santaloMahlerVolume_eq_bodySteinerSymmDir`
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 3. From Meyer–Pajor Equality to Oblique Reflection Invariance -/

section MeyerPajorToReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
-- Long geometric proof extracting oblique reflection invariance from Meyer–Pajor slice translation
/-- If `K : ConvexBody E` with nonempty interior in dimension `d ≥ 2` satisfies
`𝒫*(K) = 𝒫*(S_u K)` for a unit vector `u`, then `K` is invariant under an affine oblique
reflection along `u`. -/
theorem exists_oblique_reflection_of_santaloMahlerVolume_eq_bodySteinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty)
    (heq : santaloMahlerVolume (volume : Measure E) (K : Set E) =
      santaloMahlerVolume (volume : Measure E) (bodySteinerSymmDir hu K : Set E)) :
    ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' (K : Set E) = (K : Set E) := by
  obtain ⟨z₀, t₀, hz₀_orth, h0K₀, h0S₁, hM_pos, htrans⟩ :=
    exists_polar_slices_translate_of_santaloMahlerVolume_eq_bodySteinerSymmDir hu hd2 K hne heq
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  let K₀ : ConvexBody E := K + bodySingleton (-z₀ - t₀ • u)
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K + bodySingleton (-z₀)
  let P : Set (ℝ × H) := Φ '' polarBody (K₀ : Set E)
  let Q : Set (ℝ × H) := Φ '' polarBody (KS₁ : Set E)
  let S₀ : Set (ℝ × H) := Φ '' (K₀ : Set E)
  let S₁ : Set (ℝ × H) := Φ '' (KS₁ : Set E)
  set M : ℝ := sSup (Prod.fst '' Q)
  have hΦ_cont : Continuous Φ := continuous_orthoSplitProd hu
  have hS₀_c : IsCompact S₀ := K₀.isCompact.image hΦ_cont
  have hS₁_c : IsCompact S₁ := KS₁.isCompact.image hΦ_cont
  have hS₀_conv : Convex ℝ S₀ := K₀.convex.linear_image Φ.toLinearMap
  have hS₁_conv : Convex ℝ S₁ := KS₁.convex.linear_image Φ.toLinearMap
  have hPc : IsCompact P := (isCompact_polarBody_of_zero_mem_interior h0K₀).image hΦ_cont
  have hQc : IsCompact Q := (isCompact_polarBody_of_zero_mem_interior h0S₁).image hΦ_cont
  have h0S₀ : ((0 : ℝ), (0 : H)) ∈ interior S₀ := by
    have h1 : (orthoSplitHomeomorph hu) '' (K₀ : Set E) = S₀ := by
      have hf : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ := funext (orthoSplitHomeomorph_coe hu)
      rw [hf]
    rw [← h1, ← (orthoSplitHomeomorph hu).image_interior]
    exact ⟨0, h0K₀, by rw [orthoSplitHomeomorph_coe, map_zero]; rfl⟩
  have h0S₁' : ((0 : ℝ), (0 : H)) ∈ interior S₁ := by
    have h1 : (orthoSplitHomeomorph hu) '' (KS₁ : Set E) = S₁ := by
      have hf : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ := funext (orthoSplitHomeomorph_coe hu)
      rw [hf]
    rw [← h1, ← (orthoSplitHomeomorph hu).image_interior]
    exact ⟨0, h0S₁, by rw [orthoSplitHomeomorph_coe, map_zero]; rfl⟩
  -- Polar duality in `(ℝ × H)` coordinates: `⟪x, y⟫ = (Φ x).1 * (Φ y).1 + ⟪(Φ x).2, (Φ y).2⟫`.
  have hip_Φ : ∀ x y : E, ⟪x, y⟫ = (Φ x).1 * (Φ y).1 + ⟪(Φ x).2, (Φ y).2⟫ := fun x y => by
    dsimp only [Φ]
    rw [orthoSplitProd_apply hu x, orthoSplitProd_apply hu y]
    change ⟪x, y⟫ = ⟪x, u⟫ * ⟪y, u⟫ + ⟪x - ⟪x, u⟫ • u, y - ⟪y, u⟫ • u⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm y u]
    ring
  have hPQ_pair : ∀ p ∈ P, ∀ q ∈ S₀, p.1 * q.1 + ⟪p.2, q.2⟫ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hip_Φ x y, real_inner_comm]
    exact hx y hy
  have hQS_pair : ∀ p ∈ Q, ∀ q ∈ S₁, p.1 * q.1 + ⟪p.2, q.2⟫ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hip_Φ x y, real_inner_comm]
    exact hx y hy
  -- Fiber endpoints `b(x)`, `a(x)` of `S₀` and `L(x)` of `S₁` on `U := interior (Prod.snd '' S₀)`.
  let U : Set H := interior (Prod.snd '' S₀)
  have h0U : (0 : H) ∈ U := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0S₀)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy => ?_⟩)
    refine ⟨((0 : ℝ), y), hball ?_, rfl⟩
    rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero]
    rw [mem_ball, dist_eq_norm, sub_zero] at hy
    exact max_lt hε hy
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := (hS₀_conv.linear_image (LinearMap.snd ℝ ℝ H)).interior
  let b : H → ℝ := fun x => sSup {s : ℝ | (s, x) ∈ S₀}
  let a : H → ℝ := fun x => sInf {s : ℝ | (s, x) ∈ S₀}
  let L : H → ℝ := fun x => (b x - a x) / 2
  let m : H → ℝ := fun x => (b x + a x) / 2
  -- Show `(b x, x) ∈ S₀`, `(a x, x) ∈ S₀`, `(L x, x) ∈ S₁`, and `∀ s, (s, x) ∈ S₁ ↔ |s| ≤ L x`.
  have hfib_S₀ : ∀ x ∈ Prod.snd '' S₀,
      (b x, x) ∈ S₀ ∧ (a x, x) ∈ S₀ ∧ ∀ s : ℝ, (s, x) ∈ S₀ ↔ a x ≤ s ∧ s ≤ b x := by
    intro x hx
    let F : Set ℝ := {s : ℝ | (s, x) ∈ S₀}
    have hF_ne : F.Nonempty := by rcases hx with ⟨⟨s, _⟩, hs, rfl⟩; exact ⟨s, hs⟩
    have hF_c : IsCompact F := by
      have hcl : IsClosed F := hS₀_c.isClosed.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨R, hR⟩ := hS₀_c.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
      refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset hcl fun s hs => ?_
      have h1 := hR hs
      rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
      have h2 : |s| ≤ R := (le_max_left _ _).trans h1
      exact abs_le.mp h2
    have hb_mem : b x ∈ F := hF_c.sSup_mem hF_ne
    have ha_mem : a x ∈ F := hF_c.sInf_mem hF_ne
    have hF_conv : Convex ℝ F := fun s₁ hs₁ s₂ hs₂ u₁ u₂ hu₁ hu₂ hu12 => by
      have := hS₀_conv hs₁ hs₂ hu₁ hu₂ hu12
      simpa [F, ← add_smul, hu12] using this
    refine ⟨hb_mem, ha_mem, fun s =>
      ⟨fun hs => ⟨csInf_le hF_c.bddBelow hs, le_csSup hF_c.bddAbove hs⟩,
      fun ⟨hlo, hhi⟩ => ?_⟩⟩
    exact hF_conv.ordConnected.out ha_mem hb_mem ⟨hlo, hhi⟩
  -- Relate `S₁` to `S₀` via `bodySteinerSymmDir` translation invariance!
  have hS₁_fib : ∀ x : H, ∀ s : ℝ,
      (s, x) ∈ S₁ ↔ x ∈ Prod.snd '' S₀ ∧ |s| ≤ L x := by
    intro x s
    have hK₀_eq : (K₀ : Set E) = (fun y => y - t₀ • u) '' ((K + bodySingleton (-z₀)) : Set E) := by
      ext y; simp only [K₀, ConvexBody.coe_add, coe_bodySingleton, Set.mem_add,
        Set.mem_singleton_iff, mem_image]
      constructor
      · rintro ⟨w, hw, _, rfl, rfl⟩
        exact ⟨w + (-z₀), ⟨w, hw, -z₀, rfl, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, _, rfl, rfl⟩, rfl⟩
        exact ⟨w, hw, -z₀ - t₀ • u, rfl, by abel⟩
    have hKS₁_eq : KS₁ = bodySteinerSymmDir hu (K + bodySingleton (-z₀)) :=
      (bodySteinerSymmDir_translate_orth hu K (by rw [inner_neg_left, hz₀_orth, neg_zero])).symm
    -- Shifting `K₁ = K + {-z₀}` by `-t₀ • u` shifts every fiber of `Φ '' K₁` by `-t₀`.
    let S_K₁ : Set (ℝ × H) := Φ '' ((K + bodySingleton (-z₀)) : Set E)
    have hS₀_shift : S₀ = (fun p : ℝ × H => (p.1 - t₀, p.2)) '' S_K₁ := by
      have hΦ_shift : ∀ w : E, Φ (w - t₀ • u) = ((Φ w).1 - t₀, (Φ w).2) := fun w => by
        apply Prod.ext
        · dsimp only [Φ]
          rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
            show (orthoSplitProd hu u).1 = ⟪u, u⟫ from by rw [orthoSplitProd_apply hu u],
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        · apply Subtype.ext
          dsimp only [Φ]
          rw [map_sub, map_smul, Prod.snd_sub, Prod.smul_snd, Submodule.coe_sub, Submodule.coe_smul,
            show ((orthoSplitProd hu u).2 : E) = u - ⟪u, u⟫ • u from by
              rw [orthoSplitProd_apply hu u],
            real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self, smul_zero, sub_zero]
      ext ⟨r, y⟩
      simp only [S₀, S_K₁, hK₀_eq, mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hΦ⟩
        refine ⟨Φ w, ⟨w, hw, rfl⟩, ?_⟩
        rw [hΦ_shift w] at hΦ; exact hΦ
      · rintro ⟨_, ⟨w, hw, rfl⟩, hΦ⟩
        refine ⟨w - t₀ • u, ⟨w, hw, rfl⟩, ?_⟩
        rw [hΦ_shift w]; exact hΦ
    have hS₁_def : S₁ = steinerSymm S_K₁ := by
      dsimp only [S₁, S_K₁]
      rw [hKS₁_eq, coe_bodySteinerSymmDir]
      exact image_steinerSymmDir hu _
    have hfib_shift : {r : ℝ | (r, x) ∈ S₀} = (fun r => r - t₀) '' {r : ℝ | (r, x) ∈ S_K₁} := by
      ext r; simp only [hS₀_shift, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨⟨r', x'⟩, hr', h1⟩
        obtain ⟨hr_eq, rfl⟩ := Prod.mk.inj h1
        exact ⟨r', hr', hr_eq⟩
      · rintro ⟨r', hr', rfl⟩; exact ⟨(r', x), hr', rfl⟩
    have hproj_eq : x ∈ Prod.snd '' S₀ ↔ x ∈ Prod.snd '' S_K₁ := by
      simp only [hS₀_shift, mem_image]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨(p.1 - t₀, p.2), ⟨p, hp, rfl⟩, rfl⟩
    have hlen_eq : ∀ (hne_x : ({r : ℝ | (r, x) ∈ S_K₁}).Nonempty),
        (steinerUpper S_K₁ x - steinerLower S_K₁ x) / 2 = L x := fun hne_x => by
      have hF_bdd : BddAbove {r : ℝ | (r, x) ∈ S_K₁} ∧ BddBelow {r : ℝ | (r, x) ∈ S_K₁} := by
        have hc : IsCompact S_K₁ := ((K + bodySingleton (-z₀)).isCompact).image hΦ_cont
        obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
        refine ⟨⟨R, fun r hr => ?_⟩, ⟨-R, fun r hr => ?_⟩⟩
        · have h1 := hR hr
          rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
          exact (le_abs_self r).trans ((le_max_left _ _).trans h1)
        · have h1 := hR hr
          rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
          exact (abs_le.mp ((le_max_left _ _).trans h1)).1
      have hsup : b x = steinerUpper S_K₁ x - t₀ := by
        dsimp only [b, steinerUpper]; rw [hfib_shift]
        refine le_antisymm
          (csSup_le (hne_x.image _) (by
            rintro _ ⟨r, hr, rfl⟩; exact sub_le_sub_right (le_csSup hF_bdd.1 hr) t₀)) ?_
        have hbdd_im : BddAbove ((fun r => r - t₀) '' {r : ℝ | (r, x) ∈ S_K₁}) :=
          ⟨sSup {r : ℝ | (r, x) ∈ S_K₁} - t₀, by
            rintro _ ⟨r, hr, rfl⟩; exact sub_le_sub_right (le_csSup hF_bdd.1 hr) t₀⟩
        have h1 : sSup {r : ℝ | (r, x) ∈ S_K₁} ≤
            sSup ((fun r => r - t₀) '' {r : ℝ | (r, x) ∈ S_K₁}) + t₀ :=
          csSup_le hne_x fun r hr => by
            have := le_csSup hbdd_im ⟨r, hr, rfl⟩; linarith
        exact sub_le_iff_le_add.mpr h1
      have hinf : a x = steinerLower S_K₁ x - t₀ := by
        dsimp only [a, steinerLower]; rw [hfib_shift]
        refine le_antisymm ?_
          (le_csInf (hne_x.image _) (by
            rintro _ ⟨r, hr, rfl⟩; exact sub_le_sub_right (csInf_le hF_bdd.2 hr) t₀))
        have hbdd_im : BddBelow ((fun r => r - t₀) '' {r : ℝ | (r, x) ∈ S_K₁}) :=
          ⟨sInf {r : ℝ | (r, x) ∈ S_K₁} - t₀, by
            rintro _ ⟨r, hr, rfl⟩; exact sub_le_sub_right (csInf_le hF_bdd.2 hr) t₀⟩
        have h1 : sInf ((fun r => r - t₀) '' {r : ℝ | (r, x) ∈ S_K₁}) + t₀ ≤
            sInf {r : ℝ | (r, x) ∈ S_K₁} :=
          le_csInf hne_x fun r hr => by
            have := csInf_le hbdd_im ⟨r, hr, rfl⟩; linarith
        exact le_sub_iff_add_le.mpr h1
      dsimp only [L]; rw [hsup, hinf]; ring
    rw [hS₁_def]
    simp only [steinerSymm, mem_ofPred_eq]
    constructor
    · rintro ⟨hne_x, habs⟩
      have hx_K₁ : x ∈ Prod.snd '' S_K₁ := by rcases hne_x with ⟨t, ht⟩; exact ⟨(t, x), ht, rfl⟩
      have hx_S₀ : x ∈ Prod.snd '' S₀ := hproj_eq.mpr hx_K₁
      have hlen := hlen_eq hne_x
      exact ⟨hx_S₀, hlen ▸ habs⟩
    · rintro ⟨hx_S₀, habs⟩
      have hx_K₁ : x ∈ Prod.snd '' S_K₁ := hproj_eq.mp hx_S₀
      rcases hx_K₁ with ⟨⟨t, y⟩, ht, htx⟩
      dsimp only at htx; subst htx
      have hlen := hlen_eq ⟨t, ht⟩
      exact ⟨⟨t, ht⟩, hlen.symm ▸ habs⟩
  -- For `x ∈ U`, `L x > 0` and `(0, x) ∈ interior S₁`.
  have h0x_int : ∀ x ∈ U, (0 : ℝ) < L x ∧ ((0 : ℝ), x) ∈ interior S₁ := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0S₀)
    obtain ⟨δ, hδ, hUball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    -- Find `y` on the ray past `x` in `U` so `x` is a strict convex combination of `0` and `y`.
    have hL0_pos : 0 < L 0 := by
      have hpos : (ε / 2, (0 : H)) ∈ S₀ := hball (by
        rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero,
          Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact max_lt (half_lt_self hε) hε)
      have hneg : (-(ε / 2), (0 : H)) ∈ S₀ := hball (by
        rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero,
          Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
        exact max_lt (half_lt_self hε) hε)
      have h0_mem : (0 : H) ∈ Prod.snd '' S₀ := interior_subset h0U
      have h1 := ((hfib_S₀ 0 h0_mem).2.2 (ε / 2)).mp hpos
      have h2 := ((hfib_S₀ 0 h0_mem).2.2 (-(ε / 2))).mp hneg
      simp only [L]; linarith
    have hL_conc : ConcaveOn ℝ (Prod.snd '' S₀) L := by
      refine ⟨hS₀_conv.linear_image (LinearMap.snd ℝ ℝ H),
        fun x₁ hx₁ x₂ hx₂ u₁ u₂ hu₁ hu₂ hu12 => ?_⟩
      obtain ⟨hb1, ha1, _⟩ := hfib_S₀ x₁ hx₁
      obtain ⟨hb2, ha2, _⟩ := hfib_S₀ x₂ hx₂
      have hx12 : u₁ • x₁ + u₂ • x₂ ∈ Prod.snd '' S₀ :=
        (hS₀_conv.linear_image (LinearMap.snd ℝ ℝ H)) hx₁ hx₂ hu₁ hu₂ hu12
      have hcomb_b := hS₀_conv hb1 hb2 hu₁ hu₂ hu12
      have hcomb_a := hS₀_conv ha1 ha2 hu₁ hu₂ hu12
      have hb_le : u₁ * b x₁ + u₂ * b x₂ ≤ b (u₁ • x₁ + u₂ • x₂) :=
        ((hfib_S₀ _ hx12).2.2 _).mp hcomb_b |>.2
      have ha_le : a (u₁ • x₁ + u₂ • x₂) ≤ u₁ * a x₁ + u₂ * a x₂ :=
        ((hfib_S₀ _ hx12).2.2 _).mp hcomb_a |>.1
      simp only [smul_eq_mul, L]; linarith
    -- Construct a small ball around `(0, x)` inside `S₁`.
    have hL_pos : 0 < L x := by
      by_cases hx0 : x = 0
      · exact hx0 ▸ hL0_pos
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set t : ℝ := δ / (2 * ‖x‖)
      have ht_pos : 0 < t := div_pos hδ (by positivity)
      let y : H := (1 + t) • x
      have hyU : y ∈ Prod.snd '' S₀ := hUball (by
        rw [mem_ball, dist_eq_norm]
        have : y - x = t • x := by dsimp only [y]; module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        dsimp only [t]
        have hmul : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
        linarith)
      have hLy_nn : 0 ≤ L y := by
        obtain ⟨hb, ha, hiff⟩ := hfib_S₀ y hyU
        have := (hiff (b y)).mp hb
        simp only [L]; linarith
      have hx_eq : x = (t / (1 + t)) • (0 : H) + (1 / (1 + t)) • y := by
        dsimp only [y]
        rw [smul_zero, zero_add, smul_smul, one_div_mul_cancel (by linarith), one_smul]
      have hcomb : (t / (1 + t)) • L 0 + (1 / (1 + t)) • L y ≤
          L ((t / (1 + t)) • (0 : H) + (1 / (1 + t)) • y) :=
        hL_conc.2 (interior_subset h0U) hyU
          (div_nonneg ht_pos.le (by linarith)) (div_nonneg zero_le_one (by linarith))
          (by rw [← add_div, add_comm, div_self (by linarith)])
      simp only [smul_eq_mul] at hcomb
      rw [← hx_eq] at hcomb
      have hterm1 : 0 < t / (1 + t) * L 0 := mul_pos (div_pos ht_pos (by linarith)) hL0_pos
      have hterm2 : 0 ≤ 1 / (1 + t) * L y :=
        mul_nonneg (div_nonneg zero_le_one (by linarith)) hLy_nn
      linarith
    refine ⟨hL_pos, ?_⟩
    -- Since `x ∈ U` and `L x > 0`, `(0, x)` lies in `interior S₁`.
    have hL_cont : ContinuousOn L U := by
      have hneg : ContinuousOn (fun y => -L y) U := hL_conc.neg.continuousOn_interior
      simpa using hneg.neg
    have hnhds : ∀ᶠ y in 𝓝 x, L x / 2 < L y := by
      have hcont_at : ContinuousAt L x := hL_cont.continuousAt (hU_open.mem_nhds hx)
      exact hcont_at.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
    obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp (hnhds.and (hU_open.mem_nhds hx))
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨min δ' (L x / 2), lt_min hδ' (half_pos hL_pos), fun p hp => ?_⟩)
    rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_def] at hp
    have hp1 : |p.1| < L x / 2 := (le_max_left _ _).trans_lt (hp.trans_le (min_le_right _ _))
    have hp2 : p.2 ∈ ball x δ' := by
      rw [mem_ball, dist_eq_norm]
      exact (le_max_right _ _).trans_lt (hp.trans_le (min_le_left _ _))
    have ⟨hLp2, hp2U⟩ := hball' hp2
    exact (hS₁_fib p.2 p.1).mpr ⟨interior_subset hp2U, by linarith⟩
  -- Step 1: Show `M = (L 0)⁻¹`.
  have hL0_pos : 0 < L 0 := (h0x_int 0 h0U).1
  have hM_eq : M = (L 0)⁻¹ := by
    have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
    have hle : M ≤ (L 0)⁻¹ := by
      refine csSup_le ⟨0, ⟨(0, 0), h0Q, rfl⟩⟩ ?_
      rintro _ ⟨⟨t, y⟩, htyQ, rfl⟩
      have h0L : (L 0, (0 : H)) ∈ S₁ := (hS₁_fib 0 (L 0)).mpr
        ⟨interior_subset h0U, by rw [abs_of_pos hL0_pos]⟩
      have hpair := hQS_pair (t, y) htyQ (L 0, 0) h0L
      rw [inner_zero_right, add_zero] at hpair
      rw [inv_eq_one_div, le_div_iff₀ hL0_pos]; linarith
    have hge : (L 0)⁻¹ ≤ M := by
      have hnot_int : (L 0, (0 : H)) ∉ interior S₁ := by
        intro hint
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
        have hmem : (L 0 + ε / 2, (0 : H)) ∈ S₁ := hball (by
          rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
            add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
          exact max_lt (half_lt_self hε) hε)
        have hle' := ((hS₁_fib 0 (L 0 + ε / 2)).mp hmem).2
        rw [abs_of_pos (by linarith)] at hle'
        linarith
      obtain ⟨f, hlt⟩ := geometric_hahn_banach_open_point hS₁_conv.interior isOpen_interior hnot_int
      set α : ℝ := f (L 0, 0)
      have hα_pos : 0 < α := by
        have h := hlt (0, 0) h0S₁'
        rwa [show ((0 : ℝ), (0 : H)) = 0 from rfl, map_zero] at h
      -- Represent `f` via Riesz representation on `E` through `Φ`.
      let g : E →L[ℝ] ℝ := f.comp Φ.toContinuousLinearEquiv.toContinuousLinearMap
      let wE : E := (InnerProductSpace.toDual ℝ E).symm g
      have hpair_f : ∀ p : ℝ × H, f p = (Φ wE).1 * p.1 + ⟪(Φ wE).2, p.2⟫ := fun p => by
        have h1 : f p = g (Φ.symm p) := by simp [g]
        rw [h1, ← InnerProductSpace.toDual_symm_apply, hip_Φ, LinearEquiv.apply_symm_apply]
      have hQ_mem : (α⁻¹ • Φ wE) ∈ Q := by
        refine ⟨α⁻¹ • wE, ?_, map_smul Φ _ _⟩
        intro x hx
        have hle_α : f (Φ x) ≤ α := by
          have hcl : Φ x ∈ closure (interior S₁) := by
            have : closure (interior S₁) = S₁ :=
              hS₁_conv.closure_interior_eq_closure_of_nonempty_interior ⟨(0, 0), h0S₁'⟩ |>.trans
                hS₁_c.isClosed.closure_eq
            rw [this]; exact ⟨x, hx, rfl⟩
          exact (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
            (fun p hp => (hlt p hp).le) hcl
        have h1 : ⟪x, α⁻¹ • wE⟫ = α⁻¹ * f (Φ x) := by
          rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
          simp [g]
        rw [h1, inv_mul_eq_div, div_le_one hα_pos]
        exact hle_α
      have ht_ge : (L 0)⁻¹ ≤ (α⁻¹ • Φ wE).1 := by
        have h1 : α = (Φ wE).1 * L 0 := by
          have := hpair_f (L 0, 0)
          rw [inner_zero_right, add_zero] at this
          exact this
        have h2 : (α⁻¹ • Φ wE).1 * L 0 = 1 := by
          rw [Prod.smul_fst, smul_eq_mul, mul_assoc, ← h1, inv_mul_cancel₀ hα_pos.ne']
        rw [inv_eq_one_div, div_le_iff₀ hL0_pos]; linarith
      exact ht_ge.trans (le_csSup (hQc.image continuous_fst).bddAbove ⟨α⁻¹ • Φ wE, hQ_mem, rfl⟩)
    exact le_antisymm hle hge
  -- Step 2: Extract a single global vector `v_* ∈ H` as a cluster point of `v(t) = t⁻¹ • c(t)`.
  choose c hc_pos hc_neg using htrans
  have hc_pos' : ∀ t (ht : t ∈ Ioo 0 M),
      c t ht +ᵥ {y : H | (t, y) ∈ P} = {y : H | (t, y) ∈ Q} := hc_pos
  have hc_neg' : ∀ t (ht : t ∈ Ioo 0 M),
      (-c t ht) +ᵥ {y : H | (-t, y) ∈ P} = {y : H | (t, y) ∈ Q} := hc_neg
  let v : (t : ℝ) → t ∈ Ioo 0 M → H := fun t ht => t⁻¹ • c t ht
  -- `c t ht` lies in `Prod.snd '' Q - Prod.snd '' P`, so `v(t)` is bounded on `[M/2, M)`.
  have hc_bdd : ∃ R : ℝ, ∀ t (ht : t ∈ Ioo 0 M), ‖c t ht‖ ≤ R := by
    obtain ⟨RQ, hRQ⟩ := hQc.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
    obtain ⟨RP, hRP⟩ := hPc.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
    refine ⟨RQ + RP, fun t ht => ?_⟩
    -- Pick a point `y ∈ sliceQ t` (nonempty since `t ∈ (0, M)`).
    have hsliceQ_ne : ({y : H | (t, y) ∈ Q}).Nonempty := by
      have ht_lt : t < sSup (Prod.fst '' Q) := ht.2
      have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
      obtain ⟨_, ⟨⟨s, y⟩, hsyQ, rfl⟩, hts⟩ :=
        exists_lt_of_lt_csSup (s := Prod.fst '' Q) ⟨0, (0, 0), h0Q, rfl⟩ ht_lt
      have hlam0 : 0 ≤ t / s := div_nonneg ht.1.le (by linarith [ht.1])
      have hlam1 : t / s ≤ 1 := (div_le_one (by linarith [ht.1])).mpr hts.le
      have hQconv : Convex ℝ Q := (convex_polarBody _).linear_image Φ.toLinearMap
      have hmem := hQconv hsyQ h0Q hlam0 (sub_nonneg.mpr hlam1) (by ring)
      refine ⟨(t / s) • y, ?_⟩
      simpa [smul_zero, add_zero, div_mul_cancel₀ _ (by linarith [ht.1] : s ≠ 0)] using hmem
    obtain ⟨y, hyQ⟩ := hsliceQ_ne
    have hyP : y - c t ht ∈ {z : H | (t, z) ∈ P} := by
      rw [← hc_pos' t ht] at hyQ
      rcases hyQ with ⟨z, hz, hzy⟩
      dsimp only at hzy; rw [vadd_eq_add] at hzy
      rw [← hzy, add_sub_cancel_left]; exact hz
    have hnorm_y : ‖y‖ ≤ RQ := by
      have h1 := hRQ hyQ
      rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
      exact (le_max_right _ _).trans h1
    have hnorm_yc : ‖y - c t ht‖ ≤ RP := by
      have h1 := hRP hyP
      rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
      exact (le_max_right _ _).trans h1
    have hceq : c t ht = y - (y - c t ht) := by abel
    rw [hceq]
    exact (norm_sub_le _ _).trans (add_le_add hnorm_y hnorm_yc)
  obtain ⟨Rc, hRc⟩ := hc_bdd
  -- Pick `t_n = (1 - 1 / (n + 2)) * M → M⁻` and extract a convergent subsequence of `v(t_n)`.
  let tseq : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * M
  have htseq_mem : ∀ n : ℕ, tseq n ∈ Ioo 0 M := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨mul_pos (sub_pos.mpr h1) hM_pos,
      (mul_lt_iff_lt_one_left hM_pos).mpr (by linarith [div_pos one_pos hn])⟩
  have htseq_tendsto : Tendsto tseq atTop (𝓝 M) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
    simpa [tseq, sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const M
  have hv_seq_mem : ∀ n : ℕ,
      v (tseq n) (htseq_mem n) ∈ closedBall (0 : H) (2 * Rc / M) := fun n => by
    rw [mem_closedBall_zero_iff]
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htseq_mem n).1)]
    have hge : M / 2 ≤ tseq n := by
      dsimp only [tseq]
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      nlinarith
    have hinv_le : (tseq n)⁻¹ ≤ 2 / M := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ (htseq_mem n).1 hM_pos).mpr (by linarith)
    calc
      (tseq n)⁻¹ * ‖c (tseq n) (htseq_mem n)‖
        ≤ (2 / M) * Rc := mul_le_mul hinv_le (hRc _ _) (norm_nonneg _) (by positivity)
      _ = 2 * Rc / M := by ring
  obtain ⟨v_star, _, φ_sub, hφ_mono, hv_tendsto⟩ :=
    (isCompact_closedBall (0 : H) (2 * Rc / M)).tendsto_subseq hv_seq_mem
  have hv_t : Tendsto (fun n => v (tseq (φ_sub n)) (htseq_mem (φ_sub n))) atTop (𝓝 v_star) :=
    hv_tendsto
  have ht_sub_tendsto : Tendsto (fun n => tseq (φ_sub n)) atTop (𝓝 M) :=
    htseq_tendsto.comp hφ_mono.tendsto_atTop
  -- Helper: any `(t₀, y₀) ∈ Q` with `0 < t₀ ≤ M` yields `v_s ∈ H` with `(±t₀, y₀ ∓ t₀ • v_s) ∈ P`.
  have hlimit_P : ∀ t₀ ∈ Ioc 0 M, ∀ y₀ : H, (t₀, y₀) ∈ Q →
      ∃ v_s : H, (t₀, y₀ - t₀ • v_s) ∈ P ∧ (-t₀, y₀ + t₀ • v_s) ∈ P := by
    intro t₀ ht₀ y₀ hty₀
    by_cases hlt : t₀ < M
    · refine ⟨v t₀ ⟨ht₀.1, hlt⟩, ?_, ?_⟩
      · have h1 : y₀ ∈ c t₀ ⟨ht₀.1, hlt⟩ +ᵥ {y : H | (t₀, y) ∈ P} := by
          rw [hc_pos' t₀ ⟨ht₀.1, hlt⟩]; exact hty₀
        rcases h1 with ⟨z, hz, hzy⟩
        have hz_eq : z = y₀ - t₀ • v t₀ ⟨ht₀.1, hlt⟩ := by
          dsimp only [v]; dsimp only at hzy; rw [vadd_eq_add] at hzy
          rw [smul_smul, mul_inv_cancel₀ ht₀.1.ne', one_smul, ← hzy]
          abel
        exact hz_eq ▸ hz
      · have h1 : y₀ ∈ (-c t₀ ⟨ht₀.1, hlt⟩) +ᵥ {y : H | (-t₀, y) ∈ P} := by
          rw [hc_neg' t₀ ⟨ht₀.1, hlt⟩]; exact hty₀
        rcases h1 with ⟨z, hz, hzy⟩
        have hz_eq : z = y₀ + t₀ • v t₀ ⟨ht₀.1, hlt⟩ := by
          dsimp only [v]; dsimp only at hzy; rw [vadd_eq_add] at hzy
          rw [smul_smul, mul_inv_cancel₀ ht₀.1.ne', one_smul, ← hzy]
          abel
        exact hz_eq ▸ hz
    · have ht₀_eq : t₀ = M := le_antisymm ht₀.2 (not_lt.mp hlt)
      subst ht₀_eq
      refine ⟨v_star, ?_, ?_⟩
      · have hmem_n : ∀ n : ℕ,
            (tseq (φ_sub n), (tseq (φ_sub n) / M) • y₀ -
              tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))) ∈ P := fun n => by
          have hlam0 : 0 ≤ tseq (φ_sub n) / M := div_nonneg (htseq_mem _).1.le hM_pos.le
          have hlam1 : tseq (φ_sub n) / M ≤ 1 := (div_le_one hM_pos).mpr (htseq_mem _).2.le
          have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
          have hQconv : Convex ℝ Q := (convex_polarBody _).linear_image Φ.toLinearMap
          have hyQ : (tseq (φ_sub n) / M) • y₀ ∈ {y : H | (tseq (φ_sub n), y) ∈ Q} := by
            have h1 := hQconv hty₀ h0Q hlam0 (sub_nonneg.mpr hlam1) (by ring)
            simpa [smul_zero, add_zero, div_mul_cancel₀ _ hM_pos.ne'] using h1
          rw [← hc_pos' (tseq (φ_sub n)) (htseq_mem (φ_sub n))] at hyQ
          rcases hyQ with ⟨z, hz, hzy⟩
          have hz_eq : z = (tseq (φ_sub n) / M) • y₀ -
              tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n)) := by
            dsimp only [v]
            dsimp only at hzy; rw [vadd_eq_add] at hzy
            rw [smul_smul, mul_inv_cancel₀ (htseq_mem _).1.ne', one_smul, ← hzy]
            abel
          exact hz_eq ▸ hz
        have htend : Tendsto (fun n => (tseq (φ_sub n),
            (tseq (φ_sub n) / M) • y₀ - tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))))
            atTop (𝓝 (M, y₀ - M • v_star)) := by
          refine ht_sub_tendsto.prodMk_nhds ?_
          have h1 : Tendsto (fun n => (tseq (φ_sub n) / M) • y₀) atTop (𝓝 ((M / M) • y₀)) :=
            (ht_sub_tendsto.div_const M).smul_const y₀
          rw [div_self hM_pos.ne', one_smul] at h1
          exact h1.sub (ht_sub_tendsto.smul hv_t)
        exact hPc.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_n)
      · have hmem_n : ∀ n : ℕ,
            (-tseq (φ_sub n), (tseq (φ_sub n) / M) • y₀ +
              tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))) ∈ P := fun n => by
          have hlam0 : 0 ≤ tseq (φ_sub n) / M := div_nonneg (htseq_mem _).1.le hM_pos.le
          have hlam1 : tseq (φ_sub n) / M ≤ 1 := (div_le_one hM_pos).mpr (htseq_mem _).2.le
          have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
          have hQconv : Convex ℝ Q := (convex_polarBody _).linear_image Φ.toLinearMap
          have hyQ : (tseq (φ_sub n) / M) • y₀ ∈ {y : H | (tseq (φ_sub n), y) ∈ Q} := by
            have h1 := hQconv hty₀ h0Q hlam0 (sub_nonneg.mpr hlam1) (by ring)
            simpa [smul_zero, add_zero, div_mul_cancel₀ _ hM_pos.ne'] using h1
          rw [← hc_neg' (tseq (φ_sub n)) (htseq_mem (φ_sub n))] at hyQ
          rcases hyQ with ⟨z, hz, hzy⟩
          have hz_eq : z = (tseq (φ_sub n) / M) • y₀ +
              tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n)) := by
            dsimp only [v]
            dsimp only at hzy; rw [vadd_eq_add] at hzy
            rw [smul_smul, mul_inv_cancel₀ (htseq_mem _).1.ne', one_smul, ← hzy]
            abel
          exact hz_eq ▸ hz
        have htend : Tendsto (fun n => (-tseq (φ_sub n),
            (tseq (φ_sub n) / M) • y₀ + tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))))
            atTop (𝓝 (-M, y₀ + M • v_star)) := by
          refine ht_sub_tendsto.neg.prodMk_nhds ?_
          have h1 : Tendsto (fun n => (tseq (φ_sub n) / M) • y₀) atTop (𝓝 ((M / M) • y₀)) :=
            (ht_sub_tendsto.div_const M).smul_const y₀
          rw [div_self hM_pos.ne', one_smul] at h1
          exact h1.add (ht_sub_tendsto.smul hv_t)
        exact hPc.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_n)
  -- Step 3: Prove `m x = ⟪v_star, x⟫` for every `x ∈ U`!
  have hm_eq : ∀ x ∈ U, m x = ⟪v_star, x⟫ := by
    intro x₀ hx₀
    by_cases hx0 : x₀ = 0
    · -- At `x₀ = 0`, `m 0 = 0` directly from `(±M, y ∓ M • v_star) ∈ P`.
      subst hx0
      rw [inner_zero_right]
      -- Pick any `(M, y₀) ∈ Q` (attained by compactness of `Q`).
      obtain ⟨⟨sM, y₀⟩, hy₀Q, hsM⟩ := hQc.exists_isMaxOn
        ⟨(0, 0), ⟨0, fun x _ => by simp, map_zero Φ⟩⟩ continuous_fst.continuousOn
      have hsM_eq : sM = M := by
        refine le_antisymm (le_csSup (hQc.image continuous_fst).bddAbove ⟨(sM, y₀), hy₀Q, rfl⟩) ?_
        exact csSup_le ⟨0, ⟨(0, 0), ⟨0, fun x _ => by simp, map_zero Φ⟩, rfl⟩⟩
          (by rintro _ ⟨p, hp, rfl⟩; exact hsM hp)
      subst hsM_eq
      obtain ⟨_, hP1, hP2⟩ := hlimit_P M ⟨hM_pos, le_rfl⟩ y₀ hy₀Q
      obtain ⟨hb0, ha0, _⟩ := hfib_S₀ 0 (interior_subset h0U)
      have h1 := hPQ_pair _ hP1 _ hb0
      have h2 := hPQ_pair _ hP2 _ ha0
      rw [inner_zero_right, add_zero] at h1 h2
      have hML : M * L 0 = 1 := by rw [hM_eq, inv_mul_cancel₀ hL0_pos.ne']
      dsimp only [m, L] at hML ⊢
      nlinarith
    -- For `x₀ ∈ U \ {0}`, restrict to the ray `s ↦ s • x₀` on `I = {s | s • x₀ ∈ U}`.
    let I : Set ℝ := {s : ℝ | s • x₀ ∈ U}
    have h0I : (0 : ℝ) ∈ I := by simpa [I] using h0U
    have h1I : (1 : ℝ) ∈ I := by simpa [I] using hx₀
    have hI_open : IsOpen I := hU_open.preimage (continuous_id.smul continuous_const)
    have hI_bdd : BddAbove I := by
      obtain ⟨R, hR⟩ := hS₀_c.isBounded.subset_closedBall ((0 : ℝ), (0 : H))
      refine ⟨R / ‖x₀‖, fun s hs => ?_⟩
      obtain ⟨⟨t, _⟩, htS, rfl⟩ := interior_subset hs
      have h1 := hR htS
      rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def] at h1
      have h2 : |s| * ‖x₀‖ ≤ R := by
        have := (le_max_right _ _).trans h1
        rwa [norm_smul, Real.norm_eq_abs] at this
      exact (le_div_iff₀ (norm_pos_iff.mpr hx0)).mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg x₀)).trans h2)
    set s_hi : ℝ := sSup I
    have hs_hi_gt1 : 1 < s_hi := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds h1I)
      have hmem : 1 + δ / 2 ∈ I := hball (by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      linarith [le_csSup hI_bdd hmem]
    have hI_sub : Ioo 0 s_hi ⊆ I := fun s hs => by
      obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup ⟨1, h1I⟩ hs.2
      have hI_conv : Convex ℝ I := fun r₁ hr₁ r₂ hr₂ u₁ u₂ hu₁ hu₂ hu12 => by
        change (u₁ * r₁ + u₂ * r₂) • x₀ ∈ U
        rw [add_smul, mul_smul, mul_smul]
        exact hU_conv hr₁ hr₂ hu₁ hu₂ hu12
      exact hI_conv.ordConnected.out h0I hs' ⟨hs.1.le, hss'.le⟩
    let β : ℝ → ℝ := fun s => b (s • x₀)
    let α : ℝ → ℝ := fun s => -a (s • x₀)
    let ℓ : ℝ → ℝ := fun s => L (s • x₀)
    let μ : ℝ → ℝ := fun s => m (s • x₀)
    -- Step 3A: Supergradient pairs on `Ioo 0 s_hi` ⇒ `μ s / s` is constant on `Ioo 0 s_hi`.
    have hsupp : ∀ s ∈ Ioo 0 s_hi, ∃ p q : ℝ,
        (∀ r ∈ Ioo 0 s_hi, β r ≤ β s + (p + q) * (r - s)) ∧
        (∀ r ∈ Ioo 0 s_hi, α r ≤ α s + (p - q) * (r - s)) ∧
        (β s - α s) / 2 = q * s := by
      intro s hs
      have hsU : s • x₀ ∈ U := hI_sub hs
      have hnot_int : (ℓ s, s • x₀) ∉ interior S₁ := by
        intro hint
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
        have hmem : (ℓ s + ε / 2, s • x₀) ∈ S₁ := hball (by
          rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
            add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
          exact max_lt (half_lt_self hε) hε)
        have hle' := ((hS₁_fib (s • x₀) (ℓ s + ε / 2)).mp hmem).2
        have hℓ_pos : 0 < ℓ s := (h0x_int (s • x₀) hsU).1
        rw [abs_of_pos (by linarith)] at hle'
        linarith
      obtain ⟨f, hlt⟩ := geometric_hahn_banach_open_point hS₁_conv.interior isOpen_interior hnot_int
      set c_hb : ℝ := f (ℓ s, s • x₀)
      have hc_pos_hb : 0 < c_hb := by
        have h := hlt (0, 0) h0S₁'
        rwa [show ((0 : ℝ), (0 : H)) = 0 from rfl, map_zero] at h
      let g : E →L[ℝ] ℝ := f.comp Φ.toContinuousLinearEquiv.toContinuousLinearMap
      let wE : E := (InnerProductSpace.toDual ℝ E).symm g
      have hpair_f : ∀ p : ℝ × H, f p = (Φ wE).1 * p.1 + ⟪(Φ wE).2, p.2⟫ := fun p => by
        have h1 : f p = g (Φ.symm p) := by simp [g]
        rw [h1, ← InnerProductSpace.toDual_symm_apply, hip_Φ, LinearEquiv.apply_symm_apply]
      let q_pt : ℝ × H := c_hb⁻¹ • Φ wE
      have hq_Q : q_pt ∈ Q := by
        refine ⟨c_hb⁻¹ • wE, ?_, map_smul Φ _ _⟩
        intro x hx
        have hle_c : f (Φ x) ≤ c_hb := by
          have hcl : Φ x ∈ closure (interior S₁) := by
            have : closure (interior S₁) = S₁ :=
              hS₁_conv.closure_interior_eq_closure_of_nonempty_interior ⟨(0, 0), h0S₁'⟩ |>.trans
                hS₁_c.isClosed.closure_eq
            rw [this]; exact ⟨x, hx, rfl⟩
          exact (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
            (fun p hp => (hlt p hp).le) hcl
        have h1 : ⟪x, c_hb⁻¹ • wE⟫ = c_hb⁻¹ * f (Φ x) := by
          rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]; simp [g]
        rw [h1, inv_mul_eq_div, div_le_one hc_pos_hb]; exact hle_c
      have hsupp_eq : q_pt.1 * ℓ s + ⟪q_pt.2, s • x₀⟫ = 1 := by
        have h1 : (Φ wE).1 * ℓ s + ⟪(Φ wE).2, s • x₀⟫ = c_hb := (hpair_f (ℓ s, s • x₀)).symm
        dsimp only [q_pt]
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
          mul_assoc, ← mul_add, h1, inv_mul_cancel₀ hc_pos_hb.ne']
      have hq1_pos : 0 < q_pt.1 := by
        have h0x_lt : ⟪q_pt.2, s • x₀⟫ < 1 := by
          have h1 := hlt ((0 : ℝ), s • x₀) (h0x_int (s • x₀) hsU).2
          rw [hpair_f, mul_zero, zero_add] at h1
          dsimp only [q_pt]; rw [Prod.smul_snd, inner_smul_left, RCLike.conj_to_real]
          exact (inv_mul_lt_iff₀ hc_pos_hb).mpr (by linarith)
        have hℓ_pos : 0 < ℓ s := (h0x_int (s • x₀) hsU).1
        nlinarith
      have hq1_le : q_pt.1 ≤ M :=
        le_csSup (hQc.image continuous_fst).bddAbove ⟨q_pt, hq_Q, rfl⟩
      obtain ⟨v_s, hP1, hP2⟩ := hlimit_P q_pt.1 ⟨hq1_pos, hq1_le⟩ q_pt.2 hq_Q
      refine ⟨-⟪q_pt.2, x₀⟫ / q_pt.1, ⟪v_s, x₀⟫, ?_, ?_, ?_⟩
      · intro r hr
        have h1 := hPQ_pair _ hP1 (β r, r • x₀) (hfib_S₀ _ (interior_subset (hI_sub hr))).1
        have h2 := hPQ_pair _ hP1 (β s, s • x₀) (hfib_S₀ _ (interior_subset hsU)).1
        have h3 := hPQ_pair _ hP2 (a (s • x₀), s • x₀) (hfib_S₀ _ (interior_subset hsU)).2.1
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h1 h2
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h3
        rw [inner_smul_right] at hsupp_eq
        have h2_eq : q_pt.1 * β s + s * ⟪q_pt.2, x₀⟫ - q_pt.1 * (s * ⟪v_s, x₀⟫) = 1 := by
          dsimp only [ℓ, L, β] at hsupp_eq h2 h3 ⊢; linarith
        have hdiv : (-⟪q_pt.2, x₀⟫ / q_pt.1 + ⟪v_s, x₀⟫) * (r - s) =
            (q_pt.1 * ⟪v_s, x₀⟫ - ⟪q_pt.2, x₀⟫) * (r - s) / q_pt.1 := by
          field_simp [hq1_pos.ne']; ring
        rw [hdiv]
        have hle' : β r - β s ≤ (q_pt.1 * ⟪v_s, x₀⟫ - ⟪q_pt.2, x₀⟫) * (r - s) / q_pt.1 :=
          (le_div_iff₀ hq1_pos).mpr (by linarith)
        linarith
      · intro r hr
        have h1 := hPQ_pair _ hP2 (a (r • x₀), r • x₀) (hfib_S₀ _ (interior_subset (hI_sub hr))).2.1
        have h2 := hPQ_pair _ hP1 (β s, s • x₀) (hfib_S₀ _ (interior_subset hsU)).1
        have h3 := hPQ_pair _ hP2 (a (s • x₀), s • x₀) (hfib_S₀ _ (interior_subset hsU)).2.1
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h1 h3
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h2
        rw [inner_smul_right] at hsupp_eq
        have h3_eq : -q_pt.1 * a (s • x₀) + s * ⟪q_pt.2, x₀⟫ + q_pt.1 * (s * ⟪v_s, x₀⟫) = 1 := by
          dsimp only [ℓ, L, β] at hsupp_eq h2 h3 ⊢; linarith
        have hdiv : (-⟪q_pt.2, x₀⟫ / q_pt.1 - ⟪v_s, x₀⟫) * (r - s) =
            (-q_pt.1 * ⟪v_s, x₀⟫ - ⟪q_pt.2, x₀⟫) * (r - s) / q_pt.1 := by
          field_simp [hq1_pos.ne']; ring
        rw [hdiv]
        have hle' : α r - α s ≤ (-q_pt.1 * ⟪v_s, x₀⟫ - ⟪q_pt.2, x₀⟫) * (r - s) / q_pt.1 :=
          (le_div_iff₀ hq1_pos).mpr (by dsimp only [α]; linarith)
        linarith
      · have h2 := hPQ_pair _ hP1 (β s, s • x₀) (hfib_S₀ _ (interior_subset hsU)).1
        have h3 := hPQ_pair _ hP2 (a (s • x₀), s • x₀) (hfib_S₀ _ (interior_subset hsU)).2.1
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h2
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          inner_smul_right] at h3
        rw [inner_smul_right] at hsupp_eq
        have h2_eq : q_pt.1 * β s + s * ⟪q_pt.2, x₀⟫ - q_pt.1 * (s * ⟪v_s, x₀⟫) = 1 := by
          dsimp only [ℓ, L, β] at hsupp_eq h2 h3 ⊢; linarith
        have h3_eq : -q_pt.1 * a (s • x₀) + s * ⟪q_pt.2, x₀⟫ + q_pt.1 * (s * ⟪v_s, x₀⟫) = 1 := by
          dsimp only [ℓ, L, β] at hsupp_eq h2 h3 ⊢; linarith
        have hsub : q_pt.1 * (β s + a (s • x₀)) = 2 * q_pt.1 * (s * ⟪v_s, x₀⟫) := by linarith
        have hsum : β s + a (s • x₀) = 2 * (s * ⟪v_s, x₀⟫) :=
          mul_left_cancel₀ hq1_pos.ne' (by linarith)
        dsimp only [α]; linarith
    have hconst := const_div_of_concave_supergradient_pair hsupp le_rfl
    set c_plus : ℝ := μ 1
    have hμ_lin : ∀ s ∈ Ioo 0 s_hi, μ s = c_plus * s := fun s hs => by
      have h1 := hconst s hs 1 ⟨zero_lt_one, hs_hi_gt1⟩
      have h2 : (β s - α s) / 2 = μ s := by dsimp only [β, α, μ, m]; ring
      have h3 : (β 1 - α 1) / 2 = c_plus := by dsimp only [c_plus, β, α, μ, m]; ring
      rw [h2, h3, div_one] at h1
      exact (div_eq_iff hs.1.ne').mp h1
    -- Step 3B: Right-derivative ray at `(ℓ 0, 0)` + Hahn–Banach forces `c_plus = ⟪v_star, x₀⟫`.
    have hℓ_conc : ConcaveOn ℝ (Ico 0 s_hi) ℓ := by
      refine ⟨convex_Ico 0 s_hi, fun r₁ hr₁ r₂ hr₂ u₁ u₂ hu₁ hu₂ hu12 => ?_⟩
      have hr₁U : r₁ • x₀ ∈ Prod.snd '' S₀ := by
        rcases eq_or_lt_of_le hr₁.1 with rfl | hpos
        · simpa using interior_subset h0U
        · exact interior_subset (hI_sub ⟨hpos, hr₁.2⟩)
      have hr₂U : r₂ • x₀ ∈ Prod.snd '' S₀ := by
        rcases eq_or_lt_of_le hr₂.1 with rfl | hpos
        · simpa using interior_subset h0U
        · exact interior_subset (hI_sub ⟨hpos, hr₂.2⟩)
      obtain ⟨hb1, ha1, _⟩ := hfib_S₀ _ hr₁U
      obtain ⟨hb2, ha2, _⟩ := hfib_S₀ _ hr₂U
      have hr12U : (u₁ * r₁ + u₂ * r₂) • x₀ ∈ Prod.snd '' S₀ := by
        rw [add_smul, mul_smul, mul_smul]
        exact (hS₀_conv.linear_image (LinearMap.snd ℝ ℝ H)) hr₁U hr₂U hu₁ hu₂ hu12
      have hcb := hS₀_conv hb1 hb2 hu₁ hu₂ hu12
      have hca := hS₀_conv ha1 ha2 hu₁ hu₂ hu12
      have heq_x : u₁ • (r₁ • x₀) + u₂ • (r₂ • x₀) = (u₁ * r₁ + u₂ * r₂) • x₀ := by module
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcb hca
      rw [heq_x] at hcb hca
      have hb_le := ((hfib_S₀ _ hr12U).2.2 _).mp hcb |>.2
      have ha_le := ((hfib_S₀ _ hr12U).2.2 _).mp hca |>.1
      simp only [smul_eq_mul, ℓ, L]; linarith
    -- For concave `ℓ`, `(ℓ s - ℓ 0) / s` is bounded above via a negative point in `I`.
    -- by its limit as `s → 0⁺`, since `0 ∈ I`! Use `Ioo (-ε) s_hi` for boundedness from above!
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds h0I)
    have hneg_mem : (-(δ₀ / 2)) • x₀ ∈ Prod.snd '' S₀ :=
      interior_subset (hball₀ (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ₀)]
        exact half_lt_self hδ₀))
    let slopes : Set ℝ := (fun s => (ℓ s - ℓ 0) / s) '' Ioo 0 s_hi
    have hslopes_ne : slopes.Nonempty := ⟨(ℓ 1 - ℓ 0) / 1, 1, ⟨zero_lt_one, hs_hi_gt1⟩, rfl⟩
    have hslopes_bdd : BddAbove slopes := by
      refine ⟨(ℓ 0 - ℓ (-(δ₀ / 2))) / (δ₀ / 2), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have h0_comb : (0 : H) = (s / (s + δ₀ / 2)) • ((-(δ₀ / 2)) • x₀) +
          ((δ₀ / 2) / (s + δ₀ / 2)) • (s • x₀) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have : s / (s + δ₀ / 2) * -(δ₀ / 2) + δ₀ / 2 / (s + δ₀ / 2) * s = 0 := by
          field_simp [show s + δ₀ / 2 ≠ 0 by linarith [hs.1, hδ₀]]; ring
        rw [this, zero_smul]
      obtain ⟨hb1, ha1, _⟩ := hfib_S₀ _ hneg_mem
      obtain ⟨hb2, ha2, _⟩ := hfib_S₀ _ (interior_subset (hI_sub hs))
      have hsum_pos : 0 < s + δ₀ / 2 := by linarith [hs.1, hδ₀]
      have hcb := hS₀_conv hb1 hb2 (div_nonneg hs.1.le hsum_pos.le)
        (div_nonneg (half_pos hδ₀).le hsum_pos.le) (by rw [← add_div, div_self hsum_pos.ne'])
      have hca := hS₀_conv ha1 ha2 (div_nonneg hs.1.le hsum_pos.le)
        (div_nonneg (half_pos hδ₀).le hsum_pos.le) (by rw [← add_div, div_self hsum_pos.ne'])
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcb hca
      rw [← h0_comb] at hcb hca
      have hb_le := ((hfib_S₀ 0 (interior_subset h0U)).2.2 _).mp hcb |>.2
      have ha_le := ((hfib_S₀ 0 (interior_subset h0U)).2.2 _).mp hca |>.1
      have hL_le : s / (s + δ₀ / 2) * ℓ (-(δ₀ / 2)) + (δ₀ / 2) / (s + δ₀ / 2) * ℓ s ≤ ℓ 0 := by
        dsimp only [ℓ, L]; simp only [zero_smul] at *; linarith
      rw [div_le_div_iff₀ hs.1 (half_pos hδ₀)]
      have hmul := mul_le_mul_of_nonneg_left hL_le hsum_pos.le
      have hsimp : (s + δ₀ / 2) * (s / (s + δ₀ / 2) * ℓ (-(δ₀ / 2)) +
          (δ₀ / 2) / (s + δ₀ / 2) * ℓ s) = s * ℓ (-(δ₀ / 2)) + (δ₀ / 2) * ℓ s := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne',
          mul_div_cancel₀ _ hsum_pos.ne']
      linarith
    set d_plus : ℝ := sSup slopes
    let Ray : Set (ℝ × H) := {p | ∃ r : ℝ, 0 ≤ r ∧ p = (ℓ 0 + r * d_plus, r • x₀)}
    have hRay_conv : Convex ℝ Ray := by
      rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ u₁ u₂ hu₁ hu₂ hu12
      refine ⟨u₁ * r₁ + u₂ * r₂, by positivity, ?_⟩
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        have : u₁ * ℓ 0 + u₂ * ℓ 0 = ℓ 0 := by rw [← add_mul, hu12, one_mul]
        nlinarith
      · simp only [Prod.smul_snd, Prod.snd_add]
        module
    have hRay_disj : Disjoint (interior S₁) Ray := by
      rw [Set.disjoint_left]
      rintro p hp ⟨r, hr, rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      have hmem : (ℓ 0 + r * d_plus + ε / 2, r • x₀) ∈ S₁ := hball (by
        rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
          add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact max_lt (half_lt_self hε) hε)
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · have hle' := ((hS₁_fib 0 (ℓ 0 + 0 * d_plus + ε / 2)).mp (by simpa using hmem)).2
        have hℓ0 : ℓ 0 = L 0 := by simp [ℓ]
        rw [zero_mul, add_zero, hℓ0, abs_of_pos (by linarith)] at hle'
        linarith
      · have hr_lt : r < s_hi := by
          have hrU : r • x₀ ∈ U := by
            have h1 : r • x₀ ∈ Prod.snd '' interior S₁ := ⟨_, hp, rfl⟩
            have hopen : IsOpen (Prod.snd '' interior S₁) :=
              isOpenMap_snd _ isOpen_interior
            have hsub : Prod.snd '' interior S₁ ⊆ Prod.snd '' S₀ := by
              rintro _ ⟨⟨s, y⟩, hsy, rfl⟩
              exact ((hS₁_fib y s).mp (interior_subset hsy)).1
            exact interior_maximal hsub hopen h1
          have hrI : r ∈ I := hrU
          obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds hrI)
          have hmem' : r + δ' / 2 ∈ I := hball' (by
            rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ')]
            exact half_lt_self hδ')
          linarith [le_csSup hI_bdd hmem']
        have hle' := ((hS₁_fib (r • x₀) (ℓ 0 + r * d_plus + ε / 2)).mp hmem).2
        have hslope_le : (ℓ r - ℓ 0) / r ≤ d_plus :=
          le_csSup hslopes_bdd ⟨r, ⟨hr_pos, hr_lt⟩, rfl⟩
        have h1 : ℓ r ≤ ℓ 0 + r * d_plus := by
          have := (div_le_iff₀ hr_pos).mp hslope_le; linarith
        linarith [(le_abs_self _).trans hle']
    obtain ⟨f, c_hb, hlt, hge'⟩ := geometric_hahn_banach_open hS₁_conv.interior isOpen_interior
      hRay_conv hRay_disj
    have hc_pos_hb : 0 < c_hb := by
      have h := hlt (0, 0) h0S₁'
      rwa [show ((0 : ℝ), (0 : H)) = 0 from rfl, map_zero] at h
    let g : E →L[ℝ] ℝ := f.comp Φ.toContinuousLinearEquiv.toContinuousLinearMap
    let wE : E := (InnerProductSpace.toDual ℝ E).symm g
    have hpair_f : ∀ p : ℝ × H, f p = (Φ wE).1 * p.1 + ⟪(Φ wE).2, p.2⟫ := fun p => by
      have h1 : f p = g (Φ.symm p) := by simp [g]
      rw [h1, ← InnerProductSpace.toDual_symm_apply, hip_Φ, LinearEquiv.apply_symm_apply]
    let q_ray : ℝ × H := c_hb⁻¹ • Φ wE
    have hq_Q : q_ray ∈ Q := by
      refine ⟨c_hb⁻¹ • wE, ?_, map_smul Φ _ _⟩
      intro x hx
      have hle_c : f (Φ x) ≤ c_hb := by
        have hcl : Φ x ∈ closure (interior S₁) := by
          have : closure (interior S₁) = S₁ :=
            hS₁_conv.closure_interior_eq_closure_of_nonempty_interior ⟨(0, 0), h0S₁'⟩ |>.trans
              hS₁_c.isClosed.closure_eq
          rw [this]; exact ⟨x, hx, rfl⟩
        exact (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
          (fun p hp => (hlt p hp).le) hcl
      have h1 : ⟪x, c_hb⁻¹ • wE⟫ = c_hb⁻¹ * f (Φ x) := by
        rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]; simp [g]
      rw [h1]; exact (inv_mul_le_iff₀ hc_pos_hb).mpr (by linarith)
    have hq1_eq_M : q_ray.1 = M := by
      have hle : q_ray.1 ≤ M := le_csSup (hQc.image continuous_fst).bddAbove ⟨q_ray, hq_Q, rfl⟩
      have hge : M ≤ q_ray.1 := by
        have h0R : (ℓ 0, (0 : H)) ∈ Ray := ⟨0, le_rfl, by simp⟩
        have h1 := hge' (ℓ 0, 0) h0R
        rw [hpair_f, inner_zero_right, add_zero] at h1
        have hℓ0 : ℓ 0 = L 0 := by simp [ℓ]
        rw [hℓ0] at h1
        rw [hM_eq]
        dsimp only [q_ray]; rw [Prod.smul_fst, smul_eq_mul]
        have h2 : 1 ≤ c_hb⁻¹ * (Φ wE).1 * L 0 := by
          rw [mul_assoc, inv_mul_eq_div, one_le_div hc_pos_hb]; exact h1
        exact (inv_le_iff_one_le_mul₀' hL0_pos).mpr (by linarith)
      exact le_antisymm hle hge
    have hy_ge : -M * d_plus ≤ ⟪q_ray.2, x₀⟫ := by
      have h1R : (ℓ 0 + 1 * d_plus, (1 : ℝ) • x₀) ∈ Ray := ⟨1, zero_le_one, rfl⟩
      have h1 := hge' _ h1R
      rw [one_mul, one_smul, hpair_f] at h1
      have h2 : 1 ≤ q_ray.1 * (ℓ 0 + d_plus) + ⟪q_ray.2, x₀⟫ := by
        dsimp only [q_ray]
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
          mul_assoc, ← mul_add, inv_mul_eq_div, one_le_div hc_pos_hb]
        exact h1
      rw [hq1_eq_M, show ℓ 0 = L 0 by simp [ℓ], mul_add, hM_eq, inv_mul_cancel₀ hL0_pos.ne',
        ← hM_eq] at h2
      linarith
    -- Now use `(±M, q_ray.2 ∓ M • v_star) ∈ P` (from `v_star`!) to prove `c_plus = ⟪v_star, x₀⟫`.
    have hP_pos_M : (M, q_ray.2 - M • v_star) ∈ P := by
      have hmem_n : ∀ n : ℕ,
          (tseq (φ_sub n), (tseq (φ_sub n) / M) • q_ray.2 -
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))) ∈ P := fun n => by
        have hlam0 : 0 ≤ tseq (φ_sub n) / M := div_nonneg (htseq_mem _).1.le hM_pos.le
        have hlam1 : tseq (φ_sub n) / M ≤ 1 := (div_le_one hM_pos).mpr (htseq_mem _).2.le
        have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
        have hQconv : Convex ℝ Q := (convex_polarBody _).linear_image Φ.toLinearMap
        have hq_pair : (M, q_ray.2) ∈ Q := by rw [← hq1_eq_M]; exact hq_Q
        have hyQ : (tseq (φ_sub n) / M) • q_ray.2 ∈ {y : H | (tseq (φ_sub n), y) ∈ Q} := by
          have h1 := hQconv hq_pair h0Q hlam0 (sub_nonneg.mpr hlam1) (by ring)
          simpa [smul_zero, add_zero, div_mul_cancel₀ _ hM_pos.ne'] using h1
        rw [← hc_pos' (tseq (φ_sub n)) (htseq_mem (φ_sub n))] at hyQ
        rcases hyQ with ⟨z, hz, hzy⟩
        have hz_eq : z = (tseq (φ_sub n) / M) • q_ray.2 -
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n)) := by
          dsimp only [v]
          dsimp only at hzy; rw [vadd_eq_add] at hzy
          rw [smul_smul, mul_inv_cancel₀ (htseq_mem _).1.ne', one_smul, ← hzy]
          abel
        exact hz_eq ▸ hz
      have htend : Tendsto (fun n => (tseq (φ_sub n),
          (tseq (φ_sub n) / M) • q_ray.2 -
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))))
          atTop (𝓝 (M, q_ray.2 - M • v_star)) := by
        refine ht_sub_tendsto.prodMk_nhds ?_
        have h1 : Tendsto (fun n => (tseq (φ_sub n) / M) • q_ray.2) atTop (𝓝 ((M / M) • q_ray.2)) :=
          (ht_sub_tendsto.div_const M).smul_const q_ray.2
        rw [div_self hM_pos.ne', one_smul] at h1
        exact h1.sub (ht_sub_tendsto.smul hv_t)
      exact hPc.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_n)
    have hP_neg_M : (-M, q_ray.2 + M • v_star) ∈ P := by
      have hmem_n : ∀ n : ℕ,
          (-tseq (φ_sub n), (tseq (φ_sub n) / M) • q_ray.2 +
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))) ∈ P := fun n => by
        have hlam0 : 0 ≤ tseq (φ_sub n) / M := div_nonneg (htseq_mem _).1.le hM_pos.le
        have hlam1 : tseq (φ_sub n) / M ≤ 1 := (div_le_one hM_pos).mpr (htseq_mem _).2.le
        have h0Q : ((0 : ℝ), (0 : H)) ∈ Q := ⟨0, fun x _ => by simp, map_zero Φ⟩
        have hQconv : Convex ℝ Q := (convex_polarBody _).linear_image Φ.toLinearMap
        have hq_pair : (M, q_ray.2) ∈ Q := by rw [← hq1_eq_M]; exact hq_Q
        have hyQ : (tseq (φ_sub n) / M) • q_ray.2 ∈ {y : H | (tseq (φ_sub n), y) ∈ Q} := by
          have h1 := hQconv hq_pair h0Q hlam0 (sub_nonneg.mpr hlam1) (by ring)
          simpa [smul_zero, add_zero, div_mul_cancel₀ _ hM_pos.ne'] using h1
        rw [← hc_neg' (tseq (φ_sub n)) (htseq_mem (φ_sub n))] at hyQ
        rcases hyQ with ⟨z, hz, hzy⟩
        have hz_eq : z = (tseq (φ_sub n) / M) • q_ray.2 +
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n)) := by
          dsimp only [v]
          dsimp only at hzy; rw [vadd_eq_add] at hzy
          rw [smul_smul, mul_inv_cancel₀ (htseq_mem _).1.ne', one_smul, ← hzy]
          abel
        exact hz_eq ▸ hz
      have htend : Tendsto (fun n => (-tseq (φ_sub n),
          (tseq (φ_sub n) / M) • q_ray.2 +
            tseq (φ_sub n) • v (tseq (φ_sub n)) (htseq_mem (φ_sub n))))
          atTop (𝓝 (-M, q_ray.2 + M • v_star)) := by
        refine ht_sub_tendsto.neg.prodMk_nhds ?_
        have h1 : Tendsto (fun n => (tseq (φ_sub n) / M) • q_ray.2) atTop (𝓝 ((M / M) • q_ray.2)) :=
          (ht_sub_tendsto.div_const M).smul_const q_ray.2
        rw [div_self hM_pos.ne', one_smul] at h1
        exact h1.add (ht_sub_tendsto.smul hv_t)
      exact hPc.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_n)
    have hc_eq_v : c_plus = ⟪v_star, x₀⟫ := by
      by_contra hne_cv
      have hpos_cv : 0 < |c_plus - ⟪v_star, x₀⟫| := abs_pos.mpr (sub_ne_zero.mpr hne_cv)
      obtain ⟨_, ⟨s, hs, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup hslopes_ne
        (show d_plus - |c_plus - ⟪v_star, x₀⟫| < d_plus by linarith)
      have h1 := hPQ_pair _ hP_pos_M (β s, s • x₀) (hfib_S₀ _ (interior_subset (hI_sub hs))).1
      have h2 := hPQ_pair _ hP_neg_M (a (s • x₀), s • x₀)
        (hfib_S₀ _ (interior_subset (hI_sub hs))).2.1
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
        inner_smul_right] at h1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
        inner_smul_right] at h2
      have hβ_eq : β s = ℓ s + c_plus * s := by
        have := hμ_lin s hs; dsimp only [β, ℓ, μ, L, m] at this ⊢; linarith
      have ha_eq : -a (s • x₀) = ℓ s - c_plus * s := by
        have := hμ_lin s hs; dsimp only [ℓ, μ, L, m] at this ⊢; linarith
      have hML : M * ℓ 0 = 1 := by
        rw [show ℓ 0 = L 0 by simp [ℓ], hM_eq, inv_mul_cancel₀ hL0_pos.ne']
      have hbound1 : M * s * (c_plus - ⟪v_star, x₀⟫) ≤ M * (ℓ 0 + s * d_plus - ℓ s) := by
        nlinarith [hs.1, hy_ge, hML, h1, hβ_eq]
      have hbound2 : M * s * (⟪v_star, x₀⟫ - c_plus) ≤ M * (ℓ 0 + s * d_plus - ℓ s) := by
        nlinarith [hs.1, hy_ge, hML, h2, ha_eq]
      have habs_le : M * s * |c_plus - ⟪v_star, x₀⟫| ≤ M * (ℓ 0 + s * d_plus - ℓ s) := by
        rw [← abs_of_pos (mul_pos hM_pos hs.1), ← abs_mul, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hdiv : |c_plus - ⟪v_star, x₀⟫| ≤ d_plus - (ℓ s - ℓ 0) / s := by
        have h3 : s * |c_plus - ⟪v_star, x₀⟫| ≤ ℓ 0 + s * d_plus - ℓ s :=
          le_of_mul_le_mul_left (by linarith) hM_pos
        have h4 : |c_plus - ⟪v_star, x₀⟫| ≤ (ℓ 0 + s * d_plus - ℓ s) / s :=
          (le_div_iff₀ hs.1).mpr (by linarith)
        have h5 : (ℓ 0 + s * d_plus - ℓ s) / s = d_plus - (ℓ s - ℓ 0) / s := by
          field_simp [hs.1.ne']; ring
        linarith
      linarith
    simpa [c_plus, μ] using hc_eq_v
  -- Step 4: Construct the oblique reflection `R` with `w = u - v_star` and verify invariance.
  let w : E := u - (v_star : E)
  have hw : ⟪w, u⟫ = 1 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mem_orthoHyperplane_iff.mp v_star.2, sub_zero]
  let R : E ≃ₗ[ℝ] E := obliqueReflection u w hw
  have hR_Φ : ∀ z : E, Φ (R z) = (2 * ⟪v_star, (Φ z).2⟫ - (Φ z).1, (Φ z).2) := fun z => by
    have hz_decomp : z = (Φ z).1 • u + ((Φ z).2 : E) := by
      have h1 := orthoSplitProd_apply hu z
      have h2 : (Φ z).1 = ⟪z, u⟫ := by dsimp only [Φ]; rw [h1]
      have h3 : ((Φ z).2 : E) = z - ⟪z, u⟫ • u := by dsimp only [Φ]; rw [h1]
      rw [h2, h3]; abel
    have hzw : ⟪z, w⟫ = (Φ z).1 - ⟪v_star, (Φ z).2⟫ := by
      conv_lhs => rw [hz_decomp]
      dsimp only [w]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm (u - ↑v_star) u, hw,
        mul_one, inner_sub_right, mem_orthoHyperplane_iff.mp (Φ z).2.2, zero_sub, real_inner_comm]
      rfl
    have hRz : R z = (2 * ⟪v_star, (Φ z).2⟫ - (Φ z).1) • u + ((Φ z).2 : E) := by
      dsimp only [R]
      rw [obliqueReflection_apply, hzw]
      nth_rw 1 [hz_decomp]
      module
    have h1 : ⟪R z, u⟫ = 2 * ⟪v_star, (Φ z).2⟫ - (Φ z).1 := by
      rw [hRz, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
        one_pow, mul_one, mem_orthoHyperplane_iff.mp (Φ z).2.2, add_zero]
    apply Prod.ext
    · dsimp only [Φ]; rw [orthoSplitProd_apply hu]; exact h1
    · apply Subtype.ext
      dsimp only [Φ]; rw [orthoSplitProd_apply hu]
      change R z - ⟪R z, u⟫ • u = ((orthoSplitProd hu z).2 : E)
      rw [h1, hRz]; abel
  -- `R` preserves `interior K₀`, hence preserves `K₀ = closure (interior K₀)`.
  have hR_int : R '' interior (K₀ : Set E) = interior (K₀ : Set E) := by
    have hR_sub : R '' interior (K₀ : Set E) ⊆ interior (K₀ : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      have hΦz : Φ z ∈ interior S₀ := by
        have h1 : (orthoSplitHomeomorph hu) '' (K₀ : Set E) = S₀ := by
          have hf : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ :=
            funext (orthoSplitHomeomorph_coe hu)
          rw [hf]
        rw [← h1, ← (orthoSplitHomeomorph hu).image_interior]
        exact ⟨z, hz, orthoSplitHomeomorph_coe hu z⟩
      have hxU : (Φ z).2 ∈ U := by
        have hopen : IsOpen (Prod.snd '' interior S₀) := isOpenMap_snd _ isOpen_interior
        have hsub : Prod.snd '' interior S₀ ⊆ Prod.snd '' S₀ := image_mono interior_subset
        exact interior_maximal hsub hopen ⟨Φ z, hΦz, rfl⟩
      -- Show `Φ (R z) ∈ interior S₀` via the homeomorphism `(s, x) ↦ (2 ⟪v_star, x⟫ - s, x)`.
      have hΦRz_int : Φ (R z) ∈ interior S₀ := by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hΦz)
        have hR_cont : Continuous (fun p : ℝ × H => (2 * ⟪v_star, p.2⟫ - p.1, p.2)) :=
          ((continuous_const.mul (continuous_const.inner continuous_snd)).sub continuous_fst).prodMk
            continuous_snd
        -- The homeomorphism `T` preserves `S₀ ∩ (univ × U)`.
        let T : (ℝ × H) ≃ₜ (ℝ × H) :=
          { toFun := fun p => (2 * ⟪v_star, p.2⟫ - p.1, p.2)
            invFun := fun p => (2 * ⟪v_star, p.2⟫ - p.1, p.2)
            left_inv := fun p => by ext <;> [simp; rfl]
            right_inv := fun p => by ext <;> [simp; rfl]
            continuous_toFun := hR_cont
            continuous_invFun := hR_cont }
        have hT_sub : T '' (S₀ ∩ (Set.univ ×ˢ U)) ⊆ S₀ := by
          rintro _ ⟨⟨s, x⟩, ⟨hsx, _, hx⟩, rfl⟩
          have h1 := ((hfib_S₀ x (interior_subset hx)).2.2 s).mp hsx
          have hm_x := hm_eq x hx
          have h2 : a x ≤ 2 * ⟪v_star, x⟫ - s ∧ 2 * ⟪v_star, x⟫ - s ≤ b x := by
            dsimp only [m] at hm_x; constructor <;> linarith
          exact ((hfib_S₀ x (interior_subset hx)).2.2 _).mpr h2
        have hopen_SU : IsOpen (interior S₀ ∩ (Set.univ ×ˢ U)) :=
          isOpen_interior.inter (isOpen_univ.prod hU_open)
        have hmem_T : T (Φ z) ∈ T '' (interior S₀ ∩ (Set.univ ×ˢ U)) :=
          ⟨Φ z, ⟨hΦz, trivial, hxU⟩, rfl⟩
        have hsub_T : T '' (interior S₀ ∩ (Set.univ ×ˢ U)) ⊆ S₀ :=
          (image_mono (inter_subset_inter_left _ interior_subset)).trans hT_sub
        rw [hR_Φ z]
        exact interior_maximal hsub_T (T.isOpenMap _ hopen_SU) hmem_T
      have h1 : (orthoSplitHomeomorph hu) '' (K₀ : Set E) = S₀ := by
        have hf : (orthoSplitHomeomorph hu : E → ℝ × H) = Φ := funext (orthoSplitHomeomorph_coe hu)
        rw [hf]
      rw [← h1, ← (orthoSplitHomeomorph hu).image_interior] at hΦRz_int
      rcases hΦRz_int with ⟨y, hy, hy_eq⟩
      rw [orthoSplitHomeomorph_coe hu y] at hy_eq
      exact (Φ.injective hy_eq) ▸ hy
    refine Subset.antisymm hR_sub fun z hz => ?_
    refine ⟨R z, hR_sub ⟨z, hz, rfl⟩, ?_⟩
    dsimp only [R]
    rw [obliqueReflection_apply, obliqueReflection_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm w u, hw]; module
  have hR_K₀ : R '' (K₀ : Set E) = (K₀ : Set E) := by
    have hcl : closure (interior (K₀ : Set E)) = (K₀ : Set E) :=
      (K₀.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0K₀⟩).trans
        K₀.isClosed.closure_eq
    have hR_hom : (R.toContinuousLinearEquiv.toHomeomorph : E → E) = R := rfl
    rw [← hcl, ← hR_hom, Homeomorph.image_closure, hR_hom, hR_int]
  -- Shift back from `K₀ = K + {-p}` to `K` with `p := z₀ + t₀ • u`.
  refine ⟨z₀ + t₀ • u, w, hw, ?_⟩
  have hK₀_shift : ∀ z : E, z ∈ (K₀ : Set E) ↔ z + (z₀ + t₀ • u) ∈ (K : Set E) := fun z => by
    simp only [K₀, ConvexBody.coe_add, coe_bodySingleton, Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, _, rfl, rfl⟩; convert hx using 1; abel
    · intro hz; exact ⟨z + (z₀ + t₀ • u), hz, -z₀ - t₀ • u, rfl, by abel⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x - (z₀ + t₀ • u) ∈ (K₀ : Set E) := by
      rw [hK₀_shift]; convert hx using 1; abel
    have hRx : R (x - (z₀ + t₀ • u)) ∈ (K₀ : Set E) := by
      rw [← hR_K₀]; exact ⟨_, hx', rfl⟩
    rw [hK₀_shift] at hRx
    convert hRx using 1; abel
  · intro hy
    have hy' : y - (z₀ + t₀ • u) ∈ (K₀ : Set E) := by
      rw [hK₀_shift]; convert hy using 1; abel
    rw [← hR_K₀] at hy'
    rcases hy' with ⟨z, hz, hzy⟩
    refine ⟨z + (z₀ + t₀ • u), (hK₀_shift z).mp hz, ?_⟩
    rw [add_sub_cancel_right, hzy]; abel

end MeyerPajorToReflection


end

end ConvexGeom
