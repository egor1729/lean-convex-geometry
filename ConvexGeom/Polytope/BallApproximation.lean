/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.BallApproximationUpper
public import ConvexGeom.Polytope.LudwigLocal
public import ConvexGeom.Polytope.PolytopeApproximation

import ConvexGeom.Polytope.Faces
import ConvexGeom.Polytope.SphereCubePacking
import ConvexGeom.Volume.Continuity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Asymptotic Polytopal Approximation of the Euclidean Ball (`ludwig_ball`)

This module proves Ludwig's asymptotic theorem for best vertex-constrained polytopal approximation
of the Euclidean unit ball `B_d = closedBall 0 1 ⊆ ℝ^d` (`d ≥ 2`) in the symmetric-difference
metric (`ludwig_ball`, Ludwig 1999, Theorem 1 for `K = B_d`):
$$
  \lim_{N \to \infty} N^{2/(d-1)} \inf_{P \in \mathcal{P}_d(N)} \frac{|B_d \triangle P|}{|B_d|}
  = \frac{\operatorname{ldel}_{d-1}}{2}
    \frac{(d |B_d|)^{(d+1)/(d-1)}}{|B_d|}.
$$

## Proof outline

The asymptotic upper bound is proved in `ConvexGeom.Polytope.BallApproximationUpper`
(`eventually_bestVertexErr_closedBall_lt`). This module establishes the matching asymptotic lower
bound and combines the two via `tendsto_order`:

1. `affineSpan_gnomonicProj_eq_top`: Full linear span of tight facet vertices in `ℝ^d` projects
   under `gnomonicProj u₀` to full affine span in `(ℝ ∙ u₀)ᗮ`.
2. `lower_bound_cube_pullback`: For a polytope `P = conv V` sandwiched in `[1 - ε, 1 + ε]` with
   `16 √ε < ρ_sep`, every facet meeting `S(Q_k)` stays strictly inside the open cone over `C_k`,
   so active vertices are pairwise disjoint across cubes `k`; triangulating each projected facet
   and applying Transfer 1 (`transfer_gnomonic_to_paraboloid`) and `lowerEnvelope_chart_pullback`
   produces lifted paraboloid sets `S_k` on `[0, 1]^{d-1}` with `∑_k S_k.card ≤ V.card`.
3. `bestVertexErr_closedBall_eventually_ge_of_params` and
   `eventually_bestVertexErr_closedBall_gt`: Glue each `S_k` on `[0, 1]^{d-1}` with a uniform
   boundary-grid budget `B_N → ∞` (`K * B_N ≤ ε_v * N`), apply `ldelErr` lower bounds and Jensen's
   inequality (`jensen_rpow_neg_two_div`), and send all auxiliary parameters to their limits.
4. `tendsto_bestVertexErr_closedBall`: Main theorem combining upper and lower bounds.

## References

* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*][ludwig1999],
  Theorem 1.
-/

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

section LowerBoundHelpers

/-- If `T ⊆ E` spans `E` linearly and satisfies `⟪v, u₀⟫ > 0` for all `v ∈ T`, then its gnomonic
projection `gnomonicProj u₀ '' T` has full affine span `⊤` in `(ℝ ∙ u₀)ᗮ`. -/
private lemma affineSpan_gnomonicProj_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {T : Set E}
    (hspan : Submodule.span ℝ T = ⊤) (hpos : ∀ v ∈ T, 0 < ⟪v, u₀⟫) :
    affineSpan ℝ (gnomonicProj u₀ '' T) = ⊤ := by
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  obtain ⟨v₀, hv₀⟩ := hT_ne
  set y₀ : (ℝ ∙ u₀)ᗮ := gnomonicProj u₀ v₀
  have hy₀ : y₀ ∈ affineSpan ℝ (gnomonicProj u₀ '' T) :=
    subset_affineSpan ℝ _ ⟨v₀, hv₀, rfl⟩
  by_contra hne
  have hdir_ne : (affineSpan ℝ (gnomonicProj u₀ '' T)).direction ≠ ⊤ := fun htop => hne <| by
    ext y
    simp only [AffineSubspace.mem_top, iff_true]
    have hsub : y -ᵥ y₀ ∈ (affineSpan ℝ (gnomonicProj u₀ '' T)).direction := by rw [htop]; trivial
    have := AffineSubspace.vadd_mem_of_mem_direction hsub hy₀
    simpa [vsub_vadd] using this
  have horth_ne : (affineSpan ℝ (gnomonicProj u₀ '' T)).directionᗮ ≠ ⊥ := by
    intro hbot
    apply hdir_ne
    have h1 := Submodule.finrank_add_finrank_orthogonal
      (affineSpan ℝ (gnomonicProj u₀ '' T)).direction
    rw [hbot, finrank_bot, add_zero] at h1
    exact Submodule.eq_top_of_finrank_eq h1
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let z : E := (w : E) - ⟪w, y₀⟫ • u₀
  have hz_orth : ∀ v ∈ T, ⟪v, z⟫ = 0 := fun v hv => by
    have hv_in : ⟪v, u₀⟫ ≠ 0 := (hpos v hv).ne'
    have hgv_mem : gnomonicProj u₀ v ∈ affineSpan ℝ (gnomonicProj u₀ '' T) :=
      subset_affineSpan ℝ _ ⟨v, hv, rfl⟩
    have hdiff_dir : gnomonicProj u₀ v - y₀ ∈ (affineSpan ℝ (gnomonicProj u₀ '' T)).direction :=
      AffineSubspace.vsub_mem_direction hgv_mem hy₀
    have hw_diff : ⟪gnomonicProj u₀ v - y₀, w⟫ = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw_mem _ hdiff_dir
    have hw_eq : ⟪gnomonicProj u₀ v, w⟫ = ⟪y₀, w⟫ := sub_eq_zero.mp (by
      rwa [inner_sub_left] at hw_diff)
    have hv_decomp : v = ⟪v, u₀⟫ • (u₀ + (gnomonicProj u₀ v : E)) := by
      rw [gnomonicProj_val hu₀ hv_in, smul_smul, mul_inv_cancel₀ hv_in, one_smul]
    have hwu : ⟪(w : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    have hv_w : ⟪v, (w : E)⟫ = ⟪v, u₀⟫ * ⟪gnomonicProj u₀ v, w⟫ := by
      conv_lhs => rw [hv_decomp]
      rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_comm (w : E) u₀, hwu,
        zero_add]
      rfl
    dsimp only [z]
    rw [inner_sub_right, inner_smul_right, hv_w, hw_eq, real_inner_comm w y₀]; ring
  have hker : Submodule.span ℝ T ≤ LinearMap.ker (innerSL ℝ z).toLinearMap := by
    rw [Submodule.span_le]
    intro v hv
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    rw [real_inner_comm]; exact hz_orth v hv
  rw [hspan, top_le_iff] at hker
  have hww : ⟪(w : E), z⟫ = 0 := by
    have h1 : (w : E) ∈ LinearMap.ker (innerSL ℝ z).toLinearMap := by rw [hker]; trivial
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h1
    rwa [real_inner_comm] at h1
  have hwu : ⟪(w : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  dsimp only [z] at hww
  rw [inner_sub_right, inner_smul_right, hwu, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at hww
  have hw0 : (w : E) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
  exact hw_ne (Subtype.ext hw0)

/-- Normalize-difference Lipschitz bound on `{x | 1 - ε ≤ ‖x‖}` when `0 ≤ ε ≤ 1 / 2`. -/
private lemma norm_unit_sub_le_of_norm_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {ε : ℝ} (hε1 : ε ≤ 1 / 2) (hx : 1 - ε ≤ ‖x‖) (hy : 1 - ε ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 4 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hx_ge : (1 / 2 : ℝ) ≤ ‖x‖ := by linarith
  have hinv_le : ‖x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hx0 two_pos]; linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  rw [show ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y by
    rw [smul_sub, sub_smul]; abel]
  have hdiff : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ 2 * ‖x - y‖ := by
    rw [show |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ by
      rw [show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp [hx0.ne', hy0.ne'],
        abs_div, abs_of_pos (mul_pos hx0 hy0)]
      field_simp [hx0.ne', hy0.ne'], div_le_iff₀ hx0, abs_sub_comm]
    have h1 := abs_norm_sub_norm_le x y
    nlinarith [norm_nonneg (x - y)]
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
    _ ≤ 4 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

private lemma cubeSet_zero_eq {d : ℕ} {r δ_pack : ℝ}
    (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K) :
    Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube (d - 1) := by
  simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero, unitCube]; rfl

private lemma isCompact_cubeSet_zero {d : ℕ} {r δ_pack : ℝ}
    (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K) :
    IsCompact (Pkg.cubeSet k 0) := by
  rw [cubeSet_zero_eq]
  exact (isCompact_unitCube (d - 1)).image
    ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a)))

open Classical in
/-- Active projected facets `U_k` meeting the ray cone over `Pkg.cubeSet k δ_pack` for a single
cube `k`, together with their projected vertex sets, interior nonemptiness, containment, affine
gauge formula, and covering of `Pkg.cubeSet k δ_pack`. -/
private lemma lower_bound_active_facets_proj {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack ρ_sep ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hε_sep : 16 * Real.sqrt ε < ρ_sep)
    (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K)
    (hρ_sep : ∀ (a b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) →
      ‖a.val - b.val‖ < ρ_sep →
      b ∈ hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)))
    {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hP_in : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε) ⊆ convexHull ℝ (V : Set _))
    (hP_out : convexHull ℝ (V : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε)) :
    let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V : Set _)
    let V_k := V.filter fun v => v ∈ hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0))
    let W_u : EuclideanSpace ℝ (Fin d) → Finset (ℝ ∙ Pkg.u k)ᗮ := fun u =>
      (tightVertices V u).image (gnomonicProj (Pkg.u k))
    ∃ U_k : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ U_k,
        (interior (convexHull ℝ (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ))).Nonempty ∧
        convexHull ℝ (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ) ⊆ Pkg.cubeSet k 0 ∧
        W_u u ⊆ V_k.image (gnomonicProj (Pkg.u k)) ∧
        ∀ y ∈ convexHull ℝ (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ),
          gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) =
            ⟪(ℝ ∙ Pkg.u k)ᗮ.orthogonalProjectionOnto u, y⟫ + ⟪Pkg.u k, u⟫) ∧
      Pkg.cubeSet k δ_pack ⊆ ⋃ u ∈ U_k, convexHull ℝ (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V : Set _)
  have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 (by linarith)) hP_in)
  have hfacet_norm : ∀ u ∈ facetNormals V, ∀ x ∈ polytopeFacet V u,
      1 - ε ≤ ‖x‖ ∧ ∀ y ∈ polytopeFacet V u, ‖x - y‖ ≤ 4 * Real.sqrt ε := fun u hu x hx => by
    have hpol : ∀ p ∈ P, ⟪p, u⟫ ≤ 1 := by
      have hu_p := facetNormals_subset_polarBody V hu
      rwa [← polarBody_convexHull] at hu_p
    obtain ⟨_, hulo, _, hcap⟩ := norm_sub_le_of_supporting_sandwiched hε0.le (by linarith)
      hP_in hP_out hpol ⟨x, hx.1, hx.2⟩
    have hx_ge : 1 - ε ≤ ‖x‖ := by
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h => zero_notMem_facetNormals (h ▸ hu)
      have h1 : 1 ≤ ‖x‖ * ‖u‖ := hx.2 ▸ real_inner_le_norm x u
      have h2 : ‖u‖⁻¹ ≤ ‖x‖ := (inv_le_iff_one_le_mul₀' hu_pos).mpr (by linarith)
      linarith
    refine ⟨hx_ge, fun y hy => ?_⟩
    calc ‖x - y‖ = ‖(x - (‖u‖ ^ 2)⁻¹ • u) - (y - (‖u‖ ^ 2)⁻¹ • u)‖ := by congr 1; abel
      _ ≤ ‖x - (‖u‖ ^ 2)⁻¹ • u‖ + ‖y - (‖u‖ ^ 2)⁻¹ • u‖ := norm_sub_le _ _
      _ ≤ 4 * Real.sqrt ε := by linarith [hcap x hx.1 hx.2, hcap y hy.1 hy.2]
  have hgauge_facet : ∀ u ∈ facetNormals V, ∀ w ∈ polytopeFacet V u, gauge P w = 1 := by
    intro u hu w hw
    have hpol : ∀ p ∈ P, ⟪p, u⟫ ≤ 1 := by
      have hu_p := facetNormals_subset_polarBody V hu; rwa [← polarBody_convexHull] at hu_p
    refine le_antisymm (csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨one_pos, w, hw.1, by simp⟩)
      (le_csInf (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0P)).gauge_set_nonempty ?_)
    rintro s ⟨hs0, p, hpP, hEq⟩
    have h1 : ⟪s • p, u⟫ ≤ s := by
      rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [hpol p hpP]
    dsimp only at hEq; rwa [hEq, hw.2] at h1
  let U_k : Finset (EuclideanSpace ℝ (Fin d)) :=
    (facetNormals V).filter fun u => ∃ y ∈ Pkg.cubeSet k δ_pack, ∃ t : ℝ, 0 < t ∧
      t • (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ∈ polytopeFacet V u
  have hUk_in_cone : ∀ u ∈ U_k, ∀ w ∈ polytopeFacet V u,
      w ∈ hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)) ∧
      0 < ⟪w, Pkg.u k⟫ ∧ gnomonicProj (Pkg.u k) w ∈ interior (Pkg.cubeSet k 0) := by
    intro u hu w hw
    obtain ⟨huF, y₀, hy₀Q, t₀, ht₀, hw₀⟩ := Finset.mem_filter.mp hu
    set w₀ := t₀ • (Pkg.u k + (y₀ : EuclideanSpace ℝ (Fin d)))
    obtain ⟨hw₀_ge, hw₀_diam⟩ := hfacet_norm u huF w₀ hw₀
    obtain ⟨hw_ge, _⟩ := hfacet_norm u huF w hw
    have hw₀_pos : 0 < ‖w₀‖ := by linarith
    have hw_pos : 0 < ‖w‖ := by linarith
    let a_s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖w₀‖⁻¹ • w₀, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos),
          inv_mul_cancel₀ hw₀_pos.ne'])⟩
    let b_s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne'])⟩
    have ha_in : a_s ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) :=
      ⟨‖w₀‖⁻¹ * t₀, mul_pos (inv_pos.mpr hw₀_pos) ht₀, y₀, hy₀Q, by
        change ‖w₀‖⁻¹ • (t₀ • (Pkg.u k + (y₀ : EuclideanSpace ℝ (Fin d)))) = _
        rw [one_smul, smul_smul]⟩
    have hdist : ‖a_s.val - b_s.val‖ < ρ_sep :=
      (norm_unit_sub_le_of_norm_ge (by linarith) hw₀_ge hw_ge).trans_lt
        ((mul_le_mul_of_nonneg_left (hw₀_diam w hw) (by norm_num)).trans_lt (by linarith))
    obtain ⟨t_b, ht_b, y_b, hy_b, hb_eq⟩ := hρ_sep a_s b_s ha_in hdist
    have hw_eq : w = (‖w‖ * t_b) • (Pkg.u k + (y_b : EuclideanSpace ℝ (Fin d))) := by
      have h1 : w = ‖w‖ • b_s.val := by
        change w = ‖w‖ • (‖w‖⁻¹ • w); rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      conv_lhs => rw [h1, hb_eq, one_smul, smul_smul]
    have hwin : ⟪w, Pkg.u k⟫ = ‖w‖ * t_b := by
      conv_lhs => rw [hw_eq]
      rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        Pkg.hu k, one_pow, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y_b.property,
        add_zero, mul_one]
    exact ⟨⟨‖w‖ * t_b, mul_pos hw_pos ht_b, y_b, hy_b, by rw [one_smul, ← hw_eq]⟩,
      hwin ▸ mul_pos hw_pos ht_b,
      by rw [hw_eq, gnomonicProj_smul_add (Pkg.hu k) (mul_pos hw_pos ht_b).ne' y_b]; exact hy_b⟩
  let W_u : EuclideanSpace ℝ (Fin d) → Finset (ℝ ∙ Pkg.u k)ᗮ := fun u =>
    (tightVertices V u).image (gnomonicProj (Pkg.u k))
  have hproj_eq : ∀ u ∈ U_k,
      gnomonicProj (Pkg.u k) '' polytopeFacet V u = convexHull ℝ (W_u u : Set _) := fun u hu => by
    have huF : u ∈ facetNormals V := (Finset.mem_filter.mp hu).1
    rw [polytopeFacet_eq_convexHull_tightVertices (facetNormals_subset_polarBody V huF),
      gnomonicProj_image_convexHull (Pkg.hu k) fun v hv => (hUk_in_cone u hu v
        ⟨subset_convexHull ℝ _ (tightVertices_subset V u hv), (mem_tightVertices.mp hv).2⟩).2.1]
    simp [W_u]
  refine ⟨U_k, fun u hu => ?_, fun y hyQ => ?_⟩
  · have huF : u ∈ facetNormals V := (Finset.mem_filter.mp hu).1
    have htv_in : ∀ v ∈ tightVertices V u, v ∈ polytopeFacet V u := fun v hv =>
      ⟨subset_convexHull ℝ _ (tightVertices_subset V u hv), (mem_tightVertices.mp hv).2⟩
    have hspan_top : affineSpan ℝ (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ) = ⊤ := by
      rw [show (W_u u : Set (ℝ ∙ Pkg.u k)ᗮ) = gnomonicProj (Pkg.u k) '' (tightVertices V u : Set _)
        by simp [W_u]]
      exact affineSpan_gnomonicProj_eq_top (Pkg.hu k)
        (span_tightVertices_eq_top_of_mem_extremePoints_polarBody (mem_facetNormals.mp huF))
        fun v hv => (hUk_in_cone u hu v (htv_in v hv)).2.1
    refine ⟨(Convex.interior_nonempty_iff_affineSpan_eq_top (convex_convexHull ℝ _)).mpr
        (by rw [affineSpan_convexHull]; exact hspan_top),
      by rw [← hproj_eq u hu]; rintro _ ⟨w, hw, rfl⟩
         exact interior_subset (hUk_in_cone u hu w hw).2.2,
      fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨tightVertices_subset V u hv, (hUk_in_cone u hu v (htv_in v hv)).1⟩),
      fun y hy => ?_⟩
    rw [← hproj_eq u hu] at hy; rcases hy with ⟨w, hw, rfl⟩
    have hwin : 0 < ⟪w, Pkg.u k⟫ := (hUk_in_cone u hu w hw).2.1
    have hval := gnomonicProj_val (Pkg.hu k) hwin.ne'
    have h1 : gauge P (Pkg.u k + (gnomonicProj (Pkg.u k) w : EuclideanSpace ℝ (Fin d))) =
        ⟪w, Pkg.u k⟫⁻¹ := by
      rw [hval, gauge_smul_of_nonneg (inv_nonneg.mpr hwin.le), hgauge_facet u huF w hw,
        smul_eq_mul, mul_one]
    have h2 : ⟪Pkg.u k + (gnomonicProj (Pkg.u k) w : EuclideanSpace ℝ (Fin d)), u⟫ =
        ⟪w, Pkg.u k⟫⁻¹ := by
      rw [hval, inner_smul_left, RCLike.conj_to_real, hw.2, mul_one]
    rw [h1, ← h2, inner_add_left, add_comm]; congr 1
    rw [← (ℝ ∙ Pkg.u k)ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left
      (gnomonicProj (Pkg.u k) w) u, real_inner_comm]
  · let s : ℝ := (1 - ε) / (2 * gnomonicNorm y)
    have hs0 : 0 < s := div_pos (by linarith) (mul_pos two_pos (gnomonicNorm_pos y))
    have hzP : s • (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ∈ P := hP_in (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k)]
      dsimp only [s]; field_simp [(gnomonicNorm_pos y).ne']; linarith)
    rw [show P = convexHull ℝ (V : Set _) from rfl, ← iUnion_facetCone_eq h0P] at hzP
    rcases mem_iUnion₂.mp hzP with ⟨u, huF, hz_cone⟩
    have hF_ne : (polytopeFacet V u).Nonempty := by
      have htop :=
        span_tightVertices_eq_top_of_mem_extremePoints_polarBody (mem_facetNormals.mp huF)
      have hne : (tightVertices V u).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.coe_empty, Submodule.span_empty] at htop; exact bot_ne_top htop
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, subset_convexHull ℝ _ (tightVertices_subset V u hv), (mem_tightVertices.mp hv).2⟩
    obtain ⟨lam, hlam, w, hwF, hzw⟩ :=
      (mem_facetCone_iff (facetNormals_subset_polarBody V huF) hF_ne).mp hz_cone
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 fun h0 => by
      rw [← h0, zero_smul] at hzw; have hnorm := congrArg norm hzw
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k), norm_zero] at hnorm
      linarith [mul_pos hs0 (gnomonicNorm_pos y)]
    have hw_eq : (s / lam) • (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) = w := by
      rw [div_eq_inv_mul, mul_smul, hzw, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    have huUk : u ∈ U_k :=
      Finset.mem_filter.mpr ⟨huF, y, hyQ, s / lam, div_pos hs0 hlam_pos, hw_eq ▸ hwF⟩
    refine mem_biUnion huUk ?_
    rw [← hproj_eq u huUk]
    exact ⟨w, hwF, by
      rw [← hw_eq]; exact gnomonicProj_smul_add (Pkg.hu k) (div_pos hs0 hlam_pos).ne' y⟩

open Classical in
/-- Per-cube triangulation, Transfer 1 (`transfer_gnomonic_to_paraboloid`), and pullback to
`unitCube (d - 1)` for a single cube `k : Fin Pkg.K`. -/
private lemma lower_bound_cube_pullback_one {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack ρ_sep ε : ℝ} (hr0 : 0 < r)
    (hcurv : 1 - gnomonicLambda r <
      4 / ((((d - 1 : ℕ) : ℝ) + 2) * (((d - 1 : ℕ) : ℝ) + 3) * (((d - 1 : ℕ) : ℝ) + 4)))
    (hδ0 : 0 < δ_pack) (hδ1 : δ_pack ≤ 1 / 12) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hε_sep : 16 * Real.sqrt ε < ρ_sep) (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K)
    (hρ_sep : ∀ (a b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) →
      ‖a.val - b.val‖ < ρ_sep →
      b ∈ hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)))
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV_ne : V.Nonempty)
    (hP_in : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε) ⊆ convexHull ℝ (V : Set _))
    (hP_out : convexHull ℝ (V : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε)) :
    let m := d - 1
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
    let a_Q : ℝ := (1 - 2 * δ_pack) * Pkg.a
    let V_k := V.filter fun v => v ∈ hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0))
    ∃ S : Finset (EuclideanSpace ℝ (Fin m) × ℝ),
      S.card ≤ V_k.card ∧
      unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) ∧
      a_Q ^ (m + 2) * ∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2| ≤
        C_T1 * ∫ y in Pkg.cubeSet k 0,
          |gauge (convexHull ℝ (V : Set _)) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) -
            gnomonicNorm y| := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
  set a_Q : ℝ := (1 - 2 * δ_pack) * Pkg.a
  have haQ_pos : 0 < a_Q := mul_pos (by linarith) Pkg.ha
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V : Set _)
  have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 (by linarith)) hP_in)
  let P_body : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
    { carrier := P, convex' := convex_convexHull ℝ _,
      isCompact' := V.finite_toSet.isCompact_convexHull ℝ,
      nonempty' := hV_ne.to_set.mono (subset_convexHull ℝ _) }
  have hdim_k : Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ = m := finrank_orth_eq hd (Pkg.hu k)
  have hC0_conv : Convex ℝ (Pkg.cubeSet k 0) := by
    rw [cubeSet_zero_eq]
    exact (convex_unitCube m).affine_image (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) Pkg.ha).toAffineMap
  let V_k := V.filter fun v => v ∈ hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0))
  let W_u : EuclideanSpace ℝ (Fin d) → Finset (ℝ ∙ Pkg.u k)ᗮ := fun u =>
    (tightVertices V u).image (gnomonicProj (Pkg.u k))
  obtain ⟨U_k, hFu_props, hUk_cov⟩ :=
    lower_bound_active_facets_proj hd hε0 hε1 hε_sep Pkg k hρ_sep hP_in hP_out
  choose Tu hTu_conf hTu_verts using fun u : U_k =>
    exists_conforming_triangulation_convexHull (hFu_props u.val u.property).1
  let T_k : Finset (Finset (ℝ ∙ Pkg.u k)ᗮ) := U_k.attach.biUnion Tu
  have hTk_cov : Pkg.cubeSet k δ_pack ⊆ ⋃ σ ∈ T_k, convexHull ℝ (σ : Set _) := fun y hyQ => by
    rcases mem_iUnion₂.mp (hUk_cov hyQ) with ⟨u, huUk, hyF⟩
    rw [← (hTu_conf ⟨u, huUk⟩).iUnion_eq] at hyF
    rcases mem_iUnion₂.mp hyF with ⟨σ, hσu, hyσ⟩
    exact mem_biUnion (Finset.mem_biUnion.mpr ⟨⟨u, huUk⟩, Finset.mem_attach _ _, hσu⟩) hyσ
  have hTk_disj : (T_k : Set (Finset (ℝ ∙ Pkg.u k)ᗮ)).Pairwise
      (Function.onFun (AEDisjoint volume) fun σ : Finset (ℝ ∙ Pkg.u k)ᗮ =>
        convexHull ℝ (σ : Set (ℝ ∙ Pkg.u k)ᗮ)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    rcases Finset.mem_biUnion.mp hσ₁ with ⟨u₁, _, hσ₁u⟩
    rcases Finset.mem_biUnion.mp hσ₂ with ⟨u₂, _, hσ₂u⟩
    by_cases hu12 : u₁ = u₂
    · subst hu12
      exact pairwise_aedisjoint_of_conforming (hTu_conf u₁).affineIndependent
        (hTu_conf u₁).inter_eq hσ₁u hσ₂u hne
    · change volume (convexHull ℝ (σ₁ : Set (ℝ ∙ Pkg.u k)ᗮ) ∩
          convexHull ℝ (σ₂ : Set (ℝ ∙ Pkg.u k)ᗮ)) = 0
      have hsub_F : convexHull ℝ (σ₁ : Set (ℝ ∙ Pkg.u k)ᗮ) ∩
            convexHull ℝ (σ₂ : Set (ℝ ∙ Pkg.u k)ᗮ) ⊆
          convexHull ℝ (W_u u₁.val : Set (ℝ ∙ Pkg.u k)ᗮ) ∩
            convexHull ℝ (W_u u₂.val : Set (ℝ ∙ Pkg.u k)ᗮ) :=
        inter_subset_inter ((hTu_conf u₁).convexHull_subset hσ₁u)
          ((hTu_conf u₂).convexHull_subset hσ₂u)
      rcases (convexHull ℝ (W_u u₁.val : Set (ℝ ∙ Pkg.u k)ᗮ) ∩
          convexHull ℝ (W_u u₂.val : Set (ℝ ∙ Pkg.u k)ᗮ)).eq_empty_or_nonempty
        with hemp | ⟨y₀, hy₀₁, hy₀₂⟩
      · exact measure_mono_null (hsub_F.trans hemp.subset) measure_empty
      · let w_d : (ℝ ∙ Pkg.u k)ᗮ := (ℝ ∙ Pkg.u k)ᗮ.orthogonalProjectionOnto (u₁.val - u₂.val)
        have hwd_ne : w_d ≠ 0 := fun h0 => by
          have hmem_span : u₁.val - u₂.val ∈ ℝ ∙ Pkg.u k := by
            rw [← Submodule.orthogonal_orthogonal (ℝ ∙ Pkg.u k),
              ← Submodule.orthogonalProjectionOnto_eq_zero_iff]; exact h0
          rcases Submodule.mem_span_singleton.mp hmem_span with ⟨c, hc⟩
          have hproj_in : ∀ u : EuclideanSpace ℝ (Fin d),
              ⟪Pkg.u k + (y₀ : EuclideanSpace ℝ (Fin d)), u⟫ =
                ⟪(ℝ ∙ Pkg.u k)ᗮ.orthogonalProjectionOnto u, y₀⟫ + ⟪Pkg.u k, u⟫ := fun u => by
            rw [inner_add_left, add_comm]; congr 1
            rw [← (ℝ ∙ Pkg.u k)ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left y₀ u,
              real_inner_comm]
          have hzero : ⟪Pkg.u k + (y₀ : EuclideanSpace ℝ (Fin d)), u₁.val - u₂.val⟫ = 0 := by
            rw [inner_sub_right, hproj_in u₁.val, hproj_in u₂.val]
            linarith [(hFu_props u₁.val u₁.property).2.2.2 y₀ hy₀₁,
              (hFu_props u₂.val u₂.property).2.2.2 y₀ hy₀₂]
          rw [← hc, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq, Pkg.hu k,
            one_pow, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y₀.property, add_zero,
            mul_one] at hzero
          rw [hzero, zero_smul] at hc; exact hu12 (Subtype.ext (sub_eq_zero.mp hc.symm))
        let H_aff : AffineSubspace ℝ (ℝ ∙ Pkg.u k)ᗮ :=
          AffineSubspace.mk' y₀ (LinearMap.ker (innerSL ℝ w_d).toLinearMap)
        have hH_ne : H_aff ≠ ⊤ := fun htop => by
          have hw_ker : w_d ∈ LinearMap.ker (innerSL ℝ w_d).toLinearMap := by
            simpa [H_aff, AffineSubspace.mem_mk'] using
              (show y₀ + w_d ∈ H_aff by rw [htop]; trivial)
          exact hwd_ne (inner_self_eq_zero.mp hw_ker)
        refine measure_mono_null (hsub_F.trans fun y ⟨hy₁, hy₂⟩ => ?_)
          (Measure.addHaar_affineSubspace volume H_aff hH_ne)
        change y -ᵥ y₀ ∈ LinearMap.ker (innerSL ℝ w_d).toLinearMap
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, vsub_eq_sub]
        dsimp only [w_d]
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
        linarith [(hFu_props u₁.val u₁.property).2.2.2 y hy₁,
          (hFu_props u₂.val u₂.property).2.2.2 y hy₂,
          (hFu_props u₁.val u₁.property).2.2.2 y₀ hy₀₁,
          (hFu_props u₂.val u₂.property).2.2.2 y₀ hy₀₂]
  have hg_conv : ConvexOn ℝ (Pkg.cubeSet k 0)
      (fun y : (ℝ ∙ Pkg.u k)ᗮ => gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d)))) :=
    ⟨hC0_conv, fun y₁ _ y₂ _ α β hα hβ hαβ => by
      have hadd : Pkg.u k + ((α • y₁ + β • y₂ : (ℝ ∙ Pkg.u k)ᗮ) : EuclideanSpace ℝ (Fin d)) =
          α • (Pkg.u k + (y₁ : EuclideanSpace ℝ (Fin d))) +
          β • (Pkg.u k + (y₂ : EuclideanSpace ℝ (Fin d))) := by
        rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          smul_add, smul_add, show α • Pkg.u k + α • (y₁ : EuclideanSpace ℝ (Fin d)) +
            (β • Pkg.u k + β • (y₂ : EuclideanSpace ℝ (Fin d))) =
            (α + β) • Pkg.u k + (α • (y₁ : EuclideanSpace ℝ (Fin d)) +
              β • (y₂ : EuclideanSpace ℝ (Fin d))) by rw [add_smul]; abel, hαβ, one_smul]
      dsimp only; rw [hadd]
      exact (gauge_add_le (convex_convexHull ℝ _)
        (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0P)) _ _).trans
        (by rw [gauge_smul_of_nonneg hα, gauge_smul_of_nonneg hβ])⟩
  have hg_int : IntegrableOn (fun y : (ℝ ∙ Pkg.u k)ᗮ =>
      |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y|) (Pkg.cubeSet k 0) :=
    ((((continuous_gauge_of_zero_mem_interior P_body h0P).comp
      (continuous_const.add continuous_subtypeVal)).sub continuous_gnomonicNorm).abs
      |>.continuousOn).integrableOn_compact (isCompact_cubeSet_zero Pkg k)
  have hT1 := transfer_gnomonic_to_paraboloid (u₀ := Pkg.u k) (by omega : 1 ≤ Module.finrank ℝ _)
    hr0.le (by rw [hdim_k]; exact hcurv) (by rw [cubeSet_zero_eq]; exact Pkg.hball k) hC0_conv
    hg_conv hg_int
    (fun σ hσ => let ⟨u, _, hσu⟩ := Finset.mem_biUnion.mp hσ; (hTu_conf u).card_eq σ hσu)
    (fun σ hσ => let ⟨u, _, hσu⟩ := Finset.mem_biUnion.mp hσ; (hTu_conf u).affineIndependent σ hσu)
    hTk_cov
    (fun σ hσ => let ⟨u, _, hσu⟩ := Finset.mem_biUnion.mp hσ
      ((hTu_conf u).convexHull_subset hσu).trans (hFu_props u.val u.property).2.1)
    hTk_disj
    (fun σ hσ => let ⟨u, _, hσu⟩ := Finset.mem_biUnion.mp hσ
      ⟨(ℝ ∙ Pkg.u k)ᗮ.orthogonalProjectionOnto u.val, ⟪Pkg.u k, u.val⟫,
        fun y hy => (hFu_props u.val u.property).2.2.2 y ((hTu_conf u).convexHull_subset hσu hy)⟩)
  have hCT1_eq : 2 * (4 / (((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 2) *
      ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 3) *
      ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 4))) /
    ((4 / (((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 2) *
      ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 3) *
      ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 4))) - (1 - gnomonicLambda r)) = C_T1 := by
    rw [hdim_k]
  obtain ⟨S_par, hSpar_card, hT1_dom, hT1_int⟩ : ∃ S_par : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ),
      S_par.card ≤ V_k.card ∧
      Pkg.cubeSet k δ_pack ⊆ convexHull ℝ (Prod.fst '' (S_par : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) ∧
      ∫ y in Pkg.cubeSet k δ_pack, |lowerEnvelope S_par y - ‖y‖ ^ 2| ≤
        C_T1 * ∫ y in Pkg.cubeSet k 0,
          |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| := by
    refine ⟨_, ?_, hT1.2.1, by simpa only [hCT1_eq, Submodule.norm_coe] using hT1.2.2⟩
    have htv_sub : triangVertices T_k ⊆ V_k.image (gnomonicProj (Pkg.u k)) := fun v hv => by
      rcases mem_triangVertices.mp hv with ⟨σ, hσ, hvσ⟩
      rcases Finset.mem_biUnion.mp hσ with ⟨u, _, hσu⟩
      exact (hFu_props u.val u.property).2.2.1 (hTu_verts u (mem_triangVertices.mpr ⟨σ, hσu, hvσ⟩))
    convert (Finset.card_image_le (s := triangVertices T_k)
      (f := fun v => (v, 2 * (gauge P (Pkg.u k + (v : EuclideanSpace ℝ (Fin d))) +
        gnomonicPsi v)))).trans ((Finset.card_le_card htv_sub).trans Finset.card_image_le)
  let cQ : EuclideanSpace ℝ (Fin m) :=
    Pkg.c k + (δ_pack * Pkg.a) • WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))
  have hQ_eq : (fun x => Pkg.Φ k (cQ + a_Q • x)) '' unitCube m = Pkg.cubeSet k δ_pack := by
    ext y; simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp 2 fun i => δ_pack + (1 - 2 * δ_pack) * x i,
        fun i => ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩, ?_⟩
      congr 1; ext i; change Pkg.c k i + Pkg.a * (δ_pack + (1 - 2 * δ_pack) * x i) =
        (Pkg.c k i + δ_pack * Pkg.a * 1) + ((1 - 2 * δ_pack) * Pkg.a) * x i; ring
    · rintro ⟨x', hx', rfl⟩
      have h12 : (0 : ℝ) < 1 - 2 * δ_pack := by linarith
      refine ⟨WithLp.toLp 2 fun i => (x' i - δ_pack) / (1 - 2 * δ_pack),
        fun i => ⟨div_nonneg (by linarith [(hx' i).1]) h12.le,
          (div_le_one h12).mpr (by linarith [(hx' i).2])⟩, ?_⟩
      congr 1; ext i; change (Pkg.c k i + δ_pack * Pkg.a * 1) +
          ((1 - 2 * δ_pack) * Pkg.a) * ((x' i - δ_pack) / (1 - 2 * δ_pack)) =
        Pkg.c k i + Pkg.a * x' i
      rw [mul_comm (1 - 2 * δ_pack) Pkg.a, mul_assoc Pkg.a, mul_div_cancel₀ _ h12.ne']; ring
  obtain ⟨S, hS_card, hS_dom, hS_int⟩ := lowerEnvelope_chart_pullback (Pkg.Φ k) cQ haQ_pos S_par
  have hQ_sub : (fun x => Pkg.Φ k (cQ + a_Q • x)) '' unitCube m ⊆
      convexHull ℝ (Prod.fst '' (S_par : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) := hQ_eq.symm ▸ hT1_dom
  exact ⟨S, hS_card.trans hSpar_card, hS_dom (unitCube m) hQ_sub, by
    rw [hS_int (unitCube m) (measurableSet_unitCube m) hQ_sub, hQ_eq]; exact hT1_int⟩

/-- **Lower-Bound Cube Pullback:** Given an equal-side packing `Pkg : SphereCubePacking d r δ_pack`
with uniform spherical margin `ρ_sep > 0` between `S(Q_k)` and `S(interior C_k)ᶜ`, and a polytope
`P = conv V` sandwiched in `[1 - ε, 1 + ε]` with `16 √ε < ρ_sep`, every cube `k` receives a lifted
paraboloid set `S_k` on `unitCube (d - 1)` with `∑ k, (S_k k).card ≤ V.card` and total `L¹` error
bounded by `C_T1 * (1 + 2 ε + r²)^{d + 1} * |B_1 △ P|`. -/
private lemma lower_bound_cube_pullback {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack ρ_sep ε : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hcurv : 1 - gnomonicLambda r <
      4 / ((((d - 1 : ℕ) : ℝ) + 2) * (((d - 1 : ℕ) : ℝ) + 3) * (((d - 1 : ℕ) : ℝ) + 4)))
    (hδ0 : 0 < δ_pack) (hδ1 : δ_pack ≤ 1 / 12)
    (Pkg : SphereCubePacking d r δ_pack)
    (hρ_sep : ∀ (k : Fin Pkg.K) (a b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) →
      ‖a.val - b.val‖ < ρ_sep →
      b ∈ hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hε_sep : 16 * Real.sqrt ε < ρ_sep)
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV_ne : V.Nonempty)
    (hP_in : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε) ⊆ convexHull ℝ (V : Set _))
    (hP_out : convexHull ℝ (V : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε)) :
    let m := d - 1
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
    let a_Q : ℝ := (1 - 2 * δ_pack) * Pkg.a
    ∃ S_k : Fin Pkg.K → Finset (EuclideanSpace ℝ (Fin m) × ℝ),
      (∑ k : Fin Pkg.K, (S_k k).card) ≤ V.card ∧
      (∀ k : Fin Pkg.K, unitCube m ⊆
        convexHull ℝ (Prod.fst '' (S_k k : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)))) ∧
      a_Q ^ (m + 2) * ∑ k : Fin Pkg.K,
          ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2| ≤
        C_T1 * (1 + 2 * ε + r ^ 2) ^ (d + 1) *
          volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
            (convexHull ℝ (V : Set _))) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
  have hCT1_pos : 0 < C_T1 := by
    have : 0 < c_m := by positivity
    have : 0 < c_m - (1 - gnomonicLambda r) := sub_pos.mpr hcurv
    positivity
  set a_Q : ℝ := (1 - 2 * δ_pack) * Pkg.a
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V : Set _)
  have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 (by linarith)) hP_in)
  let P_body : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
    { carrier := P, convex' := convex_convexHull ℝ _,
      isCompact' := V.finite_toSet.isCompact_convexHull ℝ,
      nonempty' := hV_ne.to_set.mono (subset_convexHull ℝ _) }
  let V_k : Fin Pkg.K → Finset (EuclideanSpace ℝ (Fin d)) := fun k =>
    V.filter fun v => v ∈ hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0))
  have hVk_disj : Pairwise (Function.onFun Disjoint V_k) := fun k₁ k₂ hne => by
    rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    exact Set.disjoint_left.mp (Pkg.hcone_disj k₁ k₂ hne)
      (cubeSet_zero_eq Pkg k₁ ▸ (Finset.mem_filter.mp hv₁).2)
      (cubeSet_zero_eq Pkg k₂ ▸ (Finset.mem_filter.mp hv₂).2)
  have hVk_sum : (∑ k : Fin Pkg.K, (V_k k).card) ≤ V.card := by
    rw [← Finset.card_biUnion fun k₁ _ k₂ _ hne => hVk_disj hne]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ => Finset.filter_subset _ V)
  choose S_k hSk_card hSk_dom hSk_int using fun k =>
    lower_bound_cube_pullback_one hd hr0 hcurv hδ0 hδ1 hε0 hε1 hε_sep Pkg k (hρ_sep k)
      hV_ne hP_in hP_out
  set σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set f_sph : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u => |(gauge P u.val)⁻¹ ^ d - 1|
  have hf_int : Integrable f_sph σd :=
    (((((continuous_gauge_of_zero_mem_interior P_body h0P).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere P_body h0P u.property).ne').pow d
      |>.sub continuous_const).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hper_cube : ∀ k : Fin Pkg.K,
      ∫ y in Pkg.cubeSet k 0,
          |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| ≤
        (1 + 2 * ε + r ^ 2) ^ (d + 1) *
          (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0), f_sph u ∂σd) := fun k => by
    have hC0_comp := isCompact_cubeSet_zero Pkg k
    have hgn := volume_closedBall_mul_setIntegral_sphere_eq_gnomonic P_body h0P (Pkg.hu k)
      hC0_comp.isClosed.measurableSet
    simp only [finrank_euclideanSpace_fin] at hgn
    rw [show volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0), f_sph u ∂σd = _ from hgn,
      ← integral_const_mul, ← integral_const_mul]
    have hpt : ∀ y ∈ Pkg.cubeSet k 0,
        |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| ≤
          (1 + 2 * ε + r ^ 2) ^ (d + 1) * ((1 / (d : ℝ)) *
            |(gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))))⁻¹ ^ d -
              (gnomonicNorm y)⁻¹ ^ d|) := fun y hy => by
      have hIcc := gnomonicGauge_mem_Icc_of_sandwiched hε0.le (by linarith) hr0.le hP_in hP_out
        (Pkg.hu k) (mem_closedBall_zero_iff.mp (Pkg.hball k (cubeSet_zero_eq Pkg k ▸ hy)))
      have hlin := (inv_pow_sub_inv_pow_bounds (by omega : 1 ≤ d) (by positivity)
        (by nlinarith) hIcc.1 hIcc.2).1
      have hmul := mul_le_mul_of_nonneg_left hlin
        (by positivity : (0 : ℝ) ≤ (1 + 2 * ε + r ^ 2) ^ (d + 1))
      rwa [← mul_assoc, ← mul_pow,
        show (1 + 2 * ε + r ^ 2) * (1 + (2 * ε + r ^ 2))⁻¹ = 1 by
          rw [add_assoc, mul_inv_cancel₀ (by positivity)],
        one_pow, one_mul] at hmul
    have hint_lhs : IntegrableOn (fun y : (ℝ ∙ Pkg.u k)ᗮ =>
        |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y|) (Pkg.cubeSet k 0) :=
      ((((continuous_gauge_of_zero_mem_interior P_body h0P).comp
        (continuous_const.add continuous_subtypeVal)).sub continuous_gnomonicNorm).abs
        |>.continuousOn).integrableOn_compact hC0_comp
    have hint_rhs : IntegrableOn (fun y : (ℝ ∙ Pkg.u k)ᗮ =>
        (1 + 2 * ε + r ^ 2) ^ (d + 1) * ((1 / (d : ℝ)) *
          |(gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))))⁻¹ ^ d -
            (gnomonicNorm y)⁻¹ ^ d|)) (Pkg.cubeSet k 0) := by
      have hpos : ∀ y : (ℝ ∙ Pkg.u k)ᗮ,
          gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ≠ 0 := fun y => by
        have h1 := gauge_pos_of_mem_sphere P_body h0P
          (hyperplaneRadialPoint (Pkg.hu k) one_pos y).property
        simp only [hyperplaneRadialPoint, one_smul, norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k),
          gauge_smul_of_nonneg (inv_nonneg.mpr (gnomonicNorm_pos y).le), smul_eq_mul] at h1
        exact (pos_of_mul_pos_right h1 (inv_nonneg.mpr (gnomonicNorm_pos y).le)).ne'
      exact (continuous_const.mul (continuous_const.mul ((((continuous_gauge_of_zero_mem_interior
        P_body h0P).comp (continuous_const.add continuous_subtypeVal)).inv₀ hpos).pow d
        |>.sub ((continuous_gnomonicNorm.inv₀ fun y => (gnomonicNorm_pos y).ne').pow d)).abs))
        |>.continuousOn.integrableOn_compact hC0_comp
    exact setIntegral_mono_on hint_lhs hint_rhs hC0_comp.isClosed.measurableSet hpt
  have hsum_sph : ∑ k : Fin Pkg.K,
        ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0), f_sph u ∂σd ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f_sph u ∂σd := by
    have hSC_meas : ∀ k : Fin Pkg.K,
        MeasurableSet (hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0)) := fun k =>
      (isCompact_hyperplaneRadialProj (Pkg.hu k)
        (isCompact_cubeSet_zero Pkg k)).isClosed.measurableSet
    have haedisj : Pairwise (Function.onFun (AEDisjoint σd) fun k : Fin Pkg.K =>
        hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0)) := fun k₁ k₂ hne => by
      rw [Function.onFun, cubeSet_zero_eq Pkg k₁, cubeSet_zero_eq Pkg k₂]
      exact Pkg.hsph_aedisj hne
    have hunion := integral_iUnion_ae (fun k : Fin Pkg.K => (hSC_meas k).nullMeasurableSet) haedisj
      hf_int.integrableOn
    rw [tsum_fintype] at hunion; rw [← hunion]
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (subset_univ _))
  have hvol_eq := volume_real_symmDiff_closedBall_eq_integral P_body h0P one_pos
  rw [symmDiff_comm] at hvol_eq; simp only [one_pow, finrank_euclideanSpace_fin] at hvol_eq
  refine ⟨S_k, (Finset.sum_le_sum fun k _ => hSk_card k).trans hVk_sum, hSk_dom, ?_⟩
  rw [Finset.mul_sum]
  calc ∑ k : Fin Pkg.K, a_Q ^ (m + 2) * ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2|
      ≤ ∑ k : Fin Pkg.K, (C_T1 * ∫ y in Pkg.cubeSet k 0,
          |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y|) :=
        Finset.sum_le_sum fun k _ => hSk_int k
    _ = C_T1 * ∑ k : Fin Pkg.K, ∫ y in Pkg.cubeSet k 0,
          |gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_T1 * ∑ k : Fin Pkg.K, ((1 + 2 * ε + r ^ 2) ^ (d + 1) *
          (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0), f_sph u ∂σd)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hper_cube k) hCT1_pos.le
    _ = C_T1 * (1 + 2 * ε + r ^ 2) ^ (d + 1) *
          (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ∑ k : Fin Pkg.K,
              ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k 0), f_sph u ∂σd) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ C_T1 * (1 + 2 * ε + r ^ 2) ^ (d + 1) *
          (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f_sph u ∂σd) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_sph ENNReal.toReal_nonneg) (by positivity)
    _ = C_T1 * (1 + 2 * ε + r ^ 2) ^ (d + 1) *
          volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) P) :=
        congrArg (C_T1 * (1 + 2 * ε + r ^ 2) ^ (d + 1) * ·) hvol_eq.symm

/-- Pure real-algebra reduction combining Jensen's inequality on per-cube vertex budgets `n_k`
with the packing area bounds and Transfer 1 error bound. -/
private lemma bestVertexErr_closedBall_lower_algebra {d K K_shell N M : ℕ}
    (hd : 2 ≤ d) (hK : 1 ≤ K) (hK_shell : 1 ≤ K_shell) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    {r ε_v C_M δ_pack ε_pack a κ_d C_T1 sum_err vol_err : ℝ}
    (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ min (1 / 4) (ldelConst (d - 1) / 2))
    (hCM : 1 ≤ C_M) (hδp0 : 0 < δ_pack) (hδp1 : δ_pack ≤ 1 / 12) (hεp1 : ε_pack ≤ 1 / 4)
    (ha_pos : 0 < a) (hκ_pos : 0 < κ_d) (hCT1_pos : 0 < C_T1)
    (hKa_lo : (1 - ε_pack) * (d : ℝ) * κ_d ≤ (K : ℝ) * a ^ (d - 1))
    (hKa_hi : (K : ℝ) * a ^ (d - 1) ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d)
    (hM_ge : C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤ (M : ℝ))
    {n_k : Fin K → ℕ} (hnk_pos : ∀ k, 0 < n_k k)
    (hsum_nk : (∑ k : Fin K, (n_k k : ℝ)) ≤ (1 + ε_v) * (N : ℝ))
    (hsum_lb : (ldelConst (d - 1) - ε_v) *
        ∑ k : Fin K, (n_k k : ℝ) ^ (-(2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤
      (1 + (2 : ℝ) ^ (d - 1) / (K_shell : ℝ)) * sum_err +
        (K : ℝ) * (((d - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2)))
    (hsum_le_vol : ((1 - 2 * δ_pack) * a) ^ (d - 1 + 2) * sum_err ≤
      C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * vol_err) :
    let m := d - 1
    let A_lo : ℝ := (1 - 2 * δ_pack) ^ m * (1 - ε_pack) * (d : ℝ) * κ_d
    let A_hi : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
    ((ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
        A_lo ^ (((d : ℝ) + 1) / (m : ℝ)) -
      A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2))) /
      (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) *
        (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * κ_d) ≤
    (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (vol_err / κ_d) := by
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hKsh_pos : (0 : ℝ) < K_shell := Nat.cast_pos.mpr hK_shell
  let a_Q : ℝ := (1 - 2 * δ_pack) * a
  have haQ_pos : 0 < a_Q := mul_pos (by linarith) ha_pos
  let A_lo : ℝ := (1 - 2 * δ_pack) ^ m * (1 - ε_pack) * (d : ℝ) * κ_d
  let A_hi : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
  have hNinv_mul : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos, show (2 : ℝ) / (m : ℝ) + -(2 : ℝ) / (m : ℝ) = 0 by ring,
      Real.rpow_zero]
  have hjensen : (K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) *
        ((1 + ε_v) * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)) ≤
      ∑ k : Fin K, (n_k k : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) := by
    have hj := jensen_rpow_neg_two_div hK hm (fun k => Nat.cast_pos.mpr (hnk_pos k)) hsum_nk
    have hrew : (K : ℝ) * (((1 + ε_v) * (N : ℝ)) / (K : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)) =
        (K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) *
          ((1 + ε_v) * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)) := by
      rw [Real.div_rpow (by positivity) hK_pos.le, div_eq_mul_inv, ← Real.rpow_neg hK_pos.le,
        show -(-(2 : ℝ) / (m : ℝ)) = (2 : ℝ) / (m : ℝ) by ring,
        Real.rpow_add hK_pos, Real.rpow_one]
      ring
    exact hrew ▸ hj
  have hld_sub_nn : 0 ≤ ldelConst m - ε_v := by linarith [hεv1.trans (min_le_right _ _)]
  have hchain := (mul_le_mul_of_nonneg_left hjensen hld_sub_nn).trans hsum_lb
  have hmul_aQ := mul_le_mul_of_nonneg_left hchain
    (by positivity : (0 : ℝ) ≤ a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))
  have hexp_split : ((d : ℝ) + 1) / (m : ℝ) = 1 + (2 : ℝ) / (m : ℝ) := by
    have hdm : (d : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : d = m + 1)
    rw [hdm]; field_simp [hm_pos.ne']; ring
  have hKaQ_ge : A_lo ≤ (K : ℝ) * a_Q ^ m := by
    calc A_lo = (1 - 2 * δ_pack) ^ m * ((1 - ε_pack) * (d : ℝ) * κ_d) := by
          dsimp only [A_lo]; ring
      _ ≤ (1 - 2 * δ_pack) ^ m * ((K : ℝ) * a ^ m) :=
          mul_le_mul_of_nonneg_left hKa_lo (pow_nonneg (by linarith) m)
      _ = (K : ℝ) * a_Q ^ m := by dsimp only [a_Q]; rw [mul_pow]; ring
  have hLHS_ge : (ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
        A_lo ^ (((d : ℝ) + 1) / (m : ℝ)) ≤
      a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ((ldelConst m - ε_v) * ((K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) *
          ((1 + ε_v) * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)))) := by
    have haQ_K : a_Q ^ (m + 2) * (K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) =
        ((K : ℝ) * a_Q ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) := by
      rw [hexp_split, Real.mul_rpow hK_pos.le (by positivity),
        ← Real.rpow_natCast a_Q m, ← Real.rpow_mul haQ_pos.le,
        show (m : ℝ) * (1 + (2 : ℝ) / (m : ℝ)) = ((m + 2 : ℕ) : ℝ) by
          push_cast; field_simp [hm_pos.ne'],
        Real.rpow_natCast, mul_comm]
    have h1 : a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((ldelConst m - ε_v) * ((K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) *
            ((1 + ε_v) * (N : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)))) =
        (ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
          ((K : ℝ) * a_Q ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) := by
      rw [Real.mul_rpow (by linarith) hNpos.le,
        show a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          ((ldelConst m - ε_v) * ((K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ)) *
            ((1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))))) =
          (ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
            (a_Q ^ (m + 2) * (K : ℝ) ^ (1 + (2 : ℝ) / (m : ℝ))) *
            ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) by ring,
        haQ_K, hNinv_mul, mul_one]
    rw [h1]
    have hAlo_nn : 0 ≤ A_lo := by
      have h1 : (0 : ℝ) ≤ 1 - 2 * δ_pack := by linarith
      have h2 : (0 : ℝ) ≤ 1 - ε_pack := by linarith
      dsimp only [A_lo]; positivity
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hAlo_nn hKaQ_ge (by positivity)) (by positivity)
  have hgrid_le : a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ((K : ℝ) * ((m : ℝ) / (2 * (M : ℝ) ^ 2))) ≤
      A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2)) := by
    have haQ_le : a_Q ≤ a := by
      dsimp only [a_Q]; exact mul_le_of_le_one_left ha_pos.le (by linarith)
    have hKa_rpow : (K : ℝ) * a ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) =
        ((K : ℝ) * a ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) *
          ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) := by
      rw [hexp_split, Real.rpow_add (by positivity), Real.rpow_one,
        Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_natCast a m,
        ← Real.rpow_mul ha_pos.le, mul_div_cancel₀ _ hm_pos.ne',
        Real.div_rpow hNpos.le hK_pos.le, pow_add, Real.rpow_natCast a m, Real.rpow_two a]
      have hKpow_ne : (K : ℝ) ^ ((2 : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp [hKpow_ne]
    have hM_err : ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
          ((m : ℝ) / (2 * (M : ℝ) ^ 2)) ≤ (m : ℝ) / (2 * C_M ^ 2) := by
      have hM_sq : C_M ^ 2 * ((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) ≤ (M : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hM_ge 2
        rwa [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) 2,
          ← Real.rpow_mul (by positivity),
          show (1 : ℝ) / (m : ℝ) * (2 : ℕ) = (2 : ℝ) / (m : ℝ) by push_cast; ring] at hsq
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hM_sq (mul_nonneg two_pos.le hm_pos.le)
      linarith
    calc a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            ((K : ℝ) * ((m : ℝ) / (2 * (M : ℝ) ^ 2)))
        ≤ a ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            ((K : ℝ) * ((m : ℝ) / (2 * (M : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ haQ_pos.le haQ_le _) (by positivity)) (by positivity)
      _ = ((K : ℝ) * a ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ))) *
            ((m : ℝ) / (2 * (M : ℝ) ^ 2)) := by ring
      _ = ((K : ℝ) * a ^ m) ^ (((d : ℝ) + 1) / (m : ℝ)) *
            (((N : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / (m : ℝ)) *
              ((m : ℝ) / (2 * (M : ℝ) ^ 2))) := by rw [hKa_rpow]; ring
      _ ≤ A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2)) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) hKa_hi (by positivity)) hM_err
            (by positivity) (by positivity)
  have hRHS_le : a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * sum_err +
        (K : ℝ) * ((m : ℝ) / (2 * (M : ℝ) ^ 2))) ≤
      (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * κ_d) *
        ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (vol_err / κ_d)) +
      A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2)) := by
    rw [mul_add]
    refine add_le_add ?_ hgrid_le
    have hvol_rel : vol_err = κ_d * (vol_err / κ_d) := (mul_div_cancel₀ _ hκ_pos.ne').symm
    calc a_Q ^ (m + 2) * (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            ((1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * sum_err)
        = (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
            (a_Q ^ (m + 2) * sum_err) := by ring
      _ ≤ (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
            (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * vol_err) :=
          mul_le_mul_of_nonneg_left hsum_le_vol (by positivity)
      _ = _ := by (conv_lhs => rw [hvol_rel]); ring
  rw [div_le_iff₀ (by positivity), mul_comm]
  linarith [hLHS_ge.trans (hmul_aQ.trans hRHS_le)]

/-- Compact Euclidean separation `ρ_sep > 0` between each shrunk cube patch `S(Q_k)` and the
complement of `S(interior C_k)`. -/
private lemma exists_packing_sphere_sep {d : ℕ} (hd : 2 ≤ d) {r δ_pack : ℝ}
    (hδp0 : 0 < δ_pack) (Pkg : SphereCubePacking d r δ_pack) :
    ∃ ρ_sep > 0, ∀ (k : Fin Pkg.K) (a b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) →
      ‖a.val - b.val‖ < ρ_sep →
      b ∈ hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  have hex_ρ : ∀ k : Fin Pkg.K, ∃ ρ > 0,
      ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack) →
        ‖a.val - b.val‖ < ρ →
        b ∈ hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)) := fun k => by
    have hA_comp : IsCompact (hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)) :=
      isCompact_hyperplaneRadialProj (Pkg.hu k)
        (((isCompact_unitCube m).of_isClosed_subset (isClosed_innerCube m δ_pack)
          (innerCube_subset_unitCube hδp0.le)).image
          ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a))))
    have hU_open : IsOpen (hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0))) := by
      rw [show hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)) =
          Subtype.val ⁻¹' hyperplaneFullCone (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)) by
        ext u; simp [hyperplaneRadialProj, hyperplaneFullCone, hyperplaneRayCone]]
      exact (isOpen_hyperplaneFullCone (Pkg.hu k) isOpen_interior).preimage continuous_subtypeVal
    have hB_comp : IsCompact (hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)))ᶜ :=
      hU_open.isClosed_compl.isCompact
    have hsub_int : Pkg.cubeSet k δ_pack ⊆ interior (Pkg.cubeSet k 0) := by
      have hC0 : Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m := by
        simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero,
          unitCube]; rfl
      have himg : (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' interior (unitCube m) =
          interior ((fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m) :=
        (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) Pkg.ha).toContinuousAffineEquiv.toHomeomorph
          |>.image_interior _
      rw [hC0, ← himg]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, mem_interior.mpr ⟨Metric.ball x (δ_pack / 2), fun w hw i => ?_,
        isOpen_ball, mem_ball_self (half_pos hδp0)⟩, rfl⟩
      have hc := abs_le.mp ((PiLp.norm_apply_le (w - x) i).trans
        (show ‖w - x‖ < δ_pack / 2 by simpa [mem_ball, dist_eq_norm] using hw).le)
      simp only [PiLp.sub_apply] at hc
      exact ⟨by linarith [(hx i).1, hc.1], by linarith [(hx i).2, hc.2]⟩
    have hdisj : Disjoint (hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack))
        (hyperplaneRadialProj (Pkg.u k) 1 (interior (Pkg.cubeSet k 0)))ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr fun _ ⟨t, ht, y, hy, heq⟩ =>
        ⟨t, ht, y, hsub_int hy, heq⟩
    obtain ⟨ρ, hρ0, hsep⟩ := exists_dist_sep_of_compact_disjoint hA_comp hB_comp hdisj
    exact ⟨ρ, hρ0, fun a b ha hlt => by by_contra hnot; exact not_lt_of_ge (hsep a ha b hnot) hlt⟩
  choose ρf hρf_pos hρf_sep using hex_ρ
  have hK_ne : (Finset.univ : Finset (Fin Pkg.K)).Nonempty := ⟨⟨0, Pkg.hK⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hK_ne ρf, ?_, fun k a b ha hlt =>
    hρf_sep k a b ha (hlt.trans_le (Finset.inf'_le ρf (Finset.mem_univ k)))⟩
  obtain ⟨k₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hK_ne ρf
  rw [hmin]; exact hρf_pos k₀

/-- Eventual sandwiching, `L¹`-smallness, and boundary-gluing parameter inequalities as `N → ∞`. -/
private lemma eventually_lower_bound_scales {d K_shell N_ld K : ℕ} (hd : 2 ≤ d) (hK : 0 < K)
    {C_M δ₀ ε_v C_l1 T_sand T_l1 : ℝ} (hCM : 1 ≤ C_M) (hδ₀_pos : 0 < δ₀)
    (hTs_pos : 0 < T_sand) (hTl1_pos : 0 < T_l1)
    (hvert_ov : 56 * ((d - 1 : ℕ) : ℝ) * δ₀ * C_M ^ (d - 1) ≤ ε_v) :
    let m := d - 1
    let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
    let η : ℝ := δ_min ^ 2 / 2000
    let M_f : ℕ → ℕ := fun N => Nat.ceil (C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    let B_f : ℕ → ℕ := fun N =>
      4 * m * (Nat.floor (6 * δ₀ * (M_f N : ℝ)) + 2) * (M_f N + 1) ^ (m - 1)
    ∀ᶠ N : ℕ in atTop,
      (C_l1 * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) < T_sand ∧
        C_l1 * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤ T_l1) ∧
      1 ≤ N ∧ max 1 N_ld ≤ B_f N ∧ 1 ≤ M_f N ∧
      (1 : ℝ) / (M_f N : ℝ) < δ_min / 16 ∧
      (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) + η < δ_min ^ 2 / 16 ∧
      (K : ℝ) * (B_f N : ℝ) ≤ ε_v * (N : ℝ) := by
  dsimp only
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  have hδ_min_pos : 0 < δ_min := by positivity
  let R_f : ℕ → ℝ := fun N => C_M * ((N : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
  let M_f : ℕ → ℕ := fun N => Nat.ceil (R_f N)
  let B_f : ℕ → ℕ := fun N =>
    4 * m * (Nat.floor (6 * δ₀ * (M_f N : ℝ)) + 2) * (M_f N + 1) ^ (m - 1)
  have hR_tend : Tendsto R_f atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (m : ℝ))).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hK_pos))
  have hM_tend : Tendsto (fun N => (M_f N : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_ceil _) hR_tend
  have hB_tend : Tendsto B_f atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N₀, hN₀⟩ := (hM_tend.eventually_ge_atTop ((b : ℝ) / (6 * δ₀))).exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    have hfl : b ≤ Nat.floor (6 * δ₀ * (M_f N : ℝ)) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * δ₀)).mp (hN₀ N hN)
      rw [mul_comm] at h1; exact Nat.le_floor h1
    exact hfl.trans (((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))))
  have hpow_zero : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    rw [show -(2 : ℝ) / (m : ℝ) = -((2 : ℝ) / (m : ℝ)) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
  have hCpow : Tendsto (fun N : ℕ => C_l1 * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa using hpow_zero.const_mul C_l1
  have hR_big := hR_tend.eventually_ge_atTop (max 1 ((6 * δ₀ + 2) / δ₀))
  have hM_big := hM_tend.eventually_ge_atTop
    (max 1 (max (32 / δ_min) (Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) + 1)))
  have hpow_le2 : ∀ᶠ N in atTop, (1 + 2 / R_f N) ^ (m - 1) ≤ (2 : ℝ) := by
    have hlim : Tendsto (fun N => (1 + 2 / R_f N) ^ (m - 1)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop hR_tend)).pow (m - 1)
    exact hlim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hCpow.eventually (gt_mem_nhds hTs_pos), hCpow.eventually (gt_mem_nhds hTl1_pos),
    Filter.eventually_ge_atTop 1, hB_tend.eventually_ge_atTop (max 1 N_ld),
    hR_big, hM_big, hpow_le2] with N haN hbN hN1 hBN hRb hMb hpow2
  have hM1r : (1 : ℝ) ≤ (M_f N : ℝ) := (le_max_left _ _).trans hMb
  have hMpos : (0 : ℝ) < (M_f N : ℝ) := by linarith
  have hM2 : 32 / δ_min ≤ (M_f N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hMb
  have hM3 : Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) + 1 ≤ (M_f N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hMb
  refine ⟨⟨haN, hbN.le⟩, hN1, hBN, by exact_mod_cast hM1r, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hMpos]; have := (div_le_iff₀ hδ_min_pos).mp hM2; linarith
  · have hsq : 8 * (m : ℝ) / δ_min ^ 2 < (M_f N : ℝ) ^ 2 := by
      have hlt : Real.sqrt (8 * (m : ℝ) / δ_min ^ 2) < (M_f N : ℝ) := by linarith
      calc 8 * (m : ℝ) / δ_min ^ 2 = (Real.sqrt (8 * (m : ℝ) / δ_min ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ < (M_f N : ℝ) ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
    have hdiv : (m : ℝ) / (4 * (M_f N : ℝ) ^ 2) < δ_min ^ 2 / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ (sq_pos_of_pos hδ_min_pos)).mp hsq; linarith
    linarith [sq_pos_of_pos hδ_min_pos]
  · have hBr : (B_f N : ℝ) = 4 * (m : ℝ) * ((Nat.floor (6 * δ₀ * (M_f N : ℝ)) : ℝ) + 2) *
        ((M_f N : ℝ) + 1) ^ (m - 1) := by dsimp only [B_f]; push_cast; rfl
    rw [hBr]
    exact gluing_vertex_overhead_le hm hK hN1 (by linarith) hδ₀_pos hvert_ov
      ((le_max_right _ _).trans hRb) hpow2

/-- Sandwich `convexHull ℝ V` between balls of radius `1 ± ε` from a relative symmetric-difference
error bound `symmDiffRelErr (closedBall 0 1) (convexHull ℝ V) < (ε / 8)^d`. -/
private lemma closedBall_sandwiched_of_symmDiffRelErr_lt {d : ℕ} (hd : 2 ≤ d)
    {V : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrel : symmDiffRelErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (convexHull ℝ (V : Set _)) < (ε / 8) ^ d) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε) ⊆ convexHull ℝ (V : Set _) ∧
    convexHull ℝ (V : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  have hκ_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_closedBall_pos hd
  have hvol_r : volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (convexHull ℝ (V : Set _))) <
      (ε / 8) ^ d * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (div_lt_iff₀ hκ_pos).mp hrel
  have hfin_sd : volume (symmDiff (convexHull ℝ (V : Set _))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ ⊤ :=
    (((V.finite_toSet.isCompact_convexHull ℝ).union
      (isCompact_closedBall _ _)).measure_lt_top.trans_le'
      (measure_mono symmDiff_subset_union)).ne
  have hvol_lt : symmDiffVol volume (convexHull ℝ (V : Set _))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) <
      ENNReal.ofReal ((ε / 8) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [symmDiffVol, finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hfin_sd,
      ← ENNReal.ofReal_toReal
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    rw [symmDiff_comm] at hvol_r
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hκ_pos)).mpr hvol_r
  exact closedBall_sandwiched_of_symmDiffVol_lt volume (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed hε0 hε1 hvol_lt

/-- Per-cube boundary gluing and `ldelErr` asymptotic lower bound on `unitCube m`. -/
private lemma lower_bound_cube_gluing_step {m K_shell M B N_ld : ℕ} (hm : 1 ≤ m)
    (hK_shell : 1 ≤ K_shell) (hM1 : 1 ≤ M) (hBN : max 1 N_ld ≤ B)
    {δ₀ η ε₁ ε_v : ℝ}
    (hB_eq : B = 4 * m * (Nat.floor (6 * δ₀ * (M : ℝ)) + 2) * (M + 1) ^ (m - 1))
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12) (hη_pos : 0 < η)
    (hη_small : 3 * Real.sqrt (2 * η) < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 8)
    (hM_step : (1 : ℝ) / (M : ℝ) < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) / 16)
    (hM_quad : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < ((3 : ℝ)⁻¹ ^ K_shell * δ₀) ^ 2 / 16)
    (hε₁ : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ (unitCube m) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube m) →
      ∫ x in unitCube m, |f x - ‖x‖ ^ 2| ≤ ε₁ →
      ∀ x ∈ innerCube m ((3 : ℝ)⁻¹ ^ K_shell * δ₀), |f x - ‖x‖ ^ 2| ≤ η)
    (hN_ld : ∀ n ≥ N_ld,
      ENNReal.ofReal (ldelConst m - ε_v) < (n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m n)
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hS_dom : unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))
    (hl1 : ∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2| ≤ ε₁) :
    (ldelConst m - ε_v) * ((S.card + B : ℕ) : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤
      (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
        (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) +
      (m : ℝ) / (2 * (M : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have hk_int : IntegrableOn (fun x => |lowerEnvelope S x - ‖x‖ ^ 2|) (unitCube m) := by
    have hP_int : (interior (convexHull ℝ (Prod.fst ''
        (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))).Nonempty :=
      (interior_unitCube_nonempty m).mono (interior_mono hS_dom)
    obtain ⟨np, pp, bp, hrp, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope hP_int
    exact ((((continuous_piecewiseAffineMax pp bp).sub
      (continuous_norm.pow 2)).abs).continuousOn.congr fun x hx => by
        change |lowerEnvelope S x - ‖x‖ ^ 2| = |piecewiseAffineMax pp bp x - ‖x‖ ^ 2|
        rw [hrp x (hS_dom hx)]).integrableOn_compact (isCompact_unitCube m)
  have hk_linf := hε₁ (lowerEnvelope S)
    ((convexOn_lowerEnvelope S).subset hS_dom (convex_unitCube m)) hk_int hl1
  obtain ⟨_, n_star, p_star, b_star, _, _, _, _, hcard_star, hverts_star, _, _, _, herr_star⟩ :=
    exists_boundaryModified_lowerEnvelope hm hS_dom hK_shell hδ₀_pos hδ₀_le hη_pos.le
      hk_linf hη_small hM1 hM_step hM_quad
  have hcard_nk : (laguerreVertices (cubeHalfspaces m) p_star b_star).card ≤ S.card + B := by
    rw [hB_eq]; exact hverts_star.trans hcard_star
  have hld_le : ldelErr m (S.card + B) ≤
      ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|) :=
    iInf_le_of_le n_star (iInf_le_of_le p_star (iInf_le_of_le b_star
      (iInf_le_of_le hcard_nk le_rfl)))
  have hnk_ge : N_ld ≤ S.card + B := (le_max_right 1 N_ld).trans (hBN.trans (Nat.le_add_left _ _))
  have hnk_pos : (0 : ℝ) < (S.card + B : ℕ) :=
    Nat.cast_pos.mpr ((le_max_left 1 N_ld).trans (hBN.trans (Nat.le_add_left _ _)))
  have h1 : ENNReal.ofReal (ldelConst m - ε_v) ≤
      ENNReal.ofReal (((S.card + B : ℕ) : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|) := by
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hnk_pos.le hexp_pos.le, ENNReal.ofReal_natCast]
    exact (hN_ld _ hnk_ge).le.trans (mul_le_mul_right hld_le _)
  have h2 : ldelConst m - ε_v ≤ ((S.card + B : ℕ) : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
      ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_unitCube m) fun _ _ => abs_nonneg _))).mp h1
  have h3 : (ldelConst m - ε_v) * ((S.card + B : ℕ) : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤
      ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| := by
    have hmul := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hnk_pos.le (-(2 : ℝ) / (m : ℝ)))
    rw [mul_right_comm, ← Real.rpow_add hnk_pos,
      show (2 : ℝ) / (m : ℝ) + -(2 : ℝ) / (m : ℝ) = 0 by ring, Real.rpow_zero, one_mul] at hmul
    exact hmul
  exact h3.trans herr_star

/-- Fixed-parameter asymptotic lower bound on `N^{2/m} * bestVertexErr (closedBall 0 1) N`. -/
private lemma bestVertexErr_closedBall_eventually_ge_of_params {d : ℕ} (hd : 2 ≤ d)
    {r ε_v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hcurv : 1 - gnomonicLambda r <
      4 / ((((d - 1 : ℕ) : ℝ) + 2) * (((d - 1 : ℕ) : ℝ) + 3) * (((d - 1 : ℕ) : ℝ) + 4)))
    (hεv0 : 0 < ε_v) (hεv1 : ε_v ≤ min (1 / 4) (ldelConst (d - 1) / 2))
    {K_shell : ℕ} (hK_shell : 1 ≤ K_shell) {C_M δ₀ δ_pack ε_pack : ℝ}
    (hCM : 1 ≤ C_M) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (hδp0 : 0 < δ_pack) (hδp1 : δ_pack ≤ 1 / 12)
    (hεp0 : 0 < ε_pack) (hεp1 : ε_pack ≤ 1 / 4)
    (hvert_ov : 56 * ((d - 1 : ℕ) : ℝ) * δ₀ * C_M ^ (d - 1) ≤ ε_v) :
    let m := d - 1
    let κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
    let A_lo : ℝ := (1 - 2 * δ_pack) ^ m * (1 - ε_pack) * (d : ℝ) * κ_d
    let A_hi : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
    let L_ball : ℝ := ldelConst m / 2 * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)) / κ_d
    let L_param : ℝ :=
      ((ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) *
          A_lo ^ (((d : ℝ) + 1) / (m : ℝ)) -
        A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2))) /
      (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * κ_d)
    ∀ᶠ N : ℕ in atTop,
      min L_param (L_ball + 1) ≤
        (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
          bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set C_T1 : ℝ := 2 * c_m / (c_m - (1 - gnomonicLambda r))
  have hCT1_pos : 0 < C_T1 := by
    have : 0 < c_m := by positivity
    have : 0 < c_m - (1 - gnomonicLambda r) := sub_pos.mpr hcurv
    positivity
  set A_lo : ℝ := (1 - 2 * δ_pack) ^ m * (1 - ε_pack) * (d : ℝ) * κ_d
  set A_hi : ℝ := (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
  set L_ball : ℝ := ldelConst m / 2 * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)) / κ_d
  set L_param : ℝ :=
    ((ldelConst m - ε_v) * (1 + ε_v) ^ (-(2 : ℝ) / (m : ℝ)) * A_lo ^ (((d : ℝ) + 1) / (m : ℝ)) -
      A_hi ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * C_M ^ 2))) /
    (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) * κ_d)
  obtain ⟨Pkg, hKa_lo, hKa_hi, _⟩ :=
    exists_sphereCubePacking hd hr0 hr1 hεp0 hεp1 hδp0 hδp1
  have ha_pos : 0 < Pkg.a := Pkg.ha
  set a_Q : ℝ := (1 - 2 * δ_pack) * Pkg.a
  have haQ_pos : 0 < a_Q := mul_pos (by linarith) Pkg.ha
  obtain ⟨ρ_sep, hρ_pos, hρ_sep⟩ := exists_packing_sphere_sep hd hδp0 Pkg
  set ε_sand : ℝ := min (r ^ 2 / 4) (min (1 / 16) ((ρ_sep / 17) ^ 2))
  have hεs_pos : 0 < ε_sand := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hεs_r2 : ε_sand ≤ r ^ 2 / 4 := min_le_left _ _
  have hεs_16 : ε_sand ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hεs_sep : 16 * Real.sqrt ε_sand < ρ_sep := by
    have h1 : Real.sqrt ε_sand ≤ ρ_sep / 17 :=
      (Real.sqrt_le_left (by positivity)).mpr ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  set δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  have hδ_min_pos : 0 < δ_min := by positivity
  set η : ℝ := δ_min ^ 2 / 2000
  have hη_pos : 0 < η := by positivity
  have hη_small : 3 * Real.sqrt (2 * η) < δ_min / 8 := by
    have h1 : Real.sqrt (2 * η) < δ_min / 24 := by
      rw [Real.sqrt_lt' (by positivity), div_pow]; dsimp only [η]
      linarith [sq_pos_of_pos hδ_min_pos]
    linarith
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_l1_to_linfty_cube hm hδ_min_pos hη_pos
  obtain ⟨L_ld, hL_nn, hL_ld⟩ := tendsto_ldelErr hm
  have hL_eq : ldelConst m = L_ld := by
    unfold ldelConst; rw [hL_ld.limUnder_eq, ENNReal.toReal_ofReal hL_nn]
  have hld_ev_gt : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (ldelConst m - ε_v) < (n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m n := by
    rw [← hL_eq] at hL_ld
    exact hL_ld.eventually (lt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff (ldelConst_pos hm)).mpr (by linarith)))
  obtain ⟨N_ld, hN_ld⟩ := Filter.eventually_atTop.mp hld_ev_gt
  let R_f : ℕ → ℝ := fun N => C_M * ((N : ℝ) / (Pkg.K : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
  let M_f : ℕ → ℕ := fun N => Nat.ceil (R_f N)
  let B_f : ℕ → ℕ := fun N =>
    4 * m * (Nat.floor (6 * δ₀ * (M_f N : ℝ)) + 2) * (M_f N + 1) ^ (m - 1)
  have hev := eventually_lower_bound_scales (K_shell := K_shell) (N_ld := N_ld)
    (C_l1 := L_ball + 1) hd Pkg.hK hCM hδ₀_pos (by positivity : (0 : ℝ) < (ε_sand / 8) ^ d)
    (by positivity : (0 : ℝ) < a_Q ^ (m + 2) * ε₁ /
      (C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * κ_d)) hvert_ov
  filter_upwards [hev] with N ⟨⟨hsand_N, hl1_N⟩, hN1, hBN, hM1, hM_step, hM_quad, hKB_le⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNpow_pos : 0 < (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
  have hNinv_mul : (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos, show (2 : ℝ) / (m : ℝ) + -(2 : ℝ) / (m : ℝ) = 0 by ring,
      Real.rpow_zero]
  rw [← div_le_iff₀' hNpow_pos, div_eq_mul_inv,
    show ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)))⁻¹ = (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) by
      rw [← Real.rpow_neg hNpos.le]; congr 1; ring]
  refine le_csInf ((vertexPolytopes_nonempty hN1).image _) ?_
  rintro _ ⟨P, ⟨V, hV_ne, hV_card, rfl⟩, rfl⟩
  by_cases hbig : (L_ball + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) <
      symmDiffRelErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (convexHull ℝ (V : Set _))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hbig.le
  · push Not at hbig
    obtain ⟨hP_in, hP_out⟩ := closedBall_sandwiched_of_symmDiffRelErr_lt hd hεs_pos
      (by linarith) (hbig.trans_lt hsand_N)
    obtain ⟨S_k, hSk_sum, hSk_dom, hSk_int⟩ := lower_bound_cube_pullback hd hr0 hr1 hcurv hδp0 hδp1
      Pkg hρ_sep hεs_pos hεs_16 hεs_sep hV_ne hP_in hP_out
    have hvol_le : volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (convexHull ℝ (V : Set _))) ≤
        κ_d * ((L_ball + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) := by
      have h1 := (div_le_iff₀ hκ_pos).mp hbig; linarith
    have h123 : (1 + 2 * ε_sand + r ^ 2) ^ (d + 1) ≤ (1 + (3 / 2) * r ^ 2) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (d + 1)
    have hsum_le_vol : a_Q ^ (m + 2) * ∑ k : Fin Pkg.K,
          ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2| ≤
        C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) *
          volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
            (convexHull ℝ (V : Set _))) :=
      hSk_int.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h123 hCT1_pos.le) ENNReal.toReal_nonneg)
    have hl1_prod : C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * κ_d *
        ((L_ball + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))) ≤ a_Q ^ (m + 2) * ε₁ := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) <
        C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) * κ_d)).mp hl1_N
      linarith
    let n_k : Fin Pkg.K → ℕ := fun k => (S_k k).card + B_f N
    have hcube_lb : ∀ k : Fin Pkg.K,
        (ldelConst m - ε_v) * (n_k k : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) ≤
          (1 + (2 : ℝ) ^ m / (K_shell : ℝ)) *
            (∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2|) +
          (m : ℝ) / (2 * (M_f N : ℝ) ^ 2) := fun k => by
      have hk_l1 : ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2| ≤ ε₁ := by
        have h1 : ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2| ≤
            ∑ j : Fin Pkg.K, ∫ x in unitCube m, |lowerEnvelope (S_k j) x - ‖x‖ ^ 2| :=
          Finset.single_le_sum
            (f := fun j => ∫ x in unitCube m, |lowerEnvelope (S_k j) x - ‖x‖ ^ 2|)
            (fun j _ => setIntegral_nonneg (measurableSet_unitCube m) fun _ _ => abs_nonneg _)
            (Finset.mem_univ k)
        refine le_of_mul_le_mul_left (a := a_Q ^ (m + 2)) ?_ (by positivity)
        calc a_Q ^ (m + 2) * ∫ x in unitCube m, |lowerEnvelope (S_k k) x - ‖x‖ ^ 2|
            ≤ a_Q ^ (m + 2) * ∑ j : Fin Pkg.K,
                ∫ x in unitCube m, |lowerEnvelope (S_k j) x - ‖x‖ ^ 2| :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ C_T1 * (1 + (3 / 2) * r ^ 2) ^ (d + 1) *
                (κ_d * ((L_ball + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)))) :=
              hsum_le_vol.trans (mul_le_mul_of_nonneg_left hvol_le (by positivity))
          _ ≤ a_Q ^ (m + 2) * ε₁ := by linarith
      exact lower_bound_cube_gluing_step hm hK_shell hM1 hBN rfl hδ₀_pos hδ₀_le hη_pos
        hη_small hM_step hM_quad hε₁ hN_ld (hSk_dom k) hk_l1
    have hsum_nk : (∑ k : Fin Pkg.K, (n_k k : ℝ)) ≤ (1 + ε_v) * (N : ℝ) := by
      have h1 : (∑ k : Fin Pkg.K, (n_k k : ℝ)) =
          (∑ k : Fin Pkg.K, ((S_k k).card : ℝ)) + (Pkg.K : ℝ) * (B_f N : ℝ) := by
        simp only [n_k, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hSk_r : (∑ k : Fin Pkg.K, ((S_k k).card : ℝ)) ≤ (N : ℝ) := by
        exact_mod_cast hSk_sum.trans hV_card
      linarith
    have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcube_lb k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lb
    have hLparam_le : L_param ≤ (N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
        symmDiffRelErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (convexHull ℝ (V : Set _)) :=
      bestVertexErr_closedBall_lower_algebra hd Pkg.hK hK_shell hN1 hM1 hεv0 hεv1 hCM hδp0 hδp1
        hεp1 ha_pos hκ_pos hCT1_pos hKa_lo hKa_hi (Nat.le_ceil (R_f N))
        (fun k => (le_max_left 1 N_ld).trans (hBN.trans (Nat.le_add_left _ _)))
        hsum_nk hsum_lb hsum_le_vol
    calc min L_param (L_ball + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ))
        ≤ L_param * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ ((N : ℝ) ^ ((2 : ℝ) / (m : ℝ)) *
            symmDiffRelErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
              (convexHull ℝ (V : Set _))) * (N : ℝ) ^ (-(2 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hLparam_le (by positivity)
      _ = symmDiffRelErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
            (convexHull ℝ (V : Set _)) := by
          rw [mul_right_comm, hNinv_mul, one_mul]

/-- **Asymptotic Lower Bound for Polytopal Approximation of the Euclidean Ball:**
for every `d ≥ 2` and every lower threshold `a` strictly below Ludwig's ball constant,
`a < N^{2/(d-1)} * bestVertexErr (closedBall 0 1) N` eventually as `N → ∞`. -/
private theorem eventually_bestVertexErr_closedBall_gt {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : a < ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∀ᶠ N : ℕ in atTop,
      a < (N : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
        bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N := by
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdm : ((d : ℝ) - 1) = (m : ℝ) := by
    have : (d : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : d = m + 1)
    linarith
  set κ_d := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  have hcm_pos : 0 < c_m := by positivity
  set L_ball : ℝ := ldelConst m / 2 * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)) / κ_d
  -- Single-parameter sequence `n → ∞` sending all auxiliary tolerances to `0`.
  let r₀ : ℝ := min (1 / 2) (Real.sqrt (c_m / 3))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  let r_n : ℕ → ℝ := fun n => r₀ / ((n : ℝ) + 1)
  let ε_n : ℕ → ℝ := fun n => min (1 / 4) (ldelConst m / 2) / ((n : ℝ) + 1)
  let K_n : ℕ → ℕ := fun n => n + 1
  let CM_n : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ₀_n : ℕ → ℝ := fun n =>
    min (1 / 12) (ε_n n / (56 * (m : ℝ) * ((n : ℝ) + 1) ^ m))
  let δp_n : ℕ → ℝ := fun n => (12 * ((n : ℝ) + 1))⁻¹
  let εp_n : ℕ → ℝ := fun n => (4 * ((n : ℝ) + 1))⁻¹
  let CT1_n : ℕ → ℝ := fun n => 2 * c_m / (c_m - (1 - gnomonicLambda (r_n n)))
  let Alo_n : ℕ → ℝ := fun n => (1 - 2 * δp_n n) ^ m * (1 - εp_n n) * (d : ℝ) * κ_d
  let Ahi_n : ℕ → ℝ := fun n => (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d
  let LHS : ℕ → ℝ := fun n =>
    min (((ldelConst m - ε_n n) * (1 + ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) *
            (Alo_n n) ^ (((d : ℝ) + 1) / (m : ℝ)) -
          (Ahi_n n) ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * (CM_n n) ^ 2))) /
        (CT1_n n * (1 + (3 / 2) * (r_n n) ^ 2) ^ (d + 1) *
          (1 + (2 : ℝ) ^ m / (K_n n : ℝ)) * κ_d))
      (L_ball + 1)
  have hinv_zero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_zero : Tendsto r_n atTop (𝓝 0) := by
    simpa [r_n, div_eq_mul_inv] using hinv_zero.const_mul r₀
  have hε_zero : Tendsto ε_n atTop (𝓝 0) := by
    have heq : ε_n = fun n : ℕ => min (1 / 4) (ldelConst m / 2) * ((n : ℝ) + 1)⁻¹ := by
      funext n; exact div_eq_mul_inv _ _
    rw [heq]
    exact (mul_zero (min (1 / 4) (ldelConst m / 2))) ▸
      hinv_zero.const_mul (min (1 / 4) (ldelConst m / 2))
  have hδp_zero : Tendsto δp_n atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hεp_zero : Tendsto εp_n atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h1_r2 : Tendsto (fun n => 1 + (r_n n) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hr_zero.pow 2)
  have hlam_lim : Tendsto (fun n => gnomonicLambda (r_n n)) atTop (𝓝 1) := by
    simpa [gnomonicLambda] using h1_r2.rpow_const (Or.inl one_ne_zero)
  have hCT1_lim : Tendsto CT1_n atTop (𝓝 2) := by
    have hden : Tendsto (fun n => c_m - (1 - gnomonicLambda (r_n n))) atTop (𝓝 c_m) := by
      simpa using (tendsto_const_nhds (x := c_m)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim)
    have h1 := (tendsto_const_nhds (x := 2 * c_m)).div hden hcm_pos.ne'
    simpa [CT1_n, Pi.div_def, mul_div_cancel_right₀ _ hcm_pos.ne'] using h1
  have hAlo_lim : Tendsto Alo_n atTop (𝓝 ((d : ℝ) * κ_d)) := by
    have h1 : Tendsto (fun n => (1 - 2 * δp_n n) ^ m) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hδp_zero.const_mul 2)).pow m
    have h2 : Tendsto (fun n => 1 - εp_n n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hεp_zero
    simpa [Alo_n] using ((h1.mul h2).mul_const (d : ℝ)).mul_const κ_d
  have hAhi_lim : Tendsto Ahi_n atTop (𝓝 ((d : ℝ) * κ_d)) := by
    have h1 : Tendsto (fun n => (1 + (r_n n) ^ 2) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
      simpa using h1_r2.rpow_const (Or.inl one_ne_zero)
    simpa [Ahi_n] using (h1.mul_const (d : ℝ)).mul_const κ_d
  have hLHS_lim : Tendsto LHS atTop (𝓝 L_ball) := by
    have hld_lim : Tendsto (fun n => ldelConst m - ε_n n) atTop (𝓝 (ldelConst m)) := by
      simpa using tendsto_const_nhds.sub hε_zero
    have h1e_lim : Tendsto (fun n => (1 + ε_n n) ^ (-(2 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => 1 + ε_n n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε_zero
      simpa using h1.rpow_const (Or.inl one_ne_zero)
    have hAlo_pow := hAlo_lim.rpow_const (p := ((d : ℝ) + 1) / (m : ℝ))
      (Or.inl (mul_pos hd_pos hκ_pos).ne')
    have hAhi_pow := hAhi_lim.rpow_const (p := ((d : ℝ) + 1) / (m : ℝ))
      (Or.inl (mul_pos hd_pos hκ_pos).ne')
    have hCM_zero : Tendsto (fun n => (m : ℝ) / (2 * (CM_n n) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    have hnum : Tendsto (fun n =>
        (ldelConst m - ε_n n) * (1 + ε_n n) ^ (-(2 : ℝ) / (m : ℝ)) *
          (Alo_n n) ^ (((d : ℝ) + 1) / (m : ℝ)) -
        (Ahi_n n) ^ (((d : ℝ) + 1) / (m : ℝ)) * ((m : ℝ) / (2 * (CM_n n) ^ 2)))
      atTop (𝓝 (ldelConst m * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)))) := by
      simpa using ((hld_lim.mul h1e_lim).mul hAlo_pow).sub (hAhi_pow.mul hCM_zero)
    have hKn_top : Tendsto (fun n : ℕ => (K_n n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n => by
        dsimp only [K_n]; push_cast; rfl
    have hden : Tendsto (fun n => CT1_n n * (1 + (3 / 2) * (r_n n) ^ 2) ^ (d + 1) *
        (1 + (2 : ℝ) ^ m / (K_n n : ℝ)) * κ_d) atTop (𝓝 (2 * κ_d)) := by
      have h1 : Tendsto (fun n => (1 + (3 / 2) * (r_n n) ^ 2) ^ (d + 1)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((hr_zero.pow 2).const_mul (3 / 2))).pow
          (d + 1)
      have h2 : Tendsto (fun n => 1 + (2 : ℝ) ^ m / (K_n n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hKn_top)
      simpa using ((hCT1_lim.mul h1).mul h2).mul_const κ_d
    have hdiv := hnum.div hden (mul_pos two_pos hκ_pos).ne'
    have hdiv_eq : ldelConst m * ((d : ℝ) * κ_d) ^ (((d : ℝ) + 1) / (m : ℝ)) / (2 * κ_d) =
        L_ball := by dsimp only [L_ball]; ring
    rw [hdiv_eq] at hdiv
    have hmin := hdiv.min (tendsto_const_nhds (x := L_ball + 1))
    rwa [min_eq_left (by linarith : L_ball ≤ L_ball + 1)] at hmin
  rw [hdm] at ha
  obtain ⟨n₀, hn₀⟩ := (hLHS_lim.eventually (lt_mem_nhds ha)).exists
  have hn1 : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hr0 : 0 < r_n n₀ := by dsimp only [r_n]; positivity
  have hr1 : r_n n₀ ≤ 1 / 2 := by
    dsimp only [r_n]
    exact (div_le_self hr₀_pos.le hn1).trans (min_le_left _ _)
  have hcurv : 1 - gnomonicLambda (r_n n₀) < c_m := by
    have hr_sq : (r_n n₀) ^ 2 ≤ c_m / 3 := by
      have hle : r_n n₀ ≤ Real.sqrt (c_m / 3) :=
        (div_le_self hr₀_pos.le hn1).trans (min_le_right _ _)
      calc (r_n n₀) ^ 2 ≤ (Real.sqrt (c_m / 3)) ^ 2 := pow_le_pow_left₀ hr0.le hle 2
        _ = c_m / 3 := Real.sq_sqrt (by positivity)
    exact (one_sub_gnomonicLambda_le (r_n n₀)).trans_lt (by linarith)
  have hε0 : 0 < ε_n n₀ := by
    have : 0 < min (1 / 4) (ldelConst m / 2) := lt_min (by norm_num) (half_pos (ldelConst_pos hm))
    dsimp only [ε_n]; positivity
  have hε1 : ε_n n₀ ≤ min (1 / 4) (ldelConst m / 2) := by
    have : 0 ≤ min (1 / 4) (ldelConst m / 2) :=
      le_min (by norm_num) (half_pos (ldelConst_pos hm)).le
    exact div_le_self this hn1
  have hδ₀_pos : 0 < δ₀_n n₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀_n n₀ ≤ 1 / 12 := min_le_left _ _
  have hδp0 : 0 < δp_n n₀ := by dsimp only [δp_n]; positivity
  have hδp1 : δp_n n₀ ≤ 1 / 12 := by
    dsimp only [δp_n]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hεp0 : 0 < εp_n n₀ := by dsimp only [εp_n]; positivity
  have hεp1 : εp_n n₀ ≤ 1 / 4 := by
    dsimp only [εp_n]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hvert_ov : 56 * (m : ℝ) * δ₀_n n₀ * (CM_n n₀) ^ m ≤ ε_n n₀ := by
    have h1 : δ₀_n n₀ ≤ ε_n n₀ / (56 * (m : ℝ) * ((n₀ : ℝ) + 1) ^ m) := min_le_right _ _
    have hden_pos : (0 : ℝ) < 56 * (m : ℝ) * ((n₀ : ℝ) + 1) ^ m := by positivity
    have h2 := (le_div_iff₀ hden_pos).mp h1
    dsimp only [CM_n]; linarith
  have hev := bestVertexErr_closedBall_eventually_ge_of_params hd hr0 hr1 hcurv hε0 hε1
    (Nat.succ_le_succ (Nat.zero_le n₀)) hn1 hδ₀_pos hδ₀_le hδp0 hδp1 hεp0 hεp1 hvert_ov
  exact hev.mono fun N hN => hn₀.trans_le hN

end LowerBoundHelpers

public section

/-- **Ludwig's Asymptotic Formula for the Euclidean Ball (`ludwig_ball`, Ludwig 1999, Theorem 1):**
for every dimension `d ≥ 2`, the best relative symmetric-difference error of approximating the
unit ball `B_d = closedBall 0 1 ⊆ ℝ^d` by a polytope with at most `N` vertices satisfies
$$
  \lim_{N \to \infty} N^{2/(d-1)} \operatorname{bestVertexErr}(B_d, N)
  = \frac{\operatorname{ldel}_{d-1}}{2}
    \frac{(d |B_d|)^{(d+1)/(d-1)}}{|B_d|}.
$$ -/
theorem tendsto_bestVertexErr_closedBall {d : ℕ} (hd : 2 ≤ d) :
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        bestVertexErr (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N)
      atTop
      (𝓝 (ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  have hdm : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    have : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d = d - 1 + 1)
    linarith
  rw [tendsto_order]
  exact ⟨fun a ha => (eventually_bestVertexErr_closedBall_gt hd ha).mono fun N hN => by
      rwa [hdm],
    fun b hb => (eventually_bestVertexErr_closedBall_lt hd hb).mono fun N hN => by
      rwa [hdm]⟩

end

end ConvexGeom
