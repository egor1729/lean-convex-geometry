/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.LudwigLocal
public import ConvexGeom.Polytope.PolytopeApproximation
public import ConvexGeom.Polytope.SphereCubePacking

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polytope Construction on Equal-Side Spherical Cube Packings

This module provides the geometric polytope-assembly building blocks used in
`ConvexGeom.Polytope.BallApproximationUpper`:

1. `exists_packing_angular_seps`: positive angular separations `θ_A, θ_B > 0` between shrunk
   tangent cubes, their collars, distinct cubes, and gap boxes in a `SphereCubePacking`.
2. `upper_bound_cube_props`: push a boundary-modified paraboloid envelope on `[0, 1]^{d-1}` into
   every tangent cube of a `SphereCubePacking` via Transfer 2 (`transfer_paraboloid_to_gnomonic`).
3. `upper_bound_from_cube_sets`: assemble lifted cube vertices and Bern-grid gap vertices into a
   single polytope `conv V_all` and bound `|B_d △ conv V_all|` via Hahn–Banach halfspace gauges
   and gnomonic subgradient stability.

## References

* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*][ludwig1999],
  Theorem 1.
-/

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-- Positive angular separations `θ_A, θ_B > 0` separating the `3 δ_min`-shrunk cubes from the
cube collars and gap boxes, and separating each `2 δ_pack`-shrunk cube from all other cubes and
gap boxes. -/
lemma exists_packing_angular_seps {d : ℕ} (hd : 2 ≤ d)
    {r δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) {K_shell : ℕ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))) :
    let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
    let δ_pack : ℝ := (3 / 4) * δ_min
    ∃ θ_A θ_B : ℝ, 0 < θ_A ∧ 0 < θ_B ∧
      (∀ (k₁ : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        a ∈ hyperplaneRadialProj (Pkg.u k₁) 1 (Pkg.cubeSet k₁ (3 * δ_min)) →
        ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          b ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
                (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂ (2 * δ_pack)))) ∪
              ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet →
          ⟪a.val, b.val⟫ ≤ 1 - θ_A) ∧
      (∀ (k : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k (2 * δ_pack)) →
        ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          b ∈ (⋃ j ∈ (Finset.univ.erase k),
                hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0)) ∪
              ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet →
          ⟪a.val, b.val⟫ ≤ 1 - θ_B) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  let δ_pack : ℝ := (3 / 4) * δ_min
  have hδ_min_pos : 0 < δ_min := by positivity
  have hδ_pack_pos : 0 < δ_pack := by positivity
  have hcube_comp : ∀ (k : Fin Pkg.K) (s : ℝ), 0 ≤ s → IsCompact (Pkg.cubeSet k s) :=
    fun k s hs => ((isCompact_unitCube m).of_isClosed_subset (isClosed_innerCube m s)
      (innerCube_subset_unitCube hs)).image
      ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a)))
  have hgap_comp : ∀ g : Fin Pkg.G, IsCompact (Pkg.gapBox g).sphereSet := fun g =>
    isCompact_hyperplaneRadialProj (Pkg.gapBox g).hu
      ((isCompact_axisBox _ _).image (Pkg.gapBox g).Φ.continuous)
  have hA_comp : IsCompact (⋃ k : Fin Pkg.K,
      hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k (3 * δ_min))) :=
    isCompact_iUnion fun k =>
      isCompact_hyperplaneRadialProj (Pkg.hu k) (hcube_comp k _ (by positivity))
  have hXA_comp : IsCompact ((⋃ k : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k) 1
        (Pkg.cubeSet k 0 \ interior (Pkg.cubeSet k (2 * δ_pack)))) ∪
      ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet) :=
    (isCompact_iUnion fun k => isCompact_hyperplaneRadialProj (Pkg.hu k)
      ((hcube_comp k 0 le_rfl).diff isOpen_interior)).union (isCompact_iUnion hgap_comp)
  have hA_disj_XA : Disjoint (⋃ k : Fin Pkg.K,
        hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k (3 * δ_min)))
      ((⋃ k : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k) 1
          (Pkg.cubeSet k 0 \ interior (Pkg.cubeSet k (2 * δ_pack)))) ∪
        ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet) := by
    rw [Set.disjoint_left]
    rintro u huA (huC | huG)
    · rcases mem_iUnion.mp huA with ⟨k₁, hu₁⟩
      rcases mem_iUnion.mp huC with ⟨k₂, hu₂⟩
      by_cases h12 : k₁ = k₂
      · subst h12
        rcases (mem_hyperplaneRadialProj_iff (Pkg.hu k₁) one_pos).mp hu₁ with ⟨y₁, hy₁, hEq₁⟩
        rcases (mem_hyperplaneRadialProj_iff (Pkg.hu k₁) one_pos).mp hu₂ with ⟨y₂, hy₂, hEq₂⟩
        have hy_eq : y₁ = y₂ := hyperplaneRadialPoint_injective (Pkg.hu k₁) (hEq₁.trans hEq₂.symm)
        subst hy_eq
        rcases hy₁ with ⟨x, hx, rfl⟩
        apply hy₂.2
        have hx_int : x ∈ interior (innerCube m (2 * δ_pack)) :=
          mem_interior.mpr ⟨Metric.ball x (δ_min / 2), fun w hw i => by
            have hc := abs_le.mp ((PiLp.norm_apply_le (w - x) i).trans
              (show ‖w - x‖ < δ_min / 2 by simpa [mem_ball, dist_eq_norm] using hw).le)
            simp only [PiLp.sub_apply] at hc
            exact ⟨by dsimp only [δ_pack]; linarith [(hx i).1, hc.1],
              by dsimp only [δ_pack]; linarith [(hx i).2, hc.2]⟩,
            isOpen_ball, mem_ball_self (half_pos hδ_min_pos)⟩
        have himg := (chartAffineEquiv (Pkg.Φ k₁) (Pkg.c k₁) Pkg.ha)
          |>.toContinuousAffineEquiv.toHomeomorph.image_interior (innerCube m (2 * δ_pack))
        exact himg ▸ ⟨x, hx_int, rfl⟩
      · have hdisj := Set.disjoint_left.mp (Pkg.hshrunk_disj k₁ k₂ h12)
        refine hdisj (a := u) ?_ ?_
        · rcases hu₁ with ⟨t, ht, y, ⟨x, hx, rfl⟩, heq⟩
          have hδ_le : (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀) ≤ 3 * δ_min := by
            have h0 : (0 : ℝ) < (3 : ℝ)⁻¹ ^ K_shell * δ₀ := by positivity
            dsimp only [δ_min]; linarith
          exact ⟨t, ht, Pkg.chart k₁ x, ⟨x, innerCube_mono hδ_le hx, rfl⟩, heq⟩
        · rcases hu₂ with ⟨t, ht, y, hy, heq⟩
          have hC02 : Pkg.cubeSet k₂ 0 =
              (fun x => Pkg.Φ k₂ (Pkg.c k₂ + Pkg.a • x)) '' unitCube (d - 1) := by
            simp only [SphereCubePacking.cubeSet, innerCube, sub_zero, unitCube]; rfl
          exact ⟨t, ht, y, hC02 ▸ hy.1, heq⟩
    · rcases mem_iUnion.mp huA with ⟨k, hu₁⟩
      rcases mem_iUnion.mp huG with ⟨g, hu₂⟩
      refine Set.disjoint_left.mp (Pkg.hgap_disj g k) hu₂ ?_
      rcases hu₁ with ⟨t, ht, y, ⟨x, hx, rfl⟩, heq⟩
      have hδ_le : 2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) ≤ 3 * δ_min := by
        have h0 : (0 : ℝ) < (3 : ℝ)⁻¹ ^ K_shell * δ₀ := by positivity
        dsimp only [δ_min]; linarith
      exact ⟨t, ht, Pkg.chart k x, ⟨x, innerCube_mono hδ_le hx, rfl⟩, heq⟩
  obtain ⟨θ_A, hθA_pos, hθA_sep⟩ :=
    exists_angular_sep_of_compact_disjoint hA_comp hXA_comp hA_disj_XA
  have hex_θB : ∀ k : Fin Pkg.K, ∃ θ > 0,
      ∀ a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k (2 * δ_pack)),
        ∀ b ∈ (⋃ j ∈ (Finset.univ.erase k),
              hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0)) ∪
            ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet,
          ⟪a.val, b.val⟫ ≤ 1 - θ := fun k => by
    refine exists_angular_sep_of_compact_disjoint
      (isCompact_hyperplaneRadialProj (Pkg.hu k) (hcube_comp k _ (by positivity)))
      (((Finset.finite_toSet _).isCompact_biUnion fun j _ =>
          isCompact_hyperplaneRadialProj (Pkg.hu j) (hcube_comp j 0 le_rfl)).union
        (isCompact_iUnion hgap_comp)) ?_
    rw [Set.disjoint_left]
    rintro u huB (huC | huG)
    · rcases mem_iUnion₂.mp huC with ⟨j, hj, hu_j⟩
      have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hC0j : Pkg.cubeSet j 0 =
          (fun x => Pkg.Φ j (Pkg.c j + Pkg.a • x)) '' unitCube (d - 1) := by
        simp only [SphereCubePacking.cubeSet, innerCube, sub_zero, unitCube]; rfl
      rw [hC0j] at hu_j
      refine Set.disjoint_left.mp (Pkg.hshrunk_disj k j hkj) ?_ hu_j
      rcases huB with ⟨t, ht, y, ⟨x, hx, rfl⟩, heq⟩
      have hδ_le : (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀) ≤ 2 * δ_pack := by
        have h0 : (0 : ℝ) < (3 : ℝ)⁻¹ ^ K_shell * δ₀ := by positivity
        dsimp only [δ_pack, δ_min]; linarith
      exact ⟨t, ht, Pkg.chart k x, ⟨x, innerCube_mono hδ_le hx, rfl⟩, heq⟩
    · rcases mem_iUnion.mp huG with ⟨g, hug⟩
      exact Set.disjoint_left.mp (Pkg.hgap_disj g k) hug huB
  choose θBf hθBf_pos hθBf_sep using hex_θB
  have hK_ne : (Finset.univ : Finset (Fin Pkg.K)).Nonempty := ⟨⟨0, Pkg.hK⟩, Finset.mem_univ _⟩
  let θ_B : ℝ := Finset.univ.inf' hK_ne θBf
  have hθB_pos : 0 < θ_B := by
    obtain ⟨k₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hK_ne θBf
    dsimp only [θ_B]; rw [hmin]; exact hθBf_pos k₀
  have hθB_sep : ∀ (k : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      a ∈ hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k (2 * δ_pack)) →
      ∀ b ∈ (⋃ j ∈ (Finset.univ.erase k),
            hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0)) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet,
        ⟪a.val, b.val⟫ ≤ 1 - θ_B := fun k a ha b hb =>
    (hθBf_sep k a ha b hb).trans (by linarith [Finset.inf'_le θBf (Finset.mem_univ k)])
  exact ⟨θ_A, θ_B, hθA_pos, hθB_pos,
    fun k₁ a ha b hb => hθA_sep a (mem_iUnion.mpr ⟨k₁, ha⟩) b hb, hθB_sep⟩

/-- Rescale a unit-cube lower envelope `S_star` and its conforming triangulation `T_unit` to the
`k`-th tangent cube of `Pkg`, verifying affine-on-simplices representation. -/
private lemma upper_bound_cube_rescale_triang {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack : ℝ} (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K)
    {S_star : Finset (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)}
    {n_star : ℕ} {p_star : Fin (n_star + 1) → EuclideanSpace ℝ (Fin (d - 1))}
    {b_star : Fin (n_star + 1) → ℝ}
    (hdom_star : convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ))) =
      unitCube (d - 1))
    (hrepr_star : ∀ x ∈ unitCube (d - 1),
      piecewiseAffineMax p_star b_star x = lowerEnvelope S_star x)
    {T_unit : Finset (Finset (EuclideanSpace ℝ (Fin (d - 1))))}
    (hT_unit : IsConformingTriangulation (unitCube (d - 1)) T_unit)
    (hT_aff : ∀ σ ∈ T_unit, ∃ i : Fin (n_star + 1),
      ∀ x ∈ convexHull ℝ (σ : Set _),
        piecewiseAffineMax p_star b_star x = ⟪p_star i, x⟫ + b_star i) :
    let m := d - 1
    ∃ (S' : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)) (T_k : Finset (Finset (ℝ ∙ Pkg.u k)ᗮ)),
      convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0 ∧
      (∀ x ∈ unitCube m,
        lowerEnvelope S' (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
            ‖(Pkg.Φ k (Pkg.c k + Pkg.a • x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
          Pkg.a ^ 2 * (lowerEnvelope S_star x - ‖x‖ ^ 2)) ∧
      (∫ y in Pkg.cubeSet k 0, |lowerEnvelope S' y - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2| =
        Pkg.a ^ (m + 2) * ∫ x in unitCube m, |lowerEnvelope S_star x - ‖x‖ ^ 2|) ∧
      IsConformingTriangulation (Pkg.cubeSet k 0) T_k ∧
      (triangVertices T_k).card ≤ (triangVertices T_unit).card ∧
      (∀ v ∈ triangVertices T_k, ∃ x ∈ triangVertices T_unit,
        v = Pkg.Φ k (Pkg.c k + Pkg.a • x)) ∧
      (∀ σ' ∈ T_k, ∃ (aL : (ℝ ∙ Pkg.u k)ᗮ) (bL : ℝ),
        ∀ y ∈ convexHull ℝ (σ' : Set (ℝ ∙ Pkg.u k)ᗮ), lowerEnvelope S' y = ⟪aL, y⟫ + bL) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  have ha_pos : 0 < Pkg.a := Pkg.ha
  have hC0 : Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m := by
    simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero, unitCube]
    rfl
  have hres := lowerEnvelope_chart_rescale (Pkg.Φ k) (Pkg.c k) ha_pos S_star
  obtain ⟨S', hdom', hval', hint'⟩ : ∃ S' : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ),
      convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) =
        (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) ''
          convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) ∧
      (∀ x ∈ convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))),
        lowerEnvelope S' (Pkg.Φ k (Pkg.c k + Pkg.a • x)) =
          Pkg.a ^ 2 * lowerEnvelope S_star x + 2 * Pkg.a * ⟪Pkg.c k, x⟫ + ‖Pkg.c k‖ ^ 2 ∧
        lowerEnvelope S' (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
            ‖(Pkg.Φ k (Pkg.c k + Pkg.a • x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
          Pkg.a ^ 2 * (lowerEnvelope S_star x - ‖x‖ ^ 2)) ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
        A ⊆ convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) →
        ∫ y in (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' A,
            |lowerEnvelope S' y - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2| =
          Pkg.a ^ (m + 2) * ∫ x in A, |lowerEnvelope S_star x - ‖x‖ ^ 2|) :=
    ⟨_, hres.2.1, hres.2.2.1, hres.2.2.2⟩
  have hTimg := isConformingTriangulation_chart_image (Pkg.Φ k) (Pkg.c k) ha_pos hT_unit
  obtain ⟨T_k, hTk_conf, hTk_card, hTk_verts_mem, hTk_mem⟩ :
      ∃ T_k : Finset (Finset (ℝ ∙ Pkg.u k)ᗮ),
        IsConformingTriangulation ((fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m) T_k ∧
        (triangVertices T_k).card ≤ (triangVertices T_unit).card ∧
        (∀ v ∈ triangVertices T_k, ∃ x ∈ triangVertices T_unit,
          v = Pkg.Φ k (Pkg.c k + Pkg.a • x)) ∧
        ∀ σ' ∈ T_k, ∃ σ ∈ T_unit, (σ' : Set (ℝ ∙ Pkg.u k)ᗮ) =
          (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' (σ : Set (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨_, hTimg.1, ?_, fun v hv => ?_, fun σ' hσ' => ?_⟩
    · rw [hTimg.2]
      convert Finset.card_image_le (s := triangVertices T_unit)
        (f := fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x))
    · rw [hTimg.2] at hv
      have hv' : v ∈ ((triangVertices T_unit).image
          (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) : Set _) := by
        convert Finset.mem_coe.mpr hv
      rw [Finset.coe_image] at hv'
      rcases hv' with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_coe.mp hx, rfl⟩
    · have hσ'' : σ' ∈ (T_unit.image (fun σ =>
          σ.image (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x))) : Set _) := by
        convert Finset.mem_coe.mpr hσ'
      rw [Finset.coe_image] at hσ''
      rcases hσ'' with ⟨σ, hσ, rfl⟩
      exact ⟨σ, Finset.mem_coe.mp hσ, by convert Finset.coe_image⟩
  refine ⟨S', T_k, by rw [hdom', hdom_star, hC0],
    fun x hx => (hval' x (hdom_star.symm ▸ hx)).2,
    by rw [hC0]; exact hint' (unitCube m) (measurableSet_unitCube m) hdom_star.symm.subset,
    hC0.symm ▸ hTk_conf, hTk_card, hTk_verts_mem, fun σ' hσ' => ?_⟩
  obtain ⟨σ, hσ, hσ'_eq⟩ := hTk_mem σ' hσ'
  obtain ⟨i, hi_aff⟩ := hT_aff σ hσ
  let A := chartAffineEquiv (Pkg.Φ k) (Pkg.c k) ha_pos
  refine ⟨Pkg.Φ k (Pkg.a • p_star i + (2 : ℝ) • Pkg.c k),
    Pkg.a ^ 2 * b_star i - Pkg.a * ⟪p_star i, Pkg.c k⟫ - ‖Pkg.c k‖ ^ 2, fun y hy => ?_⟩
  rw [hσ'_eq] at hy
  change y ∈ convexHull ℝ (A.toAffineMap '' (σ : Set _)) at hy
  rw [← AffineMap.image_convexHull A.toAffineMap] at hy
  rcases hy with ⟨x, hxσ, rfl⟩
  have hxI : x ∈ unitCube m := hT_unit.convexHull_subset hσ hxσ
  have hv1 := (hval' x (hdom_star.symm ▸ hxI)).1
  rw [← hrepr_star x hxI, hi_aff x hxσ] at hv1
  have hAx : (A.toAffineMap x : (ℝ ∙ Pkg.u k)ᗮ) = Pkg.Φ k (Pkg.c k + Pkg.a • x) := rfl
  rw [hAx, hv1, show ⟪Pkg.Φ k (Pkg.a • p_star i + (2 : ℝ) • Pkg.c k),
      Pkg.Φ k (Pkg.c k + Pkg.a • x)⟫ =
      ⟪Pkg.a • p_star i + (2 : ℝ) • Pkg.c k, Pkg.c k + Pkg.a • x⟫ from
        (Pkg.Φ k).inner_map_map _ _]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- Derive the interior `L^∞` error `|lowerEnvelope S_bk y - gnomonicNorm y| ≤ η_ball` on
`Pkg.cubeSet k δ_pack` from the `L¹` bound via pullback to `unitCube (d - 1)`. -/
private lemma upper_bound_cube_linfty {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack : ℝ} (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K)
    {S_bk : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)} {I_ref η_ball : ℝ}
    (hSbk_dom : convexHull ℝ (Prod.fst '' (S_bk : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0)
    (hint_sb : ∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y| ≤
      Pkg.a ^ ((d - 1) + 2) * I_ref)
    (hball_linfty : ∀ f : EuclideanSpace ℝ (Fin (d - 1)) → ℝ, ConvexOn ℝ (unitCube (d - 1)) f →
      IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube (d - 1)) →
      ∫ x in unitCube (d - 1), |f x - ‖x‖ ^ 2| ≤ 2 * I_ref →
      ∀ x ∈ innerCube (d - 1) δ_pack, |f x - ‖x‖ ^ 2| ≤ 2 * η_ball / Pkg.a ^ 2) :
    ∀ y ∈ Pkg.cubeSet k δ_pack, |lowerEnvelope S_bk y - gnomonicNorm y| ≤ η_ball := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  have ha_pos : 0 < Pkg.a := Pkg.ha
  have hC0 : Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m := by
    simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero, unitCube]
    rfl
  have hC0_conv : Convex ℝ (Pkg.cubeSet k 0) := by
    rw [hC0]
    exact (convex_unitCube m).affine_image
      (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) ha_pos).toAffineMap
  let F_k : EuclideanSpace ℝ (Fin m) → ℝ := fun x =>
    (Pkg.a ^ 2)⁻¹ * (2 * (lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) +
      gnomonicPsi (Pkg.Φ k (Pkg.c k + Pkg.a • x))) - 2 * Pkg.a * ⟪Pkg.c k, x⟫ - ‖Pkg.c k‖ ^ 2)
  have hFk_diff : ∀ x : EuclideanSpace ℝ (Fin m),
      F_k x - ‖x‖ ^ 2 = (2 / Pkg.a ^ 2) *
        (lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
          gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))) := fun x => by
    have hnorm_sq : ‖(Pkg.Φ k (Pkg.c k + Pkg.a • x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        ‖Pkg.c k‖ ^ 2 + 2 * Pkg.a * ⟪Pkg.c k, x⟫ + Pkg.a ^ 2 * ‖x‖ ^ 2 := by
      have h1 : ‖(Pkg.Φ k (Pkg.c k + Pkg.a • x) : EuclideanSpace ℝ (Fin d))‖ =
          ‖Pkg.c k + Pkg.a • x‖ := (Pkg.Φ k).norm_map _
      rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos,
        inner_smul_right]; ring
    dsimp only [F_k, gnomonicPsi]; rw [hnorm_sq]; field_simp [ha_pos.ne']; ring
  have hFk_conv : ConvexOn ℝ (unitCube m) F_k := by
    have h1 : ConvexOn ℝ (Pkg.cubeSet k 0) (fun y =>
        2 * (lowerEnvelope S_bk y + gnomonicPsi y)) :=
      by simpa only [smul_eq_mul] using ((hSbk_dom ▸ convexOn_lowerEnvelope S_bk).add
        (convexOn_gnomonicPsi.subset (subset_univ _) hC0_conv)).smul (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : ConvexOn ℝ (unitCube m) (fun x =>
        2 * (lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) +
          gnomonicPsi (Pkg.Φ k (Pkg.c k + Pkg.a • x)))) := by
      have hcomp := h1.comp_affineMap (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) ha_pos).toAffineMap
      refine hcomp.subset (fun x hx => ?_) (convex_unitCube m)
      rw [hC0]; exact ⟨x, hx, rfl⟩
    have haff : ConcaveOn ℝ (unitCube m) (fun x : EuclideanSpace ℝ (Fin m) =>
        2 * Pkg.a * ⟪Pkg.c k, x⟫ + ‖Pkg.c k‖ ^ 2) :=
      ⟨convex_unitCube m, fun x₁ _ x₂ _ α β _ _ hαβ => by
        simp only [inner_add_right, inner_smul_right, smul_eq_mul]
        exact le_of_eq (by
          have : (α + β) * ‖Pkg.c k‖ ^ 2 = ‖Pkg.c k‖ ^ 2 := by rw [hαβ, one_mul]
          linarith)⟩
    have hsub : ConvexOn ℝ (unitCube m) (fun x =>
        2 * (lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) +
          gnomonicPsi (Pkg.Φ k (Pkg.c k + Pkg.a • x))) -
          (2 * Pkg.a * ⟪Pkg.c k, x⟫ + ‖Pkg.c k‖ ^ 2)) := h2.sub haff
    simpa only [F_k, smul_eq_mul, sub_add_eq_sub_sub] using
      hsub.smul (inv_nonneg.mpr (sq_nonneg Pkg.a))
  have hFk_int : IntegrableOn (fun x => |F_k x - ‖x‖ ^ 2|) (unitCube m) := by
    have hP_int :
        (interior (convexHull ℝ (Prod.fst '' (S_bk : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))))).Nonempty := by
      rw [hSbk_dom, hC0]
      have h1 : (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' interior (unitCube m) =
          interior ((fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m) :=
        (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) ha_pos).toContinuousAffineEquiv.toHomeomorph
          |>.image_interior _
      rw [← h1]; exact (interior_unitCube_nonempty m).image _
    obtain ⟨nb, pb, bb, hrb, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope hP_int
    have hchart_cont : Continuous (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) :=
      (Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a))
    have hc : Continuous (fun x => (2 / Pkg.a ^ 2) *
        |piecewiseAffineMax pb bb (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
          gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))|) :=
      continuous_const.mul
        ((((continuous_piecewiseAffineMax pb bb).comp hchart_cont).sub
          (continuous_gnomonicNorm.comp hchart_cont)).abs)
    exact (hc.continuousOn.congr fun x hx => by
      rw [hFk_diff x, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Pkg.a ^ 2),
        ← hrb (Pkg.Φ k (Pkg.c k + Pkg.a • x)) (by rw [hSbk_dom, hC0]; exact ⟨x, hx, rfl⟩)])
      |>.integrableOn_compact (isCompact_unitCube m)
  have hFk_l1 : ∫ x in unitCube m, |F_k x - ‖x‖ ^ 2| ≤ 2 * I_ref := by
    have hcongr : ∀ x ∈ unitCube m, |F_k x - ‖x‖ ^ 2| = (2 / Pkg.a ^ 2) *
        |lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
          gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))| :=
      fun x _ => by rw [hFk_diff x, abs_mul, abs_of_pos (by positivity)]
    rw [setIntegral_congr_fun (measurableSet_unitCube m) hcongr, integral_const_mul]
    have hch := setIntegral_chart_image (Pkg.Φ k) (Pkg.c k) ha_pos (measurableSet_unitCube m)
      (fun y => |lowerEnvelope S_bk y - gnomonicNorm y|)
    rw [← hC0] at hch
    have heq_mul : (2 / Pkg.a ^ 2) * ∫ x in unitCube m,
          |lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
            gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))| =
        (2 / Pkg.a ^ (m + 2)) *
          ∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y| := by
      rw [hch, pow_add]; field_simp [ha_pos.ne']; ring
    rw [heq_mul]
    calc (2 / Pkg.a ^ (m + 2)) *
          ∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y|
        ≤ (2 / Pkg.a ^ (m + 2)) * (Pkg.a ^ (m + 2) * I_ref) :=
          mul_le_mul_of_nonneg_left hint_sb (by positivity)
      _ = 2 * I_ref := by field_simp [ha_pos.ne']
  rintro _ ⟨x, hx, rfl⟩
  dsimp only [SphereCubePacking.chart]
  have h1 := hball_linfty F_k hFk_conv hFk_int hFk_l1 x hx
  rw [hFk_diff x, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Pkg.a ^ 2)] at h1
  have hpos : (0 : ℝ) < 2 / Pkg.a ^ 2 := by positivity
  have h2 : (2 / Pkg.a ^ 2) * |lowerEnvelope S_bk (Pkg.Φ k (Pkg.c k + Pkg.a • x)) -
      gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))| ≤ (2 / Pkg.a ^ 2) * η_ball := by
    linarith [show 2 * η_ball / Pkg.a ^ 2 = (2 / Pkg.a ^ 2) * η_ball by ring]
  exact le_of_mul_le_mul_left h2 hpos

/-- Push a boundary-modified paraboloid envelope `(S_star, p_star, b_star)` on `[0, 1]^{d-1}` into
every tangent cube `k : Fin Pkg.K` via Transfer 2 (`transfer_paraboloid_to_gnomonic`), producing
lifted vertex sets `S_ball k` with controlled cardinality, heights, `L¹` error, and interior
`L^∞` error. -/
lemma upper_bound_cube_props {d : ℕ} (hd : 2 ≤ d)
    {r δ₀ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hδ₀_pos : 0 < δ₀)
    {K_shell : ℕ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {S_star : Finset (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)}
    {n_star : ℕ} {p_star : Fin (n_star + 1) → EuclideanSpace ℝ (Fin (d - 1))}
    {b_star : Fin (n_star + 1) → ℝ}
    (hdom_star : convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ))) =
      unitCube (d - 1))
    (hrepr_star : ∀ x ∈ unitCube (d - 1),
      piecewiseAffineMax p_star b_star x = lowerEnvelope S_star x)
    (hverts_card : (laguerreVertices (cubeHalfspaces (d - 1)) p_star b_star).card ≤ S_star.card)
    (houter_dom : ∀ x ∈ unitCube (d - 1) \ innerCube (d - 1) (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)),
      ‖x‖ ^ 2 ≤ piecewiseAffineMax p_star b_star x)
    {η η_ball : ℝ} (hη_nn : 0 ≤ η)
    (hS_lo : ∀ q ∈ S_star, ‖q.1‖ ^ 2 - η ≤ q.2)
    (hη_a : 2 * Pkg.a ^ 2 * η ≤ 1 / 8)
    (hball_linfty :
      let m := d - 1
      let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
      let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
      ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ (unitCube m) f →
        IntegrableOn (fun x => |f x - ‖x‖ ^ 2|) (unitCube m) →
        ∫ x in unitCube m, |f x - ‖x‖ ^ 2| ≤
          2 * C_T2 * ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| →
        ∀ x ∈ innerCube m ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)),
          |f x - ‖x‖ ^ 2| ≤ 2 * η_ball / Pkg.a ^ 2) :
    let m := d - 1
    let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
    let δ_pack : ℝ := (3 / 4) * δ_min
    let c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
    let C_T2 : ℝ := gnomonicLambda r / 2 + (1 - gnomonicLambda r) / (2 * c_m)
    ∃ S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ), ∀ k : Fin Pkg.K,
      (S_ball k).card ≤ S_star.card ∧
      convexHull ℝ (Prod.fst '' (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0 ∧
      (∀ q ∈ S_ball k, (3 / 4 : ℝ) ≤ q.2 ∧
        (q.1 ∈ Pkg.cubeSet k (3 * δ_min) ∨ gnomonicNorm q.1 ≤ q.2) ∧
        gnomonicNorm q.1 - (gnomonicLambda r / 2) * Pkg.a ^ 2 * η ≤ q.2) ∧
      (∫ y in Pkg.cubeSet k 0, |lowerEnvelope (S_ball k) y - gnomonicNorm y| ≤
        C_T2 * Pkg.a ^ (m + 2) *
          ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|) ∧
      (∀ y ∈ Pkg.cubeSet k δ_pack, |lowerEnvelope (S_ball k) y - gnomonicNorm y| ≤ η_ball) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  have hm : 1 ≤ m := by omega
  let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
  let δ_pack : ℝ := (3 / 4) * δ_min
  have hδ_min_pos : 0 < δ_min := by positivity
  have hδ_pack_pos : 0 < δ_pack := by positivity
  set c_m : ℝ := 4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
  set lam : ℝ := gnomonicLambda r
  set C_T2 : ℝ := lam / 2 + (1 - lam) / (2 * c_m)
  have hhstar_lo : ∀ x ∈ unitCube m, ‖x‖ ^ 2 - η ≤ lowerEnvelope S_star x := fun x hx => by
    have hconv : ConvexOn ℝ (unitCube m) (fun z : EuclideanSpace ℝ (Fin m) => ‖z‖ ^ 2 - η) :=
      ((convexOn_norm (convex_unitCube m)).pow (fun _ _ => norm_nonneg _) 2).sub
        (concaveOn_const η (convex_unitCube m))
    exact le_lowerEnvelope_of_convexOn_le hconv (hdom_star ▸ subset_convexHull ℝ _) hS_lo
      (hdom_star.symm ▸ hx)
  obtain ⟨T_unit, hT_unit, hT_verts_sub, hT_aff⟩ :=
    exists_conforming_triangulation_piecewiseAffineMax_fullDim
      (isBounded_hPolyhedron_cubeHalfspaces m)
      (by rw [hPolyhedron_cubeHalfspaces]; exact interior_unitCube_nonempty m)
      p_star b_star
  rw [hPolyhedron_cubeHalfspaces] at hT_unit
  have hT_card_le : (triangVertices T_unit).card ≤ S_star.card :=
    (Finset.card_le_card hT_verts_sub).trans hverts_card
  suffices hper : ∀ k : Fin Pkg.K, ∃ S_bk : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ),
      S_bk.card ≤ S_star.card ∧
      convexHull ℝ (Prod.fst '' (S_bk : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0 ∧
      (∀ q ∈ S_bk, (3 / 4 : ℝ) ≤ q.2 ∧
        (q.1 ∈ Pkg.cubeSet k (3 * δ_min) ∨ gnomonicNorm q.1 ≤ q.2) ∧
        gnomonicNorm q.1 - (lam / 2) * Pkg.a ^ 2 * η ≤ q.2) ∧
      (∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y| ≤
        C_T2 * Pkg.a ^ (m + 2) *
          ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|) ∧
      (∀ y ∈ Pkg.cubeSet k δ_pack, |lowerEnvelope S_bk y - gnomonicNorm y| ≤ η_ball) by
    choose S_ball hSb using hper
    exact ⟨S_ball, hSb⟩
  intro k
  have hdim_k : Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ = m := finrank_orth_eq hd (Pkg.hu k)
  have hC0 : Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube m := by
    simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero, unitCube]
    rfl
  obtain ⟨S', T_k, hdom'_eq, hval_diff, hint'_eq, hTk_conf, hTk_card, hTk_verts_mem, hTk_aff⟩ :=
    upper_bound_cube_rescale_triang hd Pkg k hdom_star hrepr_star hT_unit
      (fun σ hσ => let ⟨i, _, hi⟩ := hT_aff σ hσ; ⟨i, hi⟩)
  have hC0_conv : Convex ℝ (Pkg.cubeSet k 0) := by
    rw [hC0]
    exact (convex_unitCube m).affine_image
      (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) Pkg.ha).toAffineMap
  have hT2 := transfer_paraboloid_to_gnomonic (u₀ := Pkg.u k) (by omega : 1 ≤ Module.finrank ℝ _)
    hr0.le hC0_conv (by rw [hC0]; exact Pkg.hball k) hTk_conf
    (hdom'_eq ▸ convexOn_lowerEnvelope S') hTk_aff
  have hC_T2_eq : gnomonicLambda r / 2 + (1 - gnomonicLambda r) /
      (2 * (4 / (((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 2) *
        ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 3) *
        ((Module.finrank ℝ (ℝ ∙ Pkg.u k)ᗮ : ℝ) + 4)))) = C_T2 := by rw [hdim_k]
  obtain ⟨S_bk, hSbk_card, hSbk_dom, hSbk_id, hSbk_int, hSbk_mem⟩ :
      ∃ S_bk : Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ),
        S_bk.card ≤ (triangVertices T_k).card ∧
        convexHull ℝ (Prod.fst '' (S_bk : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0 ∧
        (∀ v ∈ triangVertices T_k,
          1 + (lam / 2) * lowerEnvelope S' v + gnomonicPsiTilde r v =
            gnomonicNorm v +
              (lam / 2) * (lowerEnvelope S' v - ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ∧
        (∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y| ≤
          C_T2 * ∫ y in Pkg.cubeSet k 0,
            |lowerEnvelope S' y - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2|) ∧
        ∀ q ∈ S_bk, ∃ v ∈ triangVertices T_k,
          q = (v, 1 + (lam / 2) * lowerEnvelope S' v + gnomonicPsiTilde r v) := by
    refine ⟨_, hT2.1, hT2.2.1, hT2.2.2.1, ?_, fun q hq => ?_⟩
    · have := hT2.2.2.2; rwa [hC_T2_eq] at this
    · have hq' : q ∈ ((triangVertices T_k).image (fun v =>
          (v, 1 + (lam / 2) * lowerEnvelope S' v + gnomonicPsiTilde r v)) : Set _) := by
        convert Finset.mem_coe.mpr hq
      rw [Finset.coe_image] at hq'
      rcases hq' with ⟨v, hv, rfl⟩
      exact ⟨v, Finset.mem_coe.mp hv, rfl⟩
  have hint_sb : ∫ y in Pkg.cubeSet k 0, |lowerEnvelope S_bk y - gnomonicNorm y| ≤
      C_T2 * Pkg.a ^ (m + 2) *
        ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| := by
    have h3 : ∫ x in unitCube m, |lowerEnvelope S_star x - ‖x‖ ^ 2| =
        ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2| :=
      setIntegral_congr_fun (measurableSet_unitCube m) fun x hx => by rw [hrepr_star x hx]
    rw [hint'_eq, h3] at hSbk_int; linarith
  have hq_props : ∀ q ∈ S_bk, (3 / 4 : ℝ) ≤ q.2 ∧
      (q.1 ∈ Pkg.cubeSet k (3 * δ_min) ∨ gnomonicNorm q.1 ≤ q.2) ∧
      gnomonicNorm q.1 - (lam / 2) * Pkg.a ^ 2 * η ≤ q.2 := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := hSbk_mem q hq
    obtain ⟨x, hx, rfl⟩ := hTk_verts_mem v hv
    have hxI : x ∈ unitCube m := by
      rcases mem_triangVertices.mp hx with ⟨σ, hσ, hxσ⟩
      exact hT_unit.convexHull_subset hσ (subset_convexHull ℝ _ hxσ)
    have hq_val : 1 + (lam / 2) * lowerEnvelope S' (Pkg.Φ k (Pkg.c k + Pkg.a • x)) +
          gnomonicPsiTilde r (Pkg.Φ k (Pkg.c k + Pkg.a • x)) =
        gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x)) +
          (lam / 2) * Pkg.a ^ 2 * (lowerEnvelope S_star x - ‖x‖ ^ 2) := by
      rw [hSbk_id _ hv, hval_diff x hxI]; ring
    have hlo_diff : -η ≤ lowerEnvelope S_star x - ‖x‖ ^ 2 := by linarith [hhstar_lo x hxI]
    have hlam_pos : 0 < lam := gnomonicLambda_pos r
    have hlam_le1 : lam ≤ 1 := gnomonicLambda_le_one r
    have ha2η_nn : 0 ≤ Pkg.a ^ 2 * η := mul_nonneg (sq_nonneg Pkg.a) hη_nn
    have hlam_a2_nn : 0 ≤ (lam / 2) * Pkg.a ^ 2 := by positivity
    have hη_bound_a : (lam / 2) * Pkg.a ^ 2 * η ≤ 1 / 4 := by
      have : (lam / 2) * (Pkg.a ^ 2 * η) ≤ (1 / 2) * (Pkg.a ^ 2 * η) :=
        mul_le_mul_of_nonneg_right (by linarith) ha2η_nn
      linarith
    have h2 : (lam / 2) * Pkg.a ^ 2 * (-η) ≤
        (lam / 2) * Pkg.a ^ 2 * (lowerEnvelope S_star x - ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlo_diff hlam_a2_nn
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [hq_val]; linarith [one_le_gnomonicNorm (Pkg.Φ k (Pkg.c k + Pkg.a • x))]
    · by_cases hxin : x ∈ innerCube m (3 * δ_min)
      · exact Or.inl ⟨x, hxin, rfl⟩
      · right; dsimp only; rw [hq_val]
        have hge := houter_dom x ⟨hxI, hxin⟩
        rw [hrepr_star x hxI] at hge
        have : 0 ≤ (lam / 2) * Pkg.a ^ 2 * (lowerEnvelope S_star x - ‖x‖ ^ 2) :=
          mul_nonneg hlam_a2_nn (by linarith)
        linarith
    · dsimp only; rw [hq_val]; linarith
  have hlinfty_k := upper_bound_cube_linfty hd Pkg k hSbk_dom
    (I_ref := C_T2 * ∫ x in unitCube m, |piecewiseAffineMax p_star b_star x - ‖x‖ ^ 2|)
    (by linarith [hint_sb])
    (fun f hfc hfi hfl => hball_linfty f hfc hfi (by rw [mul_assoc]; exact hfl))
  exact ⟨S_bk, (hSbk_card.trans hTk_card).trans hT_card_le,
    hSbk_dom, hq_props, hint_sb, hlinfty_k⟩

/-- Angular separation `θ_A` between `3 δ_min`-shrunk cube patches and outer margins/gaps. -/
abbrev PackingMarginSepA {d K_shell : ℕ} {r δ₀ : ℝ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))) (θ_A : ℝ) : Prop :=
  ∀ (k₁ : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    a ∈ hyperplaneRadialProj (Pkg.u k₁) 1 (Pkg.cubeSet k₁ (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))) →
    ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (b ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
            (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂
              (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))))) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet) →
      ⟪a.val, b.val⟫ ≤ 1 - θ_A

/-- Angular separation `θ_B` between `2 δ_pack`-shrunk cube patches and other cubes/gaps. -/
abbrev PackingMarginSepB {d K_shell : ℕ} {r δ₀ : ℝ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))) (θ_B : ℝ) : Prop :=
  ∀ (k : Fin Pkg.K) (a : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    a ∈ hyperplaneRadialProj (Pkg.u k) 1
      (Pkg.cubeSet k (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))) →
    ∀ b : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (b ∈ (⋃ j ∈ (Finset.univ.erase k),
            hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0)) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet) →
      ⟪a.val, b.val⟫ ≤ 1 - θ_B

/-- Per-cube cardinality, domain, height, `L¹`, and `L^∞` properties of lifted sets `S_ball`. -/
abbrev UpperBoundCubeProps {d K_shell : ℕ} {r δ₀ : ℝ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ))
    (n_max : ℕ) (I_err η η_ball : ℝ) : Prop :=
  ∀ k : Fin Pkg.K,
    (S_ball k).card ≤ n_max ∧
    convexHull ℝ (Prod.fst '' (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) = Pkg.cubeSet k 0 ∧
    (∀ q ∈ S_ball k, (3 / 4 : ℝ) ≤ q.2 ∧
      (q.1 ∈ Pkg.cubeSet k (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) ∨ gnomonicNorm q.1 ≤ q.2) ∧
      gnomonicNorm q.1 - (gnomonicLambda r / 2) * Pkg.a ^ 2 * η ≤ q.2) ∧
    (∫ y in Pkg.cubeSet k 0, |lowerEnvelope (S_ball k) y - gnomonicNorm y| ≤ I_err) ∧
    (∀ y ∈ Pkg.cubeSet k ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)),
      |lowerEnvelope (S_ball k) y - gnomonicNorm y| ≤ η_ball)

end

private lemma convex_inner_halfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (t : ℝ) : Convex ℝ {z : E | ⟪z, u⟫ ≤ t} :=
  fun x₁ hx₁ x₂ hx₂ a b ha hb hab => by
    change ⟪a • x₁ + b • x₂, u⟫ ≤ t
    change ⟪x₁, u⟫ ≤ t at hx₁
    change ⟪x₂, u⟫ ≤ t at hx₂
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    calc a * ⟪x₁, u⟫ + b * ⟪x₂, u⟫ ≤ a * t + b * t :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = t := by rw [← add_mul, hab, one_mul]

private lemma interior_cubeSet_zero_nonempty {d : ℕ} {r δ_pack : ℝ}
    (Pkg : SphereCubePacking d r δ_pack) (k : Fin Pkg.K) :
    (interior (Pkg.cubeSet k 0)).Nonempty := by
  have hC0 : Pkg.cubeSet k 0 = (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube (d - 1) := by
    simp only [SphereCubePacking.cubeSet, SphereCubePacking.chart, innerCube, sub_zero, unitCube]
    rfl
  have himg : (fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' interior (unitCube (d - 1)) =
      interior ((fun x => Pkg.Φ k (Pkg.c k + Pkg.a • x)) '' unitCube (d - 1)) :=
    (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) Pkg.ha).toContinuousAffineEquiv.toHomeomorph
      |>.image_interior _
  rw [hC0, ← himg]
  exact (interior_unitCube_nonempty (d - 1)).image _

open Classical in
/-- Global polytope vertices assembled from lifted cube sets `S_ball` and gap vertices `W_g`. -/
private noncomputable abbrev assembledVerts {d : ℕ} {r δ_pack : ℝ}
    (Pkg : SphereCubePacking d r δ_pack)
    (S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ))
    (W_g : Fin Pkg.G → Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ.biUnion fun k => (S_ball k).image
    fun q => q.2⁻¹ • (Pkg.u k + (q.1 : EuclideanSpace ℝ (Fin d)))) ∪
  Finset.univ.biUnion fun g => (W_g g).image Subtype.val

/-- Every vertex `v ∈ assembledVerts Pkg S_ball W_g` satisfies `⟪v, wL⟫ ≤ 1` for the lifted
supporting functional `wL` at an inner cube point `y ∈ Pkg.cubeSet k (2 δ_pack)`. -/
private lemma upper_bound_lifted_wL_le_one {d K_shell n_max : ℕ}
    {r δ₀ θ_A θ_B I_err η η_ball : ℝ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hθB : PackingMarginSepB Pkg θ_B)
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    {W_g : Fin Pkg.G → Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hη_ball_pos : 0 < η_ball)
    (hη_tiny : 2 * Pkg.a ^ 2 * η ≤ min (1 / 8) (min (θ_A / 2) (θ_B / 4)))
    (hη_ball_subg : η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4)
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball)
    (hW_mem : ∀ g, ∀ w ∈ W_g g, w ∈ (Pkg.gapBox g).sphereSet)
    (hV_norm : ∀ v ∈ assembledVerts Pkg S_ball W_g, ‖v‖ ≤ 1 + 2 * Pkg.a ^ 2 * η)
    (k : Fin Pkg.K) (y : (ℝ ∙ Pkg.u k)ᗮ)
    (hyB : y ∈ Pkg.cubeSet k (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀))))
    {p0 : (ℝ ∙ Pkg.u k)ᗮ} {b0 : ℝ}
    (hp0_le : ∀ q ∈ S_ball k, ⟪p0, q.1⟫ + b0 ≤ q.2)
    (hsubg : ‖(b0 • Pkg.u k + (p0 : EuclideanSpace ℝ (Fin d))) -
      (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val‖ ≤ η_ball + 4 * Real.sqrt (2 * η_ball)) :
    ∀ v ∈ assembledVerts Pkg S_ball W_g,
      ⟪v, b0 • Pkg.u k + (p0 : EuclideanSpace ℝ (Fin d))⟫ ≤ 1 := by
  classical
  let wL : EuclideanSpace ℝ (Fin d) := b0 • Pkg.u k + (p0 : EuclideanSpace ℝ (Fin d))
  have hwL_le := (lifted_supporting_hyperplane (Pkg.hu k) p0 b0).2
  have hθB_pos : 0 < θ_B := by linarith [Real.sqrt_nonneg (2 * η_ball)]
  intro v hv
  rcases Finset.mem_union.mp hv with hvK | hvW
  · rcases Finset.mem_biUnion.mp hvK with ⟨j, _, hvj⟩
    by_cases hjk : j = k
    · subst hjk
      rcases Finset.mem_image.mp hvj with ⟨q, hq, rfl⟩
      exact hwL_le q.1 (by linarith [((hcube_props j).2.2.1 q hq).1]) (hp0_le q hq)
    · rcases Finset.mem_image.mp hvj with ⟨q, hq, rfl⟩
      have hq_pos : 0 < q.2 := by linarith [((hcube_props j).2.2.1 q hq).1]
      let v0 := q.2⁻¹ • (Pkg.u j + (q.1 : EuclideanSpace ℝ (Fin d)))
      have hv0_norm : ‖v0‖ ≤ 1 + 2 * Pkg.a ^ 2 * η :=
        hV_norm v0 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩))
      let u_v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        hyperplaneRadialPoint (Pkg.hu j) one_pos q.1
      have hv0_eq : v0 = ‖v0‖ • u_v.val := by
        have hn : ‖v0‖ = gnomonicNorm q.1 / q.2 := by
          dsimp only [v0]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
            norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu j), inv_mul_eq_div]
        simp only [v0, hn, u_v, hyperplaneRadialPoint, one_smul,
          norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu j), smul_smul]
        congr 1; field_simp [hq_pos.ne', (gnomonicNorm_pos q.1).ne']
      have huv_in : u_v ∈ hyperplaneRadialProj (Pkg.u j) 1 (Pkg.cubeSet j 0) :=
        (mem_hyperplaneRadialProj_iff (Pkg.hu j) one_pos).mpr ⟨q.1,
          (hcube_props j).2.1 ▸ subset_convexHull ℝ _ ⟨q, Finset.mem_coe.mpr hq, rfl⟩, rfl⟩
      have hsep := hθB k (hyperplaneRadialPoint (Pkg.hu k) one_pos y)
        ((mem_hyperplaneRadialProj_iff (Pkg.hu k) one_pos).mpr ⟨y, hyB, rfl⟩) u_v
        (Or.inl (mem_biUnion (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) huv_in))
      have hcs := real_inner_le_norm u_v.val
        (wL - (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val)
      rw [mem_sphere_zero_iff_norm.mp u_v.property, one_mul] at hcs
      have hinner : ⟪u_v.val, wL⟫ ≤ 1 - 3 * θ_B / 4 := by
        rw [show ⟪u_v.val, wL⟫ = ⟪u_v.val, (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val⟫ +
          ⟪u_v.val, wL - (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val⟫ by
            rw [inner_sub_right]; ring]
        rw [real_inner_comm] at hsep; linarith
      have hηB : 2 * Pkg.a ^ 2 * η ≤ θ_B / 4 :=
        hη_tiny.trans ((min_le_right _ _).trans (min_le_right _ _))
      change ⟪v0, wL⟫ ≤ 1
      rw [hv0_eq, inner_smul_left, RCLike.conj_to_real]
      rcases le_or_gt ⟪u_v.val, wL⟫ 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg v0) hneg).trans zero_le_one
      · calc ‖v0‖ * ⟪u_v.val, wL⟫ ≤ (1 + θ_B / 4) * (1 - 3 * θ_B / 4) :=
              mul_le_mul (by linarith) hinner hpos.le (by linarith)
          _ ≤ 1 := by nlinarith [sq_nonneg θ_B]
  · rcases Finset.mem_biUnion.mp hvW with ⟨g, _, hwg⟩
    rcases Finset.mem_image.mp hwg with ⟨w, hw, rfl⟩
    have hsep := hθB k (hyperplaneRadialPoint (Pkg.hu k) one_pos y)
      ((mem_hyperplaneRadialProj_iff (Pkg.hu k) one_pos).mpr ⟨y, hyB, rfl⟩) w
      (Or.inr (mem_iUnion.mpr ⟨g, hW_mem g w hw⟩))
    have hcs := real_inner_le_norm w.val
      (wL - (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val)
    rw [mem_sphere_zero_iff_norm.mp w.property, one_mul] at hcs
    change ⟪w.val, wL⟫ ≤ 1
    rw [show ⟪w.val, wL⟫ = ⟪w.val, (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val⟫ +
      ⟪w.val, wL - (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val⟫ by
        rw [inner_sub_right]; ring]
    rw [real_inner_comm] at hsep; linarith

/-- Per-cube gnomonic gauge error bound `|gauge P_all (u_k + y) - gnomonicNorm y| ≤
|lowerEnvelope (S_ball k) y - gnomonicNorm y|` on `Pkg.cubeSet k δ_pack`. -/
private lemma upper_bound_cube_gauge_err {d K_shell n_max : ℕ} (hd : 2 ≤ d)
    {r δ₀ θ_A θ_B I_err η η_ball : ℝ} (hr1 : r ≤ 1 / 2) (hδ₀_pos : 0 < δ₀)
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hθB : PackingMarginSepB Pkg θ_B)
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    {W_g : Fin Pkg.G → Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hη_ball_pos : 0 < η_ball) (hη_ball_tiny : η_ball ≤ 1 / 8)
    (hη_tiny : 2 * Pkg.a ^ 2 * η ≤ min (1 / 8) (min (θ_A / 2) (θ_B / 4)))
    (hη_ball_sqrt : Real.sqrt (2 * η_ball) ≤ Pkg.a * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hη_ball_subg : η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4)
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball)
    (hW_mem : ∀ g, ∀ w ∈ W_g g, w ∈ (Pkg.gapBox g).sphereSet)
    (h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (assembledVerts Pkg S_ball W_g : Set _)))
    (hV_norm : ∀ v ∈ assembledVerts Pkg S_ball W_g, ‖v‖ ≤ 1 + 2 * Pkg.a ^ 2 * η)
    (hXA_gauge_ge1 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      u ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
            (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂
              (2 * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))))) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet →
      1 ≤ gauge (convexHull ℝ (assembledVerts Pkg S_ball W_g : Set _)) u.val) :
    ∀ (k : Fin Pkg.K) (y : (ℝ ∙ Pkg.u k)ᗮ),
      y ∈ Pkg.cubeSet k ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) →
        |gauge (convexHull ℝ (assembledVerts Pkg S_ball W_g : Set _))
          (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| ≤
        |lowerEnvelope (S_ball k) y - gnomonicNorm y| := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
  have hδ_pack_pos : 0 < δ_pack := by positivity
  let V_all := assembledVerts Pkg S_ball W_g
  let P_all : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V_all : Set _)
  intro k y hyQ
  have hgb_pos : 0 < lowerEnvelope (S_ball k) y := by
    have := (abs_le.mp ((hcube_props k).2.2.2.2 y hyQ)).1; linarith [one_le_gnomonicNorm y]
  have hle_gb : gauge P_all (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ≤
      lowerEnvelope (S_ball k) y :=
    gauge_convexHull_lifted_le_lowerEnvelope
      (fun q hq => by linarith [((hcube_props k).2.2.1 q hq).1])
      (fun q hq => Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩)))
      (by rw [(hcube_props k).2.1]; rcases hyQ with ⟨x, hx, rfl⟩
          exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩)
      hgb_pos
  by_cases hyB : y ∈ Pkg.cubeSet k (2 * δ_pack)
  · have hge_gb : lowerEnvelope (S_ball k) y ≤
        gauge P_all (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) := by
      have hP_int : (interior (convexHull ℝ (Prod.fst ''
          (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))))).Nonempty :=
        (hcube_props k).2.1 ▸ interior_cubeSet_zero_nonempty Pkg k
      obtain ⟨nb, pb, bb, hrb, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope hP_int
      have hyC : y ∈ convexHull ℝ (Prod.fst '' (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) := by
        rw [(hcube_props k).2.1]; rcases hyQ with ⟨x, hx, rfl⟩
        exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (nb + 1) => ⟪pb j, y⟫ + bb j)
      let wL : EuclideanSpace ℝ (Fin d) := bb j₀ • Pkg.u k + (pb j₀ : EuclideanSpace ℝ (Fin d))
      have hwL_val := (lifted_supporting_hyperplane (Pkg.hu k) (pb j₀) (bb j₀)).1
      have hLy : ⟪pb j₀, y⟫ + bb j₀ = lowerEnvelope (S_ball k) y := by
        rw [← hrb y hyC]; exact hj₀.symm
      have hball_sub_Q : closedBall y (Pkg.a * δ_pack) ⊆ Pkg.cubeSet k δ_pack := by
        rcases hyB with ⟨x, hxB, rfl⟩
        intro z hz
        let x' := Pkg.a⁻¹ • ((Pkg.Φ k).symm z - Pkg.c k)
        have hxx' : Pkg.chart k x' = z :=
          (chartAffineEquiv (Pkg.Φ k) (Pkg.c k) Pkg.ha).apply_symm_apply z
        have hdist : ‖x' - x‖ ≤ δ_pack := by
          have h1 : ‖z - Pkg.chart k x‖ ≤ Pkg.a * δ_pack := by
            simpa [mem_closedBall, dist_eq_norm] using hz
          have h2 : Pkg.a * ‖x' - x‖ = ‖z - Pkg.chart k x‖ := by
            rw [← hxx']
            change Pkg.a * ‖x' - x‖ =
              ‖Pkg.Φ k (Pkg.c k + Pkg.a • x') - Pkg.Φ k (Pkg.c k + Pkg.a • x)‖
            rw [← map_sub, (Pkg.Φ k).norm_map,
              show (Pkg.c k + Pkg.a • x') - (Pkg.c k + Pkg.a • x) = Pkg.a • (x' - x) by module,
              norm_smul, Real.norm_eq_abs, abs_of_pos Pkg.ha]
          nlinarith [Pkg.ha]
        refine ⟨x', fun i => ?_, hxx'⟩
        have hc := abs_le.mp ((show |x' i - x i| ≤ ‖x' - x‖ by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x' - x) i).trans hdist)
        exact ⟨by linarith [(hxB i).1, hc.1], by linarith [(hxB i).2, hc.2]⟩
      have hball_half : closedBall y (Pkg.a * δ_pack) ⊆ closedBall (0 : (ℝ ∙ Pkg.u k)ᗮ) (1 / 2) :=
        (hball_sub_Q.trans fun _ ⟨x, hx, heq⟩ => heq ▸
          Pkg.hball k ⟨x, innerCube_subset_unitCube hδ_pack_pos.le hx, rfl⟩).trans
          (closedBall_subset_closedBall hr1)
      have hsubg := gnomonic_subgradient_close_to_unit (Pkg.hu k)
        (mem_closedBall_zero_iff.mp
          (hball_half (mem_closedBall_self (mul_nonneg Pkg.ha.le hδ_pack_pos.le))))
        (mul_pos Pkg.ha hδ_pack_pos) hη_ball_pos.le hη_ball_sqrt hball_half
        (fun z hz => by
          rw [hwL_val z]
          have hzC : z ∈ convexHull ℝ (Prod.fst '' (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))) := by
            rw [(hcube_props k).2.1]; rcases hball_sub_Q hz with ⟨x, hx, rfl⟩
            exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩
          have h1 : ⟪pb j₀, z⟫ + bb j₀ ≤ lowerEnvelope (S_ball k) z := by
            rw [← hrb z hzC]; exact le_piecewiseAffineMax pb bb j₀ z
          linarith [(abs_le.mp ((hcube_props k).2.2.2.2 z (hball_sub_Q hz))).2])
        (by rw [hwL_val y, hLy]; linarith [(abs_le.mp ((hcube_props k).2.2.2.2 y hyQ)).1])
      have hV_wL := upper_bound_lifted_wL_le_one Pkg hθB hη_ball_pos hη_tiny hη_ball_subg
        hcube_props hW_mem hV_norm k y hyB
        (fun q hq => (le_piecewiseAffineMax pb bb j₀ q.1).trans
          ((hrb q.1 (subset_convexHull ℝ _ ⟨q, Finset.mem_coe.mpr hq, rfl⟩)).le.trans
            (lowerEnvelope_le_of_mem hq)))
        hsubg
      have hP_wL : ∀ x ∈ P_all, ⟪x, wL⟫ ≤ 1 :=
        convexHull_min (fun v hv => hV_wL v (Finset.mem_coe.mp hv)) (convex_inner_halfspace wL 1)
      refine le_csInf
        (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0P)).gauge_set_nonempty ?_
      rintro s ⟨hs_pos, x, hxP, hEq⟩
      have h1 : ⟪s • x, wL⟫ ≤ s := by
        rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [hP_wL x hxP]
      dsimp only at hEq
      rw [hEq, hwL_val y, hLy] at h1; exact h1
    rw [le_antisymm hle_gb hge_gb]
  · have hy_out : y ∈ Pkg.cubeSet k 0 \ interior (Pkg.cubeSet k (2 * δ_pack)) := by
      refine ⟨?_, fun hint => hyB (interior_subset hint)⟩
      rcases hyQ with ⟨x, hx, rfl⟩; exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩
    have hge1 := hXA_gauge_ge1 (hyperplaneRadialPoint (Pkg.hu k) one_pos y)
      (Or.inl (mem_iUnion.mpr ⟨k, (mem_hyperplaneRadialProj_iff (Pkg.hu k) one_pos).mpr
        ⟨y, hy_out, rfl⟩⟩))
    have hge_φ : gnomonicNorm y ≤ gauge P_all (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) := by
      have h1 : (hyperplaneRadialPoint (Pkg.hu k) one_pos y).val =
          (gnomonicNorm y)⁻¹ • (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) := by
        simp [hyperplaneRadialPoint, norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k)]
      rw [h1, gauge_smul_of_nonneg (inv_nonneg.mpr (gnomonicNorm_pos y).le), smul_eq_mul,
        inv_mul_eq_div, one_le_div (gnomonicNorm_pos y)] at hge1
      exact hge1
    rw [abs_of_nonneg (sub_nonneg.mpr hge_φ)]
    exact (sub_le_sub_right hle_gb _).trans (le_abs_self _)

/-- Norm upper bound and direction localization for vertices in `assembledVerts Pkg S_ball W_g`. -/
private lemma upper_bound_lifted_verts_norm {d K_shell n_max : ℕ}
    {r δ₀ I_err η η_ball : ℝ} (hη_nn : 0 ≤ η)
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    {W_g : Fin Pkg.G → Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball) :
    ∀ v ∈ assembledVerts Pkg S_ball W_g, ‖v‖ ≤ 1 + 2 * Pkg.a ^ 2 * η ∧
      (1 < ‖v‖ → ∃ k : Fin Pkg.K, ∃ u_v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        v = ‖v‖ • u_v.val ∧
        u_v ∈ hyperplaneRadialProj (Pkg.u k) 1
          (Pkg.cubeSet k (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))) := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with hvK | hvW
  · rcases Finset.mem_biUnion.mp hvK with ⟨k, _, hvk⟩
    rcases Finset.mem_image.mp hvk with ⟨q, hq, rfl⟩
    obtain ⟨hq34, hq_dir, hq_lo⟩ := (hcube_props k).2.2.1 q hq
    have hq_pos : 0 < q.2 := by linarith
    have hnorm : ‖q.2⁻¹ • (Pkg.u k + (q.1 : EuclideanSpace ℝ (Fin d)))‖ =
        gnomonicNorm q.1 / q.2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
        norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k), inv_mul_eq_div]
    have hle : gnomonicNorm q.1 / q.2 ≤ 1 + 2 * Pkg.a ^ 2 * η := by
      rw [div_le_iff₀ hq_pos]
      have hlam1 : gnomonicLambda r ≤ 1 := gnomonicLambda_le_one r
      have ha2η_nn : 0 ≤ Pkg.a ^ 2 * η := mul_nonneg (sq_nonneg Pkg.a) hη_nn
      have hlam_a : gnomonicLambda r / 2 * Pkg.a ^ 2 * η ≤ (1 / 2) * (Pkg.a ^ 2 * η) := by
        rw [mul_assoc (gnomonicLambda r / 2)]
        exact mul_le_mul_of_nonneg_right (by linarith) ha2η_nn
      have hq_a : (3 / 2) * (Pkg.a ^ 2 * η) ≤ (2 * Pkg.a ^ 2 * η) * q.2 := by
        have h1 : (3 / 4) * (2 * Pkg.a ^ 2 * η) ≤ q.2 * (2 * Pkg.a ^ 2 * η) :=
          mul_le_mul_of_nonneg_right hq34 (by positivity)
        linarith
      have hmul_eq : (1 + 2 * Pkg.a ^ 2 * η) * q.2 = q.2 + (2 * Pkg.a ^ 2 * η) * q.2 := by ring
      rw [hmul_eq]; linarith
    refine ⟨hnorm ▸ hle, fun hgt => ?_⟩
    rw [hnorm] at hgt
    have hq_in : q.1 ∈ Pkg.cubeSet k (3 * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) :=
      hq_dir.resolve_right fun hge => not_le_of_gt hgt ((div_le_one hq_pos).mpr hge)
    refine ⟨k, hyperplaneRadialPoint (Pkg.hu k) one_pos q.1, ?_,
      (mem_hyperplaneRadialProj_iff (Pkg.hu k) one_pos).mpr ⟨q.1, hq_in, rfl⟩⟩
    simp only [hnorm, hyperplaneRadialPoint, one_smul,
      norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k), smul_smul]
    congr 1; field_simp [hq_pos.ne', (gnomonicNorm_pos q.1).ne']
  · rcases Finset.mem_biUnion.mp hvW with ⟨g, _, hwg⟩
    rcases Finset.mem_image.mp hwg with ⟨w, _, rfl⟩
    have hw1 : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    exact ⟨by rw [hw1]; nlinarith [sq_nonneg Pkg.a], fun hgt => by linarith⟩

/-- Any convex superset `P ⊇ conv (assembledVerts Pkg S_ball W_g)` has `gauge P u ≤ 1 + ε_P`
on the unit sphere `S^{d-1}`. -/
private lemma upper_bound_halfspace_gauge_le {d K_shell n_max : ℕ}
    {r δ₀ I_err η η_ball h_N : ℝ} (hδ₀_pos : 0 < δ₀) (hη_ball_pos : 0 < η_ball)
    (hη_ball_tiny : η_ball ≤ 1 / 8)
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    {W_g : Fin Pkg.G → Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball)
    (hW_gauge : ∀ g (P : Set (EuclideanSpace ℝ (Fin d))), Convex ℝ P →
      (∀ w ∈ W_g g, w.val ∈ P) →
      ∀ u ∈ (Pkg.gapBox g).sphereSet, gauge P u.val ≤ 1 + ((d - 1 : ℕ) : ℝ) / 8 * h_N ^ 2)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex ℝ P)
    (hsub : convexHull ℝ (assembledVerts Pkg S_ball W_g : Set _) ⊆ P)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gauge P u.val ≤
      1 + max (max η_ball ((((d - 1 : ℕ) : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η) := by
  classical
  let m := d - 1
  let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
  have hδ_pack_pos : 0 < δ_pack := by positivity
  set ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)
  by_cases huQ : u ∈ ⋃ k : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)
  · rcases mem_iUnion.mp huQ with ⟨k, hu_k⟩
    rcases (mem_hyperplaneRadialProj_iff (Pkg.hu k) one_pos).mp hu_k with ⟨y, hyQ, hu_eq⟩
    have hgb_pos : 0 < lowerEnvelope (S_ball k) y := by
      have := (abs_le.mp ((hcube_props k).2.2.2.2 y hyQ)).1; linarith [one_le_gnomonicNorm y]
    have hle_P :
        gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ≤ lowerEnvelope (S_ball k) y := by
      rw [← hP.convexHull_eq]
      refine gauge_convexHull_lifted_le_lowerEnvelope
        (fun q hq => by linarith [((hcube_props k).2.2.1 q hq).1])
        (fun q hq => hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩)))))
        ?_ hgb_pos
      rw [(hcube_props k).2.1]
      rcases hyQ with ⟨x, hx, rfl⟩; exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩
    have hu_val : u.val = (gnomonicNorm y)⁻¹ • (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) := by
      rw [← hu_eq]; simp [hyperplaneRadialPoint, norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k)]
    rw [hu_val, gauge_smul_of_nonneg (inv_nonneg.mpr (gnomonicNorm_pos y).le), smul_eq_mul,
      inv_mul_eq_div]
    calc gauge P (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) / gnomonicNorm y
        ≤ lowerEnvelope (S_ball k) y / gnomonicNorm y :=
          div_le_div_of_nonneg_right hle_P (gnomonicNorm_pos y).le
      _ ≤ (gnomonicNorm y + η_ball) / gnomonicNorm y :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp ((hcube_props k).2.2.2.2 y hyQ)).2])
            (gnomonicNorm_pos y).le
      _ = 1 + η_ball / gnomonicNorm y := by rw [add_div, div_self (gnomonicNorm_pos y).ne']
      _ ≤ 1 + η_ball := add_le_add le_rfl (div_le_self hη_ball_pos.le (one_le_gnomonicNorm y))
      _ ≤ 1 + ε_P := by
          linarith [le_max_left η_ball (((m : ℝ) / 8) * h_N ^ 2),
            le_max_left (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)]
  · rcases mem_iUnion.mp (Pkg.hgap_cover huQ) with ⟨g, hug⟩
    have h1 := hW_gauge g P hP (fun w hw => hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩))))) u hug
    exact h1.trans (by
      linarith [le_max_right η_ball (((m : ℝ) / 8) * h_N ^ 2),
        le_max_left (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)])

private lemma upper_bound_polytope_gauge_bounds {d : ℕ} (hd : 2 ≤ d)
    {r δ₀ : ℝ} (hr1 : r ≤ 1 / 2) (hδ₀_pos : 0 < δ₀) {K_shell : ℕ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {θ_A θ_B : ℝ} (hθA : PackingMarginSepA Pkg θ_A) (hθB : PackingMarginSepB Pkg θ_B)
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)} {n_max : ℕ} {I_err : ℝ}
    {η η_ball h_N : ℝ} (hη_nn : 0 ≤ η) (hη_ball_pos : 0 < η_ball) (hhN_pos : 0 < h_N)
    (hsmall : 2 * Pkg.a ^ 2 * η ≤ min (1 / 8) (min (θ_A / 2) (θ_B / 4)) ∧
      η_ball ≤ 1 / 8 ∧
      Real.sqrt (2 * η_ball) ≤ Pkg.a * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) ∧
      η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4 ∧
      ((d - 1 : ℕ) : ℝ) / 8 * h_N ^ 2 ≤ 1 / 8)
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball) :
    let m := d - 1
    let δ_min : ℝ := (3 : ℝ)⁻¹ ^ K_shell * δ₀
    let δ_pack : ℝ := (3 / 4) * δ_min
    let ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)
    ∃ V_all : Finset (EuclideanSpace ℝ (Fin d)),
      V_all.Nonempty ∧
      V_all.card ≤ Pkg.K * n_max +
        ∑ g : Fin Pkg.G, ∏ i : Fin m,
          (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / h_N) + 1) ∧
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε_P) ⊆ convexHull ℝ (V_all : Set _) ∧
      convexHull ℝ (V_all : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε_P) ∧
      (∀ u ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
            (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂ (2 * δ_pack)))) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet,
        1 ≤ gauge (convexHull ℝ (V_all : Set _)) u.val) ∧
      (∀ g : Fin Pkg.G, ∀ u ∈ (Pkg.gapBox g).sphereSet,
        gauge (convexHull ℝ (V_all : Set _)) u.val ≤ 1 + ((m : ℝ) / 8) * h_N ^ 2) ∧
      ∀ (k : Fin Pkg.K) (y : (ℝ ∙ Pkg.u k)ᗮ), y ∈ Pkg.cubeSet k δ_pack →
        |gauge (convexHull ℝ (V_all : Set _)) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) -
            gnomonicNorm y| ≤
          |lowerEnvelope (S_ball k) y - gnomonicNorm y| := by
  classical
  rcases hsmall with ⟨hη_tiny, hη_ball_tiny, hη_ball_sqrt, hη_ball_subg, hhN_tiny⟩
  let m := d - 1
  let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
  set ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)
  have hεP_nn : 0 ≤ ε_P := hη_ball_pos.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hεP_le : ε_P ≤ 1 / 8 :=
    max_le (max_le hη_ball_tiny hhN_tiny) (hη_tiny.trans (min_le_left _ _))
  have hex_W : ∀ g : Fin Pkg.G, ∃ W : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      W.card ≤ ∏ i : Fin m,
        (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / h_N) + 1) ∧
      (∀ w ∈ W, w ∈ (Pkg.gapBox g).sphereSet) ∧
      (∀ P : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ P → (∀ w ∈ W, w.val ∈ P) →
        ∀ u ∈ (Pkg.gapBox g).sphereSet, gauge P u.val ≤ 1 + (m : ℝ) / 8 * h_N ^ 2) := fun g =>
    exists_bernGrid_box_bound (Pkg.gapBox g).hu (Pkg.gapBox g).Φ (Pkg.gapBox g).l (Pkg.gapBox g).r
      (Pkg.gapBox g).hlr hhN_pos
  choose W_g hW_card hW_mem hW_gauge using hex_W
  let V_all := assembledVerts Pkg S_ball W_g
  set P_all : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V_all : Set _)
  have hP_conv : Convex ℝ P_all := convex_convexHull ℝ _
  have hV_ne : V_all.Nonempty := by
    let k0 : Fin Pkg.K := ⟨0, Pkg.hK⟩
    have hS_ne : (S_ball k0).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : Pkg.cubeSet k0 0 = ∅ := by rw [← (hcube_props k0).2.1, hemp]; simp
      have hmem : Pkg.chart k0 0 ∈ Pkg.cubeSet k0 0 := ⟨0, fun _ => ⟨le_rfl, by norm_num⟩, rfl⟩
      rw [h0] at hmem; exact hmem
    obtain ⟨q, hq⟩ := hS_ne
    exact ⟨q.2⁻¹ • (Pkg.u k0 + (q.1 : EuclideanSpace ℝ (Fin d))),
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨k0, Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩)⟩
  have hV_card : V_all.card ≤ Pkg.K * n_max +
      ∑ g : Fin Pkg.G, ∏ i : Fin m,
        (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / h_N) + 1) := by
    have h1 : (Finset.univ.biUnion fun k => (S_ball k).image
        fun q => q.2⁻¹ • (Pkg.u k + (q.1 : EuclideanSpace ℝ (Fin d)))).card ≤ Pkg.K * n_max := by
      calc _ ≤ ∑ k : Fin Pkg.K, ((S_ball k).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin Pkg.K, n_max :=
            Finset.sum_le_sum fun k _ => Finset.card_image_le.trans (hcube_props k).1
        _ = Pkg.K * n_max := by simp
    have h2 : (Finset.univ.biUnion fun g => (W_g g).image Subtype.val).card ≤ ∑ g : Fin Pkg.G,
        ∏ i : Fin m, (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / h_N) + 1) := by
      calc _ ≤ ∑ g : Fin Pkg.G, ((W_g g).image Subtype.val).card := Finset.card_biUnion_le
        _ ≤ ∑ g : Fin Pkg.G, (W_g g).card := Finset.sum_le_sum fun g _ => Finset.card_image_le
        _ ≤ _ := Finset.sum_le_sum fun g _ => hW_card g
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hV_norm := upper_bound_lifted_verts_norm hη_nn Pkg hcube_props (W_g := W_g)
  have hP_outer : P_all ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε_P) :=
    convexHull_min (fun v hv => by
      rw [mem_closedBall_zero_iff]
      exact (hV_norm v hv).1.trans (by
        linarith [le_max_right (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)]))
      (convex_closedBall _ _)
  have hP_inner_inv : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε_P)⁻¹ ⊆ P_all :=
    closedBall_subset_of_gauge_halfspace_le hP_conv
      (V_all.finite_toSet.isCompact_convexHull ℝ).isClosed
      (hV_ne.to_set.mono (subset_convexHull ℝ _)) (inv_pos.mpr (by linarith))
      fun ξ t _ _ hPle => by
        rw [inv_inv]
        exact upper_bound_halfspace_gauge_le hδ₀_pos hη_ball_pos hη_ball_tiny Pkg hcube_props
          hW_gauge (convex_inner_halfspace ξ.val t) hPle ξ
  have hP_inner : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε_P) ⊆ P_all :=
    (closedBall_subset_closedBall (by
      rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε_P)]; nlinarith)).trans hP_inner_inv
  have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P_all :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 (by linarith)) hP_inner)
  have hXA_gauge_ge1 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (u ∈ (⋃ k₂ : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k₂) 1
            (Pkg.cubeSet k₂ 0 \ interior (Pkg.cubeSet k₂ (2 * δ_pack)))) ∪
          ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet) →
      1 ≤ gauge P_all u.val := by
    intro u hu
    have hV_le1 : ∀ v ∈ V_all, ⟪v, u.val⟫ ≤ 1 := fun v hv => by
      by_cases h1 : ‖v‖ ≤ 1
      · calc ⟪v, u.val⟫ ≤ ‖v‖ * ‖u.val‖ := real_inner_le_norm v u.val
          _ ≤ 1 := by rw [mem_sphere_zero_iff_norm.mp u.property, mul_one]; exact h1
      · push Not at h1
        obtain ⟨k, u_v, hv_eq, hu_v⟩ := (hV_norm v hv).2 h1
        have hsep := hθA k u_v hu_v u hu
        have hnv := (hV_norm v hv).1
        have hθA_le : 2 * Pkg.a ^ 2 * η ≤ θ_A / 2 :=
          hη_tiny.trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [hv_eq, inner_smul_left, RCLike.conj_to_real]; nlinarith [norm_nonneg v]
    have hP_le1 : ∀ x ∈ P_all, ⟪x, u.val⟫ ≤ 1 :=
      convexHull_min (fun v hv => hV_le1 v (Finset.mem_coe.mp hv)) (convex_inner_halfspace u.val 1)
    refine le_csInf
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0P)).gauge_set_nonempty ?_
    rintro s ⟨hs_pos, x, hxP, hEq⟩
    have h2 : ⟪s • x, u.val⟫ ≤ s := by
      rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [hP_le1 x hxP]
    dsimp only at hEq
    rw [hEq, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow] at h2
    exact h2
  have hQk_err := upper_bound_cube_gauge_err hd hr1 hδ₀_pos Pkg hθB hη_ball_pos hη_ball_tiny
    hη_tiny hη_ball_sqrt hη_ball_subg hcube_props hW_mem h0P (fun v hv => (hV_norm v hv).1)
    hXA_gauge_ge1
  refine ⟨V_all, hV_ne, hV_card, hP_inner, hP_outer, hXA_gauge_ge1, fun g u hu => ?_, hQk_err⟩
  exact hW_gauge g P_all hP_conv (fun w hw => subset_convexHull ℝ _ (Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩)))) u hu

/-- Upper bound on the spherical-error integral summed over the `Pkg.K` shrunk cube patches. -/
private lemma upper_bound_cubes_integral_le {d K_shell n_max : ℕ} (hd : 2 ≤ d)
    {r δ₀ I_err η η_ball ε_P : ℝ} (hr0 : 0 < r) (hδ₀_pos : 0 < δ₀)
    (hεP_nn : 0 ≤ ε_P) (hεP_le : ε_P ≤ 1 / 8) (hα_lt1 : 2 * ε_P + r ^ 2 < 1)
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball)
    (P_body : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (P_body : Set _))
    (hP_inner : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 - ε_P) ⊆ (P_body : Set _))
    (hP_outer : (P_body : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + ε_P))
    (hQk_err : ∀ (k : Fin Pkg.K) (y : (ℝ ∙ Pkg.u k)ᗮ),
      y ∈ Pkg.cubeSet k ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)) →
        |gauge (P_body : Set _) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) - gnomonicNorm y| ≤
          |lowerEnvelope (S_ball k) y - gnomonicNorm y|) :
    let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
    let σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
      (∑ k : Fin Pkg.K, ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack),
        |(gauge (P_body : Set _) u.val)⁻¹ ^ d - 1| ∂σd) ≤
      (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (Pkg.K : ℝ) * I_err := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  dsimp only
  let m := d - 1
  let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
  have hδ_pack_pos : 0 < δ_pack := by positivity
  set σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
  rw [Finset.mul_sum]
  have hper : ∀ k : Fin Pkg.K,
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack),
          |(gauge (P_body : Set _) u.val)⁻¹ ^ d - 1| ∂σd ≤
        (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * I_err := fun k => by
    have hQk_comp : IsCompact (Pkg.cubeSet k δ_pack) :=
      ((isCompact_unitCube m).of_isClosed_subset (isClosed_innerCube m δ_pack)
        (innerCube_subset_unitCube hδ_pack_pos.le)).image
        ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a)))
    have hgn := volume_closedBall_mul_setIntegral_sphere_eq_gnomonic P_body h0P (Pkg.hu k)
      hQk_comp.isClosed.measurableSet
    simp only [finrank_euclideanSpace_fin] at hgn
    rw [show volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack),
          |(gauge (P_body : Set _) u.val)⁻¹ ^ d - 1| ∂σd = _ from hgn, ← integral_const_mul]
    have hpt : ∀ y ∈ Pkg.cubeSet k δ_pack,
        (1 / (d : ℝ)) * |(gauge (P_body : Set _) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))))⁻¹ ^ d -
            (gnomonicNorm y)⁻¹ ^ d| ≤
          (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) *
            |lowerEnvelope (S_ball k) y - gnomonicNorm y| := fun y hy => by
      have hy_r : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ r := by
        rcases hy with ⟨x, hx, rfl⟩
        exact mem_closedBall_zero_iff.mp
          (Pkg.hball k ⟨x, innerCube_subset_unitCube hδ_pack_pos.le hx, rfl⟩)
      have hIcc := gnomonicGauge_mem_Icc_of_sandwiched hεP_nn (by linarith) hr0.le hP_inner
        hP_outer (Pkg.hu k) hy_r
      have hlin := (inv_pow_sub_inv_pow_bounds (by omega : 1 ≤ d) (by positivity) hα_lt1
        hIcc.1 hIcc.2).2
      exact hlin.trans (mul_le_mul_of_nonneg_left (hQk_err k y hy) (by positivity))
    have hint_lhs : IntegrableOn (fun y : (ℝ ∙ Pkg.u k)ᗮ =>
          (1 / (d : ℝ)) *
            |(gauge (P_body : Set _) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))))⁻¹ ^ d -
              (gnomonicNorm y)⁻¹ ^ d|) (Pkg.cubeSet k δ_pack) := by
      have hadd : Continuous fun y : (ℝ ∙ Pkg.u k)ᗮ =>
          Pkg.u k + (y : EuclideanSpace ℝ (Fin d)) := continuous_const.add continuous_subtypeVal
      have hpos : ∀ y : (ℝ ∙ Pkg.u k)ᗮ,
          gauge (P_body : Set _) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))) ≠ 0 := fun y => by
        have h1 := gauge_pos_of_mem_sphere P_body h0P
          (hyperplaneRadialPoint (Pkg.hu k) one_pos y).property
        simp only [hyperplaneRadialPoint, one_smul,
          norm_add_orthogonal_eq_gnomonicNorm (Pkg.hu k),
          gauge_smul_of_nonneg (inv_nonneg.mpr (gnomonicNorm_pos y).le), smul_eq_mul] at h1
        exact (pos_of_mul_pos_right h1 (inv_nonneg.mpr (gnomonicNorm_pos y).le)).ne'
      exact (continuous_const.mul ((((continuous_gauge_of_zero_mem_interior P_body h0P).comp
        hadd).inv₀ hpos).pow d |>.sub ((continuous_gnomonicNorm.inv₀ fun y =>
          (gnomonicNorm_pos y).ne').pow d)).abs).continuousOn.integrableOn_compact hQk_comp
    have hint_rhs : IntegrableOn (fun y : (ℝ ∙ Pkg.u k)ᗮ =>
          |lowerEnvelope (S_ball k) y - gnomonicNorm y|) (Pkg.cubeSet k 0) := by
      have hP_int : (interior (convexHull ℝ (Prod.fst ''
          (S_ball k : Set ((ℝ ∙ Pkg.u k)ᗮ × ℝ))))).Nonempty :=
        (hcube_props k).2.1 ▸ interior_cubeSet_zero_nonempty Pkg k
      obtain ⟨nb, pb, bb, hrb, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope hP_int
      have hC0_comp : IsCompact (Pkg.cubeSet k 0) := by
        have hC0 : Pkg.cubeSet k 0 = Pkg.chart k '' unitCube m := by
          simp only [SphereCubePacking.cubeSet, innerCube, sub_zero, unitCube]; rfl
        rw [hC0]
        exact (isCompact_unitCube m).image
          ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a)))
      exact (((continuous_piecewiseAffineMax pb bb).sub continuous_gnomonicNorm).abs
        |>.continuousOn
        |>.congr fun y hy => by
          change |lowerEnvelope (S_ball k) y - gnomonicNorm y| =
            |piecewiseAffineMax pb bb y - gnomonicNorm y|
          rw [hrb y ((hcube_props k).2.1.symm ▸ hy)]).integrableOn_compact hC0_comp
    have hQ_sub_C : Pkg.cubeSet k δ_pack ⊆ Pkg.cubeSet k 0 := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, innerCube_mono hδ_pack_pos.le hx, rfl⟩
    calc ∫ y in Pkg.cubeSet k δ_pack, (1 / (d : ℝ)) *
            |(gauge (P_body : Set _) (Pkg.u k + (y : EuclideanSpace ℝ (Fin d))))⁻¹ ^ d -
              (gnomonicNorm y)⁻¹ ^ d|
        ≤ ∫ y in Pkg.cubeSet k δ_pack, (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) *
            |lowerEnvelope (S_ball k) y - gnomonicNorm y| :=
          setIntegral_mono_on hint_lhs ((hint_rhs.mono_set hQ_sub_C).const_mul _)
            hQk_comp.isClosed.measurableSet hpt
      _ = (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) *
            ∫ y in Pkg.cubeSet k δ_pack, |lowerEnvelope (S_ball k) y - gnomonicNorm y| :=
          integral_const_mul _ _
      _ ≤ (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) *
            ∫ y in Pkg.cubeSet k 0, |lowerEnvelope (S_ball k) y - gnomonicNorm y| :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_rhs
            (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hQ_sub_C)) (by positivity)
      _ ≤ (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * I_err :=
          mul_le_mul_of_nonneg_left (hcube_props k).2.2.2.1 (by positivity)
  calc ∑ k : Fin Pkg.K, volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ u in hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack),
            |(gauge (P_body : Set _) u.val)⁻¹ ^ d - 1| ∂σd
      ≤ ∑ _k : Fin Pkg.K, ((1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * I_err) :=
        Finset.sum_le_sum fun k _ => hper k
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Upper bound on the spherical-error integral over the gap complement `U_Qᶜ`. -/
private lemma upper_bound_gap_integral_le {d : ℕ} (hd : 2 ≤ d)
    {r δ_pack ε_P h_N : ℝ} (hεP_nn : 0 ≤ ε_P) (hεP_le : ε_P ≤ 1 / 8)
    (hhN_le_εP : (((d - 1 : ℕ) : ℝ) / 8) * h_N ^ 2 ≤ ε_P)
    (Pkg : SphereCubePacking d r δ_pack)
    (P_all : Set (EuclideanSpace ℝ (Fin d)))
    (hf_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      |(gauge P_all u.val)⁻¹ ^ d - 1|) (sphereProb (volume : Measure _)))
    (hUQ_meas : MeasurableSet (⋃ k : Fin Pkg.K,
      hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)))
    (hgap_ge1 : ∀ u ∈ ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet, 1 ≤ gauge P_all u.val)
    (hgap_gauge : ∀ g : Fin Pkg.G, ∀ u ∈ (Pkg.gapBox g).sphereSet,
      gauge P_all u.val ≤ 1 + (((d - 1 : ℕ) : ℝ) / 8) * h_N ^ 2) :
    let m := d - 1
    let σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
    let U_Q := ⋃ k : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
      ∫ u in U_Qᶜ, |(gauge P_all u.val)⁻¹ ^ d - 1| ∂σd ≤
      (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2) *
        ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  dsimp only
  let m := d - 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set U_Q := ⋃ k : Fin Pkg.K, hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)
  have h1e_pos : 0 < 1 - ε_P := by linarith
  have hpt_G : ∀ u ∈ U_Qᶜ,
      |(gauge P_all u.val)⁻¹ ^ d - 1| ≤
        (d : ℝ) * (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2) := fun u hu => by
    have huG : u ∈ ⋃ g : Fin Pkg.G, (Pkg.gapBox g).sphereSet := Pkg.hgap_cover hu
    have hge1 : 1 ≤ gauge P_all u.val := hgap_ge1 u huG
    rcases mem_iUnion.mp huG with ⟨g, hug⟩
    have hle_g : gauge P_all u.val ≤ 1 + (m : ℝ) / 8 * h_N ^ 2 := hgap_gauge g u hug
    have hlin := (inv_pow_sub_inv_pow_bounds (a := gauge P_all u.val) (b := 1)
      (by omega : 1 ≤ d) hεP_nn (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).2
    rw [inv_one, one_pow, abs_of_nonneg (sub_nonneg.mpr hge1)] at hlin
    have hmul := mul_le_mul_of_nonneg_left hlin hd_pos.le
    rw [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul] at hmul
    calc |(gauge P_all u.val)⁻¹ ^ d - 1|
        ≤ (d : ℝ) * ((1 - ε_P)⁻¹ ^ (d + 1) * (gauge P_all u.val - 1)) := hmul
      _ ≤ (d : ℝ) * ((1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            hd_pos.le
      _ = _ := by ring
  have h1 := setIntegral_mono_on hf_int.integrableOn
    (integrableOn_const (C := (d : ℝ) * (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2))
      (measure_ne_top _ _)) hUQ_meas.compl hpt_G
  rw [setIntegral_const, smul_eq_mul] at h1
  have hvol_G : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * σd.real U_Qᶜ ≤
      (1 / (d : ℝ)) * ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol := by
    have hsub_m : σd U_Qᶜ ≤ ∑ g : Fin Pkg.G, σd (Pkg.gapBox g).sphereSet :=
      (measure_mono Pkg.hgap_cover).trans (measure_iUnion_fintype_le _ _)
    have hper_g : ∀ g : Fin Pkg.G,
        volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * σd (Pkg.gapBox g).sphereSet ≤
          ENNReal.ofReal ((1 / (d : ℝ)) * (Pkg.gapBox g).boxVol) := fun g => by
      have hbox_comp : IsCompact (Pkg.gapBox g).tangentSet :=
        (isCompact_axisBox _ _).image (Pkg.gapBox g).Φ.continuous
      have hjac := volume_closedBall_mul_sphereProb_hyperplaneRadialProj (Pkg.gapBox g).hu one_pos
        hbox_comp.isClosed.measurableSet
      rw [finrank_euclideanSpace_fin] at hjac
      change volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        σd (Pkg.gapBox g).sphereSet = _ at hjac
      rw [hjac, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right ?_ _
      have hle1 : ∫⁻ y in (Pkg.gapBox g).tangentSet,
          ENNReal.ofReal (((1 : ℝ) ^ 2 + ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^
            (-(d : ℝ) / 2)) ≤ volume (Pkg.gapBox g).tangentSet := by
        calc _ ≤ ∫⁻ _y in (Pkg.gapBox g).tangentSet, (1 : ℝ≥0∞) :=
              setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun y _ => by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
                  (by linarith [sq_nonneg ‖(y : EuclideanSpace ℝ (Fin d))‖]) (by linarith)))
          _ = volume (Pkg.gapBox g).tangentSet := by simp
      refine hle1.trans_eq ?_
      have hpre : (Pkg.gapBox g).Φ ⁻¹' (Pkg.gapBox g).tangentSet =
          axisBox (Pkg.gapBox g).l (Pkg.gapBox g).r := by
        ext x; simp only [mem_preimage, SphereGapBox.tangentSet, mem_image]
        exact ⟨fun ⟨x', hx', hEq⟩ => (Pkg.gapBox g).Φ.injective hEq ▸ hx',
          fun hx => ⟨x, hx, rfl⟩⟩
      rw [← (Pkg.gapBox g).Φ.measurePreserving.measure_preimage
          hbox_comp.isClosed.measurableSet.nullMeasurableSet, hpre,
        volume_axisBox fun i => ((Pkg.gapBox g).hlr i).le]; rfl
    have hbox_nn : ∀ g : Fin Pkg.G, 0 ≤ (Pkg.gapBox g).boxVol := fun g =>
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Pkg.gapBox g).hlr i).le
    have htot : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * σd U_Qᶜ ≤
        ENNReal.ofReal ((1 / (d : ℝ)) * ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol) := by
      calc volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * σd U_Qᶜ
          ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
              ∑ g : Fin Pkg.G, σd (Pkg.gapBox g).sphereSet := mul_le_mul_right hsub_m _
        _ = ∑ g : Fin Pkg.G, volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
              σd (Pkg.gapBox g).sphereSet := Finset.mul_sum _ _ _
        _ ≤ ∑ g : Fin Pkg.G, ENNReal.ofReal ((1 / (d : ℝ)) * (Pkg.gapBox g).boxVol) :=
            Finset.sum_le_sum fun g _ => hper_g g
        _ = ENNReal.ofReal ((1 / (d : ℝ)) * ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol) := by
            rw [Finset.mul_sum,
              ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (by positivity) (hbox_nn g)]
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun g _ => hbox_nn g))] at htoR
    exact htoR
  calc volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ u in U_Qᶜ, |(gauge P_all u.val)⁻¹ ^ d - 1| ∂σd
      ≤ volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (σd.real U_Qᶜ * ((d : ℝ) * (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    _ = (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * σd.real U_Qᶜ) *
          ((d : ℝ) * (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2)) := by ring
    _ ≤ ((1 / (d : ℝ)) * ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol) *
          ((d : ℝ) * (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2)) :=
        mul_le_mul_of_nonneg_right hvol_G (by positivity)
    _ = (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2) *
          ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol := by field_simp [hd_pos.ne']

public section

/-- Assemble a global ball-approximating polytope `conv V_all` from lifted cube vertex sets
`S_ball k` (coming from `upper_bound_cube_props`) and Bern-grid gap vertices on `Pkg.gapBox`. -/
lemma upper_bound_from_cube_sets {d : ℕ} (hd : 2 ≤ d)
    {r δ₀ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hδ₀_pos : 0 < δ₀)
    {K_shell : ℕ}
    (Pkg : SphereCubePacking d r ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    {θ_A θ_B : ℝ}
    (hθA : PackingMarginSepA Pkg θ_A) (hθB : PackingMarginSepB Pkg θ_B)
    {S_ball : (k : Fin Pkg.K) → Finset ((ℝ ∙ Pkg.u k)ᗮ × ℝ)}
    {n_max : ℕ} {I_err : ℝ}
    {η η_ball h_N : ℝ} (hη_nn : 0 ≤ η) (hη_ball_pos : 0 < η_ball) (hhN_pos : 0 < h_N)
    (hη_tiny : 2 * Pkg.a ^ 2 * η ≤ min (1 / 8) (min (θ_A / 2) (θ_B / 4)))
    (hη_ball_tiny : η_ball ≤ 1 / 8)
    (hη_ball_sqrt : Real.sqrt (2 * η_ball) ≤ Pkg.a * ((3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)))
    (hη_ball_subg : η_ball + 4 * Real.sqrt (2 * η_ball) ≤ θ_B / 4)
    (hhN_tiny : ((d - 1 : ℕ) : ℝ) / 8 * h_N ^ 2 ≤ 1 / 8)
    (hcube_props : UpperBoundCubeProps Pkg S_ball n_max I_err η η_ball) :
    let m := d - 1
    let ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)
    ∃ V_all : Finset (EuclideanSpace ℝ (Fin d)),
      V_all.Nonempty ∧
      V_all.card ≤ Pkg.K * n_max +
        ∑ g : Fin Pkg.G, ∏ i : Fin m,
          (Nat.ceil (((Pkg.gapBox g).r i - (Pkg.gapBox g).l i) / h_N) + 1) ∧
      volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (convexHull ℝ (V_all : Set (EuclideanSpace ℝ (Fin d))))) ≤
        (1 - (2 * ε_P + r ^ 2))⁻¹ ^ (d + 1) * (Pkg.K : ℝ) * I_err +
        (1 - ε_P)⁻¹ ^ (d + 1) * (((m : ℝ) / 8) * h_N ^ 2) *
          ∑ g : Fin Pkg.G, (Pkg.gapBox g).boxVol := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  let m := d - 1
  let δ_pack : ℝ := (3 / 4) * ((3 : ℝ)⁻¹ ^ K_shell * δ₀)
  have hδ_pack_pos : 0 < δ_pack := by positivity
  set ε_P : ℝ := max (max η_ball (((m : ℝ) / 8) * h_N ^ 2)) (2 * Pkg.a ^ 2 * η)
  have hεP_nn : 0 ≤ ε_P := hη_ball_pos.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hεP_le : ε_P ≤ 1 / 8 :=
    max_le (max_le hη_ball_tiny hhN_tiny) (hη_tiny.trans (min_le_left _ _))
  have hα_lt1 : 2 * ε_P + r ^ 2 < 1 := by nlinarith
  obtain ⟨V_all, hV_ne, hV_card, hP_inner, hP_outer, hXA_gauge_ge1, hgap_gauge, hQk_err⟩ :=
    upper_bound_polytope_gauge_bounds hd hr1 hδ₀_pos Pkg hθA hθB hη_nn hη_ball_pos hhN_pos
      ⟨hη_tiny, hη_ball_tiny, hη_ball_sqrt, hη_ball_subg, hhN_tiny⟩ hcube_props
  set P_all : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (V_all : Set _)
  have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P_all :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 (by linarith)) hP_inner)
  let P_body : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
    { carrier := P_all, convex' := convex_convexHull ℝ _,
      isCompact' := V_all.finite_toSet.isCompact_convexHull ℝ,
      nonempty' := hV_ne.to_set.mono (subset_convexHull ℝ _) }
  have hvol_eq := volume_real_symmDiff_closedBall_eq_integral P_body h0P one_pos
  rw [symmDiff_comm] at hvol_eq
  simp only [one_pow, finrank_euclideanSpace_fin] at hvol_eq
  set σd := sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set f_sph : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun u => |(gauge P_all u.val)⁻¹ ^ d - 1|
  have hf_cont : Continuous f_sph :=
    ((((continuous_gauge_of_zero_mem_interior P_body h0P).comp continuous_subtypeVal).inv₀
      fun u => (gauge_pos_of_mem_sphere P_body h0P u.property).ne').pow d
      |>.sub continuous_const).abs
  have hf_int : Integrable f_sph σd :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let SQ : Fin Pkg.K → Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun k =>
    hyperplaneRadialProj (Pkg.u k) 1 (Pkg.cubeSet k δ_pack)
  have hSQ_meas : ∀ k, MeasurableSet (SQ k) := fun k =>
    (isCompact_hyperplaneRadialProj (Pkg.hu k)
      (((isCompact_unitCube m).of_isClosed_subset (isClosed_innerCube m δ_pack)
        (innerCube_subset_unitCube hδ_pack_pos.le)).image
        ((Pkg.Φ k).continuous.comp (continuous_const.add (continuous_const_smul Pkg.a)))))
      |>.isClosed.measurableSet
  have hSQ_disj : Pairwise (Function.onFun Disjoint SQ) := fun k₁ k₂ hne =>
    (Pkg.hshrunk_disj k₁ k₂ hne).mono_right (by
      rintro u ⟨t, ht, y, ⟨x, hx, rfl⟩, heq⟩
      exact ⟨t, ht, Pkg.chart k₂ x, ⟨x, innerCube_subset_unitCube hδ_pack_pos.le hx, rfl⟩, heq⟩)
  set U_Q := ⋃ k : Fin Pkg.K, SQ k
  have hUQ_meas : MeasurableSet U_Q := MeasurableSet.iUnion hSQ_meas
  have hsplit_sph : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f_sph u ∂σd =
      (∑ k : Fin Pkg.K, ∫ u in SQ k, f_sph u ∂σd) + ∫ u in U_Qᶜ, f_sph u ∂σd := by
    rw [← setIntegral_univ, ← union_compl_self U_Q,
      setIntegral_union disjoint_compl_right hUQ_meas.compl hf_int.integrableOn hf_int.integrableOn,
      integral_iUnion hSQ_meas hSQ_disj hf_int.integrableOn, tsum_fintype]
  have hsum_Q := upper_bound_cubes_integral_le hd hr0 hδ₀_pos hεP_nn hεP_le hα_lt1 Pkg
    hcube_props P_body h0P hP_inner hP_outer hQk_err
  have hgap_int := upper_bound_gap_integral_le hd hεP_nn hεP_le
    ((le_max_right η_ball _).trans (le_max_left _ _)) Pkg P_all hf_int hUQ_meas
    (fun u hu => hXA_gauge_ge1 u (Or.inr hu)) hgap_gauge
  refine ⟨V_all, hV_ne, hV_card, ?_⟩
  change volume.real (symmDiff (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (P_body : Set _)) ≤ _
  rw [hvol_eq]
  change volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * ∫ u, f_sph u ∂σd ≤ _
  rw [hsplit_sph, mul_add]
  exact add_le_add hsum_Q hgap_int

end

end ConvexGeom
