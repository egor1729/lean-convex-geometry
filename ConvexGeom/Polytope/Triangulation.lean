/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.Polyhedral

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Recursive Pulling Triangulations of Polytopes and Polyhedral Subdivisions

This module implements recursive vertex-ordered pulling triangulations (De Loera–Rambau–Santos,
§4.3.2) for arbitrary-dimensional polytopes, their boundaries, and face-to-face polyhedral
subdivisions.

## Main definitions

* `ConvexGeom.pullTriang`: recursive vertex-ordered pulling triangulation of `convexHull ℝ V`.
* `ConvexGeom.boundaryPullTriang`: conforming `(d - 1)`-simplicial boundary triangulation.
* `ConvexGeom.subdivisionPullTriang`: conforming triangulation of a face-to-face polyhedral
  subdivision.

## Main statements

* `ConvexGeom.pullTriang_subset_vertices`, `ConvexGeom.pullTriang_affineIndependent`,
  `ConvexGeom.pullTriang_card`, `ConvexGeom.pullTriang_iUnion_eq`,
  `ConvexGeom.pullTriang_inter_eq`, `ConvexGeom.pullTriang_hereditary`,
  `ConvexGeom.pullTriang_pairwise_aedisjoint`,
  `ConvexGeom.volume_convexHull_eq_sum_pullTriang`: pulling triangulation of any polytope.
* `ConvexGeom.subdivisionPullTriang_iUnion_eq`, `ConvexGeom.subdivisionPullTriang_inter_eq`,
  `ConvexGeom.boundaryPullTriang_iUnion_eq`, `ConvexGeom.boundaryPullTriang_inter_eq`:
  conforming triangulation of face-to-face polyhedral subdivisions and polytope boundaries.

## References

* [J. A. De Loera, J. Rambau, and F. Santos, *Triangulations*][deloera2010], §4.3.2.
-/

open MeasureTheory Set Finset
open scoped RealInnerProductSpace ENNReal

namespace ConvexGeom

public section

/-! ### Recursive Pulling Triangulations -/

section PullingTriangulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Deterministic `rank`-minimizing element of a nonempty finset `V`. -/
private noncomputable def minVertex (rank : E → ℕ) (V : Finset E) (hV : V.Nonempty) : E :=
  (V.exists_min_image rank hV).choose

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma minVertex_mem (rank : E → ℕ) (V : Finset E) (hV : V.Nonempty) :
    minVertex rank V hV ∈ V := (V.exists_min_image rank hV).choose_spec.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma minVertex_le (rank : E → ℕ) (V : Finset E) (hV : V.Nonempty) {v : E} (hv : v ∈ V) :
    rank (minVertex rank V hV) ≤ rank v := (V.exists_min_image rank hV).choose_spec.2 v hv

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma minVertex_eq_of_injOn {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hinj : Set.InjOn rank (V : Set E)) {v : E} (hv : v ∈ V)
    (hle : ∀ w ∈ V, rank v ≤ rank w) : minVertex rank V hV = v :=
  hinj (minVertex_mem rank V hV) hv
    (le_antisymm (minVertex_le rank V hV hv) (hle _ (minVertex_mem rank V hV)))

/-- **Recursive Pulling Triangulation (De Loera–Rambau–Santos, §4.3.2):**
given a vertex priority `rank : E → ℕ` and a finite point set `V : Finset E`, `pullTriang rank V`
recursively pulls the `rank`-minimum vertex `v₀` of `conv(V)` and joins it to the pulling
triangulations of all facets of `conv(V)` not containing `v₀`. -/
noncomputable def pullTriang (rank : E → ℕ) (V : Finset E) : Finset (Finset E) := by
  classical
  if hne : V.Nonempty then
    if hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) then
      let Vext := polytopeVertices V
      let v₀ := minVertex rank Vext (polytopeVertices_nonempty_iff.mpr hne)
      exact (((polytopeFacets V).filter (fun F => v₀ ∉ F)).attach).biUnion fun F =>
        (pullTriang rank F.val).image (insert v₀)
    else
      exact {polytopeVertices V}
  else
    exact ∅
termination_by Module.finrank ℝ (vectorSpan ℝ (V : Set E))
decreasing_by
  classical
  have hmem : F.val ∈ polytopeFacets V := (Finset.mem_filter.mp F.property).1
  have hcod := (polytopeFacets_spec hne hmem).2.2.2.2
  omega

omit [FiniteDimensional ℝ E] in
/-- Helper: for an affinely independent finset `σ` and any `α, β ⊆ σ`,
`convexHull ℝ α ∩ convexHull ℝ β = convexHull ℝ (α ∩ β)`. -/
private lemma convexHull_inter_eq_of_affineIndependent [DecidableEq E] {σ α β : Finset E}
    (hind : AffineIndependent ℝ ((↑) : σ → E)) (hα : α ⊆ σ) (hβ : β ⊆ σ) :
    convexHull ℝ (α : Set E) ∩ convexHull ℝ (β : Set E) =
      convexHull ℝ ((α ∩ β : Finset E) : Set E) := by
  classical
  apply Set.Subset.antisymm _ (Set.subset_inter
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  rintro x ⟨hxα, hxβ⟩
  rw [Finset.convexHull_eq] at hxα hxβ
  rcases hxα with ⟨w₁, hw₁0, hw₁1, hcm₁⟩
  rcases hxβ with ⟨w₂, hw₂0, hw₂1, hcm₂⟩
  let f₁ : σ → ℝ := fun v => if v.val ∈ α then w₁ v.val else 0
  let f₂ : σ → ℝ := fun v => if v.val ∈ β then w₂ v.val else 0
  have hf₁1 : ∑ v : σ, f₁ v = 1 := by
    dsimp only [f₁]
    rw [Finset.univ_eq_attach, Finset.sum_attach σ (fun v => if v ∈ α then w₁ v else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hα, hw₁1]
  have hf₂1 : ∑ v : σ, f₂ v = 1 := by
    dsimp only [f₂]
    rw [Finset.univ_eq_attach, Finset.sum_attach σ (fun v => if v ∈ β then w₂ v else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hβ, hw₂1]
  have hcomb₁ : ∑ v : σ, f₁ v • (v : E) = x := by
    dsimp only [f₁]
    rw [← hcm₁, α.centerMass_eq_of_sum_1 id hw₁1, Finset.univ_eq_attach,
      Finset.sum_attach σ (fun v => (if v ∈ α then w₁ v else 0) • v)]
    rw [← Finset.sum_subset hα (fun v _ hv => by simp [hv])]
    refine Finset.sum_congr rfl fun v hv => by simp [hv]
  have hcomb₂ : ∑ v : σ, f₂ v • (v : E) = x := by
    dsimp only [f₂]
    rw [← hcm₂, β.centerMass_eq_of_sum_1 id hw₂1, Finset.univ_eq_attach,
      Finset.sum_attach σ (fun v => (if v ∈ β then w₂ v else 0) • v)]
    rw [← Finset.sum_subset hβ (fun v _ hv => by simp [hv])]
    refine Finset.sum_congr rfl fun v hv => by simp [hv]
  have hf_sum0 : ∑ v : σ, (f₁ v - f₂ v) = 0 := by
    rw [Finset.sum_sub_distrib, hf₁1, hf₂1, sub_self]
  have hf_lin0 : ∑ v : σ, (f₁ v - f₂ v) • (v : E) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcomb₁, hcomb₂, sub_self]
  have hf_eq : ∀ v : σ, f₁ v = f₂ v := fun v =>
    sub_eq_zero.mp (affineIndependent_iff.mp hind Finset.univ (fun u => f₁ u - f₂ u)
      hf_sum0 hf_lin0 v (Finset.mem_univ v))
  have hw₁_zero : ∀ v ∈ α, v ∉ β → w₁ v = 0 := fun v hvα hvβ => by
    have := hf_eq ⟨v, hα hvα⟩
    simpa [f₁, f₂, hvα, hvβ] using this
  rw [Finset.convexHull_eq]
  refine ⟨w₁, fun v hv => hw₁0 v (Finset.mem_inter.mp hv).1, ?_, ?_⟩
  · rw [← hw₁1]
    exact Finset.sum_subset Finset.inter_subset_left fun v hvα hnot =>
      hw₁_zero v hvα (fun hvβ => hnot (Finset.mem_inter.mpr ⟨hvα, hvβ⟩))
  · have hsum_ab : ∑ v ∈ α ∩ β, w₁ v = 1 := by
      rw [← hw₁1]
      exact Finset.sum_subset Finset.inter_subset_left fun v hvα hnot =>
        hw₁_zero v hvα (fun hvβ => hnot (Finset.mem_inter.mpr ⟨hvα, hvβ⟩))
    rw [(α ∩ β).centerMass_eq_of_sum_1 id hsum_ab, ← hcm₁, α.centerMass_eq_of_sum_1 id hw₁1]
    exact Finset.sum_subset Finset.inter_subset_left fun v hvα hnot => by
      simp [hw₁_zero v hvα (fun hvβ => hnot (Finset.mem_inter.mpr ⟨hvα, hvβ⟩))]

omit [FiniteDimensional ℝ E] in
/-- Helper: adding a point `v₀` outside a supporting hyperplane containing an affinely independent
set `τ` yields an affinely independent set `insert v₀ τ`. -/
private lemma affineIndependent_insert_of_hyperplane [DecidableEq E] {τ : Finset E}
    (hind : AffineIndependent ℝ ((↑) : τ → E)) {v₀ c u : E}
    (hτ : ∀ v ∈ τ, ⟪v - c, u⟫ = 1) (hv₀ : ⟪v₀ - c, u⟫ ≠ 1) :
    AffineIndependent ℝ (Subtype.val : ↥(insert v₀ τ : Finset E) → E) := by
  classical
  have hv₀_not : v₀ ∉ τ := fun h => hv₀ (hτ v₀ h)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨v₀, Finset.mem_insert_self v₀ τ⟩]
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  -- Any linear combination of `(v - v₀)` for `v ∈ τ` with `∑ g v • (v - v₀) = 0` must be `0`.
  have hsum_g : ∑ i : {x : (insert v₀ τ : Finset E) // x ≠ ⟨v₀, Finset.mem_insert_self v₀ τ⟩},
      g i = 0 := by
    have hinner := congrArg (fun z => ⟪z, u⟫) hsum
    rw [inner_zero_left, sum_inner] at hinner
    have hterm : ∀ i : {x : (insert v₀ τ : Finset E) // x ≠ ⟨v₀, Finset.mem_insert_self v₀ τ⟩},
        ⟪g i • ((i.val : E) -ᵥ v₀), u⟫ = g i * (1 - ⟪v₀ - c, u⟫) := fun i => by
      have hiτ : i.val.val ∈ τ := by
        rcases Finset.mem_insert.mp i.val.property with h | h
        · exact absurd (Subtype.ext h) i.property
        · exact h
      rw [vsub_eq_sub, inner_smul_left, RCLike.conj_to_real,
        show i.val.val - v₀ = (i.val.val - c) - (v₀ - c) by abel, inner_sub_left, hτ i.val.val hiτ]
    simp_rw [hterm, ← Finset.sum_mul] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (sub_ne_zero.mpr hv₀.symm)
  -- Express as an affine combination on `τ` equal to `0` (`weightedVSub = 0`).
  let e : τ ≃ {x : (insert v₀ τ : Finset E) // x ≠ ⟨v₀, Finset.mem_insert_self v₀ τ⟩} :=
    { toFun := fun v => ⟨⟨v.val, Finset.mem_insert_of_mem v.property⟩,
        fun h => hv₀_not (by have h1 : v.val = v₀ := congrArg Subtype.val h; exact h1 ▸ v.property)⟩
      invFun := fun i => ⟨i.val.val, (Finset.mem_insert.mp i.val.property).resolve_left
        (fun h => i.property (Subtype.ext h))⟩
      left_inv := fun v => rfl
      right_inv := fun i => rfl }
  let w : τ → ℝ := fun v => g (e v)
  have hw_sum : ∑ v : τ, w v = 0 := by
    simpa [w] using (Equiv.sum_comp e g).trans hsum_g
  have hw_lin : ∑ v : τ, w v • (v : E) = 0 := by
    have h1 : ∑ v : τ, w v • ((v : E) - v₀) = 0 := by
      have heq := Equiv.sum_comp e (fun i => g i • ((i.val : E) -ᵥ v₀))
      simpa [w, e, vsub_eq_sub] using heq.trans hsum
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, zero_smul,
      sub_zero] at h1
    exact h1
  have hw0 := affineIndependent_iff.mp hind Finset.univ w hw_sum hw_lin
  intro i
  have := hw0 (e.symm i) (Finset.mem_univ _)
  simpa [w] using this

omit [FiniteDimensional ℝ E] in
/-- The intersection of two extreme subsets of `A` is extreme in the first. -/
private lemma isExtreme_inter_left {A B C : Set E}
    (hAB : IsExtreme ℝ A B) (hAC : IsExtreme ℝ A C) : IsExtreme ℝ B (B ∩ C) :=
  ⟨inter_subset_left, fun _ ha _ hb _ hz hseg =>
    ⟨ha, hAC.left_mem_of_mem_openSegment (hAB.subset ha) (hAB.subset hb) hz.2 hseg⟩⟩

/-- Vertices of `convexHull ℝ V` lying in `G`. -/
@[expose]
noncomputable def faceVertices (V : Finset E) (G : Set E) : Finset E := by
  classical exact (polytopeVertices V).filter (· ∈ G)

omit [FiniteDimensional ℝ E] in
lemma mem_faceVertices {V : Finset E} {G : Set E} {v : E} :
    v ∈ faceVertices V G ↔ v ∈ polytopeVertices V ∧ v ∈ G := by
  classical simp [faceVertices]

/-- **Unified Pulling Triangulation Specification (proved by strong induction on `dim P`):**
for any `V : Finset E` and `rank : E → ℕ` injective on `polytopeVertices V`:
1. Every `σ ∈ pullTriang rank V` satisfies `σ ⊆ polytopeVertices V`, is affinely independent,
   and (when `V.Nonempty`) has cardinality `finrank (vectorSpan V) + 1`.
2. `⋃ σ ∈ pullTriang rank V, convexHull ℝ σ = convexHull ℝ V`.
3. For all `σ₁, σ₂ ∈ pullTriang rank V`, `conv σ₁ ∩ conv σ₂ = conv (σ₁ ∩ σ₂)`.
4. **Hereditary face restriction:** for every nonempty convex extreme subset `G` of `conv V`,
   letting `VG := (polytopeVertices V).filter (· ∈ G)`, a finset `α` is a face of some simplex in
   `pullTriang rank V` with `(α : Set E) ⊆ G` iff `α` is a face of some simplex in
   `pullTriang rank VG`. -/
private theorem pullTriang_spec_aux :
    ∀ k : ℕ, ∀ (V : Finset E) (rank : E → ℕ),
      Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = k →
      Set.InjOn rank (polytopeVertices V : Set E) →
      (∀ σ ∈ pullTriang rank V,
        σ ⊆ polytopeVertices V ∧
        AffineIndependent ℝ ((↑) : σ → E) ∧
        (V.Nonempty → σ.card = k + 1)) ∧
      ((⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E)) ∧
      (∀ σ₁ ∈ pullTriang rank V, ∀ σ₂ ∈ pullTriang rank V,
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
          convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) ∧
      (∀ (G : Set E), G.Nonempty → Convex ℝ G →
        IsExtreme ℝ (convexHull ℝ (V : Set E)) G →
        ∀ α : Finset E,
          ((∃ σ ∈ pullTriang rank V, α ⊆ σ) ∧ (α : Set E) ⊆ G) ↔
            ∃ τ ∈ pullTriang rank (faceVertices V G), α ⊆ τ) := by
  classical
  have hface_def : ∀ (W : Finset E) (S : Set E),
      faceVertices W S = (polytopeVertices W).filter (· ∈ S) := fun W S => by
    ext x; simp [mem_faceVertices]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V rank hk hinj
    -- First handle empty `V`.
    rcases V.eq_empty_or_nonempty with rfl | hV
    · have hpt : pullTriang rank (∅ : Finset E) = ∅ := by rw [pullTriang]; simp
      rw [hpt]
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro G ⟨g, hg⟩ _ hGext
      exact absurd (hGext.subset hg) (by simp)
    -- Next handle 0-dimensional nonempty `V` (`k = 0`).
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hpt : pullTriang rank V = {polytopeVertices V} := by
        rw [pullTriang]; simp [hV, hk]
      have hVext_ne := polytopeVertices_nonempty_iff.mpr hV
      obtain ⟨v₀, hv₀⟩ := hVext_ne
      have hVext_eq : polytopeVertices V = {v₀} := by
        have hbot : vectorSpan ℝ (polytopeVertices V : Set E) = ⊥ := by
          rw [vectorSpan_polytopeVertices]; exact Submodule.finrank_eq_zero.mp hk
        ext v; simp only [Finset.mem_singleton]
        refine ⟨fun hv => ?_, fun h => h ▸ hv₀⟩
        have hvsub : v -ᵥ v₀ ∈ vectorSpan ℝ (polytopeVertices V : Set E) :=
          vsub_mem_vectorSpan ℝ hv hv₀
        rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
        exact hvsub
      rw [hpt]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro σ hσ
        rw [Finset.mem_singleton.mp hσ, hVext_eq]
        refine ⟨Finset.Subset.rfl, ?_, fun _ => by simp⟩
        exact affineIndependent_of_subsingleton ℝ _
      · simp [convexHull_polytopeVertices]
      · intro σ₁ hσ₁ σ₂ hσ₂
        rw [Finset.mem_singleton.mp hσ₁, Finset.mem_singleton.mp hσ₂, Set.inter_self,
          Set.inter_self]
      · intro G hG_ne hG_conv hG_ext α
        have hG_eq : G = {v₀} := by
          apply Set.Subset.antisymm
          · intro x hx
            have hxP : x ∈ convexHull ℝ ({v₀} : Set E) := by
              rw [← Finset.coe_singleton, ← hVext_eq, convexHull_polytopeVertices]
              exact hG_ext.subset hx
            simpa using hxP
          · obtain ⟨g, hg⟩ := hG_ne
            have hgP : g ∈ convexHull ℝ ({v₀} : Set E) := by
              rw [← Finset.coe_singleton, ← hVext_eq, convexHull_polytopeVertices]
              exact hG_ext.subset hg
            simp only [convexHull_singleton, mem_singleton_iff] at hgP
            subst hgP; exact singleton_subset_iff.mpr hg
        have hVG_eq : (polytopeVertices V).filter (· ∈ G) = {v₀} := by
          rw [hVext_eq, hG_eq]; ext x; simp
        have hptG : pullTriang rank ((polytopeVertices V).filter (· ∈ G)) = {{v₀}} := by
          rw [hVG_eq, pullTriang]
          have hdim0 : Module.finrank ℝ (vectorSpan ℝ (({v₀} : Finset E) : Set E)) = 0 := by simp
          have hverts0 : polytopeVertices ({v₀} : Finset E) = {v₀} := by
            apply Finset.coe_injective; rw [polytopeVertices_coe]; simp
          simp [hdim0, hverts0]
        rw [hface_def, hptG, hVext_eq, hG_eq]
        simp only [Finset.mem_singleton, exists_eq_left]
        exact ⟨fun h => h.1, fun h => ⟨h, by simpa using Finset.coe_subset.mpr h⟩⟩
    -- Main inductive case: `k > 0`, `V.Nonempty`.
    have hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := hk ▸ hk_pos
    set Vext := polytopeVertices V
    have hVext : Vext.Nonempty := polytopeVertices_nonempty_iff.mpr hV
    set v₀ := minVertex rank Vext hVext
    have hv₀_mem : v₀ ∈ Vext := minVertex_mem rank Vext hVext
    set Fs := (polytopeFacets V).filter (fun F => v₀ ∉ F)
    have hpt_eq :
        pullTriang rank V = Fs.biUnion fun F => (pullTriang rank F).image (insert v₀) := by
      conv_lhs => rw [pullTriang]
      simp only [hV, hdim, ↓reduceDIte]
      ext σ; simp [Fs, Vext, v₀]
    -- Helper: IH applies to every facet `F ∈ polytopeFacets V` and every proper extreme face `G`.
    have hIH_face : ∀ {G : Set E}, G.Nonempty → Convex ℝ G →
        IsExtreme ℝ (convexHull ℝ (V : Set E)) G →
        Module.finrank ℝ (vectorSpan ℝ ((Vext.filter (· ∈ G) : Finset E) : Set E)) < k →
        let VG := Vext.filter (· ∈ G)
        (∀ τ ∈ pullTriang rank VG,
          τ ⊆ polytopeVertices VG ∧ AffineIndependent ℝ ((↑) : τ → E) ∧
          (VG.Nonempty → τ.card = Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) + 1)) ∧
        ((⋃ τ ∈ pullTriang rank VG, convexHull ℝ (τ : Set E)) = convexHull ℝ (VG : Set E)) ∧
        (∀ τ₁ ∈ pullTriang rank VG, ∀ τ₂ ∈ pullTriang rank VG,
          convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E) =
            convexHull ℝ ((τ₁ ∩ τ₂ : Finset E) : Set E)) ∧
        (∀ (H : Set E), H.Nonempty → Convex ℝ H →
          IsExtreme ℝ (convexHull ℝ (VG : Set E)) H →
          ∀ α : Finset E,
            ((∃ τ ∈ pullTriang rank VG, α ⊆ τ) ∧ (α : Set E) ⊆ H) ↔
              ∃ ρ ∈ pullTriang rank (faceVertices VG H), α ⊆ ρ) := by
      intro G hG_ne hG_conv hG_ext hlt VG
      have hinjG : Set.InjOn rank (polytopeVertices VG : Set E) :=
        hinj.mono (Finset.coe_subset.mpr
          ((polytopeVertices_subset VG).trans (Finset.filter_subset _ _)))
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hlt VG rank rfl hinjG
      exact ⟨h1, h2, fun τ₁ hτ₁ τ₂ hτ₂ => by rw [Finset.coe_inter]; exact h3 τ₁ hτ₁ τ₂ hτ₂, h4⟩
    -- Every `F ∈ polytopeFacets V` has `finrank (vectorSpan F) = k - 1 < k`.
    have hIH_facet : ∀ F ∈ polytopeFacets V,
        (∀ τ ∈ pullTriang rank F,
          τ ⊆ F ∧ AffineIndependent ℝ ((↑) : τ → E) ∧ τ.card = k) ∧
        ((⋃ τ ∈ pullTriang rank F, convexHull ℝ (τ : Set E)) = convexHull ℝ (F : Set E)) ∧
        (∀ τ₁ ∈ pullTriang rank F, ∀ τ₂ ∈ pullTriang rank F,
          convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E) =
            convexHull ℝ ((τ₁ ∩ τ₂ : Finset E) : Set E)) ∧
        (∀ (H : Set E), H.Nonempty → Convex ℝ H →
          IsExtreme ℝ (convexHull ℝ (F : Set E)) H →
          ∀ α : Finset E,
            ((∃ τ ∈ pullTriang rank F, α ⊆ τ) ∧ (α : Set E) ⊆ H) ↔
              ∃ ρ ∈ pullTriang rank (faceVertices F H), α ⊆ ρ) := by
      intro F hF
      obtain ⟨hF_sub, hF_ne, hF_ext, hF_verts, hF_cod⟩ := polytopeFacets_spec hV hF
      have hF_dim : Module.finrank ℝ (vectorSpan ℝ (F : Set E)) = k - 1 := by omega
      have hlt : Module.finrank ℝ (vectorSpan ℝ (F : Set E)) < k := by omega
      have hinjF : Set.InjOn rank (polytopeVertices F : Set E) := by
        rw [hF_verts]; exact hinj.mono (Finset.coe_subset.mpr hF_sub)
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hlt F rank rfl hinjF
      refine ⟨fun τ hτ => ?_, h2,
        fun τ₁ hτ₁ τ₂ hτ₂ => by rw [Finset.coe_inter]; exact h3 τ₁ hτ₁ τ₂ hτ₂, h4⟩
      obtain ⟨hτ_sub, hτ_ind, hτ_card⟩ := h1 τ hτ
      rw [hF_verts] at hτ_sub
      exact ⟨hτ_sub, hτ_ind, by have := hτ_card hF_ne; omega⟩
    -- For any proper extreme face `H` of `conv V` (`dim H < k`), complex intersections work.
    have hcomplex_inter : ∀ {W : Finset E}, Module.finrank ℝ (vectorSpan ℝ (W : Set E)) < k →
        Set.InjOn rank (polytopeVertices W : Set E) →
        ∀ {α₁ α₂ : Finset E},
          (∃ ρ₁ ∈ pullTriang rank W, α₁ ⊆ ρ₁) →
          (∃ ρ₂ ∈ pullTriang rank W, α₂ ⊆ ρ₂) →
          convexHull ℝ (α₁ : Set E) ∩ convexHull ℝ (α₂ : Set E) =
            convexHull ℝ ((α₁ ∩ α₂ : Finset E) : Set E) := by
      intro W hWlt hWinj α₁ α₂ ⟨ρ₁, hρ₁, hα₁⟩ ⟨ρ₂, hρ₂, hα₂⟩
      obtain ⟨h1, _, h3, _⟩ := ih _ hWlt W rank rfl hWinj
      have hind₁ := (h1 ρ₁ hρ₁).2.1
      have hsub : convexHull ℝ (α₁ : Set E) ∩ convexHull ℝ (α₂ : Set E) ⊆
          convexHull ℝ ((α₁ ∩ α₂ : Finset E) : Set E) := by
        intro x ⟨hx₁, hx₂⟩
        have hx12 : x ∈ convexHull ℝ ((ρ₁ ∩ ρ₂ : Finset E) : Set E) := by
          rw [Finset.coe_inter, ← h3 ρ₁ hρ₁ ρ₂ hρ₂]
          exact ⟨convexHull_mono (Finset.coe_subset.mpr hα₁) hx₁,
            convexHull_mono (Finset.coe_subset.mpr hα₂) hx₂⟩
        have hstep1 : x ∈ convexHull ℝ ((α₁ ∩ (ρ₁ ∩ ρ₂) : Finset E) : Set E) := by
          rw [← convexHull_inter_eq_of_affineIndependent hind₁ hα₁ Finset.inter_subset_left]
          exact ⟨hx₁, hx12⟩
        have hind₂ := (h1 ρ₂ hρ₂).2.1
        have hsub2 : α₁ ∩ (ρ₁ ∩ ρ₂) ⊆ ρ₂ :=
          Finset.inter_subset_right.trans Finset.inter_subset_right
        have hstep2 : x ∈ convexHull ℝ (((α₁ ∩ (ρ₁ ∩ ρ₂)) ∩ α₂ : Finset E) : Set E) := by
          rw [← convexHull_inter_eq_of_affineIndependent hind₂ hsub2 hα₂]
          exact ⟨hstep1, hx₂⟩
        refine convexHull_mono (Finset.coe_subset.mpr ?_) hstep2
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
      exact Set.Subset.antisymm hsub (subset_inter
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
    -- Property 1: simpliciality, vertex preservation, and cardinality `k + 1`.
    have hProp1 : ∀ σ ∈ pullTriang rank V,
        σ ⊆ Vext ∧ AffineIndependent ℝ ((↑) : σ → E) ∧ (V.Nonempty → σ.card = k + 1) := by
      intro σ hσ
      rw [hpt_eq, Finset.mem_biUnion] at hσ
      rcases hσ with ⟨F, hFs, hσ_img⟩
      obtain ⟨hF, hv₀_notF⟩ := Finset.mem_filter.mp hFs
      rcases Finset.mem_image.mp hσ_img with ⟨τ, hτ, rfl⟩
      obtain ⟨hτ_sub, hτ_ind, hτ_card⟩ := (hIH_facet F hF).1 τ hτ
      have hF_sub := (polytopeFacets_spec hV hF).1
      have hv₀_notτ : v₀ ∉ τ := fun h => hv₀_notF (hτ_sub h)
      -- Recover supporting hyperplane `(u, c)` to certify `insert v₀ τ` is affinely independent.
      obtain ⟨u, c, hsupp⟩ := polytopeFacets_exists_supporting_hyperplane hV hF
      have hτ_tight : ∀ v ∈ τ, ⟪v - c, u⟫ = 1 := fun v hv =>
        (hsupp v (hF_sub (hτ_sub hv))).2.mp (hτ_sub hv)
      have hv₀_ne1 : ⟪v₀ - c, u⟫ ≠ 1 := fun h =>
        hv₀_notF ((hsupp v₀ hv₀_mem).2.mpr h)
      refine ⟨Finset.insert_subset hv₀_mem (hτ_sub.trans hF_sub),
        affineIndependent_insert_of_hyperplane hτ_ind hτ_tight hv₀_ne1,
        fun _ => by rw [Finset.card_insert_of_notMem hv₀_notτ, hτ_card]⟩
    -- Property 2: covering `⋃ σ ∈ pullTriang rank V, conv σ = conv V`.
    have hProp2 :
        (⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E) := by
      rw [← pulling_cover hV hdim hv₀_mem]
      apply Set.Subset.antisymm
      · refine iUnion₂_subset fun σ hσ x hx => ?_
        rw [hpt_eq, Finset.mem_biUnion] at hσ
        rcases hσ with ⟨F, hFs, hσ_img⟩
        obtain ⟨hF, hv₀F⟩ := Finset.mem_filter.mp hFs
        rcases Finset.mem_image.mp hσ_img with ⟨τ, hτ, rfl⟩
        have hτ_sub := ((hIH_facet F hF).1 τ hτ).1
        refine mem_biUnion hF (mem_iUnion.mpr ⟨hv₀F, ?_⟩)
        refine convexHull_mono ?_ hx
        rw [Finset.coe_insert]
        exact Set.insert_subset_insert (Finset.coe_subset.mpr hτ_sub)
      · refine iUnion₂_subset fun F hF => iUnion_subset fun hv₀F x hx => ?_
        have hFs : F ∈ Fs := Finset.mem_filter.mpr ⟨hF, hv₀F⟩
        have hF_ne := (polytopeFacets_spec hV hF).2.1
        by_cases hxv : x = v₀
        · subst hxv
          have hτ_ex : (pullTriang rank F).Nonempty := by
            obtain ⟨y, hy⟩ := hF_ne
            have hy' : y ∈ ⋃ τ ∈ pullTriang rank F, convexHull ℝ (τ : Set E) := by
              rw [(hIH_facet F hF).2.1]; exact subset_convexHull ℝ _ hy
            rcases mem_iUnion₂.mp hy' with ⟨τ, hτ, _⟩
            exact ⟨τ, hτ⟩
          obtain ⟨τ, hτ⟩ := hτ_ex
          have hmem : insert v₀ τ ∈ pullTriang rank V := by
            rw [hpt_eq]; exact Finset.mem_biUnion.mpr ⟨F, hFs, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩⟩
          exact mem_biUnion hmem
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        · obtain ⟨t, ht, y, hy, rfl⟩ := mem_convexHull_insert_iff hx hxv
          rw [← (hIH_facet F hF).2.1] at hy
          rcases mem_iUnion₂.mp hy with ⟨τ, hτ, hyτ⟩
          have hmem : insert v₀ τ ∈ pullTriang rank V := by
            rw [hpt_eq]; exact Finset.mem_biUnion.mpr ⟨F, hFs, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩⟩
          refine mem_biUnion hmem ?_
          exact (convex_convexHull ℝ _).add_smul_sub_mem
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
            (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert v₀ τ)) hyτ)
            ⟨ht.1.le, ht.2⟩ |> fun h => by
              convert h using 1; rw [sub_smul, one_smul, smul_sub]; abel
    -- Property 4 (hereditary face restriction) proved BEFORE Property 3 so Property 3 can use it!
    -- First handle Case A (`v₀ ∉ G`), then general `G`.
    have hProp4_notMem : ∀ (G : Set E), G.Nonempty → Convex ℝ G →
        IsExtreme ℝ (convexHull ℝ (V : Set E)) G → v₀ ∉ G →
        ∀ α : Finset E,
          ((∃ σ ∈ pullTriang rank V, α ⊆ σ) ∧ (α : Set E) ⊆ G) ↔
            ∃ τ ∈ pullTriang rank (Vext.filter (· ∈ G)), α ⊆ τ := by
      intro G hG_ne hG_conv hG_ext hv₀G α
      set VG := Vext.filter (· ∈ G)
      have hG_eq : convexHull ℝ (VG : Set E) = G := by
        have h1 := convexHull_inter_eq_of_isExtreme
          (convexHull_polytopeVertices V ▸ hG_ext) hG_conv
        have hcoe : (VG : Set E) = (Vext : Set E) ∩ G := by ext x; simp [VG]
        rw [hcoe]; exact h1
      -- Since `v₀ ∉ G`, there is a facet `F ∈ Fs` containing `G`.
      obtain ⟨F, hF, hGF, hv₀F⟩ := exists_facet_superset_notMem hV hG_ne hG_conv hG_ext
        (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀_mem)) hv₀G
      have hFs : F ∈ Fs := Finset.mem_filter.mpr ⟨hF, fun h => hv₀F (subset_convexHull ℝ _ h)⟩
      have hG_extF : IsExtreme ℝ (convexHull ℝ (F : Set E)) G :=
        ⟨hGF, fun x hx y hy z hz hseg =>
          hG_ext.left_mem_of_mem_openSegment ((polytopeFacets_spec hV hF).2.2.1.subset hx)
            ((polytopeFacets_spec hV hF).2.2.1.subset hy) hz hseg⟩
      have hFG_eq : faceVertices F G = VG := by
        have hF_sub := (polytopeFacets_spec hV hF).1
        rw [hface_def, (polytopeFacets_spec hV hF).2.2.2.1]
        ext x; simp only [VG, Finset.mem_filter]
        refine ⟨fun ⟨hxF, hxG⟩ => ⟨hF_sub hxF, hxG⟩, fun ⟨hxV, hxG⟩ => ⟨?_, hxG⟩⟩
        have hxF : x ∈ convexHull ℝ (F : Set E) := hGF hxG
        have hx_extF : x ∈ (convexHull ℝ (F : Set E)).extremePoints ℝ := by
          have hx_extV : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
            rw [← polytopeVertices_coe]; exact hxV
          exact ⟨hxF, fun a ha b hb hseg =>
            hx_extV.2 ((polytopeFacets_spec hV hF).2.2.1.subset ha)
              ((polytopeFacets_spec hV hF).2.2.1.subset hb) hseg⟩
        rw [← polytopeVertices_coe, (polytopeFacets_spec hV hF).2.2.2.1] at hx_extF
        exact hx_extF
      have hG_dim_lt : Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) < k := by
        have h1 : vectorSpan ℝ (VG : Set E) ≤ vectorSpan ℝ (F : Set E) := by
          rw [← hFG_eq, hface_def, (polytopeFacets_spec hV hF).2.2.2.1]
          exact vectorSpan_mono ℝ (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have h2 := Submodule.finrank_mono h1
        have h3 := (polytopeFacets_spec hV hF).2.2.2.2
        omega
      constructor
      · rintro ⟨⟨σ, hσ, hασ⟩, hαG⟩
        rw [hpt_eq, Finset.mem_biUnion] at hσ
        rcases hσ with ⟨Fw, hFws, hσ_img⟩
        obtain ⟨hFw, _⟩ := Finset.mem_filter.mp hFws
        rcases Finset.mem_image.mp hσ_img with ⟨τ, hτ, rfl⟩
        have hv₀_notα : v₀ ∉ α := fun h => hv₀G (hαG h)
        have hατ : α ⊆ τ := fun x hx =>
          (Finset.mem_insert.mp (hασ hx)).resolve_left (fun h => hv₀_notα (h ▸ hx))
        rcases α.eq_empty_or_nonempty with rfl | hα_ne
        · -- `α = ∅`: just pick any simplex in `pullTriang rank VG` (nonempty since `G.Nonempty`).
          have ⟨g, hg⟩ := hG_ne
          rw [← hG_eq, ← (hIH_face hG_ne hG_conv hG_ext hG_dim_lt).2.1] at hg
          rcases mem_iUnion₂.mp hg with ⟨ρ, hρ, _⟩
          exact ⟨ρ, hρ, Finset.empty_subset _⟩
        · set H : Set E := convexHull ℝ (Fw : Set E) ∩ G
          have hH_ne : H.Nonempty := by
            obtain ⟨a, ha⟩ := hα_ne
            exact ⟨a, subset_convexHull ℝ _ (((hIH_facet Fw hFw).1 τ hτ).1 (hατ ha)), hαG ha⟩
          have hH_conv : Convex ℝ H := (convex_convexHull ℝ _).inter hG_conv
          have hH_extFw : IsExtreme ℝ (convexHull ℝ (Fw : Set E)) H :=
            isExtreme_inter_left (polytopeFacets_spec hV hFw).2.2.1 hG_ext
          have hH_extG : IsExtreme ℝ G H := by
            dsimp only [H]; rw [Set.inter_comm]
            exact isExtreme_inter_left hG_ext (polytopeFacets_spec hV hFw).2.2.1
          have hαH : (α : Set E) ⊆ H := fun a ha =>
            ⟨subset_convexHull ℝ _ (((hIH_facet Fw hFw).1 τ hτ).1 (hατ ha)), hαG ha⟩
          -- By IH on `Fw`: `α` is a face of some simplex in `pullTriang rank (Fw.filter (· ∈ H))`.
          have hα_in_H :=
            ((hIH_facet Fw hFw).2.2.2 H hH_ne hH_conv hH_extFw α).mp ⟨⟨τ, hτ, hατ⟩, hαH⟩
          -- Show `faceVertices Fw H = faceVertices VG H`.
          have hverts_eq : faceVertices Fw H = faceVertices VG H := by
            rw [hface_def, hface_def, (polytopeFacets_spec hV hFw).2.2.2.1]
            have hFw_sub := (polytopeFacets_spec hV hFw).1
            have hVG_verts : polytopeVertices VG = VG := by
              apply Finset.coe_injective; rw [polytopeVertices_coe, hG_eq]
              apply Set.Subset.antisymm
              · intro x hx; have hxV : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
                  ⟨hG_ext.subset hx.1, fun a ha b hb hseg =>
                    hx.2 (hG_ext.left_mem_of_mem_openSegment ha hb hx.1 hseg)
                      (hG_ext.right_mem_of_mem_openSegment ha hb hx.1 hseg) hseg⟩
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨by rw [← Finset.mem_coe, polytopeVertices_coe]; exact hxV, hx.1⟩)
              · intro x hx
                obtain ⟨hxV, hxG⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
                have hxV' : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                  rw [← polytopeVertices_coe]; exact hxV
                exact ⟨hxG, fun a ha b hb hseg =>
                  hxV'.2 (hG_ext.subset ha) (hG_ext.subset hb) hseg⟩
            rw [hVG_verts]
            ext x; simp only [Finset.mem_filter, VG, H, mem_inter_iff]
            constructor
            · rintro ⟨hxFw, hxFw_ch, hxG⟩; exact ⟨⟨hFw_sub hxFw, hxG⟩, hxFw_ch, hxG⟩
            · rintro ⟨⟨hxV, _⟩, hxFw_ch, hxG⟩
              have hxV' : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                rw [← polytopeVertices_coe]; exact hxV
              have hx_extFw : x ∈ (convexHull ℝ (Fw : Set E)).extremePoints ℝ :=
                ⟨hxFw_ch, fun a ha b hb hseg =>
                  hxV'.2 ((polytopeFacets_spec hV hFw).2.2.1.subset ha)
                    ((polytopeFacets_spec hV hFw).2.2.1.subset hb) hseg⟩
              rw [← polytopeVertices_coe, (polytopeFacets_spec hV hFw).2.2.2.1] at hx_extFw
              exact ⟨hx_extFw, hxFw_ch, hxG⟩
          rw [hverts_eq] at hα_in_H
          exact (((hIH_face hG_ne hG_conv hG_ext hG_dim_lt).2.2.2 H hH_ne hH_conv
            (hG_eq.symm ▸ hH_extG) α).mpr hα_in_H).1
      · rintro ⟨ρ, hρ, hαρ⟩
        have hαG : (α : Set E) ⊆ G := by
          rw [← hG_eq]
          exact fun a ha => subset_convexHull ℝ _
            (polytopeVertices_subset VG
              (((hIH_face hG_ne hG_conv hG_ext hG_dim_lt).1 ρ hρ).1 (hαρ ha)))
        rw [← hFG_eq] at hρ
        have ⟨τ, hτ, hατ⟩ :=
          (((hIH_facet F hF).2.2.2 G hG_ne hG_conv hG_extF α).mpr ⟨ρ, hρ, hαρ⟩).1
        have hmem : insert v₀ τ ∈ pullTriang rank V := by
          rw [hpt_eq]; exact Finset.mem_biUnion.mpr ⟨F, hFs, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩⟩
        exact ⟨⟨insert v₀ τ, hmem, hατ.trans (Finset.subset_insert v₀ τ)⟩, hαG⟩
    -- Now prove Property 4 in full (handling both `v₀ ∉ G` and `v₀ ∈ G`).
    have hProp4 : ∀ (G : Set E), G.Nonempty → Convex ℝ G →
        IsExtreme ℝ (convexHull ℝ (V : Set E)) G →
        ∀ α : Finset E,
          ((∃ σ ∈ pullTriang rank V, α ⊆ σ) ∧ (α : Set E) ⊆ G) ↔
            ∃ τ ∈ pullTriang rank (Vext.filter (· ∈ G)), α ⊆ τ := by
      intro G hG_ne hG_conv hG_ext α
      by_cases hv₀G : v₀ ∈ G
      · set VG := Vext.filter (· ∈ G)
        have hG_eq : convexHull ℝ (VG : Set E) = G := by
          have h1 := convexHull_inter_eq_of_isExtreme
            (convexHull_polytopeVertices V ▸ hG_ext) hG_conv
          have hcoe : (VG : Set E) = (Vext : Set E) ∩ G := by ext x; simp [VG]
          rw [hcoe]; exact h1
        have hVG_verts : polytopeVertices VG = VG := by
          apply Finset.coe_injective; rw [polytopeVertices_coe, hG_eq]
          apply Set.Subset.antisymm
          · intro x hx
            have hxV : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
              ⟨hG_ext.subset hx.1, fun a ha b hb hseg =>
                hx.2 (hG_ext.left_mem_of_mem_openSegment ha hb hx.1 hseg)
                  (hG_ext.right_mem_of_mem_openSegment ha hb hx.1 hseg) hseg⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨by rw [← Finset.mem_coe, polytopeVertices_coe]; exact hxV, hx.1⟩)
          · intro x hx
            obtain ⟨hxV, hxG⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
            have hxV' : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
              rw [← polytopeVertices_coe]; exact hxV
            exact ⟨hxG, fun a ha b hb hseg => hxV'.2 (hG_ext.subset ha) (hG_ext.subset hb) hseg⟩
        have hv₀VG : v₀ ∈ VG := Finset.mem_filter.mpr ⟨hv₀_mem, hv₀G⟩
        have hVG_ne : VG.Nonempty := ⟨v₀, hv₀VG⟩
        by_cases hG_dim0 : Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) = 0
        · -- `G = {v₀}`!
          have hVG_eq : VG = {v₀} := by
            have hbot : vectorSpan ℝ (VG : Set E) = ⊥ := Submodule.finrank_eq_zero.mp hG_dim0
            ext v; simp only [Finset.mem_singleton]
            refine ⟨fun hv => ?_, fun h => h ▸ hv₀VG⟩
            have h1 : v -ᵥ v₀ ∈ vectorSpan ℝ (VG : Set E) := vsub_mem_vectorSpan ℝ hv hv₀VG
            rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h1; exact h1
          have hptG : pullTriang rank VG = {{v₀}} := by
            rw [hVG_eq, pullTriang]
            have hdim0 : Module.finrank ℝ (vectorSpan ℝ (({v₀} : Finset E) : Set E)) = 0 := by simp
            have hv0 : polytopeVertices ({v₀} : Finset E) = {v₀} := by
              apply Finset.coe_injective; rw [polytopeVertices_coe]; simp
            simp [hdim0, hv0]
          have hG_sing : G = (({v₀} : Finset E) : Set E) := by rw [← hG_eq, hVG_eq]; simp
          rw [hptG, hG_sing]
          simp only [Finset.mem_singleton, exists_eq_left]
          constructor
          · intro h; exact Finset.coe_subset.mp h.2
          · intro hα_sub
            -- `pullTriang rank V` is nonempty and every simplex contains `v₀`.
            have hpt_ne : (pullTriang rank V).Nonempty := by
              have hv₀P : v₀ ∈ ⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E) := by
                rw [hProp2]; exact subset_convexHull ℝ _ (polytopeVertices_subset V hv₀_mem)
              rcases mem_iUnion₂.mp hv₀P with ⟨σ, hσ, _⟩; exact ⟨σ, hσ⟩
            obtain ⟨σ, hσ⟩ := hpt_ne
            have hv₀σ : v₀ ∈ σ := by
              rw [hpt_eq, Finset.mem_biUnion] at hσ
              rcases hσ with ⟨_, _, hσ_img⟩
              rcases Finset.mem_image.mp hσ_img with ⟨_, _, rfl⟩
              exact Finset.mem_insert_self _ _
            exact ⟨⟨σ, hσ, hα_sub.trans (Finset.singleton_subset_iff.mpr hv₀σ)⟩,
              Finset.coe_subset.mpr hα_sub⟩
        · -- `dim G > 0` and `v₀ ∈ G`: `v₀` is ALSO the `rank`-minimum vertex of `VG`!
          have hG_dim : 0 < Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) :=
            Nat.pos_of_ne_zero hG_dim0
          have hVG_sub : polytopeVertices VG ⊆ Vext :=
            (polytopeVertices_subset VG).trans (Finset.filter_subset _ _)
          have hv₀_VGp : v₀ ∈ polytopeVertices VG := hVG_verts.symm ▸ hv₀VG
          have hv₀_minG : minVertex rank (polytopeVertices VG)
              (polytopeVertices_nonempty_iff.mpr hVG_ne) = v₀ := by
            refine minVertex_eq_of_injOn _ (hinj.mono (Finset.coe_subset.mpr hVG_sub))
              hv₀_VGp fun w hw => minVertex_le rank Vext hVext (hVG_sub hw)
          have hptG_eq : pullTriang rank VG =
              ((polytopeFacets VG).filter (fun H => v₀ ∉ H)).biUnion fun H =>
                (pullTriang rank H).image (insert v₀) := by
            conv_lhs => rw [pullTriang]
            simp only [hVG_ne, hG_dim, ↓reduceDIte]
            rw [hv₀_minG]
            ext σ; simp
          have hFsG_ne : ((polytopeFacets VG).filter (fun H => v₀ ∉ H)).Nonempty := by
            have hv₀_cov : v₀ ∈ ⋃ (H ∈ polytopeFacets VG) (_ : v₀ ∉ H),
                convexHull ℝ (insert v₀ (H : Set E)) := by
              rw [pulling_cover hVG_ne hG_dim hv₀_VGp]
              exact subset_convexHull ℝ _ hv₀VG
            rcases mem_iUnion₂.mp hv₀_cov with ⟨H, hH, hH'⟩
            rcases mem_iUnion.mp hH' with ⟨hv₀H, _⟩
            exact ⟨H, Finset.mem_filter.mpr ⟨hH, hv₀H⟩⟩
          constructor
          · rintro ⟨⟨σ, hσ, hασ⟩, hαG⟩
            set α' := α.erase v₀
            rcases α'.eq_empty_or_nonempty with hα'_emp | hα'_ne
            · -- `α ⊆ {v₀}`: every simplex in `pullTriang rank VG` contains `v₀`.
              obtain ⟨H, hH⟩ := hFsG_ne
              have hH_mem := (Finset.mem_filter.mp hH).1
              have hH_ne := (polytopeFacets_spec hVG_ne hH_mem).2.1
              have hH_dim_lt : Module.finrank ℝ (vectorSpan ℝ (H : Set E)) < k := by
                have h1 := (polytopeFacets_spec hVG_ne hH_mem).2.2.2.2
                have h2 : Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) ≤ k := by
                  rw [← hk, ← vectorSpan_polytopeVertices V]
                  exact Submodule.finrank_mono
                    (vectorSpan_mono ℝ (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
                omega
              have hinjH : Set.InjOn rank (polytopeVertices H : Set E) := by
                rw [(polytopeFacets_spec hVG_ne hH_mem).2.2.2.1]
                exact hinj.mono (Finset.coe_subset.mpr
                  ((polytopeFacets_spec hVG_ne hH_mem).1.trans hVG_sub))
              obtain ⟨y, hy⟩ := hH_ne
              have hy' : y ∈ ⋃ ρ ∈ pullTriang rank H, convexHull ℝ (ρ : Set E) := by
                rw [(ih _ hH_dim_lt H rank rfl hinjH).2.1]; exact subset_convexHull ℝ _ hy
              rcases mem_iUnion₂.mp hy' with ⟨ρ, hρ, _⟩
              refine ⟨insert v₀ ρ, ?_, fun x hx => ?_⟩
              · rw [hptG_eq]
                exact Finset.mem_biUnion.mpr ⟨H, hH, Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩⟩
              · by_cases hxv : x = v₀
                · exact hxv ▸ Finset.mem_insert_self _ _
                · exact absurd (Finset.mem_erase.mpr ⟨hxv, hx⟩)
                    (by rw [show α.erase v₀ = ∅ from hα'_emp]; exact Finset.notMem_empty _)
            · -- `α' = α.erase v₀` is nonempty and lies in `Fw ∩ G` where `v₀ ∉ Fw`.
              rw [hpt_eq, Finset.mem_biUnion] at hσ
              rcases hσ with ⟨Fw, hFws, hσ_img⟩
              obtain ⟨hFw, hv₀_notFw⟩ := Finset.mem_filter.mp hFws
              rcases Finset.mem_image.mp hσ_img with ⟨τ, hτ, rfl⟩
              have hα'τ : α' ⊆ τ := fun x hx => by
                obtain ⟨hxv, hxα⟩ := Finset.mem_erase.mp hx
                exact (Finset.mem_insert.mp (hασ hxα)).resolve_left hxv
              set H : Set E := convexHull ℝ (Fw : Set E) ∩ G
              have hH_ne : H.Nonempty := by
                obtain ⟨a, ha⟩ := hα'_ne
                exact ⟨a, subset_convexHull ℝ _ (((hIH_facet Fw hFw).1 τ hτ).1 (hα'τ ha)),
                  hαG (Finset.mem_of_mem_erase ha)⟩
              have hH_conv : Convex ℝ H := (convex_convexHull ℝ _).inter hG_conv
              have hH_extFw : IsExtreme ℝ (convexHull ℝ (Fw : Set E)) H :=
                isExtreme_inter_left (polytopeFacets_spec hV hFw).2.2.1 hG_ext
              have hH_extG : IsExtreme ℝ (convexHull ℝ (VG : Set E)) H := by
                dsimp only [H]; rw [hG_eq, Set.inter_comm]
                exact isExtreme_inter_left hG_ext (polytopeFacets_spec hV hFw).2.2.1
              have hv₀_notH : v₀ ∉ H := fun h => by
                have hv₀_Fw : v₀ ∈ (convexHull ℝ (Fw : Set E)).extremePoints ℝ := by
                  have hv₀_extV : v₀ ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                    rw [← polytopeVertices_coe]; exact hv₀_mem
                  exact ⟨h.1, fun a ha b hb hseg =>
                    hv₀_extV.2 ((polytopeFacets_spec hV hFw).2.2.1.subset ha)
                      ((polytopeFacets_spec hV hFw).2.2.1.subset hb) hseg⟩
                rw [← polytopeVertices_coe, (polytopeFacets_spec hV hFw).2.2.2.1] at hv₀_Fw
                exact hv₀_notFw hv₀_Fw
              have hα'H : (α' : Set E) ⊆ H := fun a ha =>
                ⟨subset_convexHull ℝ _ (((hIH_facet Fw hFw).1 τ hτ).1 (hα'τ ha)),
                  hαG (Finset.mem_of_mem_erase ha)⟩
              -- By IH on `Fw`: `α'` is a face in `pullTriang rank (Fw.filter (· ∈ H))`.
              have hα'_H := ((hIH_facet Fw hFw).2.2.2 H hH_ne hH_conv hH_extFw α').mp
                ⟨⟨τ, hτ, hα'τ⟩, hα'H⟩
              -- Separate `v₀` from `H` inside `VG` by a facet `H_fac` avoiding `v₀`.
              obtain ⟨H_fac, hH_fac, hH_sub_fac, hv₀_not_fac⟩ :=
                exists_facet_superset_notMem hVG_ne hH_ne hH_conv hH_extG
                  (subset_convexHull ℝ _ hv₀VG) hv₀_notH
              have hH_fac_lt : Module.finrank ℝ (vectorSpan ℝ (H_fac : Set E)) < k := by
                have h1 := (polytopeFacets_spec hVG_ne hH_fac).2.2.2.2
                have h2 : Module.finrank ℝ (vectorSpan ℝ (VG : Set E)) ≤ k := by
                  rw [← hk, ← vectorSpan_polytopeVertices V]
                  exact Submodule.finrank_mono
                    (vectorSpan_mono ℝ (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
                omega
              have hinj_fac : Set.InjOn rank (polytopeVertices H_fac : Set E) := by
                rw [(polytopeFacets_spec hVG_ne hH_fac).2.2.2.1]
                exact hinj.mono (Finset.coe_subset.mpr
                  ((polytopeFacets_spec hVG_ne hH_fac).1.trans hVG_sub))
              have hH_ext_fac : IsExtreme ℝ (convexHull ℝ (H_fac : Set E)) H :=
                ⟨hH_sub_fac, fun a ha b hb z hz hseg =>
                  hH_extG.left_mem_of_mem_openSegment
                    ((polytopeFacets_spec hVG_ne hH_fac).2.2.1.subset ha)
                    ((polytopeFacets_spec hVG_ne hH_fac).2.2.1.subset hb) hz hseg⟩
              -- Identify `faceVertices Fw H = faceVertices H_fac H`.
              have hverts_eq : faceVertices Fw H = faceVertices H_fac H := by
                rw [hface_def, hface_def, (polytopeFacets_spec hV hFw).2.2.2.1,
                  (polytopeFacets_spec hVG_ne hH_fac).2.2.2.1]
                have hFw_sub := (polytopeFacets_spec hV hFw).1
                have hHfac_sub := (polytopeFacets_spec hVG_ne hH_fac).1
                ext x; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hxFw, hxH⟩
                  have hxV : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                    rw [← polytopeVertices_coe]; exact hFw_sub hxFw
                  have hx_ext : x ∈ (convexHull ℝ (H_fac : Set E)).extremePoints ℝ :=
                    ⟨hH_sub_fac hxH, fun a ha b hb hseg => by
                      have hsubH := (polytopeFacets_spec hVG_ne hH_fac).2.2.1.subset
                      exact hxV.2 (hG_ext.subset (hG_eq ▸ hsubH ha))
                        (hG_ext.subset (hG_eq ▸ hsubH hb)) hseg⟩
                  rw [← polytopeVertices_coe, (polytopeFacets_spec hVG_ne hH_fac).2.2.2.1] at hx_ext
                  exact ⟨hx_ext, hxH⟩
                · rintro ⟨hxHfac, hxH⟩
                  have hxV : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                    rw [← polytopeVertices_coe]
                    exact (Finset.filter_subset _ _) (hVG_verts ▸ hHfac_sub hxHfac)
                  have hx_ext : x ∈ (convexHull ℝ (Fw : Set E)).extremePoints ℝ :=
                    ⟨hxH.1, fun a ha b hb hseg =>
                      hxV.2 ((polytopeFacets_spec hV hFw).2.2.1.subset ha)
                        ((polytopeFacets_spec hV hFw).2.2.1.subset hb) hseg⟩
                  rw [← polytopeVertices_coe, (polytopeFacets_spec hV hFw).2.2.2.1] at hx_ext
                  exact ⟨hx_ext, hxH⟩
              rw [hverts_eq] at hα'_H
              have ⟨ρ, hρ, hα'ρ⟩ := (((ih _ hH_fac_lt H_fac rank rfl hinj_fac).2.2.2
                H hH_ne hH_conv hH_ext_fac α').mpr hα'_H).1
              have hv₀_not_Hfac : v₀ ∉ H_fac := fun h => hv₀_not_fac (subset_convexHull ℝ _ h)
              refine ⟨insert v₀ ρ, ?_, ?_⟩
              · rw [hptG_eq]
                exact Finset.mem_biUnion.mpr ⟨H_fac, Finset.mem_filter.mpr ⟨hH_fac, hv₀_not_Hfac⟩,
                  Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩⟩
              · intro x hx
                by_cases hxv : x = v₀
                · exact hxv ▸ Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hα'ρ (Finset.mem_erase.mpr ⟨hxv, hx⟩))
          · -- Converse: `α ⊆ σ'` for `σ' ∈ pullTriang rank VG` → `α ⊆ σ` in `pullTriang rank V`.
            rintro ⟨σ', hσ', hασ'⟩
            rw [hptG_eq, Finset.mem_biUnion] at hσ'
            rcases hσ' with ⟨H_fac, hH_facs, hσ'_img⟩
            obtain ⟨hH_fac, hv₀_not_Hfac⟩ := Finset.mem_filter.mp hH_facs
            rcases Finset.mem_image.mp hσ'_img with ⟨ρ, hρ, rfl⟩
            have hH_sub := (polytopeFacets_spec hVG_ne hH_fac).1
            have hH_ne := (polytopeFacets_spec hVG_ne hH_fac).2.1
            have hH_extG := (polytopeFacets_spec hVG_ne hH_fac).2.2.1
            have hH_verts := (polytopeFacets_spec hVG_ne hH_fac).2.2.2.1
            have hH_extV : IsExtreme ℝ (convexHull ℝ (V : Set E)) (convexHull ℝ (H_fac : Set E)) :=
              hG_ext.trans (hG_eq ▸ hH_extG)
            have hv₀_not_convH : v₀ ∉ convexHull ℝ (H_fac : Set E) := fun hv₀_in => by
              have hv₀_extH : v₀ ∈ (convexHull ℝ (H_fac : Set E)).extremePoints ℝ := by
                have hv₀_extV : v₀ ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                  rw [← polytopeVertices_coe]; exact hv₀_mem
                exact ⟨hv₀_in, fun a ha b hb hseg =>
                  hv₀_extV.2 (hH_extV.subset ha) (hH_extV.subset hb) hseg⟩
              rw [← polytopeVertices_coe, hH_verts] at hv₀_extH
              exact hv₀_not_Hfac hv₀_extH
            have hH_filter : Vext.filter (· ∈ convexHull ℝ (H_fac : Set E)) = H_fac := by
              ext x; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hxV, hxH⟩
                have hxV' : x ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
                  rw [← polytopeVertices_coe]; exact hxV
                have hx_ext : x ∈ (convexHull ℝ (H_fac : Set E)).extremePoints ℝ :=
                  ⟨hxH, fun a ha b hb hseg =>
                    hxV'.2 (hH_extV.subset ha) (hH_extV.subset hb) hseg⟩
                rw [← polytopeVertices_coe, hH_verts] at hx_ext; exact hx_ext
              · intro hxH
                exact ⟨Finset.filter_subset _ _ (hVG_verts ▸ hH_sub hxH), subset_convexHull ℝ _ hxH⟩
            -- Apply `hProp4_notMem` to `convexHull ℝ H_fac` and `ρ`!
            have hρ_in_V : (∃ σ ∈ pullTriang rank V, ρ ⊆ σ) ∧
                (ρ : Set E) ⊆ convexHull ℝ (H_fac : Set E) :=
              (hProp4_notMem (convexHull ℝ (H_fac : Set E))
                hH_ne.to_set.convexHull (convex_convexHull ℝ _) hH_extV hv₀_not_convH ρ).mpr
                ⟨ρ, hH_filter.symm ▸ hρ, Finset.Subset.rfl⟩
            obtain ⟨⟨σ, hσ, hρσ⟩, hρH⟩ := hρ_in_V
            have hv₀σ : v₀ ∈ σ := by
              rw [hpt_eq, Finset.mem_biUnion] at hσ
              rcases hσ with ⟨_, _, hσ_img⟩
              rcases Finset.mem_image.mp hσ_img with ⟨_, _, rfl⟩
              exact Finset.mem_insert_self _ _
            have hαG : (α : Set E) ⊆ G := fun a ha => by
              rcases Finset.mem_insert.mp (hασ' ha) with rfl | haρ
              · exact hv₀G
              · exact hG_eq ▸ hH_extG.subset (hρH haρ)
            exact ⟨⟨σ, hσ, hασ'.trans (Finset.insert_subset hv₀σ hρσ)⟩, hαG⟩
      · exact hProp4_notMem G hG_ne hG_conv hG_ext hv₀G α
    -- Property 3: face-to-face conformity `conv σ₁ ∩ conv σ₂ = conv (σ₁ ∩ σ₂)`.
    have hProp3 : ∀ σ₁ ∈ pullTriang rank V, ∀ σ₂ ∈ pullTriang rank V,
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
          convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
      intro σ₁ hσ₁ σ₂ hσ₂
      apply Set.Subset.antisymm _ (Set.subset_inter
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
      have hσ₁' := hσ₁; have hσ₂' := hσ₂
      rw [hpt_eq, Finset.mem_biUnion] at hσ₁' hσ₂'
      rcases hσ₁' with ⟨F₁, hF₁s, hσ₁_img⟩
      rcases hσ₂' with ⟨F₂, hF₂s, hσ₂_img⟩
      obtain ⟨hF₁, hv₀₁⟩ := Finset.mem_filter.mp hF₁s
      obtain ⟨hF₂, hv₀₂⟩ := Finset.mem_filter.mp hF₂s
      rcases Finset.mem_image.mp hσ₁_img with ⟨τ₁, hτ₁, rfl⟩
      rcases Finset.mem_image.mp hσ₂_img with ⟨τ₂, hτ₂, rfl⟩
      have hτ₁_sub := ((hIH_facet F₁ hF₁).1 τ₁ hτ₁).1
      have hτ₂_sub := ((hIH_facet F₂ hF₂).1 τ₂ hτ₂).1
      have hτ₁_ne : τ₁.Nonempty :=
        Finset.card_pos.mp (by rw [((hIH_facet F₁ hF₁).1 τ₁ hτ₁).2.2]; exact hk_pos)
      have hτ₂_ne : τ₂.Nonempty :=
        Finset.card_pos.mp (by rw [((hIH_facet F₂ hF₂).1 τ₂ hτ₂).2.2]; exact hk_pos)
      rintro x ⟨hx₁, hx₂⟩
      by_cases hxv : x = v₀
      · subst hxv
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩))
      · obtain ⟨t, ht, y, ⟨hy₁, hy₂⟩, rfl⟩ := pulling_cone_inter hV hdim hv₀_mem
          hF₁ hv₀₁ hF₂ hv₀₂ hτ₁_sub hτ₂_sub (by simpa using hx₁) (by simpa using hx₂) hxv
        set H : Set E := convexHull ℝ (F₁ : Set E) ∩ convexHull ℝ (F₂ : Set E)
        have hH_ne : H.Nonempty :=
          ⟨y, convexHull_mono (Finset.coe_subset.mpr hτ₁_sub) hy₁,
            convexHull_mono (Finset.coe_subset.mpr hτ₂_sub) hy₂⟩
        have hH_conv : Convex ℝ H := (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
        have hH_ext₁ : IsExtreme ℝ (convexHull ℝ (F₁ : Set E)) H :=
          isExtreme_inter_left (polytopeFacets_spec hV hF₁).2.2.1
            (polytopeFacets_spec hV hF₂).2.2.1
        have hH_ext₂ : IsExtreme ℝ (convexHull ℝ (F₂ : Set E)) H := by
          dsimp only [H]; rw [Set.inter_comm]
          exact isExtreme_inter_left (polytopeFacets_spec hV hF₂).2.2.1
            (polytopeFacets_spec hV hF₁).2.2.1
        have hH_extV : IsExtreme ℝ (convexHull ℝ (V : Set E)) H :=
          (polytopeFacets_spec hV hF₁).2.2.1.trans hH_ext₁
        -- `y ∈ conv (τ₁ ∩ H)` and `y ∈ conv (τ₂ ∩ H)`.
        have hy₁' : y ∈ convexHull ℝ ((τ₁.filter (· ∈ H) : Finset E) : Set E) := by
          have hyH : y ∈ convexHull ℝ (τ₁ : Set E) ∩ H := ⟨hy₁, hH_ne.choose_spec |> fun _ =>
            ⟨convexHull_mono (Finset.coe_subset.mpr hτ₁_sub) hy₁,
              convexHull_mono (Finset.coe_subset.mpr hτ₂_sub) hy₂⟩⟩
          -- Direct extreme intersection on `conv τ₁`:
          have hExtτ₁ : IsExtreme ℝ (convexHull ℝ (τ₁ : Set E)) (convexHull ℝ (τ₁ : Set E) ∩ H) :=
            ⟨inter_subset_left, fun a ha b hb z hz hseg =>
              ⟨ha, hH_ext₁.left_mem_of_mem_openSegment
                (convexHull_mono (Finset.coe_subset.mpr hτ₁_sub) ha)
                (convexHull_mono (Finset.coe_subset.mpr hτ₁_sub) hb) hz.2 hseg⟩⟩
          have h2 := convexHull_inter_eq_of_isExtreme hExtτ₁ ((convex_convexHull ℝ _).inter hH_conv)
          have hset : (τ₁ : Set E) ∩ (convexHull ℝ (τ₁ : Set E) ∩ H) =
              ((τ₁.filter (· ∈ H) : Finset E) : Set E) := by
            ext z; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
            exact ⟨fun ⟨hzτ, _, hzH⟩ => ⟨hzτ, hzH⟩,
              fun ⟨hzτ, hzH⟩ => ⟨hzτ, subset_convexHull ℝ _ hzτ, hzH⟩⟩
          rw [← h2, hset] at hyH; exact hyH
        have hy₂' : y ∈ convexHull ℝ ((τ₂.filter (· ∈ H) : Finset E) : Set E) := by
          have hExtτ₂ : IsExtreme ℝ (convexHull ℝ (τ₂ : Set E)) (convexHull ℝ (τ₂ : Set E) ∩ H) :=
            ⟨inter_subset_left, fun a ha b hb z hz hseg =>
              ⟨ha, hH_ext₂.left_mem_of_mem_openSegment
                (convexHull_mono (Finset.coe_subset.mpr hτ₂_sub) ha)
                (convexHull_mono (Finset.coe_subset.mpr hτ₂_sub) hb) hz.2 hseg⟩⟩
          have h2 := convexHull_inter_eq_of_isExtreme hExtτ₂ ((convex_convexHull ℝ _).inter hH_conv)
          have hyH : y ∈ convexHull ℝ (τ₂ : Set E) ∩ H :=
            ⟨hy₂, convexHull_mono (Finset.coe_subset.mpr hτ₁_sub) hy₁,
              convexHull_mono (Finset.coe_subset.mpr hτ₂_sub) hy₂⟩
          have hset : (τ₂ : Set E) ∩ (convexHull ℝ (τ₂ : Set E) ∩ H) =
              ((τ₂.filter (· ∈ H) : Finset E) : Set E) := by
            ext z; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
            exact ⟨fun ⟨hzτ, _, hzH⟩ => ⟨hzτ, hzH⟩,
              fun ⟨hzτ, hzH⟩ => ⟨hzτ, subset_convexHull ℝ _ hzτ, hzH⟩⟩
          rw [← h2, hset] at hyH; exact hyH
        -- Both filtered faces lie in `pullTriang rank (F₁.filter (· ∈ H))`.
        set VH := faceVertices F₁ H
        have hVH_eq₂ : faceVertices F₂ H = VH := by
          have hF₁_sub := (polytopeFacets_spec hV hF₁).1
          have hF₂_sub := (polytopeFacets_spec hV hF₂).1
          ext z
          simp only [VH, mem_faceVertices, (polytopeFacets_spec hV hF₁).2.2.2.1,
            (polytopeFacets_spec hV hF₂).2.2.2.1]
          constructor
          · rintro ⟨hz₂, hzH⟩
            have hzV : z ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
              rw [← polytopeVertices_coe]; exact hF₂_sub hz₂
            have hz_ext₁ : z ∈ (convexHull ℝ (F₁ : Set E)).extremePoints ℝ :=
              ⟨hzH.1, fun a ha b hb hseg =>
                hzV.2 ((polytopeFacets_spec hV hF₁).2.2.1.subset ha)
                  ((polytopeFacets_spec hV hF₁).2.2.1.subset hb) hseg⟩
            rw [← polytopeVertices_coe, (polytopeFacets_spec hV hF₁).2.2.2.1] at hz_ext₁
            exact ⟨hz_ext₁, hzH⟩
          · rintro ⟨hz₁, hzH⟩
            have hzV : z ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
              rw [← polytopeVertices_coe]; exact hF₁_sub hz₁
            have hz_ext₂ : z ∈ (convexHull ℝ (F₂ : Set E)).extremePoints ℝ :=
              ⟨hzH.2, fun a ha b hb hseg =>
                hzV.2 ((polytopeFacets_spec hV hF₂).2.2.1.subset ha)
                  ((polytopeFacets_spec hV hF₂).2.2.1.subset hb) hseg⟩
            rw [← polytopeVertices_coe, (polytopeFacets_spec hV hF₂).2.2.2.1] at hz_ext₂
            exact ⟨hz_ext₂, hzH⟩
        have hα₁_VH := ((hIH_facet F₁ hF₁).2.2.2 H hH_ne hH_conv hH_ext₁ (τ₁.filter (· ∈ H))).mp
          ⟨⟨τ₁, hτ₁, Finset.filter_subset _ _⟩, fun z hz => (Finset.mem_filter.mp hz).2⟩
        have hα₂_VH := ((hIH_facet F₂ hF₂).2.2.2 H hH_ne hH_conv hH_ext₂ (τ₂.filter (· ∈ H))).mp
          ⟨⟨τ₂, hτ₂, Finset.filter_subset _ _⟩, fun z hz => (Finset.mem_filter.mp hz).2⟩
        rw [hVH_eq₂] at hα₂_VH
        have hVH_subF₁ : VH ⊆ F₁ := fun z hz =>
          (polytopeFacets_spec hV hF₁).2.2.2.1 ▸ (mem_faceVertices.mp hz).1
        have hVH_lt : Module.finrank ℝ (vectorSpan ℝ (VH : Set E)) < k := by
          have h1 := Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.mpr hVH_subF₁))
          have h2 := (polytopeFacets_spec hV hF₁).2.2.2.2
          omega
        have hVH_inj : Set.InjOn rank (polytopeVertices VH : Set E) :=
          hinj.mono (Finset.coe_subset.mpr ((polytopeVertices_subset VH).trans
            (hVH_subF₁.trans (polytopeFacets_spec hV hF₁).1)))
        have hy_inter :
            y ∈ convexHull ℝ ((τ₁.filter (· ∈ H) ∩ τ₂.filter (· ∈ H) : Finset E) : Set E) := by
          rw [← hcomplex_inter hVH_lt hVH_inj hα₁_VH hα₂_VH]
          exact ⟨hy₁', hy₂'⟩
        have hsub_inter :
            (τ₁.filter (· ∈ H) ∩ τ₂.filter (· ∈ H) : Finset E) ⊆ insert v₀ τ₁ ∩ insert v₀ τ₂ :=
          fun z hz => by
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp h1).1,
              Finset.mem_insert_of_mem (Finset.mem_filter.mp h2).1⟩
        have hy_final : y ∈ convexHull ℝ ((insert v₀ τ₁ ∩ insert v₀ τ₂ : Finset E) : Set E) :=
          convexHull_mono (Finset.coe_subset.mpr hsub_inter) hy_inter
        exact (convex_convexHull ℝ _).add_smul_sub_mem
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)))
          hy_final ⟨ht.1.le, ht.2⟩ |> fun h => by
            convert h using 1; rw [sub_smul, one_smul, smul_sub]; abel
    exact ⟨hProp1, hProp2,
      fun σ₁ hσ₁ σ₂ hσ₂ => by rw [← Finset.coe_inter]; exact hProp3 σ₁ hσ₁ σ₂ hσ₂,
      fun G h1 h2 h3 α => by rw [hface_def]; exact hProp4 G h1 h2 h3 α⟩

/-! #### Public API for `pullTriang` -/

lemma pullTriang_subset_vertices {rank : E → ℕ} {V : Finset E}
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) {σ : Finset E}
    (hσ : σ ∈ pullTriang rank V) : σ ⊆ polytopeVertices V :=
  ((pullTriang_spec_aux _ V rank rfl hinj).1 σ hσ).1

lemma pullTriang_affineIndependent {rank : E → ℕ} {V : Finset E}
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) {σ : Finset E}
    (hσ : σ ∈ pullTriang rank V) : AffineIndependent ℝ ((↑) : σ → E) :=
  ((pullTriang_spec_aux _ V rank rfl hinj).1 σ hσ).2.1

lemma pullTriang_card {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) {σ : Finset E}
    (hσ : σ ∈ pullTriang rank V) :
    σ.card = Module.finrank ℝ (vectorSpan ℝ (V : Set E)) + 1 :=
  ((pullTriang_spec_aux _ V rank rfl hinj).1 σ hσ).2.2 hV

theorem pullTriang_iUnion_eq {rank : E → ℕ} {V : Finset E}
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) :
    (⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E) :=
  (pullTriang_spec_aux _ V rank rfl hinj).2.1

theorem pullTriang_inter_eq {rank : E → ℕ} {V : Finset E}
    (hinj : Set.InjOn rank (polytopeVertices V : Set E))
    {σ₁ σ₂ : Finset E} (hσ₁ : σ₁ ∈ pullTriang rank V) (hσ₂ : σ₂ ∈ pullTriang rank V) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
      convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) :=
  (pullTriang_spec_aux _ V rank rfl hinj).2.2.1 σ₁ hσ₁ σ₂ hσ₂

theorem pullTriang_hereditary {rank : E → ℕ} {V : Finset E}
    (hinj : Set.InjOn rank (polytopeVertices V : Set E))
    {G : Set E} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_ext : IsExtreme ℝ (convexHull ℝ (V : Set E)) G) (α : Finset E) :
    ((∃ σ ∈ pullTriang rank V, α ⊆ σ) ∧ (α : Set E) ⊆ G) ↔
      ∃ τ ∈ pullTriang rank (faceVertices V G), α ⊆ τ :=
  (pullTriang_spec_aux _ V rank rfl hinj).2.2.2 G hG_ne hG_conv hG_ext α

/-- Any two distinct affinely independent simplices meeting face-to-face are `AEDisjoint` for
Lebesgue measure. -/
theorem pairwise_aedisjoint_of_conforming [MeasurableSpace E] [BorelSpace E]
    {T : Finset (Finset E)}
    (hind : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E))
    (hinter : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) :
    (T : Set (Finset E)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure E))
        (fun σ : Finset E => convexHull ℝ (σ : Set E))) := by
  classical
  intro σ₁ hσ₁ σ₂ hσ₂ hne
  change volume (convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E)) = 0
  rw [hinter σ₁ hσ₁ σ₂ hσ₂, ← Finset.coe_inter]
  have hcard_le : ∀ σ ∈ T, σ.card ≤ Module.finrank ℝ E + 1 := by
    intro σ hσ
    rcases σ.eq_empty_or_nonempty with rfl | hneσ
    · simp
    · have hpos := hneσ.card_pos
      have h1 := (hind σ hσ).finrank_vectorSpan
        (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
      have hrange : Set.range (Subtype.val : ↥σ → E) = (σ : Set E) := by
        ext x; simp
      rw [hrange] at h1
      have h2 := Submodule.finrank_le (vectorSpan ℝ (σ : Set E))
      omega
  have hcard1 := hcard_le σ₁ hσ₁
  have hcard2 := hcard_le σ₂ hσ₂
  have hcard_lt : (σ₁ ∩ σ₂).card ≤ Module.finrank ℝ E := by
    by_contra hgt; push Not at hgt
    have hle1 : (σ₁ ∩ σ₂).card ≤ σ₁.card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (σ₁ ∩ σ₂).card ≤ σ₂.card := Finset.card_le_card Finset.inter_subset_right
    have heq1 : σ₁ ∩ σ₂ = σ₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : σ₁ ∩ σ₂ = σ₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  rcases (σ₁ ∩ σ₂).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, Finset.coe_empty, convexHull_empty, measure_empty]
  · have hvs_ne : vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) ≠ ⊤ := by
      intro htop
      have hind_sub : AffineIndependent ℝ (Subtype.val : ↥(σ₁ ∩ σ₂ : Finset E) → E) :=
        (hind σ₁ hσ₁).comp_embedding
          ⟨fun v : ↥(σ₁ ∩ σ₂ : Finset E) => (⟨v.val, Finset.inter_subset_left v.property⟩ : ↥σ₁),
            fun _ _ h => Subtype.ext (congrArg (fun x : ↥σ₁ => (x : E)) h)⟩
      have hpos := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
      have hdim_eq := hind_sub.finrank_vectorSpan
        (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
      have hrange : Set.range (Subtype.val : ↥(σ₁ ∩ σ₂ : Finset E) → E) =
          ((σ₁ ∩ σ₂ : Finset E) : Set E) := by ext x; simp
      rw [hrange, htop, finrank_top] at hdim_eq
      omega
    have hsub : convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) ⊆
        (fun v : E => x₀ + v) '' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) := by
      intro y hy
      have hy' : y - x₀ ∈ vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
        rw [← vectorSpan_convexHull_eq]
        exact vsub_mem_vectorSpan ℝ hy (subset_convexHull ℝ _ hx₀)
      exact ⟨y - x₀, hy', add_sub_cancel x₀ y⟩
    have hpre : (fun v : E => x₀ + v) '' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) =
        (fun y : E => -x₀ + y) ⁻¹' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hy; exact ⟨-x₀ + y, hy, by simp⟩
    refine measure_mono_null hsub ?_
    rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume _ hvs_ne]

/-- Distinct simplices in a full-dimensional pulling triangulation intersect in a lower-dimensional
simplex, hence are pairwise `AEDisjoint` for Lebesgue measure. -/
theorem pullTriang_pairwise_aedisjoint [MeasurableSpace E] [BorelSpace E]
    {rank : E → ℕ} {V : Finset E} (_hV : V.Nonempty)
    (_hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = Module.finrank ℝ E)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) :
    (pullTriang rank V : Set (Finset E)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure E))
        (fun σ : Finset E => convexHull ℝ (σ : Set E))) :=
  pairwise_aedisjoint_of_conforming
    (fun _ hσ => pullTriang_affineIndependent hinj hσ)
    (fun _ hσ₁ _ hσ₂ => pullTriang_inter_eq hinj hσ₁ hσ₂)

/-- **Volume Additivity for Pulling Triangulations:**
for a full-dimensional polytope `convexHull ℝ V`, its volume is the sum of the volumes of the
simplices in `pullTriang rank V`. -/
theorem volume_convexHull_eq_sum_pullTriang [MeasurableSpace E] [BorelSpace E]
    {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = Module.finrank ℝ E)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) :
    volume (convexHull ℝ (V : Set E)) =
      ∑ σ ∈ pullTriang rank V, volume (convexHull ℝ (σ : Set E)) := by
  classical
  rw [← pullTriang_iUnion_eq hinj]
  have hcov : (⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E)) =
      ⋃ σ : pullTriang rank V, convexHull ℝ (σ.val : Set E) := by ext x; simp
  rw [hcov]
  have hpw : Pairwise (Function.onFun (AEDisjoint (volume : Measure E))
      (fun σ : pullTriang rank V => convexHull ℝ (σ.val : Set E))) := fun σ₁ σ₂ hne =>
    pullTriang_pairwise_aedisjoint hV hfull hinj σ₁.property σ₂.property (fun h =>
      hne (Subtype.ext h))
  rw [measure_iUnion₀ hpw (fun σ =>
      (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet),
    tsum_fintype, Finset.univ_eq_attach,
    Finset.sum_attach (pullTriang rank V) (fun σ => volume (convexHull ℝ (σ : Set E)))]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every finite set `V : Finset E` admits an injective vertex ranking `rank : E → ℕ`. -/
lemma exists_injOn_rank (U : Finset E) : ∃ rank : E → ℕ, Set.InjOn rank (U : Set E) := by
  classical
  let e : U ≃ Fin U.card := U.equivFin
  refine ⟨fun x => if hx : x ∈ U then (e ⟨x, hx⟩).val else 0, ?_⟩
  intro x hx y hy hEq
  have hx' : x ∈ U := Finset.mem_coe.mp hx
  have hy' : y ∈ U := Finset.mem_coe.mp hy
  simp only [hx', hy', ↓reduceDIte] at hEq
  exact congrArg Subtype.val (e.injective (Fin.ext hEq))

/-! #### Conforming Triangulation of Polyhedral Subdivisions and Boundaries -/

/-- The pulling triangulation of a finite collection `cells : Finset (Finset E)` of polytopes with
respect to a single shared vertex ranking `rank : E → ℕ`. -/
@[expose]
noncomputable def subdivisionPullTriang (rank : E → ℕ) (cells : Finset (Finset E)) :
    Finset (Finset E) := by
  classical exact cells.biUnion fun V => pullTriang rank V

/-- **Conforming Triangulation of a Face-to-Face Polyhedral Subdivision:**
if `cells : Finset (Finset E)` is a face-to-face polyhedral subdivision (for all `V₁, V₂ ∈ cells`,
`conv V₁ ∩ conv V₂` is an extreme subset of both `conv V₁` and `conv V₂`), and `rank : E → ℕ` is
injective on `⋃ V ∈ cells, polytopeVertices V`, then `subdivisionPullTriang rank cells` covers
`⋃ V ∈ cells, conv V` and satisfies face-to-face conformity `conv σ₁ ∩ conv σ₂ = conv (σ₁ ∩ σ₂)`
across ALL simplices (even from different cells!). -/
theorem subdivisionPullTriang_iUnion_eq {rank : E → ℕ} {cells : Finset (Finset E)}
    (hinj : Set.InjOn rank (⋃ V ∈ cells, (polytopeVertices V : Set E))) :
    (⋃ σ ∈ subdivisionPullTriang rank cells, convexHull ℝ (σ : Set E)) =
      ⋃ V ∈ cells, convexHull ℝ (V : Set E) := by
  classical
  ext x
  simp only [subdivisionPullTriang, mem_iUnion, Finset.mem_biUnion, exists_prop]
  constructor
  · rintro ⟨σ, ⟨V, hV, hσ⟩, hxσ⟩
    have hinjV : Set.InjOn rank (polytopeVertices V : Set E) :=
      hinj.mono fun v hv => mem_biUnion hV hv
    exact ⟨V, hV, (pullTriang_iUnion_eq hinjV) ▸ mem_biUnion hσ hxσ⟩
  · rintro ⟨V, hV, hxV⟩
    have hinjV : Set.InjOn rank (polytopeVertices V : Set E) :=
      hinj.mono fun v hv => mem_biUnion hV hv
    rw [← pullTriang_iUnion_eq hinjV] at hxV
    rcases mem_iUnion₂.mp hxV with ⟨σ, hσ, hxσ⟩
    exact ⟨σ, ⟨V, hV, hσ⟩, hxσ⟩

theorem subdivisionPullTriang_inter_eq {rank : E → ℕ} {cells : Finset (Finset E)}
    (hface : ∀ V₁ ∈ cells, ∀ V₂ ∈ cells,
      IsExtreme ℝ (convexHull ℝ (V₁ : Set E))
        (convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E)))
    (hinj : Set.InjOn rank (⋃ V ∈ cells, (polytopeVertices V : Set E)))
    {σ₁ σ₂ : Finset E}
    (hσ₁ : σ₁ ∈ subdivisionPullTriang rank cells)
    (hσ₂ : σ₂ ∈ subdivisionPullTriang rank cells) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
      convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) := by
  classical
  rw [← Finset.coe_inter]
  apply Set.Subset.antisymm _ (Set.subset_inter
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  rcases Finset.mem_biUnion.mp hσ₁ with ⟨V₁, hV₁, hσ₁V⟩
  rcases Finset.mem_biUnion.mp hσ₂ with ⟨V₂, hV₂, hσ₂V⟩
  have hinj₁ : Set.InjOn rank (polytopeVertices V₁ : Set E) :=
    hinj.mono fun v hv => mem_biUnion hV₁ hv
  have hinj₂ : Set.InjOn rank (polytopeVertices V₂ : Set E) :=
    hinj.mono fun v hv => mem_biUnion hV₂ hv
  set G : Set E := convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E)
  rintro x ⟨hx₁, hx₂⟩
  have hxG : x ∈ G :=
    ⟨(pullTriang_iUnion_eq hinj₁) ▸ mem_biUnion hσ₁V hx₁,
      (pullTriang_iUnion_eq hinj₂) ▸ mem_biUnion hσ₂V hx₂⟩
  have hG_ne : G.Nonempty := ⟨x, hxG⟩
  have hG_conv : Convex ℝ G := (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
  have hG_ext₁ : IsExtreme ℝ (convexHull ℝ (V₁ : Set E)) G := hface V₁ hV₁ V₂ hV₂
  have hG_ext₂ : IsExtreme ℝ (convexHull ℝ (V₂ : Set E)) G := by
    simpa [G, inter_comm] using hface V₂ hV₂ V₁ hV₁
  -- Restrict `σ₁, σ₂` to `G`: `x ∈ conv(σ₁ ∩ G)` and `x ∈ conv(σ₂ ∩ G)`.
  have hσ₁_subP : convexHull ℝ (σ₁ : Set E) ⊆ convexHull ℝ (V₁ : Set E) := by
    rw [← pullTriang_iUnion_eq hinj₁]
    exact fun y hy => mem_biUnion hσ₁V hy
  have hσ₂_subP : convexHull ℝ (σ₂ : Set E) ⊆ convexHull ℝ (V₂ : Set E) := by
    rw [← pullTriang_iUnion_eq hinj₂]
    exact fun y hy => mem_biUnion hσ₂V hy
  have hx₁' : x ∈ convexHull ℝ ((σ₁.filter (· ∈ G) : Finset E) : Set E) := by
    have hExt : IsExtreme ℝ (convexHull ℝ (σ₁ : Set E)) (convexHull ℝ (σ₁ : Set E) ∩ G) :=
      ⟨inter_subset_left, fun a ha b hb z hz hseg =>
        ⟨ha, hG_ext₁.left_mem_of_mem_openSegment (hσ₁_subP ha) (hσ₁_subP hb) hz.2 hseg⟩⟩
    have h2 := convexHull_inter_eq_of_isExtreme hExt ((convex_convexHull ℝ _).inter hG_conv)
    have hmem : x ∈ convexHull ℝ (σ₁ : Set E) ∩ G := ⟨hx₁, hxG⟩
    have hset : (σ₁ : Set E) ∩ (convexHull ℝ (σ₁ : Set E) ∩ G) =
        ((σ₁.filter (· ∈ G) : Finset E) : Set E) := by
      ext z; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, subset_convexHull ℝ _ h1, h3⟩⟩
    rw [← h2, hset] at hmem; exact hmem
  have hx₂' : x ∈ convexHull ℝ ((σ₂.filter (· ∈ G) : Finset E) : Set E) := by
    have hExt : IsExtreme ℝ (convexHull ℝ (σ₂ : Set E)) (convexHull ℝ (σ₂ : Set E) ∩ G) :=
      ⟨inter_subset_left, fun a ha b hb z hz hseg =>
        ⟨ha, hG_ext₂.left_mem_of_mem_openSegment (hσ₂_subP ha) (hσ₂_subP hb) hz.2 hseg⟩⟩
    have h2 := convexHull_inter_eq_of_isExtreme hExt ((convex_convexHull ℝ _).inter hG_conv)
    have hmem : x ∈ convexHull ℝ (σ₂ : Set E) ∩ G := ⟨hx₂, hxG⟩
    have hset : (σ₂ : Set E) ∩ (convexHull ℝ (σ₂ : Set E) ∩ G) =
        ((σ₂.filter (· ∈ G) : Finset E) : Set E) := by
      ext z; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, subset_convexHull ℝ _ h1, h3⟩⟩
    rw [← h2, hset] at hmem; exact hmem
  -- Identify the vertex sets of `G` from `V₁` and `V₂`.
  set VG := faceVertices V₁ G
  have hVG_eq : faceVertices V₂ G = VG := by
    ext z; simp only [VG, mem_faceVertices]
    constructor
    · rintro ⟨hz₂, hzG⟩
      have hz₂' : z ∈ (convexHull ℝ (V₂ : Set E)).extremePoints ℝ := by
        rw [← polytopeVertices_coe]; exact hz₂
      have hz_extG : z ∈ G.extremePoints ℝ :=
        ⟨hzG, fun a ha b hb hseg => hz₂'.2 (hG_ext₂.subset ha) (hG_ext₂.subset hb) hseg⟩
      have hz_ext₁ : z ∈ (convexHull ℝ (V₁ : Set E)).extremePoints ℝ :=
        ⟨hG_ext₁.subset hzG, fun a ha b hb hseg =>
          hz_extG.2 (hG_ext₁.left_mem_of_mem_openSegment ha hb hzG hseg)
            (hG_ext₁.right_mem_of_mem_openSegment ha hb hzG hseg) hseg⟩
      rw [← polytopeVertices_coe] at hz_ext₁
      exact ⟨hz_ext₁, hzG⟩
    · rintro ⟨hz₁, hzG⟩
      have hz₁' : z ∈ (convexHull ℝ (V₁ : Set E)).extremePoints ℝ := by
        rw [← polytopeVertices_coe]; exact hz₁
      have hz_extG : z ∈ G.extremePoints ℝ :=
        ⟨hzG, fun a ha b hb hseg => hz₁'.2 (hG_ext₁.subset ha) (hG_ext₁.subset hb) hseg⟩
      have hz_ext₂ : z ∈ (convexHull ℝ (V₂ : Set E)).extremePoints ℝ :=
        ⟨hG_ext₂.subset hzG, fun a ha b hb hseg =>
          hz_extG.2 (hG_ext₂.left_mem_of_mem_openSegment ha hb hzG hseg)
            (hG_ext₂.right_mem_of_mem_openSegment ha hb hzG hseg) hseg⟩
      rw [← polytopeVertices_coe] at hz_ext₂
      exact ⟨hz_ext₂, hzG⟩
  obtain ⟨ρ₁, hρ₁, hα₁⟩ := (pullTriang_hereditary hinj₁ hG_ne hG_conv hG_ext₁
    (σ₁.filter (· ∈ G))).mp ⟨⟨σ₁, hσ₁V, Finset.filter_subset _ _⟩,
      fun z hz => (Finset.mem_filter.mp hz).2⟩
  obtain ⟨ρ₂, hρ₂, hα₂⟩ := (pullTriang_hereditary hinj₂ hG_ne hG_conv hG_ext₂
    (σ₂.filter (· ∈ G))).mp ⟨⟨σ₂, hσ₂V, Finset.filter_subset _ _⟩,
      fun z hz => (Finset.mem_filter.mp hz).2⟩
  rw [hVG_eq] at hρ₂
  have hinjG : Set.InjOn rank (polytopeVertices VG : Set E) :=
    hinj₁.mono (Finset.coe_subset.mpr ((polytopeVertices_subset VG).trans
      (fun v hv => (mem_faceVertices.mp hv).1)))
  have hind₁ := pullTriang_affineIndependent hinjG hρ₁
  have hind₂ := pullTriang_affineIndependent hinjG hρ₂
  have hx12 : x ∈ convexHull ℝ ((ρ₁ ∩ ρ₂ : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← pullTriang_inter_eq hinjG hρ₁ hρ₂]
    exact ⟨convexHull_mono (Finset.coe_subset.mpr hα₁) hx₁',
      convexHull_mono (Finset.coe_subset.mpr hα₂) hx₂'⟩
  have hstep1 : x ∈ convexHull ℝ (((σ₁.filter (· ∈ G)) ∩ (ρ₁ ∩ ρ₂) : Finset E) : Set E) := by
    rw [← convexHull_inter_eq_of_affineIndependent hind₁ hα₁ Finset.inter_subset_left]
    exact ⟨hx₁', hx12⟩
  have hstep2 : x ∈ convexHull ℝ
      ((((σ₁.filter (· ∈ G)) ∩ (ρ₁ ∩ ρ₂)) ∩ (σ₂.filter (· ∈ G)) : Finset E) : Set E) := by
    rw [← convexHull_inter_eq_of_affineIndependent hind₂
      (Finset.inter_subset_right.trans Finset.inter_subset_right) hα₂]
    exact ⟨hstep1, hx₂'⟩
  refine convexHull_mono (Finset.coe_subset.mpr ?_) hstep2
  intro z hz
  simp only [Finset.mem_inter, Finset.mem_filter] at hz ⊢
  exact ⟨hz.1.1.1, hz.2.1⟩

/-- Conforming boundary triangulation of all facets of `convexHull ℝ V` without adding vertices. -/
@[expose]
noncomputable def boundaryPullTriang (rank : E → ℕ) (V : Finset E) : Finset (Finset E) :=
  subdivisionPullTriang rank (polytopeFacets V)

theorem boundaryPullTriang_iUnion_eq {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) :
    (⋃ σ ∈ boundaryPullTriang rank V, convexHull ℝ (σ : Set E)) =
      ⋃ F ∈ polytopeFacets V, convexHull ℝ (F : Set E) := by
  refine subdivisionPullTriang_iUnion_eq (hinj.mono ?_)
  intro v hv
  rcases mem_iUnion₂.mp hv with ⟨F, hF, hvF⟩
  have hspec := polytopeFacets_spec hV hF
  exact Finset.mem_coe.mpr (hspec.1 (hspec.2.2.2.1 ▸ Finset.mem_coe.mp hvF))

theorem boundaryPullTriang_inter_eq {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E))
    {σ₁ σ₂ : Finset E} (hσ₁ : σ₁ ∈ boundaryPullTriang rank V)
    (hσ₂ : σ₂ ∈ boundaryPullTriang rank V) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
      convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) := by
  refine subdivisionPullTriang_inter_eq ?_ (hinj.mono ?_) hσ₁ hσ₂
  · intro F₁ hF₁ F₂ hF₂
    exact isExtreme_inter_left (polytopeFacets_spec hV hF₁).2.2.1
      (polytopeFacets_spec hV hF₂).2.2.1
  · intro v hv
    rcases mem_iUnion₂.mp hv with ⟨F, hF, hvF⟩
    have hspec := polytopeFacets_spec hV hF
    exact Finset.mem_coe.mpr (hspec.1 (hspec.2.2.2.1 ▸ Finset.mem_coe.mp hvF))

end PullingTriangulation

end

end ConvexGeom
