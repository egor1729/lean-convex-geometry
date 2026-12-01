/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Projection
public import ConvexGeom.Spherical.HausdorffMeasure
public import ConvexGeom.Volume.HausdorffMeasure
public import ConvexGeom.Volume.Isoperimetric

import ConvexGeom.Volume.Continuity
import ConvexGeom.Volume.DirectionalSteiner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Outer Minkowski Surface Area and `(d - 1)`-Dimensional Hausdorff Measure

This file establishes the fundamental measure bridge between outer Minkowski content
`ConvexGeom.minkowskiSurfaceArea` and normalized `(d - 1)`-dimensional Euclidean Hausdorff measure
`μHE[d - 1]` on the boundary `frontier K` of any full-dimensional convex body `K : ConvexBody E`:
$$\mathrm{minkowskiSurfaceArea}(K) = \mu\mathcal{H}_{\mathrm{Eucl}}^{d - 1}(\partial K).$$

## Proof architecture

1. **Boundary monotonicity (`euclideanHausdorffMeasure_frontier_mono`):**
   for convex bodies `K₁ ⊆ K₂`, the 1-Lipschitz metric projection `metricProj K₁` maps
   `frontier K₂` onto `frontier K₁` (via supporting outer normal rays), immediately giving
   `μHE[k] (frontier K₁) ≤ μHE[k] (frontier K₂)`.
2. **Dimension `1`:** every full-dimensional convex body is a positive-radius closed ball `[a, b]`,
   where both `minkowskiSurfaceArea` and `μHE[0] (frontier ·)` equal `2`.
3. **Full-dimensional H-polytopes (`d ≥ 2`):**
   for a compact convex intersection of halfspaces `P = ⋂ i, {x | ⟪x, u i⟫ ≤ h i}` with distinct
   unit normals and nonempty interior, the outward normal prisms `Q i t` over the facets `F i` are
   pairwise disjoint subsets of `(P + t • B₁) \ P` of volume `t * μHE[d - 1] (F i)`, while the
   complement lies in the `t`-neighborhood of the `(d - 2)`-dimensional ridge skeleton
   `⋃_{i ≠ j} (F i ∩ F j)`, whose volume is `O(t²)`.
4. **Circumscribed polytope sandwich and Brunn–Minkowski concavity:**
   for any convex body `K` with `0 ∈ interior K` and `ε > 0`, intersecting supporting halfspaces
   over a fine net of `S^{d-1}` produces a circumscribed H-polytope `P` with
   `K ⊆ P ⊆ (1 + ε) • K`. Passing to the limit `ε → 0⁺` via the finite-`t` prism lower bound
   gives `μHE[d - 1] (frontier K) ≤ minkowskiSurfaceArea K`, while passing to the limit via
   Brunn–Minkowski concavity of `t ↦ volume (P + t • B₁) ^ (1 / d)` gives the reverse inequality.

## Main statements

* `ConvexGeom.frontier_subset_image_metricProj_frontier`:
  `frontier K₁ ⊆ metricProj K₁ '' frontier K₂` for convex bodies `K₁ ⊆ K₂`.
* `ConvexGeom.euclideanHausdorffMeasure_frontier_mono`: monotonicity of boundary Hausdorff measure
  under inclusion of convex bodies.
* `ConvexGeom.minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier`:
  `minkowskiSurfaceArea (K : Set E) = (μHE[Module.finrank ℝ E - 1] : Measure E) (frontier K)`
  for every full-dimensional convex body `K`.
* `ConvexGeom.euclideanHausdorffMeasure_sphere_eq`:
  `(μHE[Module.finrank ℝ E - 1] : Measure E) (sphere (0 : E) 1) = d * volume (closedBall 0 1)`.

## References

* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §4.2
* [H. Federer, *Geometric Measure Theory*][federer1969], §3.2.39
-/

open MeasureTheory Measure Metric Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ### 1. Boundary Monotonicity, Scaling, and Translation Invariance -/

/-- If `K₁ ⊆ K₂` are convex bodies, the metric projection `metricProj K₁` maps `frontier K₂` onto
`frontier K₁`. -/
theorem frontier_subset_image_metricProj_frontier
    {K₁ K₂ : ConvexBody E} (hsub : (K₁ : Set E) ⊆ (K₂ : Set E)) :
    frontier (K₁ : Set E) ⊆ metricProj K₁ '' frontier (K₂ : Set E) := by
  intro y hy
  have hyK₁ : y ∈ (K₁ : Set E) := by
    have := hy.1
    rwa [K₁.isClosed.closure_eq] at this
  obtain ⟨u, hu_norm, hu_nc⟩ := exists_supporting_normal_of_mem_frontier K₁ hy
  have hu_le : ∀ z ∈ (K₁ : Set E), ⟪z - y, u⟫ ≤ 0 := (mem_normalCone (S := (K₁ : Set E))).mp hu_nc
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y + t • u ∈ (K₂ : Set E)}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hsub hyK₁⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter
      (K₂.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨R, hR⟩ := K₂.isCompact.isBounded.subset_closedBall (0 : E)
  have hS_bdd : BddAbove S := by
    refine ⟨R + ‖y‖, fun t ht => ?_⟩
    have hmem : ‖y + t • u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ht.2
    have htnorm : ‖t • u‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm, mul_one]
    have htri : ‖t • u‖ ≤ ‖y + t • u‖ + ‖y‖ := by
      have h1 := norm_sub_le (y + t • u) y
      simpa using h1
    linarith
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hfr : y + t₀ • u ∈ frontier (K₂ : Set E) := by
    rw [frontier, K₂.isClosed.closure_eq]
    refine ⟨ht₀_mem.2, ?_⟩
    intro hint
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (y + t₀ • u) hint
    have hmem : y + (t₀ + δ / 2) • u ∈ (K₂ : Set E) :=
      interior_subset (hball (by
        rw [mem_ball, dist_eq_norm]
        have hdiff : (y + (t₀ + δ / 2) • u) - (y + t₀ • u) = (δ / 2) • u := by
          rw [add_smul]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos), hu_norm, mul_one]
        linarith))
    have hinS : t₀ + δ / 2 ∈ S := ⟨by linarith [ht₀_mem.1], hmem⟩
    linarith [le_csSup hS_bdd hinS]
  refine ⟨y + t₀ • u, hfr, ?_⟩
  rw [metricProj_eq_iff]
  refine ⟨hyK₁, fun z hz => ?_⟩
  have hsub_eq : (y + t₀ • u) - y = t₀ • u := by abel
  rw [hsub_eq, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos ht₀_mem.1 (hu_le z hz)

omit [FiniteDimensional ℝ E] in
private lemma frontier_smul_of_pos {c : ℝ} (hc : 0 < c) (s : Set E) :
    frontier (c • s) = c • frontier s := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have heq : (h '' s) = c • s := by ext x; simp [h, Set.mem_smul_set]
  have heq' : (h '' frontier s) = c • frontier s := by ext x; simp [h, Set.mem_smul_set]
  rw [← heq, ← heq', h.image_frontier]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma frontier_vadd_eq (a : E) (s : Set E) : frontier (a +ᵥ s) = a +ᵥ frontier s := by
  let h : E ≃ₜ E := Homeomorph.addLeft a
  have hmem : ∀ A : Set E, h '' A = a +ᵥ A := fun A => by ext x; rfl
  rw [← hmem s, ← hmem (frontier s), h.image_frontier]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Monotonicity of Boundary Hausdorff Measure for Convex Bodies:**
if `K₁ ⊆ K₂`, then `μHE[k] (frontier K₁) ≤ μHE[k] (frontier K₂)` for every `k : ℕ`. -/
theorem euclideanHausdorffMeasure_frontier_mono (k : ℕ)
    {K₁ K₂ : ConvexBody E} (hsub : (K₁ : Set E) ⊆ (K₂ : Set E)) :
    (μHE[k] : Measure E) (frontier (K₁ : Set E)) ≤
      (μHE[k] : Measure E) (frontier (K₂ : Set E)) := by
  have hH : (μH[(k : ℝ)] : Measure E) (frontier (K₁ : Set E)) ≤
      (μH[(k : ℝ)] : Measure E) (frontier (K₂ : Set E)) := by
    calc
      (μH[(k : ℝ)] : Measure E) (frontier (K₁ : Set E))
          ≤ (μH[(k : ℝ)] : Measure E) (metricProj K₁ '' frontier (K₂ : Set E)) :=
            measure_mono (frontier_subset_image_metricProj_frontier hsub)
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (k : ℝ) * (μH[(k : ℝ)] : Measure E) (frontier (K₂ : Set E)) :=
            (lipschitzWith_metricProj K₁).hausdorffMeasure_image_le (Nat.cast_nonneg k) _
      _ = (μH[(k : ℝ)] : Measure E) (frontier (K₂ : Set E)) := by simp
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, smul_apply, ENNReal.smul_def,
    ENNReal.smul_def]
  gcongr

omit [FiniteDimensional ℝ E] in
private lemma euclideanHausdorffMeasure_frontier_smul (k : ℕ) {c : ℝ} (hc : 0 < c) (s : Set E) :
    (μHE[k] : Measure E) (frontier (c • s)) =
      ENNReal.ofReal (c ^ k) * (μHE[k] : Measure E) (frontier s) := by
  rw [frontier_smul_of_pos hc s, Measure.euclideanHausdorffMeasure_smul₀ k hc.ne',
    ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_pow hc.le, ENNReal.coe_pow]
  congr 1
  rw [ENNReal.ofReal_eq_coe_nnreal hc.le]
  congr 1
  ext
  simp [Real.norm_eq_abs, abs_of_pos hc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma euclideanHausdorffMeasure_vadd (k : ℕ) (a : E) (s : Set E) :
    (μHE[k] : Measure E) (a +ᵥ s) = (μHE[k] : Measure E) s := by
  have heq : a +ᵥ s = (fun x : E => a + x) '' s := by ext x; rfl
  rw [heq]
  exact (isometry_add_left a).euclideanHausdorffMeasure_image s

private lemma minkowskiSurfaceArea_vadd (a : E) (s : Set E) :
    minkowskiSurfaceArea (a +ᵥ s) = minkowskiSurfaceArea s := by
  unfold minkowskiSurfaceArea minkowskiFirstDiff
  congr 1
  funext t
  have h1 : (a +ᵥ s) + t • closedBall (0 : E) 1 = a +ᵥ (s + t • closedBall (0 : E) 1) := by
    rw [vadd_add_assoc]
  have hvol : ∀ A : Set E, volume (a +ᵥ A) = volume A := fun A => by
    have : a +ᵥ A = (fun x => -a + x) ⁻¹' A := by
      ext x
      simp only [mem_vadd_set, mem_preimage, vadd_eq_add]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨-a + x, hx, by abel⟩
    rw [this, measure_preimage_add]
  rw [h1, hvol, hvol]

/-! ### 2. Dimension 1 Case -/

private lemma minkowskiSurfaceArea_eq_hausdorff_dim_one
    (hd : Module.finrank ℝ E = 1) (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (μHE[Module.finrank ℝ E - 1] : Measure E) (frontier (K : Set E)) := by
  have hd_pos : 0 < Module.finrank ℝ E := by omega
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hd_pos
  let u₀ : E := (stdOrthonormalBasis ℝ E) ⟨0, hd_pos⟩
  have hu₀ : ‖u₀‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 _
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have htop : Submodule.span ℝ {u₀} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    exact exists_smul_eq_of_finrank_eq_one hd hu₀_ne
  let e : E ≃ₗᵢ[ℝ] ℝ :=
    ((LinearIsometryEquiv.toSpanUnitSingleton u₀ hu₀).trans
      (LinearIsometryEquiv.ofTop E _ htop)).symm
  let J : Set ℝ := e '' (K : Set E)
  have hJc : IsCompact J := K.isCompact.image e.continuous
  have hJconv : Convex ℝ J := K.convex.linear_image e.toLinearMap
  have hJne : J.Nonempty := K.nonempty.image e
  have hJint : (interior J).Nonempty := by
    rcases hKint with ⟨x₀, hx₀⟩
    refine ⟨e x₀, ?_⟩
    have hJimg : J = e.toHomeomorph '' (K : Set E) := rfl
    rw [hJimg, ← e.toHomeomorph.image_interior]
    exact ⟨x₀, hx₀, rfl⟩
  set a := sInf J
  set b := sSup J
  have ha_mem : a ∈ J := hJc.isClosed.csInf_mem hJne hJc.isBounded.bddBelow
  have hb_mem : b ∈ J := hJc.isClosed.csSup_mem hJne hJc.isBounded.bddAbove
  have hab : a < b := by
    rcases hJint with ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
    have h1 : t₀ - δ / 2 ∈ J := interior_subset (hball (by
      rw [mem_ball, Real.dist_eq, show t₀ - δ / 2 - t₀ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; linarith))
    have h2 : t₀ + δ / 2 ∈ J := interior_subset (hball (by
      rw [mem_ball, Real.dist_eq, show t₀ + δ / 2 - t₀ = δ / 2 by ring,
        abs_of_pos (half_pos hδ_pos)]; linarith))
    have hle1 : a ≤ t₀ - δ / 2 := csInf_le hJc.isBounded.bddBelow h1
    have hle2 : t₀ + δ / 2 ≤ b := le_csSup hJc.isBounded.bddAbove h2
    linarith
  have hJeq : J = Icc a b := by
    refine Subset.antisymm (fun t ht => ⟨csInf_le hJc.isBounded.bddBelow ht,
      le_csSup hJc.isBounded.bddAbove ht⟩) (hJconv.ordConnected.out ha_mem hb_mem)
  set c : E := e.symm ((a + b) / 2)
  set r : ℝ := (b - a) / 2
  have hr_pos : 0 < r := half_pos (sub_pos.mpr hab)
  have hKeq : (K : Set E) = closedBall c r := by
    ext x
    have hiff : x ∈ (K : Set E) ↔ e x ∈ J :=
      ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx]⟩
    rw [hiff, hJeq, mem_Icc, mem_closedBall, dist_eq_norm, ← e.norm_map, map_sub,
      e.apply_symm_apply, Real.norm_eq_abs, abs_le]
    dsimp only [r]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hKeq, minkowskiSurfaceArea_closedBall c hr_pos, hd, Nat.sub_self, pow_zero,
    ENNReal.ofReal_one, Nat.cast_one, one_mul, one_mul, Measure.euclideanHausdorffMeasure_zero]
  have hvol : volume (closedBall (0 : E) 1) = 2 := by
    have himg : closedBall (0 : E) 1 = e ⁻¹' closedBall (0 : ℝ) 1 := by
      ext x; simp [mem_closedBall, dist_zero_right]
    rw [himg, e.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      Real.volume_closedBall]
    norm_num
  have hfr : frontier (closedBall c r) = {e.symm a, e.symm b} := by
    have hfrJ : frontier (Icc a b) = {a, b} := by rw [frontier_Icc hab.le]
    have hfrK : frontier (K : Set E) = e.toHomeomorph.symm '' frontier J := by
      have : (K : Set E) = e.toHomeomorph.symm '' J := by
        ext x
        constructor
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      rw [this, e.toHomeomorph.symm.image_frontier]
    rw [← hKeq, hfrK, hJeq, hfrJ, image_pair]
    rfl
  have hne : e.symm a ≠ e.symm b := fun h => hab.ne (e.symm.injective h)
  rw [hvol, hfr, show ({e.symm a, e.symm b} : Set E) = {e.symm a} ∪ {e.symm b} from rfl,
    measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
    hausdorffMeasure_zero_singleton, hausdorffMeasure_zero_singleton]
  norm_num

/-! ### 3. Full-Dimensional H-Polytopes (`d ≥ 2`) -/

section HPolytope

/-- Volume of the `t`-neighborhood of a bounded subset of a codimension-2 subspace is `O(t²)`. -/
private lemma volume_subspace_codim2_add_ball_le
    {W : Submodule ℝ E} (hW : Module.finrank ℝ Wᗮ = 2)
    {A : Set E} (hA_bdd : Bornology.IsBounded A) {x₀ : E} (hA_sub : A ⊆ x₀ +ᵥ (W : Set E)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      volume (A + t • closedBall (0 : E) 1) ≤ C * ENNReal.ofReal (t ^ 2) := by
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (W × Wᗮ) :=
    { toFun := fun x => WithLp.toLp 2 (W.orthogonalProjectionOnto x, Wᗮ.orthogonalProjectionOnto x)
      invFun := fun p => (p.ofLp.1 : E) + (p.ofLp.2 : E)
      map_add' := fun x y => WithLp.ofLp_injective 2 (Prod.ext (map_add _ x y) (map_add _ x y))
      map_smul' := fun c x => WithLp.ofLp_injective 2 (Prod.ext (map_smul _ c x) (map_smul _ c x))
      left_inv := fun x => W.starProjection_add_starProjection_orthogonal x
      right_inv := fun p => by
        have h1 : W.orthogonalProjectionOnto ((p.ofLp.1 : E) + (p.ofLp.2 : E)) = p.ofLp.1 := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p.ofLp.1,
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr p.ofLp.2.2, add_zero]
        have h2 : Wᗮ.orthogonalProjectionOnto ((p.ofLp.1 : E) + (p.ofLp.2 : E)) = p.ofLp.2 := by
          have hp1 : (p.ofLp.1 : E) ∈ Wᗮᗮ := by
            rw [Submodule.orthogonal_orthogonal]; exact p.ofLp.1.2
          rw [map_add, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hp1, zero_add,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p.ofLp.2]
        exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)
      norm_map' := fun x => by
        set y : WithLp 2 (W × Wᗮ) :=
          WithLp.toLp 2 (W.orthogonalProjectionOnto x, Wᗮ.orthogonalProjectionOnto x)
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          have horth :
              ⟪(W.orthogonalProjectionOnto x : E), (Wᗮ.orthogonalProjectionOnto x : E)⟫ = 0 :=
            (Wᗮ.orthogonalProjectionOnto x).2 _ (W.orthogonalProjectionOnto x).2
          have hsum :
              (W.orthogonalProjectionOnto x : E) + (Wᗮ.orthogonalProjectionOnto x : E) = x :=
            W.starProjection_add_starProjection_orthogonal x
          conv_rhs => rw [← hsum]
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
          rfl
        nlinarith [norm_nonneg x, norm_nonneg y] }
  obtain ⟨R, hR⟩ := (hA_bdd.vadd (-x₀)).subset_closedBall (0 : E)
  set R' : ℝ := max R 0
  have hA0 : ∀ y ∈ (-x₀) +ᵥ A, y ∈ (W : Set E) ∧ ‖y‖ ≤ R' := by
    rintro y ⟨a, ha, rfl⟩
    rcases hA_sub ha with ⟨w, hw, rfl⟩
    refine ⟨by simpa [vadd_eq_add] using hw, ?_⟩
    have h1 : ‖(-x₀) +ᵥ (x₀ +ᵥ w)‖ ≤ R := by
      have := hR ⟨x₀ +ᵥ w, ha, rfl⟩
      simpa [mem_closedBall, dist_zero_right] using this
    exact h1.trans (le_max_left R 0)
  let φ : E ≃ᵐ W × Wᗮ := e.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (W × Wᗮ)).symm
  have hφ : MeasurePreserving φ volume volume :=
    e.measurePreserving.trans (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod W Wᗮ)
  refine ⟨volume (closedBall (0 : W) (R' + 1)) * volume (closedBall (0 : Wᗮ) 1),
    ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (isCompact_closedBall _ _).measure_lt_top.ne, fun {t} ht0 ht1 => ?_⟩
  have hshift : volume (A + t • closedBall (0 : E) 1) =
      volume (((-x₀) +ᵥ A) + t • closedBall (0 : E) 1) := by
    have heq : ((-x₀) +ᵥ A) + t • closedBall (0 : E) 1 =
        (fun x => x₀ + x) ⁻¹' (A + t • closedBall (0 : E) 1) := by
      ext x
      simp only [mem_preimage, Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
        exact ⟨a, ha, b, hb, by abel⟩
      · rintro ⟨a, ha, b, hb, h⟩
        refine ⟨-x₀ + a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
        calc
          -x₀ + a + b = -x₀ + (a + b) := by abel
          _ = -x₀ + (x₀ + x) := by rw [h]
          _ = x := by abel
    rw [heq, measure_preimage_add]
  rw [hshift]
  have hsub_prod : φ '' (((-x₀) +ᵥ A) + t • closedBall (0 : E) 1) ⊆
      closedBall (0 : W) (R' + 1) ×ˢ closedBall (0 : Wᗮ) t := by
    rintro _ ⟨z, ⟨y, hy, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    have ⟨hyW, hyR⟩ := hA0 y hy
    have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
    have htb : ‖t • b‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      change ‖W.orthogonalProjectionOnto (y + t • b)‖ ≤ R' + 1
      rw [map_add]
      calc
        ‖W.orthogonalProjectionOnto y + W.orthogonalProjectionOnto (t • b)‖
            ≤ ‖W.orthogonalProjectionOnto y‖ + ‖W.orthogonalProjectionOnto (t • b)‖ :=
              norm_add_le _ _
        _ ≤ ‖y‖ + ‖t • b‖ := add_le_add (Submodule.norm_orthogonalProjectionOnto_apply_le W y)
              (Submodule.norm_orthogonalProjectionOnto_apply_le W (t • b))
        _ ≤ R' + 1 := by linarith
    · rw [mem_closedBall, dist_zero_right]
      change ‖Wᗮ.orthogonalProjectionOnto (y + t • b)‖ ≤ t
      have hy0 : Wᗮ.orthogonalProjectionOnto y = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
        exact hyW
      rw [map_add, hy0, zero_add]
      exact (Submodule.norm_orthogonalProjectionOnto_apply_le Wᗮ (t • b)).trans htb
  have hvol_t : volume (closedBall (0 : Wᗮ) t) =
      ENNReal.ofReal (t ^ 2) * volume (closedBall (0 : Wᗮ) 1) := by
    have hWpos : 0 < Module.finrank ℝ Wᗮ := by omega
    have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hWpos
    rw [Measure.addHaar_closedBall (volume : Measure Wᗮ) 0 ht0.le, hW,
      ← Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure Wᗮ) 0 1]
  calc
    volume (((-x₀) +ᵥ A) + t • closedBall (0 : E) 1)
        = volume (φ '' (((-x₀) +ᵥ A) + t • closedBall (0 : E) 1)) := by
          rw [← hφ.measure_preimage_emb φ.measurableEmbedding, preimage_image_eq _ φ.injective]
    _ ≤ volume (closedBall (0 : W) (R' + 1) ×ˢ closedBall (0 : Wᗮ) t) := measure_mono hsub_prod
    _ = volume (closedBall (0 : W) (R' + 1)) * volume (closedBall (0 : Wᗮ) t) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = volume (closedBall (0 : W) (R' + 1)) * volume (closedBall (0 : Wᗮ) 1) *
          ENNReal.ofReal (t ^ 2) := by
          rw [hvol_t]; ring

/-- **Exact Polytope Identity (`d ≥ 2`):**
for any compact convex H-polytope `P = ⋂ i, {x | ⟪x, u i⟫ ≤ h i}` with distinct unit normals and
nonempty interior:
1. For every `t > 0`, `ENNReal.ofReal t * μHE[d - 1] (frontier P) ≤ volume (P + t • B₁) - volume P`.
2. `minkowskiSurfaceArea P = μHE[d - 1] (frontier P)`. -/
private lemma hpolytope_surfaceArea_eq {ι : Type*} [Finite ι] (hd2 : 2 ≤ Module.finrank ℝ E)
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (hu_inj : Function.Injective u)
    (h : ι → ℝ)
    (hP_comp : IsCompact (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}))
    (hP_int : (interior (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})).Nonempty) :
    (∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal t *
          (μHE[Module.finrank ℝ E - 1] : Measure E)
            (frontier (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})) ≤
        volume ((⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}) + t • closedBall (0 : E) 1) -
          volume (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})) ∧
    minkowskiSurfaceArea (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}) =
      (μHE[Module.finrank ℝ E - 1] : Measure E)
        (frontier (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})) := by
  classical
  cases nonempty_fintype ι
  set P : Set E := ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}
  set d := Module.finrank ℝ E
  have hP_conv : Convex ℝ P := convex_iInter fun i => by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : a * ⟪x, u i⟫ ≤ a * h i := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * ⟪y, u i⟫ ≤ b * h i := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * h i + b * h i = h i := by rw [← add_mul, hab, one_mul]
    linarith
  have hP_ne : P.Nonempty := hP_int.mono interior_subset
  let PB : ConvexBody E := ⟨P, hP_conv, hP_comp, hP_ne⟩
  let F : ι → Set E := fun i => P ∩ {x : E | ⟪x, u i⟫ = h i}
  have hF_closed : ∀ i, IsClosed (F i) := fun i =>
    hP_comp.isClosed.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hF_comp : ∀ i, IsCompact (F i) := fun i =>
    hP_comp.of_isClosed_subset (hF_closed i) inter_subset_left
  obtain ⟨x_int, hx_int⟩ := hP_int
  have hx_strict : ∀ i, ⟪x_int, u i⟫ < h i := by
    intro i
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x_int hx_int
    have hmem : x_int + (δ / 2) • u i ∈ P := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos), hu_norm i, mul_one]; linarith))
    have hle : ⟪x_int + (δ / 2) • u i, u i⟫ ≤ h i := mem_iInter.mp hmem i
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hu_norm i, one_pow, mul_one] at hle
    linarith
  -- Step A: `frontier P = ⋃ i, F i`.
  have hfr_eq : frontier P = ⋃ i : ι, F i := by
    ext x
    rw [frontier, hP_comp.isClosed.closure_eq, Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨hxP, hxnotint⟩
      by_contra hnone
      push Not at hnone
      apply hxnotint
      have hopen : IsOpen (⋂ i : ι, {y : E | ⟪y, u i⟫ < h i}) :=
        isOpen_iInter_of_finite fun i =>
          isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hx_in : x ∈ ⋂ i : ι, {y : E | ⟪y, u i⟫ < h i} := by
        refine mem_iInter.mpr fun i => ?_
        have hle : ⟪x, u i⟫ ≤ h i := mem_iInter.mp hxP i
        have hne : ⟪x, u i⟫ ≠ h i := fun heq => hnone i ⟨hxP, heq⟩
        exact lt_of_le_of_ne hle hne
      have hsub : (⋂ i : ι, {y : E | ⟪y, u i⟫ < h i}) ⊆ P :=
        iInter_mono fun i y hy => le_of_lt (show ⟪y, u i⟫ < h i from hy)
      exact interior_maximal hsub hopen hx_in
    · rintro ⟨i, hxP, hxeq⟩
      refine ⟨hxP, fun hxint => ?_⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      have hmem : x + (δ / 2) • u i ∈ P := interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_pos), hu_norm i, mul_one]; linarith))
      have hle : ⟪x + (δ / 2) • u i, u i⟫ ≤ h i := mem_iInter.mp hmem i
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu_norm i, one_pow, mul_one, hxeq] at hle
      linarith
  -- Step B: Ridges `F i ∩ F j` (`i ≠ j`) have `μHE[d - 1] = 0` and `O(t²)` neighborhood volume.
  have hridge_props : ∀ i j : ι, i ≠ j →
      (μHE[d - 1] : Measure E) (F i ∩ F j) = 0 ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        volume ((F i ∩ F j) + t • closedBall (0 : E) 1) ≤ C * ENNReal.ofReal (t ^ 2) := by
    intro i j hij
    by_cases hemp : (F i ∩ F j).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hemp
      have hnot_opp : u i ≠ -u j := by
        intro hopp
        have h1 : ⟪x₀, u i⟫ = h i := hx₀.1.2
        have h2 : ⟪x₀, u j⟫ = h j := hx₀.2.2
        have h3 : ⟪x_int, u i⟫ < h i := hx_strict i
        have h4 : ⟪x_int, u j⟫ < h j := hx_strict j
        rw [hopp, inner_neg_right] at h1 h3
        linarith
      have hindep : LinearIndependent ℝ ![u i, u j] := by
        rw [linearIndependent_fin2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by intro h0; have := hu_norm j; rw [h0, norm_zero] at this; norm_num at this, ?_⟩
        intro a ha
        have hnorm : |a| = 1 := by
          have h1 := congrArg norm ha
          rw [norm_smul, Real.norm_eq_abs, hu_norm j, hu_norm i, mul_one] at h1
          exact h1
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm with rfl | rfl
        · rw [one_smul] at ha
          exact hij (hu_inj ha.symm)
        · rw [neg_one_smul] at ha
          exact hnot_opp ha.symm
      let S2 : Submodule ℝ E := Submodule.span ℝ (Set.range ![u i, u j])
      let W : Submodule ℝ E := S2ᗮ
      have hS2_dim : Module.finrank ℝ S2 = 2 := by
        rw [finrank_span_eq_card hindep, Fintype.card_fin]
      have hW_orth_dim : Module.finrank ℝ Wᗮ = 2 := by
        have : Wᗮ = S2 := Submodule.orthogonal_orthogonal S2
        rw [this, hS2_dim]
      have hW_dim : Module.finrank ℝ W = d - 2 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal S2
        change Module.finrank ℝ S2 + Module.finrank ℝ W = d at hsum
        omega
      have hsubW : F i ∩ F j ⊆ x₀ +ᵥ (W : Set E) := by
        intro x hx
        refine ⟨x - x₀, ?_, by simp⟩
        intro v hv
        rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv with ⟨a, rfl⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, inner_sub_right, inner_sub_right]
        have hxi : ⟪u i, x⟫ = h i := by rw [real_inner_comm]; exact hx.1.2
        have hx0i : ⟪u i, x₀⟫ = h i := by rw [real_inner_comm]; exact hx₀.1.2
        have hxj : ⟪u j, x⟫ = h j := by rw [real_inner_comm]; exact hx.2.2
        have hx0j : ⟪u j, x₀⟫ = h j := by rw [real_inner_comm]; exact hx₀.2.2
        rw [hxi, hx0i, hxj, hx0j, sub_self, sub_self]
        ring
      have hzero_H : (μHE[d - 1] : Measure E) (F i ∩ F j) = 0 := by
        have hfin_W : (μHE[d - 2] : Measure E) (F i ∩ F j) < ⊤ := by
          have hcomp_inter : IsCompact (F i ∩ F j) := (hF_comp i).inter_right (hF_closed j)
          have hsub_tr : ((-x₀) +ᵥ (F i ∩ F j)) ⊆ (W : Set E) := by
            rintro _ ⟨x, hx, rfl⟩
            rcases hsubW hx with ⟨w, hw, rfl⟩
            simpa using hw
          let A_W : Set W := Subtype.val ⁻¹' ((-x₀) +ᵥ (F i ∩ F j))
          have hA_comp : IsCompact A_W := by
            have h1 : IsCompact ((-x₀) +ᵥ (F i ∩ F j)) := hcomp_inter.vadd (-x₀)
            have hcl : IsClosed A_W := h1.isClosed.preimage continuous_subtype_val
            obtain ⟨R, hR⟩ := h1.isBounded.subset_closedBall (0 : E)
            have hsubB : A_W ⊆ closedBall (0 : W) R := fun w hw => by
              simpa [mem_closedBall, dist_zero_right] using hR hw
            exact (isCompact_closedBall (0 : W) R).of_isClosed_subset hcl hsubB
          have himg : Subtype.val '' A_W = (-x₀) +ᵥ (F i ∩ F j) := by
            ext x
            simp only [A_W, mem_image, mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hsub_tr hx, hx⟩⟩
          rw [← euclideanHausdorffMeasure_vadd (d - 2) (-x₀), ← himg,
            isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hW_dim,
            InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
          exact hA_comp.measure_lt_top
        rcases Measure.euclideanHausdorffMeasure_zero_or_top (show d - 2 < d - 1 by omega)
            (F i ∩ F j) with h0 | htop
        · exact h0
        · exact absurd htop hfin_W.ne
      exact ⟨hzero_H, volume_subspace_codim2_add_ball_le hW_orth_dim
        ((hF_comp i).inter_right (hF_closed j)).isBounded hsubW⟩
    · rw [not_nonempty_iff_eq_empty] at hemp
      refine ⟨by simp [hemp], 0, by norm_num, fun _ _ => by simp [hemp]⟩
  -- Step C: `μHE[d - 1] (frontier P) = ∑ i, μHE[d - 1] (F i)`.
  have hfr_sum : (μHE[d - 1] : Measure E) (frontier P) =
      ∑ i : ι, (μHE[d - 1] : Measure E) (F i) := by
    rw [hfr_eq]
    have hfin_sum : ∀ s : Finset ι,
        (μHE[d - 1] : Measure E) (⋃ i ∈ s, F i) = ∑ i ∈ s, (μHE[d - 1] : Measure E) (F i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
        have hinter_zero : (μHE[d - 1] : Measure E) (F a ∩ ⋃ i ∈ s, F i) = 0 := by
          rw [inter_iUnion₂]
          refine (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj => ?_
          exact (hridge_props a j (fun heq => ha (heq ▸ hj))).1
        have hmeas : MeasurableSet (⋃ i ∈ s, F i) :=
          MeasurableSet.biUnion s.countable_toSet fun j _ => (hF_closed j).measurableSet
        have hadd := measure_union_add_inter (μ := (μHE[d - 1] : Measure E)) (F a) hmeas
        rw [hinter_zero, add_zero] at hadd
        exact hadd
    simpa using hfin_sum Finset.univ
  -- Step D: Outward normal prisms `Q i t` over each facet `F i`.
  let Q : ι → ℝ → Set E := fun i t => {z : E | ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t, z = x + s • u i}
  have hQ_proj : ∀ i t z, z ∈ Q i t → ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t,
      z = x + s • u i ∧ metricProj PB z = x := by
    rintro i t z ⟨x, hx, s, hs, rfl⟩
    refine ⟨x, hx, s, hs, rfl, ?_⟩
    rw [metricProj_eq_iff]
    refine ⟨hx.1, fun y hy => ?_⟩
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    have hyu : ⟪u i, y⟫ ≤ h i := by rw [real_inner_comm]; exact mem_iInter.mp hy i
    have hxu : ⟪u i, x⟫ = h i := by rw [real_inner_comm]; exact hx.2
    rw [hxu]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (sub_nonpos.mpr hyu)
  have hQ_disj : ∀ t : ℝ, Pairwise (Function.onFun Disjoint fun i : ι => Q i t) := by
    intro t i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj => hij ?_
    obtain ⟨x₁, _, s₁, hs₁, hz₁, hp₁⟩ := hQ_proj i t z hzi
    obtain ⟨x₂, _, s₂, hs₂, hz₂, hp₂⟩ := hQ_proj j t z hzj
    have hx_eq : x₁ = x₂ := hp₁.symm.trans hp₂
    subst hx_eq
    have hsu : s₁ • u i = s₂ • u j := add_left_cancel (hz₁.symm.trans hz₂)
    have hs_eq : s₁ = s₂ := by
      have := congrArg norm hsu
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hs₁.1, abs_of_pos hs₂.1, hu_norm i, hu_norm j, mul_one, mul_one] at this
      exact this
    subst hs_eq
    exact hu_inj (smul_right_injective E hs₁.1.ne' hsu)
  have hQ_sub : ∀ i {t : ℝ}, 0 < t → Q i t ⊆ (P + t • closedBall (0 : E) 1) \ P := by
    rintro i t ht z ⟨x, hx, s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨x, hx.1, s • u i, ⟨(s / t) • u i, ?_, ?_⟩, rfl⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hs.1.le ht.le), hu_norm i, mul_one]
        exact (div_le_one ht).mpr hs.2
      · change t • ((s / t) • u i) = s • u i
        rw [smul_smul, mul_div_cancel₀ s ht.ne']
    · intro hmem
      have hle : ⟪x + s • u i, u i⟫ ≤ h i := mem_iInter.mp hmem i
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu_norm i, one_pow, mul_one, hx.2] at hle
      linarith [hs.1]
  have hQ_meas_vol : ∀ i {t : ℝ}, 0 < t →
      MeasurableSet (Q i t) ∧
        volume (Q i t) = ENNReal.ofReal t * (μHE[d - 1] : Measure E) (F i) := by
    intro i t ht
    let ψ := orthoSplitProd (hu_norm i)
    have hψ_cont : Continuous ψ := continuous_orthoSplitProd (hu_norm i)
    have hψ_mp : MeasurePreserving ψ volume volume := measurePreserving_orthoSplitProd (hu_norm i)
    let F' : Set (orthoHyperplane (u i)) := {w | h i • u i + (w : E) ∈ F i}
    have hF'_closed : IsClosed F' :=
      (hF_closed i).preimage (continuous_const.add continuous_subtype_val)
    have hQ_pre : Q i t = ψ ⁻¹' (Ioc (h i) (h i + t) ×ˢ F') := by
      ext z
      simp only [mem_preimage, mem_prod, mem_Ioc, F', mem_ofPred_eq]
      rw [orthoSplitProd_apply (hu_norm i) z]
      constructor
      · rintro ⟨x, hx, s, hs, rfl⟩
        have hxu : ⟪x + s • u i, u i⟫ = h i + s := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hu_norm i, one_pow, mul_one, hx.2]
        have hproj : h i • u i + ((x + s • u i) - ⟪x + s • u i, u i⟫ • u i) = x := by
          rw [hxu, add_smul]
          abel
        refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        change h i • u i + ((x + s • u i) - ⟪x + s • u i, u i⟫ • u i) ∈ F i
        rwa [hproj]
      · rintro ⟨⟨hgt, hle⟩, hxF⟩
        change h i • u i + (z - ⟪z, u i⟫ • u i) ∈ F i at hxF
        refine ⟨h i • u i + (z - ⟪z, u i⟫ • u i), hxF, ⟪z, u i⟫ - h i,
          ⟨by linarith, by linarith⟩, ?_⟩
        rw [sub_smul]
        abel
    have hF_img : F i = (fun w : orthoHyperplane (u i) => h i • u i + (w : E)) '' F' := by
      ext x
      constructor
      · intro hx
        refine ⟨⟨x - h i • u i, by
          rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hu_norm i, one_pow, mul_one, hx.2, sub_self]⟩, ?_, ?_⟩
        · change h i • u i + (x - h i • u i) ∈ F i
          simpa [add_sub_cancel] using hx
        · change h i • u i + (x - h i • u i) = x
          exact add_sub_cancel _ _
      · rintro ⟨w, hw, rfl⟩
        exact hw
    have hiso_w : Isometry (fun w : orthoHyperplane (u i) => h i • u i + (w : E)) := by
      intro w₁ w₂
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
      rfl
    have hW_dim : Module.finrank ℝ (orthoHyperplane (u i)) = d - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u i)
      have hspan : Module.finrank ℝ (ℝ ∙ u i) = 1 :=
        finrank_span_singleton
          (by intro h0; have := hu_norm i; rw [h0, norm_zero] at this; norm_num at this)
      have hdef : orthoHyperplane (u i) = (ℝ ∙ u i)ᗮ := rfl
      rw [hdef]
      omega
    have hF_H : (μHE[d - 1] : Measure E) (F i) = volume F' := by
      rw [hF_img, hiso_w.euclideanHausdorffMeasure_image, ← hW_dim,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    refine ⟨?_, ?_⟩
    · rw [hQ_pre]
      exact (measurableSet_Ioc.prod hF'_closed.measurableSet).preimage hψ_cont.measurable
    · rw [hQ_pre, hψ_mp.measure_preimage
          (measurableSet_Ioc.prod hF'_closed.measurableSet).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, add_sub_cancel_left, hF_H]
  -- Step E: Finite-`t` lower bound.
  have hlower : ∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier P) ≤
        volume (P + t • closedBall (0 : E) 1) - volume P := by
    intro t ht
    have hP_sub : P ⊆ P + t • closedBall (0 : E) 1 := fun x hx =>
      ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
    have hdiff : volume ((P + t • closedBall (0 : E) 1) \ P) =
        volume (P + t • closedBall (0 : E) 1) - volume P :=
      measure_sdiff hP_sub hP_comp.isClosed.nullMeasurableSet hP_comp.measure_lt_top.ne
    rw [← hdiff, hfr_sum, Finset.mul_sum]
    calc
      ∑ i : ι, ENNReal.ofReal t * (μHE[d - 1] : Measure E) (F i)
          = ∑ i : ι, volume (Q i t) := Finset.sum_congr rfl fun i _ => (hQ_meas_vol i ht).2.symm
      _ = volume (⋃ i : ι, Q i t) := by
          rw [measure_iUnion (hQ_disj t) fun i => (hQ_meas_vol i ht).1, tsum_fintype]
      _ ≤ volume ((P + t • closedBall (0 : E) 1) \ P) :=
          measure_mono (iUnion_subset fun i => hQ_sub i ht)
  -- Step F: Complement of `⋃ i, Q i t` lies in the `t`-neighborhood of ridges.
  have hrem_sub : ∀ {t : ℝ}, 0 < t →
      ((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t) ⊆
        ⋃ i : ι, ⋃ j ∈ Finset.univ.erase i, ((F i ∩ F j) + t • closedBall (0 : E) 1) := by
    intro t ht z ⟨⟨hz_add, hz_notP⟩, hz_notQ⟩
    set x : E := metricProj PB z
    have hx_fr : x ∈ frontier P := metricProj_mem_frontier_of_not_mem (K := PB) hz_notP
    have hzx_pos : 0 < ‖z - x‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hz_notP (heq ▸ metricProj_mem PB z))
    have hzx_le : ‖z - x‖ ≤ t := by
      rcases hz_add with ⟨y, hyP, _, ⟨b, hb, rfl⟩, rfl⟩
      have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
      calc
        ‖(y + t • b) - x‖ ≤ ‖(y + t • b) - y‖ := norm_sub_metricProj_le PB (y + t • b) hyP
        _ = ‖t • b‖ := by rw [add_sub_cancel_left]
        _ = t * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        _ ≤ t := by nlinarith
    rw [hfr_eq, mem_iUnion] at hx_fr
    obtain ⟨i, hxi⟩ := hx_fr
    by_cases hother : ∃ j, j ≠ i ∧ x ∈ F j
    · obtain ⟨j, hji, hxj⟩ := hother
      refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        ?_⟩⟩
      refine ⟨x, ⟨hxi, hxj⟩, z - x, ⟨t⁻¹ • (z - x), ?_, ?_⟩, add_sub_cancel x z⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
        exact hzx_le
      · change t • (t⁻¹ • (z - x)) = z - x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    · exfalso
      apply hz_notQ
      refine mem_iUnion.mpr ⟨i, ?_⟩
      push Not at hother
      have hstrict_other : ∀ j, j ≠ i → ⟪x, u j⟫ < h j := fun j hji =>
        lt_of_le_of_ne (mem_iInter.mp hxi.1 j) fun heq => hother j hji ⟨hxi.1, heq⟩
      have horth_zx : ∀ w : E, ⟪w, u i⟫ = 0 → ⟪z - x, w⟫ = 0 := by
        intro w hw
        have hmem_eps : ∀ v : E, ⟪v, u i⟫ = 0 → ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ P := by
          intro v hv
          let S_other := Finset.univ.erase i
          by_cases hS : S_other.Nonempty
          · let m := S_other.inf' hS fun j => h j - ⟪x, u j⟫
            have hm_pos : 0 < m :=
              (Finset.lt_inf'_iff hS).mpr fun j hj =>
                sub_pos.mpr (hstrict_other j (Finset.ne_of_mem_erase hj))
            set ε : ℝ := m / (2 * (‖v‖ + 1))
            refine ⟨ε, by positivity, mem_iInter.mpr fun j => ?_⟩
            by_cases hji : j = i
            · subst hji
              change ⟪x + ε • v, u j⟫ ≤ h j
              rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv, mul_zero, add_zero,
                hxi.2]
            · change ⟪x + ε • v, u j⟫ ≤ h j
              have hj_mem : j ∈ S_other := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
              have hm_le : m ≤ h j - ⟪x, u j⟫ := Finset.inf'_le _ hj_mem
              have hcs : ⟪v, u j⟫ ≤ ‖v‖ := by
                calc
                  ⟪v, u j⟫ ≤ ‖v‖ * ‖u j‖ := real_inner_le_norm v (u j)
                  _ = ‖v‖ := by rw [hu_norm j, mul_one]
              rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
              have hε_bound : ε * ‖v‖ ≤ m / 2 := by
                dsimp only [ε]
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [norm_nonneg v]
              have hε_pos : 0 < ε := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hcs hε_pos.le]
          · refine ⟨1, zero_lt_one, mem_iInter.mpr fun j => ?_⟩
            have hji : j = i := by
              by_contra hne
              have hmem : j ∈ S_other := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
              exact hS ⟨j, hmem⟩
            subst hji
            change ⟪x + (1 : ℝ) • v, u j⟫ ≤ h j
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv, mul_zero, add_zero, hxi.2]
        obtain ⟨ε₁, hε₁, hp₁⟩ := hmem_eps w hw
        obtain ⟨ε₂, hε₂, hp₂⟩ := hmem_eps (-w) (by rw [inner_neg_left, hw, neg_zero])
        have hle₁ : ⟪z - x, (x + ε₁ • w) - x⟫ ≤ 0 := inner_sub_metricProj_le_zero PB z hp₁
        have hle₂ : ⟪z - x, (x + ε₂ • (-w)) - x⟫ ≤ 0 := inner_sub_metricProj_le_zero PB z hp₂
        rw [add_sub_cancel_left, inner_smul_right] at hle₁ hle₂
        rw [inner_neg_right] at hle₂
        have h1 : ⟪z - x, w⟫ ≤ 0 := nonpos_of_mul_nonpos_right hle₁ hε₁
        have h2 : 0 ≤ ⟪z - x, w⟫ := by nlinarith
        linarith
      set s : ℝ := ⟪z - x, u i⟫
      have hzx_eq : z - x = s • u i := by
        set w : E := (z - x) - s • u i
        have hw_orth : ⟪w, u i⟫ = 0 := by
          dsimp only [w, s]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hu_norm i, one_pow, mul_one, sub_self]
        have hw0 : ⟪z - x, w⟫ = 0 := horth_zx w hw_orth
        have hwsq : ‖w‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          calc
            ⟪w, w⟫ = ⟪z - x, w⟫ - s * ⟪u i, w⟫ := by
              dsimp only [w]
              rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
            _ = 0 - s * 0 := by rw [hw0, real_inner_comm, hw_orth]
            _ = 0 := by ring
        have : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
        exact sub_eq_zero.mp this
      have hs_nn : 0 ≤ s := by
        have hint_le : ⟪z - x, x_int - x⟫ ≤ 0 :=
          inner_sub_metricProj_le_zero PB z (interior_subset hx_int)
        rw [hzx_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right] at hint_le
        have h1 : ⟪u i, x_int⟫ < h i := by rw [real_inner_comm]; exact hx_strict i
        have h2 : ⟪u i, x⟫ = h i := by rw [real_inner_comm]; exact hxi.2
        rw [h2] at hint_le
        have hneg : ⟪u i, x_int⟫ - h i < 0 := sub_neg.mpr h1
        nlinarith
      have hs_pos : 0 < s := by
        rcases hs_nn.eq_or_lt with hs0 | hs_lt
        · rw [← hs0, zero_smul] at hzx_eq
          have : ‖z - x‖ = 0 := by rw [hzx_eq, norm_zero]
          linarith
        · exact hs_lt
      have hs_le : s ≤ t := by
        have : ‖z - x‖ = s := by
          rw [hzx_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hu_norm i, mul_one]
        linarith
      exact ⟨x, hxi, s, ⟨hs_pos, hs_le⟩, by rw [← hzx_eq]; abel⟩
  -- Step G: Combine Steps E and F to get `minkowskiSurfaceArea P = μHE[d - 1] (frontier P)`.
  refine ⟨hlower, le_antisymm ?_ ?_⟩
  · choose C hC_fin hC_le using fun i j (hij : i ≠ j) => (hridge_props i j hij).2
    let Csum : ℝ≥0∞ := ∑ i : ι, ∑ j : {j : ι // j ≠ i}, C i j.1 j.2.symm
    have hCsum_fin : Csum ≠ ⊤ := by
      refine (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => ?_).ne
      exact lt_top_iff_ne_top.mpr (hC_fin i j.1 j.2.symm)
    have hupper_t : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        (volume (P + t • closedBall (0 : E) 1) - volume P) / ENNReal.ofReal t ≤
          (μHE[d - 1] : Measure E) (frontier P) + Csum * ENNReal.ofReal t := by
      intro t ht ht1
      have hP_sub : P ⊆ P + t • closedBall (0 : E) 1 := fun x hx =>
        ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
      have hdiff : volume (P + t • closedBall (0 : E) 1) - volume P =
          volume ((P + t • closedBall (0 : E) 1) \ P) :=
        (measure_sdiff hP_sub hP_comp.isClosed.nullMeasurableSet hP_comp.measure_lt_top.ne).symm
      have hQ_union_vol : volume (⋃ i : ι, Q i t) =
          ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier P) := by
        rw [measure_iUnion (hQ_disj t) fun i => (hQ_meas_vol i ht).1, tsum_fintype,
          hfr_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (hQ_meas_vol i ht).2
      have hrem_vol : volume (((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t)) ≤
          Csum * ENNReal.ofReal (t ^ 2) := by
        calc
          volume (((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t))
              ≤ volume (⋃ i : ι, ⋃ j ∈ Finset.univ.erase i,
                  ((F i ∩ F j) + t • closedBall (0 : E) 1)) := measure_mono (hrem_sub ht)
          _ ≤ ∑ i : ι, volume (⋃ j ∈ Finset.univ.erase i,
                ((F i ∩ F j) + t • closedBall (0 : E) 1)) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                volume ((F i ∩ F j) + t • closedBall (0 : E) 1) :=
                Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ i : ι, ∑ j : {j : ι // j ≠ i}, C i j.1 j.2.symm * ENNReal.ofReal (t ^ 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have heq : ∑ j ∈ Finset.univ.erase i,
                    volume ((F i ∩ F j) + t • closedBall (0 : E) 1) =
                    ∑ j : {j : ι // j ≠ i},
                      volume ((F i ∩ F j.1) + t • closedBall (0 : E) 1) := by
                  refine Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
                    (fun _ _ => rfl)
                rw [heq]
                exact Finset.sum_le_sum fun j _ => hC_le i j.1 j.2.symm ht ht1
          _ = Csum * ENNReal.ofReal (t ^ 2) := by
                dsimp only [Csum]
                simp_rw [Finset.sum_mul]
      have hsplit_le : volume ((P + t • closedBall (0 : E) 1) \ P) ≤
          volume (⋃ i : ι, Q i t) +
            volume (((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t)) := by
        calc
          volume ((P + t • closedBall (0 : E) 1) \ P)
              ≤ volume ((⋃ i : ι, Q i t) ∪
                  (((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t))) :=
                measure_mono fun z hz => by
                  by_cases hmem : z ∈ ⋃ i : ι, Q i t
                  · exact Or.inl hmem
                  · exact Or.inr ⟨hz, hmem⟩
          _ ≤ _ := measure_union_le _ _
      rw [hdiff, ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      calc
        volume ((P + t • closedBall (0 : E) 1) \ P)
            ≤ ENNReal.ofReal t * (μHE[d - 1] : Measure E) (frontier P) +
                Csum * ENNReal.ofReal (t ^ 2) := by
              rw [← hQ_union_vol]
              exact hsplit_le.trans (add_le_add_right hrem_vol _)
        _ = ((μHE[d - 1] : Measure E) (frontier P) + Csum * ENNReal.ofReal t) *
              ENNReal.ofReal t := by
              rw [sq, ENNReal.ofReal_mul ht.le]
              ring
    have htend : Tendsto (fun t : ℝ => (μHE[d - 1] : Measure E) (frontier P) +
          Csum * ENNReal.ofReal t) (𝓝[>] (0 : ℝ))
        (𝓝 ((μHE[d - 1] : Measure E) (frontier P))) := by
      have h0 : Tendsto (fun t : ℝ => Csum * ENNReal.ofReal t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Csum * ENNReal.ofReal t) (𝓝[>] (0 : ℝ))
            (𝓝 (Csum * ENNReal.ofReal 0)) :=
          ENNReal.Tendsto.const_mul
            ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hCsum_fin)
        simpa using h1
      simpa using tendsto_const_nhds.add h0
    calc
      minkowskiSurfaceArea P
          ≤ Filter.liminf (fun t : ℝ => (μHE[d - 1] : Measure E) (frontier P) +
              Csum * ENNReal.ofReal t) (𝓝[>] (0 : ℝ)) := by
            refine liminf_le_liminf ?_
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            exact hupper_t ht.1 ht.2.le
      _ = (μHE[d - 1] : Measure E) (frontier P) := htend.liminf_eq
  · unfold minkowskiSurfaceArea minkowskiFirstDiff
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hlower ht

end HPolytope

/-! ### 4. Circumscribed H-Polytopes and General Full-Dimensional Convex Bodies -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Given a convex body `K` with `0 ∈ interior K` and `ε > 0`, there exists a finite family of
distinct unit vectors `u : Fin m → E` such that the circumscribed H-polytope
`P = ⋂ i, {x | ⟪x, u i⟫ ≤ supportFn K (u i)}` satisfies `K ⊆ P ⊆ (1 + ε) • K`. -/
private lemma exists_circumscribed_hpolytope [Nontrivial E]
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
  let u : Fin U.card → E := fun i => (eFin i).1
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i =>
    mem_sphere_zero_iff_norm.mp (hU_sub (hU_fin.mem_toFinset.mp (eFin i).2))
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
  have hvol_sand : ∀ (t : ℝ), 0 ≤ t →
      Tendsto (fun n => volume (P n + t • closedBall (0 : E) 1)) atTop
        (𝓝 (volume ((K₀ : Set E) + t • closedBall (0 : E) 1))) := by
    intro t ht
    have hlow : ∀ n, volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≤
        volume (P n + t • closedBall (0 : E) 1) := fun n =>
      measure_mono (add_subset_add_right (hK_sub_P n))
    have hhigh : ∀ n, volume (P n + t • closedBall (0 : E) 1) ≤
        ENNReal.ofReal (c n ^ d) * volume ((K₀ : Set E) + t • closedBall (0 : E) 1) := fun n => by
      have hsub : P n + t • closedBall (0 : E) 1 ⊆
          c n • ((K₀ : Set E) + t • closedBall (0 : E) 1) := by
        rw [smul_add]
        refine add_subset_add (hP_sub_K n) ?_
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
  have hvol_P_tend : Tendsto (fun n => volume (P n)) atTop (𝓝 (volume (K₀ : Set E))) := by
    simpa using hvol_sand 0 le_rfl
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
        ENNReal.Tendsto.sub (hvol_sand t ht.le) tendsto_const_nhds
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
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    set v0 : ℝ := (volume (K₀ : Set E)).toReal
    have hv0_pos : 0 < v0 := by
      refine ENNReal.toReal_pos ?_ K₀.isCompact.measure_lt_top.ne
      exact ((isOpen_interior.measure_pos volume ⟨0, h0_int⟩).trans_le
        (measure_mono interior_subset)).ne'
    let gK : ℝ → ℝ := fun t =>
      (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ))
    have hslope_K : ∀ {t : ℝ}, 0 < t →
        (d : ℝ) * v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * ((gK t - gK 0) / t) ≤ H_real := by
      intro t ht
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
          (hvol_sand t ht.le)
      have hlhs_tend : Tendsto lhs_n atTop
          (𝓝 ((d : ℝ) * v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * ((gK t - gK 0) / t))) := by
        have h1 : Tendsto (fun n => (volume (P n)).toReal ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) atTop
            (𝓝 (v0 ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) :=
          (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hvol_real_0
        have h2 : Tendsto
            (fun n => (volume (P n + t • closedBall (0 : E) 1)).toReal ^ (1 / (d : ℝ)))
            atTop (𝓝 (gK t)) := by
          have hv_pos : 0 < (volume ((K₀ : Set E) + t • closedBall (0 : E) 1)).toReal := by
            have hle : volume (K₀ : Set E) ≤ volume ((K₀ : Set E) + t • closedBall (0 : E) 1) :=
              measure_mono fun x hx => ⟨x, hx, 0, ⟨0, by simp, by simp⟩, by simp⟩
            have hfin : volume ((K₀ : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
              (K₀.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
            exact lt_of_lt_of_le hv0_pos (ENNReal.toReal_mono hfin hle)
          exact (Real.continuousAt_rpow_const _ _ (Or.inl hv_pos.ne')).tendsto.comp hvol_real_t
        have h3 : Tendsto (fun n => (volume (P n)).toReal ^ (1 / (d : ℝ))) atTop (𝓝 (gK 0)) := by
          have hg0_eq : gK 0 = v0 ^ (1 / (d : ℝ)) := by simp [gK, v0]
          rw [hg0_eq]
          exact (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hvol_real_0
        exact (tendsto_const_nhds.mul h1).mul ((h2.sub h3).div_const t)
      have hrhs_tend : Tendsto (fun n => c n ^ (d - 1) * H_real) atTop (𝓝 H_real) := by
        simpa using (hc_tend.pow (d - 1)).mul_const H_real
      exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hle_n)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0_int
    have hball_r : closedBall (0 : E) (r / 2) ⊆ (K₀ : Set E) := fun x hx =>
      interior_subset (hr_sub (by
        rw [mem_ball, dist_zero_right]
        have hx' : ‖x‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hx
        linarith))
    have hgK_tend : Tendsto gK (𝓝[>] (0 : ℝ)) (𝓝 (gK 0)) := by
      have hvol_t_tend : Tendsto (fun t : ℝ => volume ((K₀ : Set E) + t • closedBall (0 : E) 1))
          (𝓝[>] (0 : ℝ)) (𝓝 (volume (K₀ : Set E))) := by
        have hlow : ∀ t : ℝ, 0 < t →
            volume (K₀ : Set E) ≤ volume ((K₀ : Set E) + t • closedBall (0 : E) 1) := fun t _ =>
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
      have hg0_eq : gK 0 = v0 ^ (1 / (d : ℝ)) := by simp [gK, v0]
      rw [hg0_eq]
      exact (Real.continuousAt_rpow_const v0 _ (Or.inl hv0_pos.ne')).tendsto.comp hreal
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
    have hgK0_pos : 0 < gK 0 := by
      rw [show gK 0 = v0 ^ (1 / (d : ℝ)) by simp [gK, v0]]
      exact Real.rpow_pos_of_pos hv0_pos _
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
        rw [show gK 0 = v0 ^ (1 / (d : ℝ)) by simp [gK, v0]]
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
        rw [show gK 0 = v0 ^ (1 / (d : ℝ)) by simp [gK, v0], ← Real.rpow_natCast,
          ← Real.rpow_mul hv0_pos.le, one_div_mul_eq_div]
      rw [hg0_pred] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hslope_K ht) (by positivity))
    have htend_rhs : Tendsto
        (fun t : ℝ => ENNReal.ofReal ((gK t / gK 0) ^ (d - 1) * H_real))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal H_real)) := by
      have h1 : Tendsto (fun t : ℝ => (gK t / gK 0) ^ (d - 1) * H_real) (𝓝[>] (0 : ℝ))
          (𝓝 H_real) := by
        have hdiv : Tendsto (fun t : ℝ => gK t / gK 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa [div_self hgK0_pos.ne'] using hgK_tend.div_const (gK 0)
        simpa using (hdiv.pow (d - 1)).mul_const H_real
      exact (ENNReal.continuous_ofReal.tendsto H_real).comp h1
    rw [← hH_eq]
    calc
      minkowskiSurfaceArea (K₀ : Set E)
          ≤ Filter.liminf (fun t : ℝ => ENNReal.ofReal ((gK t / gK 0) ^ (d - 1) * H_real))
              (𝓝[>] (0 : ℝ)) := by
            refine liminf_le_liminf ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact hquot_le ht
      _ = ENNReal.ofReal H_real := htend_rhs.liminf_eq
  exact le_antisymm hupper_K hlower_K

/-! ### 5. Exact Surface Area of the Unit Sphere -/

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
    have himg := isometry_subtype_coe.euclideanHausdorffMeasure_image (d := k)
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
