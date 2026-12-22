/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Projection
public import ConvexGeom.Volume.HausdorffMeasure
public import ConvexGeom.Volume.Isoperimetric

import ConvexGeom.Volume.DirectionalSteiner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Boundary Hausdorff Monotonicity and Polytopal Surface Area

This module establishes boundary Hausdorff monotonicity under convex-body inclusion, the
1-dimensional surface-area bridge, and the exact equality between outer Minkowski surface area and
`(d - 1)`-dimensional Euclidean Hausdorff measure on the frontier of full-dimensional H-polytopes.

## Main statements

* `ConvexGeom.frontier_subset_image_metricProj_frontier`:
  `frontier K₁ ⊆ metricProj K₁ '' frontier K₂` for convex bodies `K₁ ⊆ K₂`.
* `ConvexGeom.euclideanHausdorffMeasure_frontier_mono`: monotonicity of boundary Hausdorff measure
  under inclusion of convex bodies.
* `ConvexGeom.minkowskiSurfaceArea_eq_hausdorff_dim_one`: 1-dimensional surface-area bridge.
* `ConvexGeom.hpolytope_surfaceArea_eq`: exact Minkowski surface area = `μHE[d - 1] (frontier P)`
  and finite-`t` normal-prism lower bound for full-dimensional H-polytopes (`d ≥ 2`).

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
lemma frontier_vadd_eq (a : E) (s : Set E) : frontier (a +ᵥ s) = a +ᵥ frontier s := by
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
lemma euclideanHausdorffMeasure_frontier_smul (k : ℕ) {c : ℝ} (hc : 0 < c) (s : Set E) :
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
lemma euclideanHausdorffMeasure_vadd (k : ℕ) (a : E) (s : Set E) :
    (μHE[k] : Measure E) (a +ᵥ s) = (μHE[k] : Measure E) s :=
  measure_vadd _ a s

lemma minkowskiSurfaceArea_vadd (a : E) (s : Set E) :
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

lemma minkowskiSurfaceArea_eq_hausdorff_dim_one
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
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr p.ofLp.2.property, add_zero]
        have h2 : Wᗮ.orthogonalProjectionOnto ((p.ofLp.1 : E) + (p.ofLp.2 : E)) = p.ofLp.2 := by
          have hp1 : (p.ofLp.1 : E) ∈ Wᗮᗮ := by
            rw [Submodule.orthogonal_orthogonal]; exact p.ofLp.1.property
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
            (Wᗮ.orthogonalProjectionOnto x).property _ (W.orthogonalProjectionOnto x).property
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hpolytope_frontier_eq {ι : Type*} [Finite ι]
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (h : ι → ℝ)
    (hP_closed : IsClosed (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})) :
    let P : Set E := ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}
    frontier P = ⋃ i : ι, (P ∩ {x : E | ⟪x, u i⟫ = h i}) := by
  intro P
  ext x
  rw [frontier, hP_closed.closure_eq, Set.mem_sdiff, mem_iUnion]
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

private lemma hpolytope_ridge_props {ι : Type*} (hd2 : 2 ≤ Module.finrank ℝ E)
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (hu_inj : Function.Injective u) (h : ι → ℝ)
    (hP_comp : IsCompact (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}))
    {x_int : E} (hx_strict : ∀ i, ⟪x_int, u i⟫ < h i) {i j : ι} (hij : i ≠ j) :
    let P : Set E := ⋂ k : ι, {x : E | ⟪x, u k⟫ ≤ h k}
    let F : ι → Set E := fun k => P ∩ {x : E | ⟪x, u k⟫ = h k}
    (μHE[Module.finrank ℝ E - 1] : Measure E) (F i ∩ F j) = 0 ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        volume ((F i ∩ F j) + t • closedBall (0 : E) 1) ≤ C * ENNReal.ofReal (t ^ 2) := by
  intro P F
  set d := Module.finrank ℝ E
  have hF_closed : ∀ k, IsClosed (F k) := fun k =>
    hP_comp.isClosed.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hF_comp : ∀ k, IsCompact (F k) := fun k =>
    hP_comp.of_isClosed_subset (hF_closed k) inter_subset_left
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
          have hcl : IsClosed A_W := h1.isClosed.preimage continuous_subtypeVal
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
          isometry_subtypeVal.euclideanHausdorffMeasure_image, ← hW_dim,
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

private lemma hpolytope_prism_props {ι : Type*}
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (hu_inj : Function.Injective u) (h : ι → ℝ)
    (PB : ConvexBody E) (hPB : (PB : Set E) = ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}) :
    let P : Set E := ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}
    let F : ι → Set E := fun i => P ∩ {x : E | ⟪x, u i⟫ = h i}
    let Q : ι → ℝ → Set E := fun i t =>
      {z : E | ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t, z = x + s • u i}
    (∀ t : ℝ, Pairwise (Function.onFun Disjoint fun i : ι => Q i t)) ∧
    (∀ i {t : ℝ}, 0 < t → Q i t ⊆ (P + t • closedBall (0 : E) 1) \ P) ∧
    (∀ i {t : ℝ}, 0 < t →
      MeasurableSet (Q i t) ∧
        volume (Q i t) = ENNReal.ofReal t * (μHE[Module.finrank ℝ E - 1] : Measure E) (F i)) := by
  intro P F Q
  set d := Module.finrank ℝ E
  have hP_eq : P = (PB : Set E) := hPB.symm
  have hmemPB : ∀ y : E, y ∈ PB ↔ y ∈ P := fun y => by rw [← SetLike.mem_coe, ← hP_eq]
  have hP_closed : IsClosed P := hP_eq ▸ PB.isClosed
  have hF_closed : ∀ i, IsClosed (F i) := fun i =>
    hP_closed.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hQ_proj : ∀ i t z, z ∈ Q i t → ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t,
      z = x + s • u i ∧ metricProj PB z = x := by
    rintro i t z ⟨x, hx, s, hs, rfl⟩
    refine ⟨x, hx, s, hs, rfl, ?_⟩
    rw [metricProj_eq_iff]
    refine ⟨(hmemPB x).mpr hx.1, fun y hy => ?_⟩
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    have hyu : ⟪u i, y⟫ ≤ h i := by rw [real_inner_comm]; exact mem_iInter.mp ((hmemPB y).mp hy) i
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
      (hF_closed i).preimage (continuous_const.add continuous_subtypeVal)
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
          rw [hxu, add_smul]; abel
        refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        change h i • u i + ((x + s • u i) - ⟪x + s • u i, u i⟫ • u i) ∈ F i
        rwa [hproj]
      · rintro ⟨⟨hgt, hle⟩, hxF⟩
        change h i • u i + (z - ⟪z, u i⟫ • u i) ∈ F i at hxF
        refine ⟨h i • u i + (z - ⟪z, u i⟫ • u i), hxF, ⟪z, u i⟫ - h i,
          ⟨by linarith, by linarith⟩, ?_⟩
        rw [sub_smul]; abel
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
      rw [hdef]; omega
    have hF_H : (μHE[d - 1] : Measure E) (F i) = volume F' := by
      rw [hF_img, hiso_w.euclideanHausdorffMeasure_image, ← hW_dim,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    refine ⟨?_, ?_⟩
    · rw [hQ_pre]
      exact (measurableSet_Ioc.prod hF'_closed.measurableSet).preimage hψ_cont.measurable
    · rw [hQ_pre, hψ_mp.measure_preimage
          (measurableSet_Ioc.prod hF'_closed.measurableSet).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, add_sub_cancel_left, hF_H]
  exact ⟨hQ_disj, hQ_sub, hQ_meas_vol⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hpolytope_rem_subset_ridge_nbhd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (h : ι → ℝ)
    (PB : ConvexBody E) (hPB : (PB : Set E) = ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i})
    {x_int : E} (hx_int : x_int ∈ interior (⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}))
    (hx_strict : ∀ i, ⟪x_int, u i⟫ < h i) {t : ℝ} (ht : 0 < t) :
    let P : Set E := ⋂ i : ι, {x : E | ⟪x, u i⟫ ≤ h i}
    let F : ι → Set E := fun i => P ∩ {x : E | ⟪x, u i⟫ = h i}
    let Q : ι → Set E := fun i => {z : E | ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t, z = x + s • u i}
    ((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i) ⊆
      ⋃ i : ι, ⋃ j ∈ Finset.univ.erase i, ((F i ∩ F j) + t • closedBall (0 : E) 1) := by
  intro P F Q z ⟨⟨hz_add, hz_notP⟩, hz_notQ⟩
  have hP_eq : P = (PB : Set E) := hPB.symm
  have hmemPB : ∀ y : E, y ∈ PB ↔ y ∈ P := fun y => by rw [← SetLike.mem_coe, ← hP_eq]
  have hP_closed : IsClosed P := hP_eq ▸ PB.isClosed
  have hfr_eq : frontier P = ⋃ i : ι, F i := hpolytope_frontier_eq hu_norm h hP_closed
  set x : E := metricProj PB z
  have hx_fr : x ∈ frontier P := by
    rw [hP_eq] at hz_notP ⊢
    exact metricProj_mem_frontier_of_not_mem (K := PB) hz_notP
  have hzx_pos : 0 < ‖z - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq =>
      hz_notP ((hmemPB z).mp (heq ▸ metricProj_mem PB z)))
  have hzx_le : ‖z - x‖ ≤ t := by
    rcases hz_add with ⟨y, hyP, _, ⟨b, hb, rfl⟩, rfl⟩
    have hb1 : ‖b‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hb
    calc
      ‖(y + t • b) - x‖ ≤ ‖(y + t • b) - y‖ :=
        norm_sub_metricProj_le PB (y + t • b) ((hmemPB y).mpr hyP)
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
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv, mul_zero, add_zero, hxi.2]
          · change ⟪x + ε • v, u j⟫ ≤ h j
            have hj_mem : j ∈ S_other := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hm_le : m ≤ h j - ⟪x, u j⟫ := Finset.inf'_le _ hj_mem
            have hcs : ⟪v, u j⟫ ≤ ‖v‖ :=
              (real_inner_le_norm v (u j)).trans_eq (by rw [hu_norm j, mul_one])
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
            exact hS ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩⟩
          subst hji
          change ⟪x + (1 : ℝ) • v, u j⟫ ≤ h j
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv, mul_zero, add_zero, hxi.2]
      obtain ⟨ε₁, hε₁, hp₁⟩ := hmem_eps w hw
      obtain ⟨ε₂, hε₂, hp₂⟩ := hmem_eps (-w) (by rw [inner_neg_left, hw, neg_zero])
      have hle₁ : ⟪z - x, (x + ε₁ • w) - x⟫ ≤ 0 :=
        inner_sub_metricProj_le_zero PB z ((hmemPB _).mpr hp₁)
      have hle₂ : ⟪z - x, (x + ε₂ • (-w)) - x⟫ ≤ 0 :=
        inner_sub_metricProj_le_zero PB z ((hmemPB _).mpr hp₂)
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
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))
    have hs_nn : 0 ≤ s := by
      have hint_le : ⟪z - x, x_int - x⟫ ≤ 0 :=
        inner_sub_metricProj_le_zero PB z ((hmemPB x_int).mpr (interior_subset hx_int))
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

/-- **Exact Polytope Identity (`d ≥ 2`):**
for any compact convex H-polytope `P = ⋂ i, {x | ⟪x, u i⟫ ≤ h i}` with distinct unit normals and
nonempty interior:
1. For every `t > 0`, `ENNReal.ofReal t * μHE[d - 1] (frontier P) ≤ volume (P + t • B₁) - volume P`.
2. `minkowskiSurfaceArea P = μHE[d - 1] (frontier P)`. -/
lemma hpolytope_surfaceArea_eq {ι : Type*} [Finite ι] (hd2 : 2 ≤ Module.finrank ℝ E)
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
  have hfr_eq : frontier P = ⋃ i : ι, F i := hpolytope_frontier_eq hu_norm h hP_comp.isClosed
  have hridge_props : ∀ i j : ι, i ≠ j →
      (μHE[d - 1] : Measure E) (F i ∩ F j) = 0 ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        volume ((F i ∩ F j) + t • closedBall (0 : E) 1) ≤ C * ENNReal.ofReal (t ^ 2) :=
    fun i j hij => hpolytope_ridge_props hd2 hu_norm hu_inj h hP_comp hx_strict hij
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
  let Q : ι → ℝ → Set E := fun i t => {z : E | ∃ x ∈ F i, ∃ s ∈ Ioc (0 : ℝ) t, z = x + s • u i}
  obtain ⟨hQ_disj, hQ_sub, hQ_meas_vol⟩ := hpolytope_prism_props hu_norm hu_inj h PB rfl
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
  have hrem_sub : ∀ {t : ℝ}, 0 < t →
      ((P + t • closedBall (0 : E) 1) \ P) \ (⋃ i : ι, Q i t) ⊆
        ⋃ i : ι, ⋃ j ∈ Finset.univ.erase i, ((F i ∩ F j) + t • closedBall (0 : E) 1) :=
    fun ht => hpolytope_rem_subset_ridge_nbhd hu_norm h PB rfl hx_int hx_strict ht
  refine ⟨hlower, le_antisymm ?_ ?_⟩
  · choose C hC_fin hC_le using fun i j (hij : i ≠ j) => (hridge_props i j hij).2
    let Csum : ℝ≥0∞ := ∑ i : ι, ∑ j : {j : ι // j ≠ i}, C i j.val j.property.symm
    have hCsum_fin : Csum ≠ ⊤ := by
      refine (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => ?_).ne
      exact lt_top_iff_ne_top.mpr (hC_fin i j.val j.property.symm)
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
          _ ≤ ∑ i : ι, ∑ j : {j : ι // j ≠ i},
            C i j.val j.property.symm * ENNReal.ofReal (t ^ 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have heq : ∑ j ∈ Finset.univ.erase i,
                    volume ((F i ∩ F j) + t • closedBall (0 : E) 1) =
                    ∑ j : {j : ι // j ≠ i},
                      volume ((F i ∩ F j.val) + t • closedBall (0 : E) 1) := by
                  refine Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun b _ => ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
                    (fun _ _ => rfl)
                rw [heq]
                exact Finset.sum_le_sum fun j _ => hC_le i j.val j.property.symm ht ht1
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
end

end ConvexGeom
