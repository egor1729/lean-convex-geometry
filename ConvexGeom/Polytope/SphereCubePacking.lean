/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.PolytopeApproximation

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equal-Side Gnomonic Cube Packings of `S^{d-1}`

This module constructs an explicit equal-side gnomonic cube packing of the Euclidean unit sphere
`S^{d-1} ⊆ ℝ^d` (`d ≥ 2`) by:

1. Subdividing each of the `2 d` faces of `∂[-1, 1]^d` into `L₀^{d-1}` axis-aligned subcubes
   `D_j` and projecting each `D_j` radially onto the tangent hyperplane `u_j + (ℝ ∙ u_j)ᗮ` at its
   normalized center `u_j`, yielding compact convex patches `Ω_j ⊆ closedBall 0 r`.
2. Tiling each `Ω_j` in orthonormal coordinates by a common axis-aligned grid of side `a > 0`,
   keeping interior grid cubes `C_k` separated by a `10 √(d-1) a` frontier buffer from
   `frontier Ω_{j(k)}`, and covering the complement of the shrunken cubes `Q_k ⊂ C_k` by finitely
   many axis-aligned gap boxes of arbitrarily small total `(d - 1)`-volume that stay strictly
   outside `S(cubeSet k (2 δ))`.
-/

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Axis-Aligned Boxes, Scaled Cubes, and Packing Structure -/

section PackingDefs

/-- An axis-aligned box `∏_i [l i, r i]` in `ℝ^m`. -/
@[expose]
def axisBox {m : ℕ} (l r : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, x i ∈ Icc (l i) (r i)}

lemma mem_axisBox {m : ℕ} {l r : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ axisBox l r ↔ ∀ i, x i ∈ Icc (l i) (r i) := Iff.rfl

lemma isCompact_axisBox {m : ℕ} (l r : Fin m → ℝ) : IsCompact (axisBox l r) := by
  have heq : axisBox l r =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' Icc l r := by
    ext x
    exact ⟨fun hx => ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, by simp⟩,
      fun ⟨y, hy, hyx⟩ i => by rw [← hyx]; exact ⟨hy.1 i, hy.2 i⟩⟩
  rw [heq]; exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

lemma measurableSet_axisBox {m : ℕ} (l r : Fin m → ℝ) : MeasurableSet (axisBox l r) :=
  (isCompact_axisBox l r).isClosed.measurableSet

lemma convex_axisBox {m : ℕ} (l r : Fin m → ℝ) : Convex ℝ (axisBox l r) :=
  fun _ hp _ hq _ _ hα hβ hαβ i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (convex_Icc _ _) (hp i) (hq i) hα hβ hαβ

lemma volume_axisBox {m : ℕ} {l r : Fin m → ℝ} (hlr : ∀ i, l i ≤ r i) :
    volume (axisBox l r) = ENNReal.ofReal (∏ i : Fin m, (r i - l i)) := by
  have hpre : axisBox l r =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹' Icc l r := by
    ext x; simp [axisBox, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hlr i)]

lemma volume_real_axisBox {m : ℕ} {l r : Fin m → ℝ} (hlr : ∀ i, l i ≤ r i) :
    volume.real (axisBox l r) = ∏ i : Fin m, (r i - l i) := by
  rw [Measure.real, volume_axisBox hlr,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hlr i))]

/-- A single gap box in tangent coordinates on `sphere (0 : ℝ^d) 1`. -/
structure SphereGapBox (d : ℕ) where
  /-- Tangent unit vector `‖u‖ = 1`. -/
  u : EuclideanSpace ℝ (Fin d)
  hu : ‖u‖ = 1
  /-- Orthonormal coordinate chart `ℝ^{d-1} ≃ₗᵢ (ℝ ∙ u)ᗮ`. -/
  Φ : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ
  /-- Lower coordinate bounds of the box. -/
  l : Fin (d - 1) → ℝ
  /-- Upper coordinate bounds of the box. -/
  r : Fin (d - 1) → ℝ
  hlr : ∀ i, l i < r i

/-- The image of a gap box in `(ℝ ∙ B.u)ᗮ`. -/
@[expose]
def SphereGapBox.tangentSet {d : ℕ} (B : SphereGapBox d) : Set (ℝ ∙ B.u)ᗮ :=
  B.Φ '' axisBox B.l B.r

/-- The spherical radial projection of a gap box onto `sphere (0 : ℝ^d) 1`. -/
@[expose]
noncomputable def SphereGapBox.sphereSet {d : ℕ} (B : SphereGapBox d) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  hyperplaneRadialProj B.u 1 B.tangentSet

/-- The `(d - 1)`-dimensional Euclidean volume of a gap box. -/
@[expose]
def SphereGapBox.boxVol {d : ℕ} (B : SphereGapBox d) : ℝ :=
  ∏ i : Fin (d - 1), (B.r i - B.l i)

/-- An equal-side gnomonic cube packing of `S^{d-1} ⊆ ℝ^d` (`d ≥ 2`) with gap-box cover. -/
structure SphereCubePacking (d : ℕ) (r δ : ℝ) where
  /-- Number of equal-side tangent cubes. -/
  K : ℕ
  hK : 1 ≤ K
  /-- Common side length `a > 0`. -/
  a : ℝ
  ha : 0 < a
  /-- Tangent unit centers `‖u k‖ = 1`. -/
  u : Fin K → EuclideanSpace ℝ (Fin d)
  hu : ∀ k, ‖u k‖ = 1
  /-- Orthonormal coordinate charts `ℝ^{d-1} ≃ₗᵢ (ℝ ∙ u k)ᗮ`. -/
  Φ : (k : Fin K) → EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ u k)ᗮ
  /-- Cube origins in `ℝ^{d-1}`. -/
  c : Fin K → EuclideanSpace ℝ (Fin (d - 1))
  /-- All outer cubes `C k` lie inside `closedBall 0 r`. -/
  hball : ∀ k, (fun x => Φ k (c k + a • x)) '' unitCube (d - 1) ⊆ closedBall 0 r
  /-- Open full cones over `interior (C k)` are pairwise strictly disjoint. -/
  hcone_disj : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint
      (hyperplaneFullCone (u k₁) 1 (interior ((fun x => Φ k₁ (c k₁ + a • x)) '' unitCube (d - 1))))
      (hyperplaneFullCone (u k₂) 1 (interior ((fun x => Φ k₂ (c k₂ + a • x)) '' unitCube (d - 1))))
  /-- Spherical projections of `C k` are pairwise `AEDisjoint` under `sphereProb volume`. -/
  hsph_aedisj : Pairwise
    (Function.onFun (AEDisjoint (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      fun k => hyperplaneRadialProj (u k) 1 ((fun x => Φ k (c k + a • x)) '' unitCube (d - 1)))
  /-- For `k₁ ≠ k₂`, the shrunken cube `Q_{k₁}` is disjoint from `C_{k₂}` on `S^{d-1}`. -/
  hshrunk_disj : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint
      (hyperplaneRadialProj (u k₁) 1 ((fun x => Φ k₁ (c k₁ + a • x)) '' innerCube (d - 1) δ))
      (hyperplaneRadialProj (u k₂) 1 ((fun x => Φ k₂ (c k₂ + a • x)) '' unitCube (d - 1)))
  /-- Number of axis-aligned gap boxes covering `S^{d-1} \ ⋃_k S(Q_k)`. -/
  G : ℕ
  /-- Axis-aligned gap boxes covering `S^{d-1} \ ⋃_k S(Q_k)`. -/
  gapBox : Fin G → SphereGapBox d
  hgap_cover : (⋃ k : Fin K,
      hyperplaneRadialProj (u k) 1 ((fun x => Φ k (c k + a • x)) '' innerCube (d - 1) δ))ᶜ ⊆
    ⋃ g : Fin G, (gapBox g).sphereSet
  /-- Every gap box stays strictly outside `S(cubeSet k (2 δ))`. -/
  hgap_disj : ∀ (g : Fin G) (k : Fin K),
    Disjoint (gapBox g).sphereSet
      (hyperplaneRadialProj (u k) 1
        ((fun x => Φ k (c k + a • x)) '' innerCube (d - 1) (2 * δ)))

/-- Affine coordinate chart `x ↦ Φ k (c k + a • x)` for cube `k`. -/
@[expose]
def SphereCubePacking.chart {d : ℕ} {r δ : ℝ} (P : SphereCubePacking d r δ) (k : Fin P.K) :
    EuclideanSpace ℝ (Fin (d - 1)) → (ℝ ∙ P.u k)ᗮ :=
  fun x => P.Φ k (P.c k + P.a • x)

/-- Shrunken cube `chart k '' innerCube (d - 1) s` in `(ℝ ∙ P.u k)ᗮ`. -/
@[expose]
def SphereCubePacking.cubeSet {d : ℕ} {r δ : ℝ} (P : SphereCubePacking d r δ)
    (k : Fin P.K) (s : ℝ) : Set (ℝ ∙ P.u k)ᗮ :=
  P.chart k '' innerCube (d - 1) s

end PackingDefs

end

/-! ### 3. Construction Helpers -/

section Helpers

/-- Integer grid cube `G_a(z) = ∏_i [z_i a, (z_i + 1) a]` in `ℝ^m`. -/
private def gridCube {m : ℕ} (a : ℝ) (z : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) :=
  axisBox (fun i => (z i : ℝ) * a) (fun i => ((z i : ℝ) + 1) * a)

private lemma gridCube_eq_image_unitCube {m : ℕ} {a : ℝ} (ha : 0 < a) (z : Fin m → ℤ) :
    gridCube a z = (fun x => WithLp.toLp 2 (fun i => (z i : ℝ) * a) + a • x) '' unitCube m := by
  ext y
  simp only [gridCube, axisBox, mem_ofPred_eq, mem_Icc, mem_image, mem_unitCube]
  constructor
  · intro hy
    refine ⟨WithLp.toLp 2 fun i => (y i - (z i : ℝ) * a) / a, fun i => ?_, ?_⟩
    · change (y i - (z i : ℝ) * a) / a ∈ Icc 0 1
      exact ⟨div_nonneg (by linarith [(hy i).1]) ha.le,
        (div_le_one ha).mpr (by linarith [(hy i).2])⟩
    · ext i; change (z i : ℝ) * a + a * ((y i - (z i : ℝ) * a) / a) = y i
      field_simp [ha.ne']; ring
  · rintro ⟨x, hx, rfl⟩ i
    change (z i : ℝ) * a + a * x i ∈ Icc ((z i : ℝ) * a) (((z i : ℝ) + 1) * a)
    exact ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩

private lemma interior_gridCube_disjoint {m : ℕ} {a : ℝ} (ha : 0 < a)
    {z₁ z₂ : Fin m → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (interior (gridCube a z₁)) (gridCube a z₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin m, z₁ i ≠ z₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hx₁_open : x i ∈ Ioo ((z₁ i : ℝ) * a) (((z₁ i : ℝ) + 1) * a) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    have hlo : x - (ε / 2) • EuclideanSpace.single i (1 : ℝ) ∈ gridCube a z₁ :=
      interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hε), EuclideanSpace.orthonormal_single.1 _, mul_one]; linarith))
    have hhi : x + (ε / 2) • EuclideanSpace.single i (1 : ℝ) ∈ gridCube a z₁ :=
      interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hε), EuclideanSpace.orthonormal_single.1 _, mul_one]; linarith))
    have h1 := (hlo i).1; have h2 := (hhi i).2
    have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsi, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hx₂_i := hx₂ i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith [hx₁_open.2, hx₂_i.1]
  · have hle : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith [hx₁_open.1, hx₂_i.2]

private lemma gridCube_diam {m : ℕ} {a : ℝ} (ha : 0 < a) (z : Fin m → ℤ)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ gridCube a z) (hy : y ∈ gridCube a z) :
    dist x y ≤ Real.sqrt (m : ℝ) * a := by
  have hsq : ‖x - y‖ ^ 2 ≤ (m : ℝ) * a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin m, a ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have habs : |x i - y i| ≤ a :=
            abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
          nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
      _ = (m : ℝ) * a ^ 2 := by simp
  rw [dist_eq_norm]
  have hnn : 0 ≤ Real.sqrt (m : ℝ) * a := by positivity
  have hrhs_sq : (Real.sqrt (m : ℝ) * a) ^ 2 = (m : ℝ) * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  nlinarith [norm_nonneg (x - y)]

private lemma volume_biUnion_gridCube {m : ℕ} {a : ℝ} (ha : 0 < a) (S : Finset (Fin m → ℤ)) :
    volume (⋃ z ∈ S, gridCube a z) = ENNReal.ofReal ((S.card : ℝ) * a ^ m) := by
  have hvol : ∀ z : Fin m → ℤ, volume (gridCube a z) = ENNReal.ofReal (a ^ m) := fun z => by
    rw [gridCube, volume_axisBox fun i => by linarith]
    simp only [add_mul, one_mul, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hpw : (S : Set (Fin m → ℤ)).Pairwise (Function.onFun (AEDisjoint volume) (gridCube a)) :=
    fun z₁ _ z₂ _ hne => by
      change volume (gridCube a z₁ ∩ gridCube a z₂) = 0
      refine measure_mono_null ?_
        ((convex_axisBox (fun i => (z₁ i : ℝ) * a) (fun i => ((z₁ i : ℝ) + 1) * a)).addHaar_frontier
          volume)
      exact fun x hx => ⟨subset_closure hx.1, fun hint =>
        Set.disjoint_left.mp (interior_gridCube_disjoint ha hne) hint hx.2⟩
  rw [measure_biUnion_finset₀ hpw fun z _ => (measurableSet_axisBox _ _).nullMeasurableSet]
  simp_rw [hvol, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- Normalization `a ↦ ‖a‖⁻¹ • a` is `2`-Lipschitz on `{a | 1 ≤ ‖a‖}`. -/
private lemma norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₁ a₂ : E} (ha₁_ge : 1 ≤ ‖a₁‖) (ha₂_ge : 1 ≤ ‖a₂‖) :
    ‖‖a₁‖⁻¹ • a₁ - ‖a₂‖⁻¹ • a₂‖ ≤ 2 * ‖a₁ - a₂‖ := by
  have ha₁ : 0 < ‖a₁‖ := by linarith
  have ha₂ : 0 < ‖a₂‖ := by linarith
  rw [show ‖a₁‖⁻¹ • a₁ - ‖a₂‖⁻¹ • a₂ = ‖a₁‖⁻¹ • (a₁ - a₂) + (‖a₁‖⁻¹ - ‖a₂‖⁻¹) • a₂ by
    rw [smul_sub, sub_smul]; abel]
  have hdiff : |‖a₁‖⁻¹ - ‖a₂‖⁻¹| * ‖a₂‖ ≤ ‖a₁ - a₂‖ := by
    rw [show |‖a₁‖⁻¹ - ‖a₂‖⁻¹| * ‖a₂‖ = |‖a₂‖ - ‖a₁‖| / ‖a₁‖ by
      rw [show ‖a₁‖⁻¹ - ‖a₂‖⁻¹ = (‖a₂‖ - ‖a₁‖) / (‖a₁‖ * ‖a₂‖) by
        field_simp [ha₁.ne', ha₂.ne'], abs_div, abs_of_pos (mul_pos ha₁ ha₂)]
      field_simp [ha₁.ne', ha₂.ne'], div_le_iff₀ ha₁, abs_sub_comm]
    exact (abs_norm_sub_norm_le a₁ a₂).trans (le_mul_of_one_le_right (norm_nonneg _) ha₁_ge)
  have hinv1 : ‖a₁‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha₁_ge
  calc _ ≤ ‖‖a₁‖⁻¹ • (a₁ - a₂)‖ + ‖(‖a₁‖⁻¹ - ‖a₂‖⁻¹) • a₂‖ := norm_add_le _ _
    _ = ‖a₁‖⁻¹ * ‖a₁ - a₂‖ + |‖a₁‖⁻¹ - ‖a₂‖⁻¹| * ‖a₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₁)]
    _ ≤ 2 * ‖a₁ - a₂‖ := by nlinarith [norm_nonneg (a₁ - a₂)]

/-- Gnomonic projection `gnomonicProj u₀` is `(9/2)`-Lipschitz between unit vectors with
`⟪u, u₀⟫ ≥ 4/5` and `⟪v, u₀⟫ ≥ 1/2`. -/
private lemma norm_gnomonicProj_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ u v : E}
    (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1) (hu_in : 4 / 5 ≤ ⟪u, u₀⟫) (hv_in : 1 / 2 ≤ ⟪v, u₀⟫) :
    ‖gnomonicProj u₀ v - gnomonicProj u₀ u‖ ≤ (9 / 2) * ‖v - u‖ := by
  have hu_pos : 0 < ⟪u, u₀⟫ := by linarith
  have hv_pos : 0 < ⟪v, u₀⟫ := by linarith
  rw [show gnomonicProj u₀ v - gnomonicProj u₀ u =
    (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (⟪v, u₀⟫⁻¹ • v - ⟪u, u₀⟫⁻¹ • u) by
    unfold gnomonicProj; rw [← map_sub]]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le (K := (ℝ ∙ u₀)ᗮ) _).trans ?_
  rw [show ⟪v, u₀⟫⁻¹ • v - ⟪u, u₀⟫⁻¹ • u =
    ⟪v, u₀⟫⁻¹ • (v - u) + (⟪v, u₀⟫⁻¹ - ⟪u, u₀⟫⁻¹) • u by rw [smul_sub, sub_smul]; abel]
  have hv_inv : ⟪v, u₀⟫⁻¹ ≤ 2 := by rw [inv_le_comm₀ hv_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hu_inv : ⟪u, u₀⟫⁻¹ ≤ 5 / 4 := by
    rw [inv_le_comm₀ hu_pos (by norm_num : (0 : ℝ) < 5 / 4)]; linarith
  have hterm2 : |⟪v, u₀⟫⁻¹ - ⟪u, u₀⟫⁻¹| ≤ (5 / 2) * ‖v - u‖ := by
    rw [show ⟪v, u₀⟫⁻¹ - ⟪u, u₀⟫⁻¹ = ⟪u - v, u₀⟫ / (⟪v, u₀⟫ * ⟪u, u₀⟫) by
      rw [inner_sub_left]; field_simp [hu_pos.ne', hv_pos.ne'],
      abs_div, abs_of_pos (mul_pos hv_pos hu_pos), div_eq_mul_inv, mul_inv]
    have hcs : |⟪u - v, u₀⟫| ≤ ‖v - u‖ :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [hu₀, mul_one, norm_sub_rev])
    have hprod_inv : ⟪v, u₀⟫⁻¹ * ⟪u, u₀⟫⁻¹ ≤ 5 / 2 := by
      nlinarith [inv_nonneg.mpr hv_pos.le, inv_nonneg.mpr hu_pos.le]
    nlinarith [norm_nonneg (v - u), abs_nonneg ⟪u - v, u₀⟫]
  calc _ ≤ ‖⟪v, u₀⟫⁻¹ • (v - u)‖ + ‖(⟪v, u₀⟫⁻¹ - ⟪u, u₀⟫⁻¹) • u‖ := norm_add_le _ _
    _ = ⟪v, u₀⟫⁻¹ * ‖v - u‖ + |⟪v, u₀⟫⁻¹ - ⟪u, u₀⟫⁻¹| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), hu, mul_one]
    _ ≤ (9 / 2) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]

/-- Compact convex tangent patches obtained by subdividing `∂[-1, 1]^d` into small subcubes. -/
private structure FaceSubcubeCover (d : ℕ) (r : ℝ) where
  Idx : Type
  fintype : Fintype Idx
  nonempty : Nonempty Idx
  uF : Idx → EuclideanSpace ℝ (Fin d)
  huF : ∀ idx, ‖uF idx‖ = 1
  ΦF : (idx : Idx) → EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ uF idx)ᗮ
  Ωset : (idx : Idx) → Set (ℝ ∙ uF idx)ᗮ
  D : Idx → Set (EuclideanSpace ℝ (Fin d))
  Dopen : Idx → Set (EuclideanSpace ℝ (Fin d))
  hΩ_eq : ∀ idx, Ωset idx = gnomonicProj (uF idx) '' D idx
  hD_inner : ∀ idx, ∀ x ∈ D idx, (1 : ℝ) / 2 ≤ ⟪x, uF idx⟫
  hΩ_ball : ∀ idx, Ωset idx ⊆ closedBall (0 : (ℝ ∙ uF idx)ᗮ) r
  hΩ_conv : ∀ idx, Convex ℝ (Ωset idx)
  hΩ_comp : ∀ idx, IsCompact (Ωset idx)
  hΩ_int_sub_Dopen : ∀ idx,
    hyperplaneFullCone (uF idx) 1 (interior (Ωset idx)) ⊆ Ioi (0 : ℝ) • Dopen idx
  hDopen_disj : ∀ idx₁ idx₂, idx₁ ≠ idx₂ →
    Disjoint (Ioi (0 : ℝ) • Dopen idx₁) (Ioi (0 : ℝ) • D idx₂)
  hcover_sphere : (⋃ idx, hyperplaneRadialProj (uF idx) 1 (Ωset idx)) = Set.univ
  hsum_Ω_lo : (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
    letI := fintype; ∑ idx : Idx, volume.real (Ωset idx)
  hsum_Ω_hi : (letI := fintype; ∑ idx : Idx, volume.real (Ωset idx)) ≤
    (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Open-cone inclusion for a face subcube `D ⊆ {x | x i = s}` with `s ≠ 0`: any ray through
`interior (gnomonicProj u '' D)` passes through the coordinatewise open face subcube `Dopen`. -/
private lemma faceSubcube_open_cone {d : ℕ} {i : Fin d} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) {l r_b : Fin d → ℝ}
    {D Dopen : Set (EuclideanSpace ℝ (Fin d))}
    (hD_i : ∀ x ∈ D, x i = s)
    (hD_bounds : ∀ x ∈ D, ∀ j, j ≠ i → x j ∈ Icc (l j) (r_b j))
    (hD_open : ∀ x ∈ D, (∀ j, j ≠ i → x j ∈ Ioo (l j) (r_b j)) → x ∈ Dopen)
    (hD_inner : ∀ x ∈ D, (1 : ℝ) / 2 ≤ ⟪x, u⟫) :
    hyperplaneFullCone u 1 (interior (gnomonicProj u '' D)) ⊆ Ioi (0 : ℝ) • Dopen := by
  rintro _ ⟨t, ht0, y, hy_int, rfl⟩
  rcases interior_subset hy_int with ⟨x, hxD, hxy⟩
  have hx_in : 0 < ⟪x, u⟫ := lt_of_lt_of_le (by norm_num) (hD_inner x hxD)
  have hval := gnomonicProj_val hu hx_in.ne'; rw [hxy] at hval
  refine ⟨t * ⟪x, u⟫⁻¹, mul_pos ht0 (inv_pos.mpr hx_in), x, hD_open x hxD fun j hji => ?_,
    by rw [one_smul, hval, smul_smul]⟩
  have hcont_g : ContinuousAt (gnomonicProj u) x :=
    ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.continuous.continuousAt).comp
      (((continuous_id.inner continuous_const).continuousAt.inv₀ hx_in.ne').smul continuousAt_id)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont_g.preimage_mem_nhds (by rwa [hxy, ← mem_interior_iff_mem_nhds]))
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hpert : ∀ σ : ℝ, |σ| < ε → 0 < ⟪x + σ • e_j, u⟫ → x + σ • e_j ∈ D := fun σ hσ hpos => by
    rcases hball (show x + σ • e_j ∈ Metric.ball x ε by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        show ‖e_j‖ = 1 from EuclideanSpace.orthonormal_single.1 _, mul_one]; exact hσ) with
      ⟨x', hx'D, hx'eq⟩
    have hx'in : 0 < ⟪x', u⟫ := lt_of_lt_of_le (by norm_num) (hD_inner x' hx'D)
    have hray : ⟪x', u⟫⁻¹ • x' = ⟪x + σ • e_j, u⟫⁻¹ • (x + σ • e_j) := by
      have h1 := gnomonicProj_val hu hx'in.ne'; rw [hx'eq] at h1
      exact h1.symm.trans (gnomonicProj_val hu hpos.ne')
    have hcoord_i := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) hray
    have heji : e_j i = 0 := by dsimp only [e_j]; simp [Ne.symm hji]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, heji, mul_zero, add_zero,
      hD_i x' hx'D, hD_i x hxD] at hcoord_i
    rw [mul_right_cancel₀ hs hcoord_i] at hray
    rwa [← smul_right_injective _ (inv_pos.mpr hpos).ne' hray]
  let σ : ℝ := min (ε / 2) (⟪x, u⟫ / 2)
  have hσ0 : 0 < σ := lt_min (half_pos hε) (half_pos hx_in)
  have hσ_pos : ∀ τ : ℝ, |τ| = σ → 0 < ⟪x + τ • e_j, u⟫ := fun τ hτ => by
    have hcs : |⟪τ • e_j, u⟫| ≤ σ := (abs_real_inner_le_norm _ _).trans_eq (by
      rw [norm_smul, Real.norm_eq_abs, hτ,
        show ‖e_j‖ = 1 from EuclideanSpace.orthonormal_single.1 _, mul_one, hu, mul_one])
    rw [inner_add_left]; linarith [(abs_le.mp hcs).1, min_le_right (ε / 2) (⟪x, u⟫ / 2)]
  have hσε : σ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hejj : e_j j = 1 := by dsimp only [e_j]; simp
  have h1 := (hD_bounds _ (hpert (-σ) (by rwa [abs_neg, abs_of_pos hσ0])
    (hσ_pos (-σ) (by rw [abs_neg, abs_of_pos hσ0]))) j hji).1
  have h2 := (hD_bounds _ (hpert σ (by rwa [abs_of_pos hσ0])
    (hσ_pos σ (abs_of_pos hσ0))) j hji).2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hejj, mul_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma sphereProb_hyperplaneRadialProj_frontier_zero {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {S : Set (ℝ ∙ u)ᗮ} (hS : Convex ℝ S) :
    sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (hyperplaneRadialProj u 1 (frontier S)) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  have hmul := volume_closedBall_mul_sphereProb_hyperplaneRadialProj (F₀ := frontier S) hu one_pos
    isClosed_frontier.measurableSet
  rw [Measure.restrict_eq_zero.mpr (hS.addHaar_frontier volume), lintegral_zero_measure,
    mul_zero] at hmul
  have hvol_ne : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    exact (Metric.measure_ball_pos volume _ one_pos).ne'
  exact (mul_eq_zero.mp hmul).resolve_left hvol_ne

/-- Total tangent `(d-1)`-volume bounds for an `AEDisjoint` finite cover of `S^{d-1}` by compact
tangent patches `Ωset idx ⊆ closedBall 0 r`. -/
private lemma sum_tangent_volume_bounds {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {Idx : Type*} [Fintype Idx] {uF : Idx → EuclideanSpace ℝ (Fin d)} (huF : ∀ idx, ‖uF idx‖ = 1)
    {Ωset : (idx : Idx) → Set (ℝ ∙ uF idx)ᗮ}
    (hΩ_ball : ∀ idx, Ωset idx ⊆ closedBall 0 r) (hΩ_comp : ∀ idx, IsCompact (Ωset idx))
    (hcover : (⋃ idx, hyperplaneRadialProj (uF idx) 1 (Ωset idx)) = Set.univ)
    (haedisj : Pairwise (Function.onFun
      (AEDisjoint (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      fun idx => hyperplaneRadialProj (uF idx) 1 (Ωset idx))) :
    (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ∑ idx, volume.real (Ωset idx) ∧
    ∑ idx, volume.real (Ωset idx) ≤
      (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set κ_d : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hper : ∀ idx : Idx,
      (1 + r ^ 2) ^ (-(d : ℝ) / 2) * volume.real (Ωset idx) ≤
        (d : ℝ) * (κ_d * (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
          (hyperplaneRadialProj (uF idx) 1 (Ωset idx))) ∧
      (d : ℝ) * (κ_d * (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
          (hyperplaneRadialProj (uF idx) 1 (Ωset idx))) ≤
        volume.real (Ωset idx) := fun idx => by
    have htoReal := congrArg ENNReal.toReal
      (volume_closedBall_mul_sphereProb_hyperplaneRadialProj (huF idx) one_pos
        (hΩ_comp idx).isClosed.measurableSet)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin] at htoReal
    have hfin_Ω : volume (Ωset idx) < ⊤ := (hΩ_comp idx).measure_lt_top
    have hint_lo : ENNReal.ofReal ((1 + r ^ 2) ^ (-(d : ℝ) / 2)) * volume (Ωset idx) ≤
        ∫⁻ y in Ωset idx, ENNReal.ofReal
          (((1 : ℝ) ^ 2 + ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(d : ℝ) / 2)) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy =>
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) (by
          have hyr : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ r :=
            mem_closedBall_zero_iff.mp (hΩ_ball idx hy)
          nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin d))]) (by linarith)))
    have hint_hi : ∫⁻ y in Ωset idx,
          ENNReal.ofReal (((1 : ℝ) ^ 2 + ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^
            (-(d : ℝ) / 2)) ≤ volume (Ωset idx) := by
      calc _ ≤ ∫⁻ _y in Ωset idx, (1 : ℝ≥0∞) :=
            setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun y _ => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
                (by linarith [sq_nonneg ‖(y : EuclideanSpace ℝ (Fin d))‖]) (by linarith)))
        _ = volume (Ωset idx) := by simp
    have hlo_r := ENNReal.toReal_mono (lt_of_le_of_lt hint_hi hfin_Ω).ne hint_lo
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hlo_r
    have heq_d : (d : ℝ) * (κ_d * (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
          (hyperplaneRadialProj (uF idx) 1 (Ωset idx))) =
        (∫⁻ y in Ωset idx, ENNReal.ofReal (((1 : ℝ) ^ 2 + ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^
          (-(d : ℝ) / 2))).toReal := by
      change (d : ℝ) * ((volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (hyperplaneRadialProj (uF idx) 1 (Ωset idx))).toReal) = _
      rw [htoReal, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]
    rw [heq_d]; exact ⟨hlo_r, ENNReal.toReal_mono hfin_Ω.ne hint_hi⟩
  have hsum_prob : ∑ idx : Idx, (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
      (hyperplaneRadialProj (uF idx) 1 (Ωset idx)) = 1 := by
    have hunion := measure_iUnion₀ haedisj fun idx => by
      rw [show hyperplaneRadialProj (uF idx) 1 (Ωset idx) =
          Subtype.val ⁻¹' hyperplaneFullCone (uF idx) 1 (Ωset idx) by
        ext u; simp [hyperplaneRadialProj, hyperplaneFullCone, hyperplaneRayCone]]
      exact ((measurableSet_hyperplaneRayCone (huF idx) one_pos
        (hΩ_comp idx).isClosed.measurableSet measurableSet_Ioi Subset.rfl).preimage
        continuous_subtypeVal.measurable).nullMeasurableSet
    rw [hcover, measure_univ, tsum_fintype] at hunion
    have htoR := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_one, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htoR
    exact htoR.symm
  have hsum_eq : ∑ idx : Idx, (d : ℝ) * (κ_d *
      (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
        (hyperplaneRadialProj (uF idx) 1 (Ωset idx))) = (d : ℝ) * κ_d := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_prob, mul_one]
  refine ⟨hsum_eq ▸ Finset.sum_le_sum fun idx _ => (hper idx).2, ?_⟩
  have hlow : (1 + r ^ 2) ^ (-(d : ℝ) / 2) * ∑ idx : Idx, volume.real (Ωset idx) ≤ (d : ℝ) * κ_d :=
    by rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun idx _ => (hper idx).1).trans_eq hsum_eq
  have hpos : 0 < (1 + r ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hinv : ((1 + r ^ 2) ^ (-(d : ℝ) / 2))⁻¹ = (1 + r ^ 2) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  calc ∑ idx : Idx, volume.real (Ωset idx)
      = ((1 + r ^ 2) ^ (-(d : ℝ) / 2))⁻¹ *
          ((1 + r ^ 2) ^ (-(d : ℝ) / 2) * ∑ idx : Idx, volume.real (Ωset idx)) :=
          (inv_mul_cancel_left₀ hpos.ne' _).symm
    _ ≤ ((1 + r ^ 2) ^ (-(d : ℝ) / 2))⁻¹ * ((d : ℝ) * κ_d) :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)
    _ = (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d := by rw [hinv, mul_assoc]

/-- Pairwise `AEDisjoint` spherical projections from pairwise disjoint open face cones. -/
private lemma aedisjoint_of_open_cone_disjoint {d : ℕ} (hd : 2 ≤ d) {Idx : Type*}
    {uF : Idx → EuclideanSpace ℝ (Fin d)} (huF : ∀ idx, ‖uF idx‖ = 1)
    {Ωset : (idx : Idx) → Set (ℝ ∙ uF idx)ᗮ} {D Dopen : Idx → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_eq : ∀ idx, Ωset idx = gnomonicProj (uF idx) '' D idx)
    (hD_inner : ∀ idx, ∀ x ∈ D idx, (1 : ℝ) / 2 ≤ ⟪x, uF idx⟫)
    (hΩ_conv : ∀ idx, Convex ℝ (Ωset idx))
    (hΩ_int : ∀ idx, hyperplaneFullCone (uF idx) 1 (interior (Ωset idx)) ⊆ Ioi (0 : ℝ) • Dopen idx)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Ioi (0 : ℝ) • Dopen i₁) (Ioi (0 : ℝ) • D i₂)) :
    Pairwise (Function.onFun (AEDisjoint (sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      fun idx => hyperplaneRadialProj (uF idx) 1 (Ωset idx)) := fun idx₁ idx₂ hne => by
  change sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (hyperplaneRadialProj (uF idx₁) 1 (Ωset idx₁) ∩
      hyperplaneRadialProj (uF idx₂) 1 (Ωset idx₂)) = 0
  refine measure_mono_null ?_
    (sphereProb_hyperplaneRadialProj_frontier_zero hd (huF idx₁) (hΩ_conv idx₁))
  rintro u ⟨⟨t₁, ht₁, y₁, hy₁, hu₁⟩, ⟨t₂, ht₂, y₂, hy₂, hu₂⟩⟩
  rw [hΩ_eq idx₂] at hy₂; rcases hy₂ with ⟨x₂, hx₂D, rfl⟩
  by_cases hy₁_int : y₁ ∈ interior (Ωset idx₁)
  · exfalso
    have hx₂_in : 0 < ⟪x₂, uF idx₂⟫ := lt_of_lt_of_le (by norm_num) (hD_inner idx₂ x₂ hx₂D)
    exact Set.disjoint_left.mp (hdisj idx₁ idx₂ hne) (hΩ_int idx₁ ⟨t₁, ht₁, y₁, hy₁_int, hu₁⟩)
      ⟨t₂ * ⟪x₂, uF idx₂⟫⁻¹, mul_pos ht₂ (inv_pos.mpr hx₂_in), x₂, hx₂D, by
        rw [hu₂, one_smul, gnomonicProj_val (huF idx₂) hx₂_in.ne', smul_smul]⟩
  · exact ⟨t₁, ht₁, y₁, ⟨subset_closure hy₁, hy₁_int⟩, hu₁⟩

/-- Every unit vector `u ∈ S^{d-1}` lies on a positive ray through some subcube of `∂[-1,1]^d`. -/
private lemma exists_faceSubcube_ray {d m L₀ : ℕ} (hd : 2 ≤ d) (hL₀ : 1 ≤ L₀)
    (skipIdx : Fin d → Fin m ↪ Fin d) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ (i : Fin d) (s : Bool) (c : Fin m → Fin L₀) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      0 < t ∧ u.val = t • x ∧ x i = (if s then (1 : ℝ) else -1) ∧
      ∀ q : Fin m, x (skipIdx i q) ∈
        Icc (-1 + 2 * ((c q : ℕ) : ℝ) / (L₀ : ℝ)) (-1 + 2 * (((c q : ℕ) : ℝ) + 1) / (L₀ : ℝ)) := by
  have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hL₀_pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => |u.val j|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hMi_pos : 0 < |u.val i| := by
    by_contra h0; push Not at h0
    have hu0 : u.val = 0 := by
      ext j; exact abs_eq_zero.mp (le_antisymm ((himax j (Finset.mem_univ j)).trans h0)
        (abs_nonneg _))
    rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
  let x : EuclideanSpace ℝ (Fin d) := |u.val i|⁻¹ • u.val
  let s : Bool := decide (0 ≤ u.val i)
  have hxi : x i = if s then (1 : ℝ) else -1 := by
    change |u.val i|⁻¹ * u.val i = _
    by_cases hpos : 0 ≤ u.val i
    · simp only [s, decide_eq_true hpos, ↓reduceIte, abs_of_nonneg hpos]
      exact inv_mul_cancel₀ (by linarith [abs_of_nonneg hpos])
    · push Not at hpos
      simp only [s, decide_eq_false (not_le.mpr hpos), Bool.false_eq_true, ↓reduceIte,
        abs_of_neg hpos]; field_simp [hpos.ne]
  have hx_le1 : ∀ q : Fin m, x (skipIdx i q) ∈ Icc (-1 : ℝ) 1 := fun q =>
    abs_le.mp (by
      change |(|u.val i|⁻¹ * u.val (skipIdx i q))| ≤ 1
      rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ hMi_pos, mul_one]
      exact himax _ (Finset.mem_univ _))
  have hex_c : ∀ q : Fin m, ∃ c : Fin L₀, x (skipIdx i q) ∈
      Icc (-1 + 2 * ((c : ℕ) : ℝ) / (L₀ : ℝ))
        (-1 + 2 * (((c : ℕ) : ℝ) + 1) / (L₀ : ℝ)) := fun q => by
    have h01 : 0 ≤ (x (skipIdx i q) + 1) * (L₀ : ℝ) / 2 := by have := (hx_le1 q).1; nlinarith
    let k : ℕ := min (Nat.floor ((x (skipIdx i q) + 1) * (L₀ : ℝ) / 2)) (L₀ - 1)
    have hk_lt : k < L₀ := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hL₀ one_pos)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (x (skipIdx i q) + 1) * (L₀ : ℝ) / 2 :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h01)
      have : 2 * (k : ℝ) / (L₀ : ℝ) ≤ x (skipIdx i q) + 1 := by rw [div_le_iff₀ hL₀_pos]; linarith
      linarith
    · by_cases hmin : Nat.floor ((x (skipIdx i q) + 1) * (L₀ : ℝ) / 2) ≤ L₀ - 1
      · have hlt := Nat.lt_floor_add_one ((x (skipIdx i q) + 1) * (L₀ : ℝ) / 2)
        rw [← min_eq_left hmin] at hlt
        have : x (skipIdx i q) + 1 ≤ 2 * ((k : ℝ) + 1) / (L₀ : ℝ) := by
          rw [le_div_iff₀ hL₀_pos]; linarith
        linarith
      · have hk_eq : k = L₀ - 1 := min_eq_right (by omega)
        rw [show (k : ℝ) + 1 = (L₀ : ℝ) by exact_mod_cast (by omega : k + 1 = L₀),
          mul_div_cancel_right₀ _ hL₀_pos.ne']
        linarith [(hx_le1 q).2]
  choose c hc using hex_c
  exact ⟨i, s, c, x, |u.val i|, hMi_pos,
    by dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ hMi_pos.ne', one_smul], hxi, hc⟩

/-- Open-cone disjointness between distinct subcubes of `∂[-1, 1]^d`. -/
private lemma faceSubcube_dopen_disjoint {d m L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (skipIdx : Fin d → Fin m ↪ Fin d)
    (hskip_surj : ∀ i j, j ≠ i → ∃ q, skipIdx i q = j)
    {D Dopen : (Fin d × Bool × (Fin m → Fin L₀)) → Set (EuclideanSpace ℝ (Fin d))}
    (hD_i : ∀ idx x, x ∈ D idx → x idx.1 = if idx.2.1 then 1 else -1)
    (hD_q : ∀ idx x, x ∈ D idx → ∀ q,
      x (skipIdx idx.1 q) ∈
        Icc (-1 + 2 * ((idx.2.2 q : ℕ) : ℝ) / (L₀ : ℝ))
            (-1 + 2 * (((idx.2.2 q : ℕ) : ℝ) + 1) / (L₀ : ℝ)))
    (hDopen_i : ∀ idx x, x ∈ Dopen idx → x idx.1 = if idx.2.1 then 1 else -1)
    (hDopen_q : ∀ idx x, x ∈ Dopen idx → ∀ q,
      x (skipIdx idx.1 q) ∈
        Ioo (-1 + 2 * ((idx.2.2 q : ℕ) : ℝ) / (L₀ : ℝ))
            (-1 + 2 * (((idx.2.2 q : ℕ) : ℝ) + 1) / (L₀ : ℝ))) :
    ∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (Ioi (0 : ℝ) • Dopen idx₁) (Ioi (0 : ℝ) • D idx₂) := by
  have hL₀_pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  have hsub_b : ∀ c : Fin L₀,
      (-1 : ℝ) ≤ -1 + 2 * ((c : ℕ) : ℝ) / (L₀ : ℝ) ∧
      -1 + 2 * (((c : ℕ) : ℝ) + 1) / (L₀ : ℝ) ≤ 1 := fun c =>
    ⟨by have : (0 : ℝ) ≤ 2 * ((c : ℕ) : ℝ) / (L₀ : ℝ) := by positivity
        linarith,
     by have hlt : ((c : ℕ) : ℝ) + 1 ≤ (L₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.isLt
        have : 2 * (((c : ℕ) : ℝ) + 1) / (L₀ : ℝ) ≤ 2 := by rw [div_le_iff₀ hL₀_pos]; linarith
        linarith⟩
  rintro ⟨i₁, s₁, c₁⟩ ⟨i₂, s₂, c₂⟩ hne
  rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, x₁, hx₁, rfl⟩ ⟨t₂, ht₂, x₂, hx₂, hEq⟩
  rw [mem_Ioi] at ht₁ ht₂
  have hx₁_i : |x₁ i₁| = 1 := by rw [hDopen_i _ _ hx₁]; cases s₁ <;> norm_num
  have hx₁_lt : ∀ j : Fin d, j ≠ i₁ → |x₁ j| < 1 := fun j hj => by
    obtain ⟨q, rfl⟩ := hskip_surj i₁ j hj; have hq := hDopen_q ⟨i₁, s₁, c₁⟩ x₁ hx₁ q
    exact abs_lt.mpr ⟨by linarith [(hsub_b (c₁ q)).1, hq.1], by linarith [(hsub_b (c₁ q)).2, hq.2]⟩
  have hx₂_i : |x₂ i₂| = 1 := by rw [hD_i _ _ hx₂]; cases s₂ <;> norm_num
  have hx₂_le : ∀ j : Fin d, |x₂ j| ≤ 1 := fun j => by
    by_cases hji : j = i₂
    · subst hji; exact hx₂_i.le
    · obtain ⟨q, rfl⟩ := hskip_surj i₂ j hji; have hq := hD_q ⟨i₂, s₂, c₂⟩ x₂ hx₂ q
      exact abs_le.mpr ⟨by linarith [(hsub_b (c₂ q)).1, hq.1],
        by linarith [(hsub_b (c₂ q)).2, hq.2]⟩
  have hcoord : ∀ j : Fin d, t₂ * |x₂ j| = t₁ * |x₁ j| := fun j => by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => |w j|) hEq
    simpa [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht₁, abs_of_pos ht₂] using this
  have ht_eq : t₁ = t₂ := le_antisymm
    (by have h := hcoord i₁; rw [hx₁_i, mul_one] at h; nlinarith [hx₂_le i₁])
    (by have h := hcoord i₂; rw [hx₂_i, mul_one] at h
        have hle : |x₁ i₂| ≤ 1 := if h12 : i₂ = i₁ then by rw [h12, hx₁_i] else (hx₁_lt i₂ h12).le
        nlinarith)
  have hx_eq : x₁ = x₂ := smul_right_injective _ ht₁.ne' (ht_eq ▸ hEq.symm)
  have hi_eq : i₁ = i₂ := by
    by_contra h12; have := hx₁_lt i₂ (Ne.symm h12)
    rw [hx_eq, hx₂_i] at this; exact lt_irrefl _ this
  subst hi_eq
  have hs_eq : s₁ = s₂ := by
    have h1 := hDopen_i ⟨i₁, s₁, c₁⟩ x₁ hx₁; rw [hx_eq, hD_i ⟨i₁, s₂, c₂⟩ x₂ hx₂] at h1
    cases s₁ <;> cases s₂ <;> simp at h1 ⊢ <;> norm_num at h1
  subst hs_eq
  have hc_eq : c₁ = c₂ := funext fun q => by
    by_contra hq
    have h1 := hDopen_q ⟨i₁, s₁, c₁⟩ x₁ hx₁ q; rw [hx_eq] at h1
    have h2 := hD_q ⟨i₁, s₁, c₂⟩ x₂ hx₂ q
    have hsep : ∀ {a b : Fin L₀}, a.val < b.val →
        -1 + 2 * (((a : ℕ) : ℝ) + 1) / (L₀ : ℝ) ≤ -1 + 2 * ((b : ℕ) : ℝ) / (L₀ : ℝ) :=
      fun {a b} hlt => by
        have hle : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [div_le_div_of_nonneg_right
          (by linarith : 2 * (((a : ℕ) : ℝ) + 1) ≤ 2 * ((b : ℕ) : ℝ)) hL₀_pos.le]
    rcases lt_or_gt_of_ne (fun h => hq (Fin.ext h)) with hlt | hgt
    · linarith [hsep hlt, h1.2, h2.1]
    · linarith [hsep hgt, h1.1, h2.2]
  subst hc_eq; exact hne rfl

/-- **Steps 1–2:** Construct `FaceSubcubeCover d r` from `2 d L₀^{d-1}` subcubes of `∂[-1, 1]^d`. -/
private lemma exists_faceSubcubeCover {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    Nonempty (FaceSubcubeCover d r) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hmd : m + 1 = d := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let L₀ : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (m : ℝ) / r) + 1)
  have hL₀_pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hL₀_bound : 2 * Real.sqrt (m : ℝ) / (L₀ : ℝ) < r := by
    have hceil : 2 * Real.sqrt (m : ℝ) / r < (L₀ : ℝ) :=
      (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
        (Nat.ceil (2 * Real.sqrt (m : ℝ) / r) : ℝ) <
          (Nat.ceil (2 * Real.sqrt (m : ℝ) / r) + 1 : ℕ)).trans_le
        (Nat.cast_le.mpr (le_max_right _ _)))
    rw [div_lt_iff₀ hL₀_pos]; linarith [(div_lt_iff₀ hr0).mp hceil]
  have hrad_half : Real.sqrt (m : ℝ) / (L₀ : ℝ) ≤ 1 / 2 := by
    linarith [show 2 * (Real.sqrt (m : ℝ) / (L₀ : ℝ)) = 2 * Real.sqrt (m : ℝ) / (L₀ : ℝ) by ring]
  let skipIdx : Fin d → Fin m ↪ Fin d := fun i =>
    (Fin.succAboveEmb ((finCongr hmd).symm i)).trans (finCongr hmd).toEmbedding
  have hskip_ne : ∀ (i : Fin d) (q : Fin m), skipIdx i q ≠ i := fun i q h => by
    have h1 := congrArg (finCongr hmd).symm h
    simp only [skipIdx, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, Fin.succAboveEmb_apply] at h1
    exact Fin.succAbove_ne ((finCongr hmd).symm i) q h1
  have hskip_surj : ∀ (i j : Fin d), j ≠ i → ∃ q : Fin m, skipIdx i q = j := fun i j hne => by
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq
      (fun h => hne ((finCongr hmd).symm.injective h))
    exact ⟨q, by simp only [skipIdx, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.succAboveEmb_apply, hq, Equiv.apply_symm_apply]⟩
  let FaceIdx := Fin d × Bool × (Fin m → Fin L₀)
  let faceSign : Bool → ℝ := fun s => if s then 1 else -1
  let subLo : Fin L₀ → ℝ := fun c => -1 + 2 * ((c : ℕ) : ℝ) / (L₀ : ℝ)
  let subHi : Fin L₀ → ℝ := fun c => -1 + 2 * (((c : ℕ) : ℝ) + 1) / (L₀ : ℝ)
  let subMid : Fin L₀ → ℝ := fun c => -1 + (2 * ((c : ℕ) : ℝ) + 1) / (L₀ : ℝ)
  let loVec : FaceIdx → Fin d → ℝ := fun ⟨i, s, c⟩ j =>
    if h : j = i then faceSign s else subLo (c (Classical.choose (hskip_surj i j h)))
  let hiVec : FaceIdx → Fin d → ℝ := fun ⟨i, s, c⟩ j =>
    if h : j = i then faceSign s else subHi (c (Classical.choose (hskip_surj i j h)))
  let D : FaceIdx → Set (EuclideanSpace ℝ (Fin d)) := fun idx => axisBox (loVec idx) (hiVec idx)
  let Dopen : FaceIdx → Set (EuclideanSpace ℝ (Fin d)) := fun ⟨i, s, c⟩ =>
    {x | x i = faceSign s ∧ ∀ j : Fin d, j ≠ i → x j ∈ Ioo (loVec ⟨i, s, c⟩ j) (hiVec ⟨i, s, c⟩ j)}
  have hchoose_skip : ∀ (i : Fin d) (q : Fin m),
      Classical.choose (hskip_surj i (skipIdx i q) (hskip_ne i q)) = q := fun i q =>
    (skipIdx i).injective (Classical.choose_spec (hskip_surj i (skipIdx i q) (hskip_ne i q)))
  have hlo_q : ∀ (i : Fin d) (s : Bool) (c : Fin m → Fin L₀) (q : Fin m),
      loVec ⟨i, s, c⟩ (skipIdx i q) = subLo (c q) := fun i s c q => by
    simp only [loVec, hskip_ne i q, ↓reduceDIte, hchoose_skip]
  have hhi_q : ∀ (i : Fin d) (s : Bool) (c : Fin m → Fin L₀) (q : Fin m),
      hiVec ⟨i, s, c⟩ (skipIdx i q) = subHi (c q) := fun i s c q => by
    simp only [hiVec, hskip_ne i q, ↓reduceDIte, hchoose_skip]
  have hD_i : ∀ (idx : FaceIdx) {x : EuclideanSpace ℝ (Fin d)}, x ∈ D idx →
      x idx.1 = faceSign idx.2.1 := fun ⟨i, s, c⟩ x hx => by
    have h1 := hx i; simp only [loVec, hiVec, ↓reduceDIte, mem_Icc] at h1; linarith
  have hD_q : ∀ (idx : FaceIdx) {x : EuclideanSpace ℝ (Fin d)}, x ∈ D idx → ∀ q : Fin m,
      x (skipIdx idx.1 q) ∈ Icc (subLo (idx.2.2 q)) (subHi (idx.2.2 q)) :=
    fun ⟨i, _, _⟩ _ hx q => by simpa only [hlo_q, hhi_q] using hx (skipIdx i q)
  let centerPt : FaceIdx → EuclideanSpace ℝ (Fin d) := fun ⟨i, s, c⟩ =>
    WithLp.toLp 2 fun j =>
      if h : j = i then faceSign s else subMid (c (Classical.choose (hskip_surj i j h)))
  have hcenter_i : ∀ idx : FaceIdx, centerPt idx idx.1 = faceSign idx.2.1 := fun ⟨_, _, _⟩ => by
    simp [centerPt]
  have hcenter_q : ∀ (idx : FaceIdx) (q : Fin m),
      centerPt idx (skipIdx idx.1 q) = subMid (idx.2.2 q) := fun ⟨i, s, c⟩ q => by
    simp only [centerPt, hskip_ne i q, ↓reduceDIte, hchoose_skip]
  have hcenter_ge : ∀ idx : FaceIdx, 1 ≤ ‖centerPt idx‖ := fun ⟨i, s, c⟩ => by
    have h1 : |centerPt ⟨i, s, c⟩ i| ≤ ‖centerPt ⟨i, s, c⟩‖ := by
      simpa using PiLp.norm_apply_le (centerPt ⟨i, s, c⟩) i
    rw [hcenter_i ⟨i, s, c⟩] at h1
    cases s <;> simp only [faceSign] at h1 <;> norm_num at h1 <;> linarith
  have hcenter_ne : ∀ idx : FaceIdx, centerPt idx ≠ 0 := fun idx h => by
    have := hcenter_ge idx; rw [h, norm_zero] at this; linarith
  let uF : FaceIdx → EuclideanSpace ℝ (Fin d) := fun idx => ‖centerPt idx‖⁻¹ • centerPt idx
  have huF : ∀ idx : FaceIdx, ‖uF idx‖ = 1 := fun idx => by
    dsimp only [uF]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hcenter_ne idx))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hcenter_ne idx))]
  have hD_dist : ∀ (idx : FaceIdx) {x : EuclideanSpace ℝ (Fin d)}, x ∈ D idx →
      ‖x - centerPt idx‖ ≤ Real.sqrt (m : ℝ) / (L₀ : ℝ) := fun ⟨i, s, c⟩ x hx => by
    have hsq : ‖x - centerPt ⟨i, s, c⟩‖ ^ 2 ≤ (m : ℝ) / (L₀ : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin d, ‖(x - centerPt ⟨i, s, c⟩) j‖ ^ 2 ≤
          if j = i then 0 else ((L₀ : ℝ) ^ 2)⁻¹ := fun j => by
        by_cases hji : j = i
        · subst hji; simp [hD_i ⟨j, s, c⟩ hx, hcenter_i ⟨j, s, c⟩]
        · simp only [hji, ↓reduceIte]
          obtain ⟨q, rfl⟩ := hskip_surj i j hji
          rw [PiLp.sub_apply, hcenter_q ⟨i, s, c⟩ q, Real.norm_eq_abs, sq_abs]
          have h1 : subLo (c q) = subMid (c q) - (L₀ : ℝ)⁻¹ := by
            dsimp only [subLo, subMid]; field_simp [hL₀_pos.ne']; ring
          have h2 : subHi (c q) = subMid (c q) + (L₀ : ℝ)⁻¹ := by
            dsimp only [subHi, subMid]; field_simp [hL₀_pos.ne']; ring
          have hq := hD_q ⟨i, s, c⟩ hx q
          have habs : |x (skipIdx i q) - subMid (c q)| ≤ (L₀ : ℝ)⁻¹ :=
            abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
          rw [← sq_abs, ← inv_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact (Finset.sum_le_sum fun j _ => hcoord j).trans_eq (by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, div_eq_mul_inv])
    have hrhs_sq : (Real.sqrt (m : ℝ) / (L₀ : ℝ)) ^ 2 = (m : ℝ) / (L₀ : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
    nlinarith [norm_nonneg (x - centerPt ⟨i, s, c⟩), div_nonneg (Real.sqrt_nonneg m) hL₀_pos.le]
  have hD_inner : ∀ idx : FaceIdx, ∀ x ∈ D idx, (1 : ℝ) / 2 ≤ ⟪x, uF idx⟫ := fun idx x hx => by
    have h1 : ⟪centerPt idx, uF idx⟫ = ‖centerPt idx‖ := by
      dsimp only [uF]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hcenter_ne idx)), one_mul]
    have hcs := abs_real_inner_le_norm (x - centerPt idx) (uF idx)
    rw [huF idx, mul_one, abs_le] at hcs
    linarith [hcenter_ge idx, hD_dist idx hx, hrad_half,
      show ⟪x, uF idx⟫ = ‖centerPt idx‖ + ⟪x - centerPt idx, uF idx⟫ by
        rw [inner_sub_left, h1]; ring]
  let Ωset : (idx : FaceIdx) → Set (ℝ ∙ uF idx)ᗮ := fun idx => gnomonicProj (uF idx) '' D idx
  have hΩ_ball : ∀ idx : FaceIdx, Ωset idx ⊆ closedBall (0 : (ℝ ∙ uF idx)ᗮ) r := by
    rintro idx _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hin : 0 < ⟪x, uF idx⟫ := lt_of_lt_of_le (by norm_num) (hD_inner idx x hx)
    have hproj : gnomonicProj (uF idx) x =
        ⟪x, uF idx⟫⁻¹ • (ℝ ∙ uF idx)ᗮ.orthogonalProjectionOnto (x - centerPt idx) := by
      have hc0 : (ℝ ∙ uF idx)ᗮ.orthogonalProjectionOnto (centerPt idx) = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
          show centerPt idx = ‖centerPt idx‖ • uF idx by
            dsimp only [uF]
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hcenter_ne idx)), one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      dsimp only [gnomonicProj]; rw [map_smul, map_sub, hc0, sub_zero]
    rw [hproj, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hin)]
    have hop := Submodule.norm_orthogonalProjectionOnto_apply_le (K := (ℝ ∙ uF idx)ᗮ)
      (x - centerPt idx)
    have hinv : ⟪x, uF idx⟫⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hin (by norm_num : (0 : ℝ) < 2)]; linarith [hD_inner idx x hx]
    have hmul := mul_le_mul hinv (hop.trans (hD_dist idx hx)) (norm_nonneg _) (by norm_num)
    linarith [mul_div_assoc (2 : ℝ) (Real.sqrt (m : ℝ)) (L₀ : ℝ)]
  have hΩ_conv : ∀ idx : FaceIdx, Convex ℝ (Ωset idx) := fun idx => by
    have hch := gnomonicProj_image_convexHull (huF idx)
      (fun x hx => lt_of_lt_of_le (by norm_num) (hD_inner idx x hx))
    rw [(convex_axisBox _ _).convexHull_eq] at hch
    exact (show Ωset idx = convexHull ℝ _ from hch) ▸ convex_convexHull ℝ _
  have hΩ_comp : ∀ idx : FaceIdx, IsCompact (Ωset idx) := fun idx =>
    (isCompact_axisBox _ _).image_of_continuousOn
      (((ℝ ∙ uF idx)ᗮ.orthogonalProjectionOnto.continuous.continuousOn).comp
        (((continuous_id.inner continuous_const).continuousOn.inv₀ fun x hx =>
          (lt_of_lt_of_le (by norm_num) (hD_inner idx x hx)).ne').smul continuousOn_id)
        (mapsTo_univ _ _))
  have hΩ_int_sub_Dopen : ∀ idx : FaceIdx,
      hyperplaneFullCone (uF idx) 1 (interior (Ωset idx)) ⊆ Ioi (0 : ℝ) • Dopen idx :=
    fun ⟨i, s, c⟩ => faceSubcube_open_cone (huF ⟨i, s, c⟩) (by cases s <;> simp [faceSign])
      (fun _ hx => hD_i ⟨i, s, c⟩ hx) (fun _ hx j _ => hx j)
      (fun _ hx hopen => ⟨hD_i ⟨i, s, c⟩ hx, hopen⟩) (hD_inner ⟨i, s, c⟩)
  have hDopen_disj : ∀ idx₁ idx₂ : FaceIdx, idx₁ ≠ idx₂ →
      Disjoint (Ioi (0 : ℝ) • Dopen idx₁) (Ioi (0 : ℝ) • D idx₂) :=
    faceSubcube_dopen_disjoint (le_max_left 1 _) skipIdx hskip_surj
      (fun idx _ hx => hD_i idx hx) (fun idx _ hx q => hD_q idx hx q)
      (fun _ _ hx => hx.1)
      (fun ⟨i, s, c⟩ _ hx q => by simpa only [hlo_q, hhi_q] using hx.2 (skipIdx i q) (hskip_ne i q))
  have hcover_sphere :
      (⋃ idx : FaceIdx, hyperplaneRadialProj (uF idx) 1 (Ωset idx)) = Set.univ := by
    ext u; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, s, c, x, t, ht0, hu_eq, hxi, hc⟩ :=
      exists_faceSubcube_ray hd (le_max_left 1 _) skipIdx u
    have hxD : x ∈ D ⟨i, s, c⟩ := fun j => by
      by_cases hji : j = i
      · subst hji; simp [loVec, hiVec, faceSign, hxi]
      · obtain ⟨q, rfl⟩ := hskip_surj i j hji; rw [hlo_q, hhi_q]; exact hc q
    have hxin : 0 < ⟪x, uF ⟨i, s, c⟩⟫ := lt_of_lt_of_le (by norm_num) (hD_inner ⟨i, s, c⟩ x hxD)
    refine ⟨⟨i, s, c⟩, t * ⟪x, uF ⟨i, s, c⟩⟫, mul_pos ht0 hxin,
      gnomonicProj (uF ⟨i, s, c⟩) x, ⟨x, hxD, rfl⟩, ?_⟩
    rw [one_smul, gnomonicProj_val (huF ⟨i, s, c⟩) hxin.ne', smul_smul, mul_assoc,
      mul_inv_cancel₀ hxin.ne', mul_one, ← hu_eq]
  have hΩ_aedisj := aedisjoint_of_open_cone_disjoint hd huF (fun _ => rfl) hD_inner hΩ_conv
    hΩ_int_sub_Dopen hDopen_disj
  have hsum_Ω_bounds := sum_tangent_volume_bounds hd huF hΩ_ball hΩ_comp hcover_sphere hΩ_aedisj
  have hdim_H : ∀ idx : FaceIdx, Module.finrank ℝ (ℝ ∙ uF idx)ᗮ = m := fun idx => by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ uF idx)
    have h2 : Module.finrank ℝ (ℝ ∙ uF idx) = 1 :=
      finrank_span_singleton fun h => by
        have := huF idx; rw [h, norm_zero] at this; norm_num at this
    rw [finrank_euclideanSpace_fin] at h1; omega
  exact ⟨{
    Idx := FaceIdx, fintype := inferInstance
    nonempty := ⟨⟨⟨0, by omega⟩, true, fun _ => ⟨0, lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩⟩⟩
    uF := uF, huF := huF
    ΦF := fun idx =>
      ((stdOrthonormalBasis ℝ (ℝ ∙ uF idx)ᗮ).reindex (finCongr (hdim_H idx))).repr.symm
    Ωset := Ωset, D := D, Dopen := Dopen, hΩ_eq := fun _ => rfl
    hD_inner := hD_inner, hΩ_ball := hΩ_ball, hΩ_conv := hΩ_conv, hΩ_comp := hΩ_comp
    hΩ_int_sub_Dopen := hΩ_int_sub_Dopen, hDopen_disj := hDopen_disj
    hcover_sphere := hcover_sphere, hsum_Ω_lo := hsum_Ω_bounds.1, hsum_Ω_hi := hsum_Ω_bounds.2 }⟩

/-- Cross-face disjointness of a boundary gap box `gridCube a z` on face `idx₁` against an interior
cube `gridCube a z_k` on a distinct face `idx₂` protected by the `10 √m a` frontier buffer. -/
private lemma cross_face_gap_disjoint {d : ℕ} {r a : ℝ} (ha : 0 < a) (hr1 : r ≤ 1 / 2)
    (hbuf : 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ 1 / 4)
    (FC : FaceSubcubeCover d r) {idx₁ idx₂ : FC.Idx} (hf : idx₁ ≠ idx₂)
    {z z_k : Fin (d - 1) → ℤ} {x₀ x_g : EuclideanSpace ℝ (Fin (d - 1))}
    (hx₀_g : x₀ ∈ gridCube a z) (hx_g : x_g ∈ gridCube a z)
    (hx₀_Ω : FC.ΦF idx₁ x₀ ∈ FC.Ωset idx₁)
    (hz_k_sub : gridCube a z_k ⊆ interior ((FC.ΦF idx₂).symm '' FC.Ωset idx₂))
    (hz_k_buf : Disjoint (gridCube a z_k)
      (Metric.cthickening (10 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a)
        (frontier ((FC.ΦF idx₂).symm '' FC.Ωset idx₂))))
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {t_g t_k : ℝ} (ht_g : 0 < t_g) (ht_k : 0 < t_k)
    {y_k : (ℝ ∙ FC.uF idx₂)ᗮ} (hyk_int : y_k ∈ interior (FC.ΦF idx₂ '' gridCube a z_k))
    (hu_g : u.val = t_g • ((1 : ℝ) • FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))))
    (hu_k : u.val = t_k • ((1 : ℝ) • FC.uF idx₂ + (y_k : EuclideanSpace ℝ (Fin d)))) : False := by
  let Ωc₂ : Set (EuclideanSpace ℝ (Fin (d - 1))) := (FC.ΦF idx₂).symm '' FC.Ωset idx₂
  let y₀ : (ℝ ∙ FC.uF idx₁)ᗮ := FC.ΦF idx₁ x₀
  let v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := hyperplaneRadialPoint (FC.huF idx₁) one_pos y₀
  have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hu_eq_g : u.val = ‖FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))‖⁻¹ •
      (FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))) := by
    have h1 : t_g * ‖FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      have := congrArg norm hu_g
      rw [hu_norm, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_g] at this; exact this.symm
    simpa [eq_inv_of_mul_eq_one_left h1] using hu_g
  have hv_eq : v.val = ‖FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))‖⁻¹ •
      (FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))) := by simp [v, hyperplaneRadialPoint]
  have hvu_dist : ‖v.val - u.val‖ ≤ 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a := by
    rw [hv_eq, hu_eq_g]
    have hge1 : 1 ≤ ‖FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))‖ := by
      rw [norm_add_orthogonal_eq_gnomonicNorm (FC.huF idx₁)]; exact one_le_gnomonicNorm _
    have hge2 : 1 ≤ ‖FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))‖ := by
      rw [norm_add_orthogonal_eq_gnomonicNorm (FC.huF idx₁)]; exact one_le_gnomonicNorm _
    have hsub_eq : (FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))) -
        (FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d))) =
        ((FC.ΦF idx₁ (x₀ - x_g) : (ℝ ∙ FC.uF idx₁)ᗮ) : EuclideanSpace ℝ (Fin d)) := by
      simp only [y₀, map_sub, Submodule.coe_sub]; abel
    calc _ ≤ 2 * ‖(FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))) -
            (FC.uF idx₁ + (FC.ΦF idx₁ x_g : EuclideanSpace ℝ (Fin d)))‖ :=
          norm_normalize_sub_le hge1 hge2
      _ = 2 * dist x₀ x_g := by
          rw [hsub_eq]; change 2 * ‖FC.ΦF idx₁ (x₀ - x_g)‖ = 2 * dist x₀ x_g
          rw [(FC.ΦF idx₁).norm_map, dist_eq_norm]
      _ ≤ 2 * (Real.sqrt ((d - 1 : ℕ) : ℝ) * a) :=
          mul_le_mul_of_nonneg_left (gridCube_diam ha z hx₀_g hx_g) (by norm_num)
      _ = 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a := by ring
  rcases interior_subset hyk_int with ⟨x_k, hxk_g, hxk_eq⟩
  have hyk_Ω : y_k ∈ FC.Ωset idx₂ := by
    rcases interior_subset (hz_k_sub hxk_g) with ⟨y', hy', hy'x⟩
    rw [← hxk_eq, ← hy'x, (FC.ΦF idx₂).apply_symm_apply]; exact hy'
  have hu_in_k : 4 / 5 ≤ ⟪u.val, FC.uF idx₂⟫ := by
    have hyk_ball : ‖(y_k : EuclideanSpace ℝ (Fin d))‖ ≤ r :=
      mem_closedBall_zero_iff.mp (FC.hΩ_ball idx₂ hyk_Ω)
    have hgn_le : gnomonicNorm y_k ≤ 5 / 4 := (gnomonicNorm_le_one_add_half_sq y_k).trans
      (by nlinarith [norm_nonneg (y_k : EuclideanSpace ℝ (Fin d))])
    have ht_eq : t_k = (gnomonicNorm y_k)⁻¹ := by
      have := congrArg norm hu_k
      rw [hu_norm, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_k,
        norm_add_orthogonal_eq_gnomonicNorm (FC.huF idx₂)] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [hu_k, ht_eq, one_smul, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      real_inner_self_eq_norm_sq, FC.huF idx₂, one_pow,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y_k.property, add_zero, mul_one,
      le_inv_comm₀ (by norm_num : (0 : ℝ) < 4 / 5) (gnomonicNorm_pos y_k)]; linarith
  have hv_in_k : 1 / 2 ≤ ⟪v.val, FC.uF idx₂⟫ := by
    have hcs := abs_real_inner_le_norm (v.val - u.val) (FC.uF idx₂)
    rw [FC.huF idx₂, mul_one, abs_le] at hcs
    rw [show ⟪v.val, FC.uF idx₂⟫ = ⟪u.val, FC.uF idx₂⟫ + ⟪v.val - u.val, FC.uF idx₂⟫ by
      rw [inner_sub_left]; ring]; linarith [hcs.1]
  let w_k : (ℝ ∙ FC.uF idx₂)ᗮ := gnomonicProj (FC.uF idx₂) v.val
  have hwk_dist : ‖w_k - y_k‖ ≤ 9 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a := by
    have hyk_proj : gnomonicProj (FC.uF idx₂) u.val = y_k := by
      rw [hu_k, one_smul]; exact gnomonicProj_smul_add (FC.huF idx₂) ht_k.ne' y_k
    dsimp only [w_k]; rw [← hyk_proj]
    exact (norm_gnomonicProj_sub_le (FC.huF idx₂) hu_norm hu_in_k hv_in_k).trans (by linarith)
  have hwk_in_int : (FC.ΦF idx₂).symm w_k ∈ interior Ωc₂ := by
    by_contra hnot
    obtain ⟨t₀, ht₀, hy_fr⟩ := exists_mem_segment_frontier (hz_k_sub hxk_g) hnot
    apply Set.disjoint_left.mp hz_k_buf hxk_g; rw [Metric.mem_cthickening_iff]
    refine (Metric.infEDist_le_edist_of_mem hy_fr).trans ?_
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have hseg : dist x_k ((1 - t₀) • x_k + t₀ • (FC.ΦF idx₂).symm w_k) ≤
        dist x_k ((FC.ΦF idx₂).symm w_k) := by
      rw [dist_eq_norm, dist_eq_norm, show x_k - ((1 - t₀) • x_k + t₀ • (FC.ΦF idx₂).symm w_k) =
          t₀ • (x_k - (FC.ΦF idx₂).symm w_k) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀.2
    have hdx : dist x_k ((FC.ΦF idx₂).symm w_k) = ‖w_k - y_k‖ := by
      rw [dist_eq_norm, norm_sub_rev, ← (FC.ΦF idx₂).norm_map, map_sub,
        (FC.ΦF idx₂).apply_symm_apply, hxk_eq]
    nlinarith [Real.sqrt_nonneg ((d - 1 : ℕ) : ℝ)]
  have hwk_Ωint : w_k ∈ interior (FC.Ωset idx₂) := by
    have hmem : FC.ΦF idx₂ ((FC.ΦF idx₂).symm w_k) ∈ FC.ΦF idx₂ '' interior Ωc₂ :=
      ⟨_, hwk_in_int, rfl⟩
    have himg : FC.ΦF idx₂ '' interior Ωc₂ = interior (FC.ΦF idx₂ '' Ωc₂) :=
      (FC.ΦF idx₂).toHomeomorph.image_interior Ωc₂
    rw [(FC.ΦF idx₂).apply_symm_apply, himg, show FC.ΦF idx₂ '' Ωc₂ = FC.Ωset idx₂ by
      ext z; simp only [Ωc₂, mem_image]
      exact ⟨fun ⟨_, ⟨y', hy', hy'x⟩, hz⟩ => by
          rw [← hz, ← hy'x, (FC.ΦF idx₂).apply_symm_apply]; exact hy',
        fun hz => ⟨(FC.ΦF idx₂).symm z, ⟨z, hz, rfl⟩, (FC.ΦF idx₂).apply_symm_apply z⟩⟩] at hmem
    exact hmem
  have hv_Dopen : v.val ∈ Ioi (0 : ℝ) • FC.Dopen idx₂ :=
    FC.hΩ_int_sub_Dopen idx₂ ⟨⟪v.val, FC.uF idx₂⟫, mem_Ioi.mpr (by linarith), w_k, hwk_Ωint, by
      rw [one_smul, gnomonicProj_val (FC.huF idx₂) (by linarith), smul_smul,
        mul_inv_cancel₀ (by linarith), one_smul]⟩
  rw [FC.hΩ_eq] at hx₀_Ω
  rcases hx₀_Ω with ⟨x_D, hx_D, hx_D_eq⟩
  have hxD_in : 0 < ⟪x_D, FC.uF idx₁⟫ := lt_of_lt_of_le (by norm_num) (FC.hD_inner idx₁ x_D hx_D)
  have hv_D : v.val ∈ Ioi (0 : ℝ) • FC.D idx₁ :=
    ⟨‖FC.uF idx₁ + (y₀ : EuclideanSpace ℝ (Fin d))‖⁻¹ * ⟪x_D, FC.uF idx₁⟫⁻¹,
      mul_pos (inv_pos.mpr (by
        rw [norm_add_orthogonal_eq_gnomonicNorm (FC.huF idx₁)]; exact gnomonicNorm_pos y₀))
        (inv_pos.mpr hxD_in),
      x_D, hx_D, by rw [hv_eq, show y₀ = gnomonicProj (FC.uF idx₁) x_D from hx_D_eq.symm,
        gnomonicProj_val (FC.huF idx₁) hxD_in.ne', smul_smul]⟩
  exact Set.disjoint_left.mp (FC.hDopen_disj idx₂ idx₁ (Ne.symm hf)) hv_Dopen hv_D

/-- Any grid cube meeting `Ω` that is not buffered inside `interior Ω` lies in the `ρ`-thickening
of `frontier Ω` whenever `11 √m a ≤ ρ`. -/
private lemma grid_bdy_sub_cthickening {m : ℕ} {a ρ : ℝ} (ha : 0 < a)
    (hρ : 11 * Real.sqrt (m : ℝ) * a ≤ ρ) {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {z : Fin m → ℤ} (hmeet : (gridCube a z ∩ Ω).Nonempty)
    (hnot : ¬ (gridCube a z ⊆ interior Ω ∧
      Disjoint (gridCube a z) (Metric.cthickening (10 * Real.sqrt (m : ℝ) * a) (frontier Ω)))) :
    gridCube a z ⊆ Metric.cthickening ρ (frontier Ω) := by
  intro x hx; rcases hmeet with ⟨x₁, hx₁_g, hx₁_Ω⟩; rw [Metric.mem_cthickening_iff]
  rcases not_and_or.mp hnot with hnot_sub | hnot_disj
  · obtain ⟨x₂, hx₂_g, hx₂_not⟩ := Set.not_subset.mp hnot_sub
    have hfront : ∃ y ∈ gridCube a z, y ∈ frontier Ω := by
      by_cases hx₁_int : x₁ ∈ interior Ω
      · obtain ⟨t₀, ht₀, hy_fr⟩ := exists_mem_segment_frontier hx₁_int hx₂_not
        exact ⟨_, convex_axisBox _ _ hx₁_g hx₂_g (by linarith [ht₀.2]) ht₀.1 (by ring), hy_fr⟩
      · exact ⟨x₁, hx₁_g, subset_closure hx₁_Ω, hx₁_int⟩
    rcases hfront with ⟨y, hy_g, hy_fr⟩
    exact (Metric.infEDist_le_edist_of_mem hy_fr).trans (by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ((gridCube_diam ha z hx hy_g).trans
        (by nlinarith [Real.sqrt_nonneg (m : ℝ)])))
  · rcases Set.not_disjoint_iff.mp hnot_disj with ⟨w, hw_g, hw_th⟩
    rw [Metric.mem_cthickening_iff] at hw_th
    calc Metric.infEDist x (frontier Ω)
        ≤ edist x w + Metric.infEDist w (frontier Ω) := Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (Real.sqrt (m : ℝ) * a) + ENNReal.ofReal (10 * Real.sqrt (m : ℝ) * a) := by
          rw [edist_dist]
          exact add_le_add (ENNReal.ofReal_le_ofReal (gridCube_diam ha z hx hw_g)) hw_th
      _ = ENNReal.ofReal (11 * Real.sqrt (m : ℝ) * a) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hρ

/-- Construct either a boundary-cell gap box or an inner-cube boundary slab gap box. -/
private def mkGridGapBox {d K : ℕ} {r a δ : ℝ} (ha_pos : 0 < a) (hδ0 : 0 < δ)
    (FC : FaceSubcubeCover d r) (kFace : Fin K → FC.Idx) (kGrid : Fin K → (Fin (d - 1) → ℤ)) :
    (FC.Idx × (Fin (d - 1) → ℤ)) ⊕ (Fin K × Fin (d - 1) × Bool) → SphereGapBox d
  | Sum.inl ⟨idx, z⟩ =>
    { u := FC.uF idx, hu := FC.huF idx, Φ := FC.ΦF idx
      l := fun q => (z q : ℝ) * a, r := fun q => ((z q : ℝ) + 1) * a
      hlr := fun q => by linarith }
  | Sum.inr ⟨k, q₀, side⟩ =>
    { u := FC.uF (kFace k), hu := FC.huF (kFace k), Φ := FC.ΦF (kFace k)
      l := fun q =>
        if q = q₀ then (if side then ((kGrid k q : ℝ) + (1 - δ)) * a else (kGrid k q : ℝ) * a)
        else (kGrid k q : ℝ) * a
      r := fun q =>
        if q = q₀ then (if side then ((kGrid k q : ℝ) + 1) * a else ((kGrid k q : ℝ) + δ) * a)
        else ((kGrid k q : ℝ) + 1) * a
      hlr := fun q => by split_ifs <;> nlinarith }

/-- Disjointness of each boundary or slab gap box from every `2 δ`-shrunk interior cube. -/
private lemma mkGridGapBox_disj {d K : ℕ} {r δ a : ℝ} (hr1 : r ≤ 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 12) (ha_pos : 0 < a)
    (ha_quarter : 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ 1 / 4) (FC : FaceSubcubeCover d r)
    {kFace : Fin K → FC.Idx} {kGrid : Fin K → (Fin (d - 1) → ℤ)}
    (hI_sub : ∀ k, gridCube a (kGrid k) ⊆ interior ((FC.ΦF (kFace k)).symm '' FC.Ωset (kFace k)) ∧
      Disjoint (gridCube a (kGrid k)) (Metric.cthickening (10 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a)
        (frontier ((FC.ΦF (kFace k)).symm '' FC.Ωset (kFace k)))))
    (hinner_sub_int : ∀ (k : Fin K) {s : ℝ}, 0 < s →
      (fun x => FC.ΦF (kFace k) ((WithLp.toLp 2 fun q => (kGrid k q : ℝ) * a) + a • x)) ''
        innerCube (d - 1) s ⊆ interior (FC.ΦF (kFace k) '' gridCube a (kGrid k)))
    (hcube_int_disj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      Disjoint (hyperplaneFullCone (FC.uF (kFace k₁)) 1
          (interior (FC.ΦF (kFace k₁) '' gridCube a (kGrid k₁))))
        (hyperplaneFullCone (FC.uF (kFace k₂)) 1 (FC.ΦF (kFace k₂) '' gridCube a (kGrid k₂))))
    (g : (FC.Idx × (Fin (d - 1) → ℤ)) ⊕ (Fin K × Fin (d - 1) × Bool))
    (hg : match g with
      | Sum.inl ⟨idx, z⟩ => (gridCube a z ∩ ((FC.ΦF idx).symm '' FC.Ωset idx)).Nonempty ∧
          ∀ k, idx = kFace k → kGrid k ≠ z
      | Sum.inr _ => True) (k : Fin K) :
    Disjoint (mkGridGapBox ha_pos hδ0 FC kFace kGrid g).sphereSet
      (hyperplaneRadialProj (FC.uF (kFace k)) 1
        ((fun x => FC.ΦF (kFace k) ((WithLp.toLp 2 fun q => (kGrid k q : ℝ) * a) + a • x)) ''
          innerCube (d - 1) (2 * δ))) := by
  have hray : ∀ {idx : FC.Idx} {t₁ t₂ : ℝ}, t₁ ≠ 0 → t₂ ≠ 0 → ∀ {y₁ y₂ : (ℝ ∙ FC.uF idx)ᗮ},
      t₁ • ((1 : ℝ) • FC.uF idx + (y₁ : EuclideanSpace ℝ (Fin d))) =
        t₂ • ((1 : ℝ) • FC.uF idx + (y₂ : EuclideanSpace ℝ (Fin d))) → y₁ = y₂ := by
    intro idx t₁ t₂ ht₁ ht₂ y₁ y₂ hEq
    rw [one_smul] at hEq
    rw [← gnomonicProj_smul_add (FC.huF idx) ht₁ y₁, hEq,
      gnomonicProj_smul_add (FC.huF idx) ht₂ y₂]
  rw [Set.disjoint_left]; rintro u hu_g ⟨t_k, ht_k, y_k, hy_k, hu_k⟩
  have hyk_int := hinner_sub_int k (by linarith : 0 < 2 * δ) hy_k
  cases g with
  | inl b =>
    rcases b with ⟨idx, z⟩
    rcases hu_g with ⟨t_g, ht_g, _, ⟨x_g, hx_g, rfl⟩, hu_g_eq⟩
    by_cases hf : idx = kFace k
    · have hz_ne : kGrid k ≠ z := hg.2 k hf
      subst hf
      have hy_eq : y_k = FC.ΦF (kFace k) x_g := hray ht_k.ne' ht_g.ne' (hu_k.symm.trans hu_g_eq)
      rw [show interior (FC.ΦF (kFace k) '' gridCube a (kGrid k)) =
        FC.ΦF (kFace k) '' interior (gridCube a (kGrid k)) from
        ((FC.ΦF (kFace k)).toHomeomorph.image_interior _).symm] at hyk_int
      rcases hyk_int with ⟨w_k, hwk_int, hwk_eq⟩
      exact Set.disjoint_left.mp (interior_gridCube_disjoint ha_pos hz_ne) hwk_int
        (((FC.ΦF (kFace k)).injective (hwk_eq.trans hy_eq)) ▸ hx_g)
    · obtain ⟨x₀, hx₀_g, ⟨y', hy', hy'x⟩⟩ := hg.1
      have hx₀_Ω : FC.ΦF idx x₀ ∈ FC.Ωset idx := by rwa [← hy'x, (FC.ΦF idx).apply_symm_apply]
      exact cross_face_gap_disjoint ha_pos hr1 ha_quarter FC hf hx₀_g hx_g hx₀_Ω
        (hI_sub k).1 (hI_sub k).2 ht_g ht_k hyk_int hu_g_eq hu_k
  | inr s =>
    rcases s with ⟨k', q₀, side⟩
    rcases hu_g with ⟨t_g, ht_g, _, ⟨x_g, hx_g, rfl⟩, hu_g_eq⟩
    have hxg_cube : x_g ∈ gridCube a (kGrid k') := fun q => by
      have hq := hx_g q; dsimp only [mkGridGapBox] at hq
      by_cases hqq : q = q₀
      · subst hqq; simp only [↓reduceIte] at hq
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq
        · exact ⟨hq.1, by nlinarith [hq.2]⟩
        · exact ⟨by nlinarith [hq.1], hq.2⟩
      · simpa only [hqq, ↓reduceIte] using hq
    by_cases hkk : k = k'
    · subst hkk
      have hy_eq : y_k = FC.ΦF (kFace k) x_g := hray ht_k.ne' ht_g.ne' (hu_k.symm.trans hu_g_eq)
      rcases hy_k with ⟨w_k, hwk_in, hwk_eq⟩
      have hxw := (FC.ΦF (kFace k)).injective (hwk_eq.trans hy_eq)
      have hq_slab := hx_g q₀
      dsimp only [mkGridGapBox] at hq_slab; simp only [↓reduceIte] at hq_slab
      have hcoord : x_g q₀ = (kGrid k q₀ : ℝ) * a + a * w_k q₀ := by rw [← hxw]; rfl
      have hw0 := hwk_in q₀
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq_slab <;>
        nlinarith [hw0.1, hw0.2, hq_slab.1, hq_slab.2]
    · exact Set.disjoint_left.mp (hcube_int_disj k k' hkk)
        ⟨t_k, ht_k, y_k, hyk_int, hu_k⟩
        ⟨t_g, ht_g, FC.ΦF (kFace k') x_g, ⟨x_g, hxg_cube, rfl⟩, hu_g_eq⟩

/-- Total volume bound for boundary and slab gap boxes in `mkSphereCubePacking_of_grid`. -/
private lemma mkGridGapBox_sum_vol {d K : ℕ} (hd : 2 ≤ d) {r ε_pack δ a V : ℝ}
    (hδ0 : 0 < δ) (ha_pos : 0 < a) (FC : FaceSubcubeCover d r) [Fintype FC.Idx]
    {B_grid : FC.Idx → Finset (Fin (d - 1) → ℤ)}
    (hB_vol_sum : ∑ idx : FC.Idx, ((B_grid idx).card : ℝ) * a ^ (d - 1) ≤ ε_pack * (d : ℝ) * V)
    (hK_vol_hi : (K : ℝ) * a ^ (d - 1) ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * V)
    (kFace : Fin K → FC.Idx) (kGrid : Fin K → (Fin (d - 1) → ℤ)) :
    let bdyBoxes := (Finset.univ.sigma B_grid).map
      ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
    ∑ g : bdyBoxes ⊕ (Fin K × Fin (d - 1) × Bool),
      (mkGridGapBox ha_pos hδ0 FC kFace kGrid (g.map Subtype.val id)).boxVol ≤
      (ε_pack + 2 * ((d - 1 : ℕ) : ℝ) * δ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) * (d : ℝ) * V := by
  classical
  have hm : 1 ≤ d - 1 := by omega
  intro bdyBoxes; rw [Fintype.sum_sum_type]; simp only [Sum.map_inl, Sum.map_inr, id_eq]
  have hsum_bdy : ∑ b : bdyBoxes,
      (mkGridGapBox ha_pos hδ0 FC kFace kGrid (Sum.inl b.val)).boxVol ≤ ε_pack * (d : ℝ) * V := by
    have hterm : ∀ b : bdyBoxes,
        (mkGridGapBox ha_pos hδ0 FC kFace kGrid (Sum.inl b.val)).boxVol = a ^ (d - 1) :=
      fun ⟨⟨_, z⟩, _⟩ => by
        dsimp only [mkGridGapBox, SphereGapBox.boxVol]
        simp_rw [show ∀ q : Fin (d - 1), ((z q : ℝ) + 1) * a - (z q : ℝ) * a = a by intro q; ring]
        simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [show (bdyBoxes.card : ℝ) = ∑ idx : FC.Idx, ((B_grid idx).card : ℝ) by
      dsimp only [bdyBoxes]; rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum], Finset.sum_mul]
    exact hB_vol_sum
  have hsum_slab : ∑ s : Fin K × Fin (d - 1) × Bool,
      (mkGridGapBox ha_pos hδ0 FC kFace kGrid (Sum.inr s)).boxVol ≤
      2 * ((d - 1 : ℕ) : ℝ) * δ * (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * V := by
    have hterm : ∀ s : Fin K × Fin (d - 1) × Bool,
        (mkGridGapBox ha_pos hδ0 FC kFace kGrid (Sum.inr s)).boxVol = δ * a ^ (d - 1) := by
      rintro ⟨k, q₀, side⟩; dsimp only [mkGridGapBox, SphereGapBox.boxVol]
      simp_rw [show ∀ q : Fin (d - 1),
          ((if q = q₀ then if side then ((kGrid k q : ℝ) + 1) * a else ((kGrid k q : ℝ) + δ) * a
            else ((kGrid k q : ℝ) + 1) * a) -
           (if q = q₀ then if side then ((kGrid k q : ℝ) + (1 - δ)) * a else (kGrid k q : ℝ) * a
            else (kGrid k q : ℝ) * a)) = if q = q₀ then δ * a else a from fun q => by
        by_cases hqq : q = q₀
        · subst hqq; cases side <;> simp <;> ring
        · simp [hqq]; ring]
      simp only [Finset.prod_ite, Finset.prod_const, Finset.filter_eq', Finset.mem_univ,
        ↓reduceIte, Finset.card_singleton, pow_one, Finset.filter_ne',
        Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (K : ℝ) * (((d - 1 : ℕ) : ℝ) * 2) * (δ * a ^ (d - 1)) =
      2 * ((d - 1 : ℕ) : ℝ) * δ * ((K : ℝ) * a ^ (d - 1)) by ring]
    exact (mul_le_mul_of_nonneg_left hK_vol_hi (by positivity)).trans_eq (by ring)
  linarith

/-- Assemble `SphereCubePacking` and its gap-box volume bound from precomputed grid data. -/
private lemma mkSphereCubePacking_of_grid {d : ℕ} (hd : 2 ≤ d)
    {r ε_pack δ a : ℝ} (hr1 : r ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 12) (ha_pos : 0 < a)
    (ha_quarter : 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ 1 / 4)
    (FC : FaceSubcubeCover d r) [Fintype FC.Idx]
    {Zbox : Finset (Fin (d - 1) → ℤ)}
    (hZbox_cover : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r,
      ∃ z ∈ Zbox, x ∈ gridCube a z)
    {I_grid B_grid : FC.Idx → Finset (Fin (d - 1) → ℤ)}
    (hI_sub : ∀ idx z, z ∈ I_grid idx →
      gridCube a z ⊆ interior ((FC.ΦF idx).symm '' FC.Ωset idx) ∧
      Disjoint (gridCube a z) (Metric.cthickening (10 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a)
        (frontier ((FC.ΦF idx).symm '' FC.Ωset idx))))
    (hB_mem : ∀ idx z, z ∈ B_grid idx ↔
      z ∈ Zbox ∧ (gridCube a z ∩ ((FC.ΦF idx).symm '' FC.Ωset idx)).Nonempty ∧ z ∉ I_grid idx)
    (hB_vol_sum : ∑ idx : FC.Idx, ((B_grid idx).card : ℝ) * a ^ (d - 1) ≤
      ε_pack * (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    {Kfin : Finset (FC.Idx × (Fin (d - 1) → ℤ))}
    (hKfin : Kfin = (Finset.univ.sigma I_grid).map
      ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩)
    (hK_pos : 1 ≤ Kfin.card)
    (hK_vol_lo : (1 - ε_pack) * (d : ℝ) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      (Kfin.card : ℝ) * a ^ (d - 1))
    (hK_vol_hi : (Kfin.card : ℝ) * a ^ (d - 1) ≤
      (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ P : SphereCubePacking d r δ,
      (1 - ε_pack) * (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        (P.K : ℝ) * P.a ^ (d - 1) ∧
      (P.K : ℝ) * P.a ^ (d - 1) ≤
        (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∑ g : Fin P.G, (P.gapBox g).boxVol ≤
        (ε_pack + 2 * ((d - 1 : ℕ) : ℝ) * δ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) *
          (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have hΦ_int : ∀ (idx : FC.Idx) (S : Set (EuclideanSpace ℝ (Fin (d - 1)))),
      interior (FC.ΦF idx '' S) = FC.ΦF idx '' interior S := fun idx S =>
    ((FC.ΦF idx).toHomeomorph.image_interior S).symm
  let eK : Fin Kfin.card ≃ Kfin := Kfin.equivFin.symm
  let kFace : Fin Kfin.card → FC.Idx := fun k => (eK k).val.1
  let kGrid : Fin Kfin.card → (Fin (d - 1) → ℤ) := fun k => (eK k).val.2
  have hk_mem_I : ∀ k : Fin Kfin.card, kGrid k ∈ I_grid (kFace k) := fun k => by
    rcases Finset.mem_map.mp ((Finset.ext_iff.mp hKfin (eK k).val).mp (eK k).property) with
      ⟨⟨idx, z⟩, hsig, heq⟩
    have hp := Prod.mk.inj heq
    dsimp only [kFace, kGrid]; rw [← hp.1, ← hp.2]; exact (Finset.mem_sigma.mp hsig).2
  let cK : Fin Kfin.card → EuclideanSpace ℝ (Fin (d - 1)) := fun k =>
    WithLp.toLp 2 fun q => (kGrid k q : ℝ) * a
  have hchart_cube : ∀ k : Fin Kfin.card,
      (fun x => FC.ΦF (kFace k) (cK k + a • x)) '' unitCube (d - 1) =
        FC.ΦF (kFace k) '' gridCube a (kGrid k) := fun k => by
    rw [gridCube_eq_image_unitCube ha_pos (kGrid k), ← Set.image_comp]; rfl
  have hk_sub_Ω : ∀ k, FC.ΦF (kFace k) '' gridCube a (kGrid k) ⊆ FC.Ωset (kFace k) := by
    rintro k _ ⟨w, hw, rfl⟩
    rcases interior_subset ((hI_sub _ _ (hk_mem_I k)).1 hw) with ⟨y, hy, hyw⟩
    rwa [← hyw, (FC.ΦF (kFace k)).apply_symm_apply]
  have hinner_sub_int : ∀ (k : Fin Kfin.card) {s : ℝ}, 0 < s →
      (fun x => FC.ΦF (kFace k) (cK k + a • x)) '' innerCube (d - 1) s ⊆
        interior (FC.ΦF (kFace k) '' gridCube a (kGrid k)) := fun k {s} hs => by
    rw [hΦ_int]; rintro _ ⟨x, hx, rfl⟩
    exact ⟨cK k + a • x, mem_interior.mpr ⟨Metric.ball (cK k + a • x) (s * a), fun w hw q => by
      have hcoord : |w q - ((kGrid k q : ℝ) * a + a * x q)| < s * a :=
        (PiLp.norm_apply_le (w - (cK k + a • x)) q).trans_lt
          (by simpa [mem_ball, dist_eq_norm] using hw)
      rw [abs_lt] at hcoord; exact ⟨by nlinarith [(hx q).1], by nlinarith [(hx q).2]⟩,
      isOpen_ball, mem_ball_self (mul_pos hs ha_pos)⟩, rfl⟩
  have hcube_int_disj : ∀ k₁ k₂ : Fin Kfin.card, k₁ ≠ k₂ →
      Disjoint
        (hyperplaneFullCone (FC.uF (kFace k₁)) 1
          (interior (FC.ΦF (kFace k₁) '' gridCube a (kGrid k₁))))
        (hyperplaneFullCone (FC.uF (kFace k₂)) 1
          (FC.ΦF (kFace k₂) '' gridCube a (kGrid k₂))) := fun k₁ k₂ hne => by
    rw [Set.disjoint_left]; rintro x ⟨t₁, ht₁, y₁, hy₁, rfl⟩ ⟨t₂, ht₂, y₂, hy₂, hEq⟩
    by_cases hf : kFace k₁ = kFace k₂
    · have hz_ne : kGrid k₁ ≠ kGrid k₂ := fun hzeq =>
        hne (eK.injective (Subtype.ext (Prod.ext hf hzeq)))
      have hy_val : (y₁ : EuclideanSpace ℝ (Fin d)) = (y₂ : EuclideanSpace ℝ (Fin d)) := by
        rw [one_smul, one_smul] at hEq
        have := congrArg (fun v => (gnomonicProj (FC.uF (kFace k₁)) v : EuclideanSpace ℝ (Fin d)))
          hEq
        rw [gnomonicProj_smul_add (FC.huF (kFace k₁)) ht₁.ne' y₁] at this
        rw [this, hf, gnomonicProj_smul_add (FC.huF (kFace k₂)) ht₂.ne' y₂]
      rw [hΦ_int] at hy₁; rcases hy₁ with ⟨w₁, hw₁, hw₁_eq⟩; rcases hy₂ with ⟨w₂, hw₂, hw₂_eq⟩
      have hw_eq : w₁ = w₂ := (FC.ΦF (kFace k₁)).injective (Subtype.ext (by
        have h1 : (FC.ΦF (kFace k₁) w₁ : EuclideanSpace ℝ (Fin d)) =
            (FC.ΦF (kFace k₂) w₂ : EuclideanSpace ℝ (Fin d)) := by rw [hw₁_eq, hw₂_eq, hy_val]
        rwa [← hf] at h1))
      exact Set.disjoint_left.mp (interior_gridCube_disjoint ha_pos hz_ne) hw₁ (hw_eq ▸ hw₂)
    · have h1 := FC.hΩ_int_sub_Dopen (kFace k₁) ⟨t₁, ht₁, y₁, interior_mono (hk_sub_Ω k₁) hy₁, rfl⟩
      have hy₂Ω : y₂ ∈ FC.Ωset (kFace k₂) := hk_sub_Ω k₂ hy₂
      rw [FC.hΩ_eq] at hy₂Ω; rcases hy₂Ω with ⟨w₂, hw₂D, rfl⟩
      have hw₂_in : 0 < ⟪w₂, FC.uF (kFace k₂)⟫ :=
        lt_of_lt_of_le (by norm_num) (FC.hD_inner (kFace k₂) w₂ hw₂D)
      exact Set.disjoint_left.mp (FC.hDopen_disj (kFace k₁) (kFace k₂) hf) h1
        ⟨t₂ * ⟪w₂, FC.uF (kFace k₂)⟫⁻¹, mul_pos ht₂ (inv_pos.mpr hw₂_in), w₂, hw₂D, by
          rw [hEq, one_smul, gnomonicProj_val (FC.huF (kFace k₂)) hw₂_in.ne', smul_smul]⟩
  let bdyBoxes : Finset (FC.Idx × (Fin (d - 1) → ℤ)) := Finset.univ.sigma B_grid |>.map
    ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
  let GapIdx := bdyBoxes ⊕ (Fin Kfin.card × Fin (d - 1) × Bool)
  let mkGapBox : GapIdx → SphereGapBox d := fun g =>
    mkGridGapBox ha_pos hδ0 FC kFace kGrid (g.map Subtype.val id)
  let eG : Fin (Fintype.card GapIdx) ≃ GapIdx := (Fintype.equivFin GapIdx).symm
  let P : SphereCubePacking d r δ :=
    { K := Kfin.card, hK := hK_pos, a := a, ha := ha_pos
      u := fun k => FC.uF (kFace k), hu := fun k => FC.huF (kFace k)
      Φ := fun k => FC.ΦF (kFace k), c := cK
      hball := fun k => (hchart_cube k ▸ hk_sub_Ω k).trans (FC.hΩ_ball (kFace k))
      hcone_disj := fun k₁ k₂ hne => by
        rw [hchart_cube k₁, hchart_cube k₂]
        exact (hcube_int_disj k₁ k₂ hne).mono_right (by
          rintro _ ⟨t, ht, y, hy, h⟩; exact ⟨t, ht, y, interior_subset hy, h⟩)
      hsph_aedisj := fun k₁ k₂ hne => by
        change sphereProb (volume : Measure (EuclideanSpace ℝ (Fin d))) (_ ∩ _) = 0
        dsimp only; rw [hchart_cube k₁, hchart_cube k₂]
        have hconv_C : Convex ℝ (FC.ΦF (kFace k₁) '' gridCube a (kGrid k₁)) :=
          (convex_axisBox _ _).linear_image (FC.ΦF (kFace k₁)).toLinearMap
        refine measure_mono_null ?_
          (sphereProb_hyperplaneRadialProj_frontier_zero hd (FC.huF (kFace k₁)) hconv_C)
        rintro u ⟨⟨t₁, ht₁, y₁, hy₁, hu₁⟩, ⟨t₂, ht₂, y₂, hy₂, hu₂⟩⟩
        by_cases h1 : y₁ ∈ interior (FC.ΦF (kFace k₁) '' gridCube a (kGrid k₁))
        · exact (Set.disjoint_left.mp (hcube_int_disj k₁ k₂ hne)
            ⟨t₁, ht₁, y₁, h1, hu₁⟩ ⟨t₂, ht₂, y₂, hy₂, hu₂⟩).elim
        · exact ⟨t₁, ht₁, y₁, ⟨subset_closure hy₁, h1⟩, hu₁⟩
      hshrunk_disj := fun k₁ k₂ hne => Set.disjoint_left.mpr fun u ⟨t₁, ht₁, y₁, hy₁, hu₁⟩
        ⟨t₂, ht₂, y₂, hy₂, hu₂⟩ => Set.disjoint_left.mp (hcube_int_disj k₁ k₂ hne)
          ⟨t₁, ht₁, y₁, hinner_sub_int k₁ hδ0 hy₁, hu₁⟩ ⟨t₂, ht₂, y₂, hchart_cube k₂ ▸ hy₂, hu₂⟩
      G := Fintype.card GapIdx, gapBox := fun g => mkGapBox (eG g)
      hgap_cover := fun u hu => by
        rcases mem_iUnion.mp (FC.hcover_sphere.symm ▸ mem_univ u) with ⟨idx, t, ht0, y, hyΩ, hu_eq⟩
        let x : EuclideanSpace ℝ (Fin (d - 1)) := (FC.ΦF idx).symm y
        have hx_ball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r := by
          rw [mem_closedBall_zero_iff]; dsimp only [x]; rw [(FC.ΦF idx).symm.norm_map]
          exact mem_closedBall_zero_iff.mp (FC.hΩ_ball idx hyΩ)
        obtain ⟨z, hzZ, hxz⟩ := hZbox_cover x hx_ball
        by_cases hzI : z ∈ I_grid idx
        · have hmemK : (idx, z) ∈ Kfin := hKfin ▸ Finset.mem_map.mpr
            ⟨⟨idx, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hzI⟩, rfl⟩
          let k : Fin Kfin.card := eK.symm ⟨(idx, z), hmemK⟩
          have hk_face : kFace k = idx := by dsimp only [kFace, k]; simp
          have hk_grid : kGrid k = z := by dsimp only [kGrid, k]; simp
          have hu_k_eq : u.val = t • ((1 : ℝ) • FC.uF (kFace k) +
              (FC.ΦF (kFace k) x : EuclideanSpace ℝ (Fin d))) := by
            have h1 : (FC.ΦF (kFace k) x : EuclideanSpace ℝ (Fin d)) =
                (y : EuclideanSpace ℝ (Fin d)) := by
              rw [hk_face]; exact congrArg Subtype.val ((FC.ΦF idx).apply_symm_apply y)
            rw [h1, hk_face]; exact hu_eq
          have hx_not_in : ∃ q₀ : Fin (d - 1),
              x q₀ < ((z q₀ : ℝ) + δ) * a ∨ ((z q₀ : ℝ) + (1 - δ)) * a < x q₀ := by
            by_contra hall; push Not at hall; apply hu; refine mem_iUnion.mpr ⟨k, ?_⟩
            let w : EuclideanSpace ℝ (Fin (d - 1)) :=
              WithLp.toLp 2 fun q => (x q - (z q : ℝ) * a) / a
            have hw_in : w ∈ innerCube (d - 1) δ := fun q =>
              ⟨(le_div_iff₀ ha_pos).mpr (by linarith [(hall q).1]),
               (div_le_iff₀ ha_pos).mpr (by linarith [(hall q).2])⟩
            have hcw : cK k + a • w = x := by
              ext q; change (kGrid k q : ℝ) * a + a * ((x q - (z q : ℝ) * a) / a) = x q
              rw [hk_grid]; field_simp [ha_pos.ne']; ring
            exact ⟨t, ht0, FC.ΦF (kFace k) x, ⟨w, hw_in, by dsimp only; rw [hcw]⟩, hu_k_eq⟩
          rcases hx_not_in with ⟨q₀, hside⟩
          have hslab : ∀ (side : Bool),
              (if side then ((z q₀ : ℝ) + (1 - δ)) * a < x q₀ else x q₀ < ((z q₀ : ℝ) + δ) * a) →
              u ∈ ⋃ g : Fin (Fintype.card GapIdx), (mkGapBox (eG g)).sphereSet := fun side hs => by
            refine mem_iUnion.mpr ⟨eG.symm (Sum.inr ⟨k, q₀, side⟩), ?_⟩
            rw [Equiv.apply_symm_apply]
            refine ⟨t, ht0, FC.ΦF (kFace k) x, ⟨x, fun q => ?_, rfl⟩, hu_k_eq⟩
            change x q ∈ Icc _ _; dsimp only [mkGapBox]; simp only [Sum.map_inr, id_eq]
            dsimp only [mkGridGapBox]; by_cases hqq : q = q₀
            · subst hqq; cases side <;> simp only [↓reduceIte, Bool.false_eq_true, hk_grid] at hs ⊢
              · exact ⟨(hxz q).1, hs.le⟩
              · exact ⟨hs.le, (hxz q).2⟩
            · simp only [hqq, ↓reduceIte, hk_grid]; exact hxz q
          exact hside.elim (hslab false) (hslab true)
        · have hmemB : (idx, z) ∈ bdyBoxes := Finset.mem_map.mpr
            ⟨⟨idx, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              (hB_mem idx z).mpr ⟨hzZ, ⟨x, hxz, ⟨y, hyΩ, rfl⟩⟩, hzI⟩⟩, rfl⟩
          refine mem_iUnion.mpr ⟨eG.symm (Sum.inl ⟨(idx, z), hmemB⟩), ?_⟩
          rw [Equiv.apply_symm_apply]
          exact ⟨t, ht0, y, ⟨x, hxz, (FC.ΦF idx).apply_symm_apply y⟩, hu_eq⟩
      hgap_disj := fun g k => mkGridGapBox_disj hr1 hδ0 hδ1 ha_pos ha_quarter FC
        (fun k' => hI_sub _ _ (hk_mem_I k')) hinner_sub_int hcube_int_disj
        ((eG g).map Subtype.val id) (by
          cases eG g with
          | inl b =>
            simp only [Sum.map_inl]
            rcases Finset.mem_map.mp b.property with ⟨⟨_, _⟩, hsig, heq⟩
            have hp := Prod.mk.inj heq
            have hzB : b.val.2 ∈ B_grid b.val.1 := by
              rw [← hp.1, ← hp.2]; exact (Finset.mem_sigma.mp hsig).2
            exact ⟨((hB_mem _ _).mp hzB).2.1, fun k' hf hzeq =>
              ((hB_mem _ _).mp hzB).2.2 (hf ▸ hzeq ▸ hk_mem_I k')⟩
          | inr _ => trivial) k }
  refine ⟨P, hK_vol_lo, hK_vol_hi, ?_⟩
  change ∑ g : Fin (Fintype.card GapIdx), (mkGapBox (eG g)).boxVol ≤ _
  rw [Equiv.sum_comp eG (fun x => (mkGapBox x).boxVol)]
  exact mkGridGapBox_sum_vol hd hδ0 ha_pos FC hB_vol_sum hK_vol_hi kFace kGrid

end Helpers

public section

section Construction

/-- **Existence of an Equal-Side Gnomonic Cube Packing of `S^{d-1}`:**
for every `d ≥ 2`, gnomonic radius bound `0 < r ≤ 1/2`, packing tolerance `0 < ε_pack ≤ 1/4`,
and inner margin `0 < δ ≤ 1/12`, there exists `P : SphereCubePacking d r δ` such that:
1. `(1 - ε_pack) * d * κ_d ≤ P.K * P.a^(d - 1) ≤ (1 + r²)^{d/2} * d * κ_d`,
2. `∑ g, (P.gapBox g).boxVol ≤ (ε_pack + 2 * (d - 1) * δ * (1 + r²)^{d/2}) * d * κ_d`. -/
theorem exists_sphereCubePacking {d : ℕ} (hd : 2 ≤ d)
    {r ε_pack δ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hε0 : 0 < ε_pack) (hε1 : ε_pack ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 12) :
    ∃ P : SphereCubePacking d r δ,
      (1 - ε_pack) * (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        (P.K : ℝ) * P.a ^ (d - 1) ∧
      (P.K : ℝ) * P.a ^ (d - 1) ≤
        (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∑ g : Fin P.G, (P.gapBox g).boxVol ≤
        (ε_pack + 2 * ((d - 1 : ℕ) : ℝ) * δ * (1 + r ^ 2) ^ ((d : ℝ) / 2)) *
          (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  have hm : 1 ≤ d - 1 := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set κ_d : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hκ_pos : 0 < κ_d := volume_real_closedBall_pos hd
  obtain ⟨FC⟩ := exists_faceSubcubeCover hd hr0 hr1
  have : Fintype FC.Idx := FC.fintype; have : Nonempty FC.Idx := FC.nonempty
  let Ωcoord : FC.Idx → Set (EuclideanSpace ℝ (Fin (d - 1))) :=
    fun idx => (FC.ΦF idx).symm '' FC.Ωset idx
  have hΩc_comp : ∀ idx, IsCompact (Ωcoord idx) := fun idx =>
    (FC.hΩ_comp idx).image (FC.ΦF idx).symm.continuous
  have hΩc_conv : ∀ idx, Convex ℝ (Ωcoord idx) := fun idx =>
    (FC.hΩ_conv idx).linear_image (FC.ΦF idx).symm.toLinearMap
  have hΩc_vol : ∀ idx, volume (Ωcoord idx) = volume (FC.Ωset idx) := fun idx => by
    rw [show Ωcoord idx = (FC.ΦF idx) ⁻¹' FC.Ωset idx from
      (Equiv.image_symm_eq_preimage (FC.ΦF idx).toEquiv _),
      (FC.ΦF idx).measurePreserving.measure_preimage
        (FC.hΩ_comp idx).isClosed.measurableSet.nullMeasurableSet]
  have hΩc_ball : ∀ idx, Ωcoord idx ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r := by
    rintro idx _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, (FC.ΦF idx).symm.norm_map]
    exact mem_closedBall_zero_iff.mp (FC.hΩ_ball idx hy)
  have hJ_pos : 0 < Fintype.card FC.Idx := Fintype.card_pos
  have hε_each : 0 < ε_pack * (d : ℝ) * κ_d / (Fintype.card FC.Idx : ℝ) := by positivity
  have hex_ρ : ∀ idx : FC.Idx, ∃ ρ : ℝ, 0 < ρ ∧
      volume (Metric.cthickening ρ (frontier (Ωcoord idx))) <
        ENNReal.ofReal (ε_pack * (d : ℝ) * κ_d / (Fintype.card FC.Idx : ℝ)) := fun idx =>
    exists_cthickening_volume_lt
      ((hΩc_comp idx).of_isClosed_subset isClosed_frontier (hΩc_comp idx).isClosed.frontier_subset)
      ((hΩc_conv idx).addHaar_frontier volume) hε_each
  choose ρf hρf_pos hρf_vol using hex_ρ
  let ρ_min : ℝ := (Finset.univ : Finset FC.Idx).inf' Finset.univ_nonempty ρf
  have hρ_min_pos : 0 < ρ_min := by
    obtain ⟨idx₀, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ρf
    dsimp only [ρ_min]; rw [hmin]; exact hρf_pos idx₀
  set ρ_step : ℝ := min ρ_min (1 / 4)
  have hρ_step_pos : 0 < ρ_step := lt_min hρ_min_pos (by norm_num)
  set a : ℝ := ρ_step / (12 * Real.sqrt ((d - 1 : ℕ) : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  have ha_buf : 12 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ ρ_step := by
    dsimp only [a]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg ((d - 1 : ℕ) : ℝ)]
  have ha_diam_buf : 11 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ ρ_min := by
    linarith [min_le_left ρ_min (1 / 4), mul_nonneg (Real.sqrt_nonneg ((d - 1 : ℕ) : ℝ)) ha_pos.le]
  have ha_quarter : 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a ≤ 1 / 4 := by
    linarith [min_le_right ρ_min (1 / 4), mul_nonneg (Real.sqrt_nonneg ((d - 1 : ℕ) : ℝ)) ha_pos.le]
  let Rz : ℤ := Nat.ceil (r / a) + 2
  let Zbox : Finset (Fin (d - 1) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Rz) Rz
  have hZbox_cover : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r,
      ∃ z ∈ Zbox, x ∈ gridCube a z := fun x hx => by
    let z : Fin (d - 1) → ℤ := fun q => Int.floor (x q / a)
    refine ⟨z, Fintype.mem_piFinset.mpr fun q => Finset.mem_Icc.mpr ?_, fun q =>
      ⟨(le_div_iff₀ ha_pos).mp (Int.floor_le _),
        ((div_lt_iff₀ ha_pos).mp (Int.lt_floor_add_one _)).le⟩⟩
    have hxq := abs_le.mp ((PiLp.norm_apply_le x q).trans (mem_closedBall_zero_iff.mp hx))
    have hdiv_lo : -(r / a) ≤ x q / a := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hxq.1 ha_pos.le
    have hdiv_hi : x q / a ≤ r / a := div_le_div_of_nonneg_right hxq.2 ha_pos.le
    have hceil : r / a ≤ (Nat.ceil (r / a) : ℝ) := Nat.le_ceil _
    have hz_le : (z q : ℝ) ≤ x q / a := Int.floor_le _
    have hz_gt : x q / a - 1 < (z q : ℝ) := by linarith [Int.lt_floor_add_one (x q / a)]
    exact ⟨by exact_mod_cast (show ((-Rz : ℤ) : ℝ) ≤ (z q : ℝ) by
        dsimp only [Rz]; push_cast; linarith),
      by exact_mod_cast (show (z q : ℝ) ≤ (Rz : ℝ) by dsimp only [Rz]; push_cast; linarith)⟩
  let I_grid : FC.Idx → Finset (Fin (d - 1) → ℤ) := fun idx =>
    Zbox.filter fun z => gridCube a z ⊆ interior (Ωcoord idx) ∧
      Disjoint (gridCube a z)
        (Metric.cthickening (10 * Real.sqrt ((d - 1 : ℕ) : ℝ) * a) (frontier (Ωcoord idx)))
  let B_grid : FC.Idx → Finset (Fin (d - 1) → ℤ) := fun idx =>
    Zbox.filter fun z => (gridCube a z ∩ Ωcoord idx).Nonempty ∧ z ∉ I_grid idx
  have hB_vol_sum : ∑ idx : FC.Idx, ((B_grid idx).card : ℝ) * a ^ (d - 1) ≤
      ε_pack * (d : ℝ) * κ_d := by
    have hper : ∀ idx : FC.Idx, ((B_grid idx).card : ℝ) * a ^ (d - 1) ≤
        ε_pack * (d : ℝ) * κ_d / (Fintype.card FC.Idx : ℝ) := fun idx =>
      ((ENNReal.ofReal_lt_ofReal_iff hε_each).mp (by
        rw [← volume_biUnion_gridCube ha_pos (B_grid idx)]
        refine (measure_mono (iUnion₂_subset fun z hz => ?_)).trans_lt (hρf_vol idx)
        obtain ⟨hzZ, hmeet, hnotI⟩ := Finset.mem_filter.mp hz
        exact grid_bdy_sub_cthickening ha_pos
          (ha_diam_buf.trans (Finset.inf'_le ρf (Finset.mem_univ idx))) hmeet
          fun h => hnotI (Finset.mem_filter.mpr ⟨hzZ, h⟩))).le
    exact (Finset.sum_le_sum fun idx _ => hper idx).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hJ_pos).ne')
  have hI_vol : ∀ idx : FC.Idx,
      volume.real (FC.Ωset idx) - ((B_grid idx).card : ℝ) * a ^ (d - 1) ≤
        ((I_grid idx).card : ℝ) * a ^ (d - 1) ∧
      ((I_grid idx).card : ℝ) * a ^ (d - 1) ≤ volume.real (FC.Ωset idx) := fun idx => by
    constructor
    · have hcov : Ωcoord idx ⊆
          (⋃ z ∈ I_grid idx, gridCube a z) ∪ (⋃ z ∈ B_grid idx, gridCube a z) := fun x hx => by
        obtain ⟨z, hzZ, hxz⟩ := hZbox_cover x (hΩc_ball idx hx)
        by_cases hzI : z ∈ I_grid idx
        · exact Or.inl (mem_biUnion hzI hxz)
        · exact Or.inr (mem_biUnion (Finset.mem_filter.mpr ⟨hzZ, ⟨x, hxz, hx⟩, hzI⟩) hxz)
      have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
      rw [hΩc_vol idx, volume_biUnion_gridCube ha_pos, volume_biUnion_gridCube ha_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
      have hle_r := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      change volume.real (FC.Ωset idx) ≤ _ at hle_r; linarith
    · have hle := measure_mono (μ := volume) (iUnion₂_subset fun z hz =>
        (Finset.mem_filter.mp hz).2.1.trans interior_subset :
          (⋃ z ∈ I_grid idx, gridCube a z) ⊆ Ωcoord idx)
      rw [hΩc_vol idx, volume_biUnion_gridCube ha_pos] at hle
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (FC.hΩ_comp idx).measure_lt_top.ne hle)
  let Kfin : Finset (FC.Idx × (Fin (d - 1) → ℤ)) := Finset.univ.sigma I_grid |>.map
    ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
  have hK_eq : (Kfin.card : ℝ) = ∑ idx : FC.Idx, ((I_grid idx).card : ℝ) := by
    dsimp only [Kfin]; rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  have hK_vol_lo : (1 - ε_pack) * (d : ℝ) * κ_d ≤ (Kfin.card : ℝ) * a ^ (d - 1) := by
    rw [hK_eq, Finset.sum_mul]
    have h1 := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => (hI_vol idx).1
    rw [Finset.sum_sub_distrib] at h1
    have hlo : (d : ℝ) * κ_d ≤ ∑ idx : FC.Idx, volume.real (FC.Ωset idx) := by convert FC.hsum_Ω_lo
    linarith [hB_vol_sum]
  have hK_vol_hi : (Kfin.card : ℝ) * a ^ (d - 1) ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) * (d : ℝ) * κ_d := by
    rw [hK_eq, Finset.sum_mul]
    exact (Finset.sum_le_sum fun idx _ => (hI_vol idx).2).trans (by convert FC.hsum_Ω_hi)
  have hK_pos : 1 ≤ Kfin.card := by
    by_contra h0; have hK0 : Kfin.card = 0 := by omega
    rw [hK0, Nat.cast_zero, zero_mul] at hK_vol_lo
    linarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 - ε_pack) hd_pos) hκ_pos]
  exact mkSphereCubePacking_of_grid hd hr1 hδ0 hδ1 ha_pos ha_quarter FC hZbox_cover
    (fun idx z hz => (Finset.mem_filter.mp hz).2)
    (fun idx z => Finset.mem_filter) hB_vol_sum rfl hK_pos hK_vol_lo hK_vol_hi

end Construction

end

end ConvexGeom
