/-
Copyright (c) 2026 Yegor Gorodzha, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha, The Tau Ceti contributors
-/
module

public import ConvexGeom.Volume.Isoperimetric
public import Mathlib.Analysis.Convex.Deriv

import ConvexGeom.Volume.BrunnConcavity
import ConvexGeom.Volume.Continuity
import ConvexGeom.Volume.MonotoneTransport
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Equality Cases of Brunn–Minkowski and Convex-Body Isoperimetry

This module proves the Kneser–Süss equality characterization of the Brunn–Minkowski inequality for
convex bodies, the concavity of parallel-body volume roots, and ball rigidity in the Euclidean
isoperimetric inequality for convex bodies of positive volume.

The proof architecture is adapted from the Tau Ceti library (`v4.36.0`, Apache-2.0) — specifically
`TauCeti.Analysis.Convex.{Parallel,Separation}`, `TauCeti.Analysis.MeanInequalities`, and
`TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.{Equality,Homothety,Parallel}` — and
connected directly to `ConvexGeom.Volume.MonotoneTransport`, `ConvexGeom.Volume.BrunnConcavity`,
`ConvexGeom.Volume.BrunnMinkowski`, and `ConvexGeom.Volume.Isoperimetric`.

## Main statements

* `ConvexGeom.add_smul_interpolation`, `ConvexGeom.add_smul_interpolation_sub`: affine
  interpolation of outer parallel convex sets `A + t • B`.
* `ConvexGeom.exists_eq_vadd_of_volume_le`, `ConvexGeom.volume_smul_add_smul_eq_iff`: equality in
  multiplicative Brunn–Minkowski for compact convex sets of positive volume holds iff they are
  translates.
* `ConvexGeom.exists_eq_vadd_smul_of_volume_real_rpow_le`,
  `ConvexGeom.volume_real_smul_add_smul_rpow_eq_iff`: equality in additive Brunn–Minkowski for
  compact convex sets of positive volume holds iff they are positively homothetic.
* `ConvexGeom.concaveOn_volume_real_add_smul_rpow`,
  `ConvexGeom.hasDerivWithinAt_volume_real_add_smul_closedBall_rpow_iff_exists_eq_closedBall`:
  concavity of `t ↦ volume.real (K + t • L) ^ (1 / n)` and sharp first-variation ball rigidity.
* `ConvexGeom.minkowskiSurfaceArea_eq_isoperimetric_iff_exists_eq_closedBall`: a convex body of
  positive volume attains equality in `ConvexGeom.isoperimetric_inequality` iff it is a closed
  Euclidean ball of positive radius.

## References

* H. Kneser and W. Süss, *Die Volumina in linearen Scharen konvexer Körper*, Mat. Tidsskr. B
  (1932), 19–25.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014, §§7.1–7.2 [schneider2014].
* The Tau Ceti contributors, *Tau Ceti* (`v4.36.0`) [tauceti2026].
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexGeom

public section

/-! ### 1. Parallel Set Interpolation and Elementary Helpers -/

section Helpers

/-- Weighted interpolation between parallel convex sets `A + s • B` and `A + t • B` is the
parallel set at the correspondingly weighted parameter.
Adapted from `TauCeti.Analysis.Convex.Parallel`. -/
theorem add_smul_interpolation {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {A B : Set E} (hA : Convex 𝕜 A) (hB : Convex 𝕜 B)
    {p q s t : 𝕜} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p • (A + s • B) + q • (A + t • B) = A + (p * s + q * t) • B := by
  have hA' : p • A + q • A = A := by rw [← hA.add_smul hp hq, hpq, one_smul]
  have hB' : (p * s) • B + (q * t) • B = (p * s + q * t) • B :=
    (hB.add_smul (mul_nonneg hp hs) (mul_nonneg hq ht)).symm
  calc p • (A + s • B) + q • (A + t • B)
      = (p • A + q • A) + ((p * s) • B + (q * t) • B) := by
        simp only [smul_add, smul_smul]
        exact add_add_add_comm _ _ _ _
    _ = A + (p * s + q * t) • B := by rw [hA', hB']

/-- Convex-combination form of `add_smul_interpolation`, parametrized by `u ∈ [0, 1]`. -/
theorem add_smul_interpolation_sub {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {A B : Set E} (hA : Convex 𝕜 A) (hB : Convex 𝕜 B)
    {u s t : 𝕜} (hu : u ∈ Icc 0 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 - u) • (A + s • B) + u • (A + t • B) = A + ((1 - u) * s + u * t) • B :=
  add_smul_interpolation hA hB (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u) hs ht

private lemma rpow_one_sub_mul_rpow_eq_div_mul {A B a b θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) :
    A ^ (1 - θ) * B ^ θ = (A / a) ^ (1 - θ) * (B / b) ^ θ * (a ^ (1 - θ) * b ^ θ) := by
  rw [Real.div_rpow hA ha.le, Real.div_rpow hB hb.le]
  have := (Real.rpow_pos_of_pos ha (1 - θ)).ne'
  have := (Real.rpow_pos_of_pos hb θ).ne'
  field_simp

private lemma geom_mean_le_arith_mean2_weighted_div_mul {A B a b θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    A ^ (1 - θ) * B ^ θ ≤ ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ) := by
  rw [rpow_one_sub_mul_rpow_eq_div_mul hA hB ha hb]
  exact mul_le_mul_of_nonneg_right
    (Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ₀
      (div_nonneg hA ha.le) (div_nonneg hB hb.le) (by ring))
    (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _))

private lemma geom_mean_lt_arith_mean2_weighted_div_mul {A B a b θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hne : A / a ≠ B / b) :
    A ^ (1 - θ) * B ^ θ < ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ) := by
  rw [rpow_one_sub_mul_rpow_eq_div_mul hA hB ha hb]
  exact mul_lt_mul_of_pos_right
    ((Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (by linarith) hθ₀
      (div_nonneg hA ha.le) (div_nonneg hB hb.le) (by ring)).2 hne)
    (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _))

/-- If the heights `⟪u, x⟫` of points of `U` along every unit vector `u` lie in those of a nonempty
open convex set `W`, then `U ⊆ W`. Adapted from `TauCeti.Analysis.Convex.Separation`. -/
private theorem subset_of_image_inner_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U W : Set E} (hW : Convex ℝ W) (hWo : IsOpen W)
    (hWn : W.Nonempty)
    (hUW : ∀ u : E, ‖u‖ = 1 → (fun x => ⟪u, x⟫) '' U ⊆ (fun x => ⟪u, x⟫) '' W) : U ⊆ W := by
  intro x hx
  by_contra hxW
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hW hWo hxW
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hfw (y : E) : f y = ⟪w, y⟫ := InnerProductSpace.toDual_symm_apply.symm
  have hw : w ≠ 0 := by
    rintro hw
    obtain ⟨a, ha⟩ := hWn
    simpa [hfw, hw] using hf a ha
  obtain ⟨a, ha, hax⟩ : ⟪‖w‖⁻¹ • w, x⟫ ∈ (fun y => ⟪‖w‖⁻¹ • w, y⟫) '' W :=
    hUW _ (norm_smul_inv_norm (𝕜 := ℝ) hw) (mem_image_of_mem _ hx)
  simp only [real_inner_smul_left] at hax
  have := hf a ha
  rw [hfw, hfw, ← mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 hw)) hax] at this
  exact lt_irrefl _ this

private theorem exists_eq_vadd_smul_of_subsingleton {E : Type*} [AddMonoid E] [MulAction ℝ E]
    [Subsingleton E] {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A :=
  ⟨0, 1, one_pos, by rw [hA.eq_univ, hB.eq_univ, one_smul, zero_vadd]⟩

private lemma real_add_pow_ge_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {d : ℕ}, 1 ≤ d → a ^ d + (d : ℝ) * a ^ (d - 1) * b ≤ (a + b) ^ d
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp
  | d + 2, _ => by
    have ih := real_add_pow_ge_linear ha hb (d := d + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hmul : (a ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * a ^ d * b) * (a + b) ≤
        (a + b) ^ (d + 1) * (a + b) :=
      mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    have hrem : 0 ≤ ((d + 1 : ℕ) : ℝ) * a ^ d * b ^ 2 := by positivity
    rw [pow_succ (a + b), show d + 2 - 1 = d + 1 by omega]
    have hexp : (a ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * a ^ d * b) * (a + b) =
        a ^ (d + 2) + ((d + 2 : ℕ) : ℝ) * a ^ (d + 1) * b +
          ((d + 1 : ℕ) : ℝ) * a ^ d * b ^ 2 := by
      push_cast; ring
    linarith

end Helpers

/-! ### 2. Orthogonal Slicing and Height Quantiles for Convex Bodies -/

section HeightQuantiles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal splitting `E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ)` along a unit vector `e`. -/
private noncomputable def splitEquiv {e : E} (he : ‖e‖ = 1) :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) where
  toFun x := WithLp.toLp 2 (⟪e, x⟫, ⟨x - ⟪e, x⟫ • e, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]⟩)
  invFun p := (WithLp.ofLp p).1 • e + ((WithLp.ofLp p).2 : E)
  left_inv x := by
    change ⟪e, x⟫ • e + (x - ⟪e, x⟫ • e) = x
    abel
  right_inv p := by
    apply WithLp.ofLp_injective 2
    rcases p with ⟨⟨t, ⟨y, hy⟩⟩⟩
    have hye : ⟪e, y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    have hin : ⟪e, t • e + y⟫ = t := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        hye, add_zero]
    ext
    · exact hin
    · change t • e + y - ⟪e, t • e + y⟫ • e = y
      rw [hin]; abel
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext
    · exact inner_add_right e x y
    · change (x + y) - ⟪e, x + y⟫ • e = (x - ⟪e, x⟫ • e) + (y - ⟪e, y⟫ • e)
      rw [inner_add_right, add_smul]; abel
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext
    · simp [inner_smul_right]
    · change c • x - ⟪e, c • x⟫ • e = c • (x - ⟪e, x⟫ • e)
      rw [inner_smul_right, smul_sub, smul_smul]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (⟪e, x⟫, (⟨x - ⟪e, x⟫ • e, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]⟩ : (ℝ ∙ e)ᗮ))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖⟪e, x⟫‖ ^ 2 + ‖x - ⟪e, x⟫ • e‖ ^ 2 = ‖x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one,
        sq_abs, inner_smul_right, real_inner_comm x e]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def splitProd {e : E} (he : ‖e‖ = 1) :
    E ≃ₗ[ℝ] ℝ × (ℝ ∙ e)ᗮ :=
  (splitEquiv he).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ e)ᗮ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma splitProd_apply {e : E} (he : ‖e‖ = 1) (x : E) :
    (splitProd he x).1 = ⟪e, x⟫ ∧ ((splitProd he x).2 : E) = x - ⟪e, x⟫ • e :=
  ⟨rfl, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_splitProd {e : E} (he : ‖e‖ = 1) : Continuous (splitProd he) :=
  (splitProd he).toLinearMap.continuous_of_finiteDimensional

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_splitProd_symm {e : E} (he : ‖e‖ = 1) :
    Continuous (splitProd he).symm :=
  (splitProd he).symm.toLinearMap.continuous_of_finiteDimensional

private lemma measurePreserving_splitProd {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (splitProd he) (volume : Measure E)
      (volume : Measure (ℝ × (ℝ ∙ e)ᗮ)) :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := (ℝ ∙ e)ᗮ)).comp
    (splitEquiv he).measurePreserving

private lemma measurableEmbedding_splitProd {e : E} (he : ‖e‖ = 1) :
    MeasurableEmbedding (splitProd he) :=
  ({ toEquiv := (splitProd he).toEquiv
     continuous_toFun := continuous_splitProd he
     continuous_invFun := continuous_splitProd_symm he } :
    E ≃ₜ ℝ × (ℝ ∙ e)ᗮ).measurableEmbedding

/-- Hyperplane section `{y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ S}` at height `t`. -/
private def hSection (e : E) (S : Set E) (t : ℝ) : Set (ℝ ∙ e)ᗮ :=
  {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ S}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hSection_eq_slice {e : E} (he : ‖e‖ = 1) (S : Set E) (t : ℝ) :
    hSection e S t = slice (splitProd he '' S) t := by
  ext y
  simp only [hSection, slice, mem_ofPred_eq, mem_image]
  constructor
  · intro hy
    refine ⟨(y : E) + t • e, hy, ?_⟩
    have hye : ⟪e, (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    have hin : ⟪e, (y : E) + t • e⟫ = t := by
      rw [inner_add_right, hye, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
    ext
    · exact hin
    · change ((y : E) + t • e) - ⟪e, (y : E) + t • e⟫ • e = (y : E)
      rw [hin]; abel
  · rintro ⟨x, hx, hxp⟩
    have h1 : (splitProd he x).1 = t := congrArg Prod.fst hxp
    have h2 : ((splitProd he x).2 : E) = (y : E) := congrArg (fun p => (p.2 : E)) hxp
    have hsum : (y : E) + t • e = x := by
      rw [← h2, ← h1, (splitProd_apply he x).2, (splitProd_apply he x).1]
      abel
    rwa [hsum]

private lemma volume_eq_lintegral_hSection {e : E} (he : ‖e‖ = 1) {S : Set E}
    (hSm : MeasurableSet S) :
    volume S = ∫⁻ t : ℝ, volume (hSection e S t) := by
  have hmp := measurePreserving_splitProd he
  have hSm' : MeasurableSet (splitProd he '' S) :=
    (measurableEmbedding_splitProd he).measurableSet_image.mpr hSm
  have hv : volume S = volume (splitProd he '' S) := by
    rw [← hmp.measure_preimage hSm'.nullMeasurableSet,
      Set.preimage_image_eq _ (splitProd he).injective]
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hSm']
  refine lintegral_congr fun t => ?_
  rw [hSection_eq_slice he S t]
  rfl

private lemma volume_interior_eq_of_convex {K : Set E} (hK : Convex ℝ K) :
    volume (interior K) = volume K := by
  have hsub : K \ interior K ⊆ frontier K := fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hnull : volume (K \ interior K) = 0 :=
    measure_mono_null hsub (hK.addHaar_frontier volume)
  have hunion : K = interior K ∪ (K \ interior K) := (union_sdiff_cancel interior_subset).symm
  have hle : volume K ≤ volume (interior K) := by
    calc volume K = volume (interior K ∪ (K \ interior K)) := congrArg volume hunion
      _ ≤ volume (interior K) + volume (K \ interior K) := measure_union_le _ _
      _ = volume (interior K) := by rw [hnull, add_zero]
  exact le_antisymm (measure_mono interior_subset) hle

private lemma interior_nonempty_of_volume_ne_zero {K : Set E} (hK : Convex ℝ K)
    (hK0 : volume K ≠ 0) : (interior K).Nonempty := by
  rw [← volume_interior_eq_of_convex hK] at hK0
  exact nonempty_of_measure_ne_zero hK0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isOpen_image_inner_interior {e : E} (he : ‖e‖ = 1) (K : Set E) :
    IsOpen ((fun x => ⟪e, x⟫) '' interior K) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine Filter.mem_of_superset (Metric.ball_mem_nhds ⟪e, x⟫ hr) fun s hs => ?_
  refine ⟨x + (s - ⟪e, x⟫) • e, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one]
    exact Metric.mem_ball.mp hs
  · dsimp only
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    ring

private lemma volume_hSection_pos_of_mem_image_interior {e : E} (he : ‖e‖ = 1) {K : Set E}
    (hKc : IsCompact K) {t : ℝ} (ht : t ∈ (fun x => ⟪e, x⟫) '' interior K) :
    0 < volume.real (hSection e K t) := by
  rcases ht with ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let y₀ : (ℝ ∙ e)ᗮ := (splitProd he x).2
  have hsub : Metric.ball y₀ r ⊆ hSection e K ⟪e, x⟫ := by
    intro y hy
    have hdist : dist ((y : E) + ⟪e, x⟫ • e) x < r := by
      have h1 : ((y : E) + ⟪e, x⟫ • e) - x = (y : E) - (y₀ : E) := by
        change (y : E) + ⟪e, x⟫ • e - x = (y : E) - (x - ⟪e, x⟫ • e)
        abel
      rw [dist_eq_norm, h1]
      simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    exact (interior_subset (hball (Metric.mem_ball.mpr hdist)) : (y : E) + ⟪e, x⟫ • e ∈ K)
  have hpos : 0 < volume (hSection e K ⟪e, x⟫) :=
    (measure_ball_pos volume y₀ hr).trans_le (measure_mono hsub)
  have hfin : volume (hSection e K ⟪e, x⟫) < ⊤ := by
    rw [hSection_eq_slice he K]
    exact (isCompact_slice (hKc.image (continuous_splitProd he)) _).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

private lemma continuousOn_volume_real_hSection {e : E} (he : ‖e‖ = 1) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) :
    ContinuousOn (fun t => volume.real (hSection e K t)) ((fun x => ⟪e, x⟫) '' interior K) := by
  let I : Set ℝ := (fun x => ⟪e, x⟫) '' interior K
  have hIopen : IsOpen I := isOpen_image_inner_interior he K
  have hIconv : Convex ℝ I := hK.interior.linear_image (innerₛₗ ℝ e)
  by_cases hH : Subsingleton (ℝ ∙ e)ᗮ
  · have hconst : EqOn (fun t => volume.real (hSection e K t))
        (fun _ => volume.real (univ : Set (ℝ ∙ e)ᗮ)) I := by
      rintro t ⟨x, hx, rfl⟩
      have hne : (hSection e K ⟪e, x⟫).Nonempty := by
        refine ⟨(splitProd he x).2, ?_⟩
        change (x - ⟪e, x⟫ • e) + ⟪e, x⟫ • e ∈ K
        rw [sub_add_cancel]
        exact interior_subset hx
      dsimp only
      rw [hne.eq_univ]
    exact continuousOn_const.congr hconst
  · have : Nontrivial (ℝ ∙ e)ᗮ := not_subsingleton_iff_nontrivial.mp hH
    set K' : Set (ℝ × (ℝ ∙ e)ᗮ) := splitProd he '' K
    have hK'conv : Convex ℝ K' := hK.linear_image (splitProd he).toLinearMap
    have hK'c : IsCompact K' := hKc.image (continuous_splitProd he)
    set m := Module.finrank ℝ (ℝ ∙ e)ᗮ
    have hm : 0 < m := Module.finrank_pos
    have hconc := concaveOn_volume_slice_rpow hK'conv hK'c
    have hIsub : I ⊆ {t : ℝ | (slice K' t).Nonempty} := by
      rintro t ⟨x, hx, rfl⟩
      refine ⟨(splitProd he x).2, ?_⟩
      rw [← hSection_eq_slice he K]
      change (x - ⟪e, x⟫ • e) + ⟪e, x⟫ • e ∈ K
      rw [sub_add_cancel]
      exact interior_subset hx
    have hconcI : ConcaveOn ℝ I (fun t => (volume (slice K' t)).toReal ^ (1 / (m : ℝ))) :=
      hconc.subset hIsub hIconv
    have hcont_g : ContinuousOn (fun t => (volume (slice K' t)).toReal ^ (1 / (m : ℝ))) I :=
      hconcI.continuousOn hIopen
    have hpow : ContinuousOn (fun t => ((volume (slice K' t)).toReal ^ (1 / (m : ℝ))) ^ m) I :=
      hcont_g.pow m
    refine hpow.congr fun t _ => ?_
    dsimp only
    rw [hSection_eq_slice he K, measureReal_def, ← Real.rpow_natCast,
      ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (Nat.cast_pos.mpr hm).ne',
      Real.rpow_one]

/-- Existence and mean-height identity for the Kneser–Süss height quantile `z_K : (0, 1) → I_K`
built directly from `ConvexGeom.exists_cdf_quantile_inverse_on`. -/
private theorem exists_height_quantile {e : E} (he : ‖e‖ = 1) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hK0 : volume K ≠ 0) :
    let I := (fun x => ⟪e, x⟫) '' interior K
    let f : ℝ → ℝ := fun t => volume.real (hSection e K t)
    ∃ z : ℝ → ℝ,
      z '' Ioo 0 1 = I ∧
      StrictMonoOn z (Ioo 0 1) ∧
      (∀ τ ∈ Ioo 0 1, HasDerivAt z (volume.real K / f (z τ)) τ) ∧
      IntegrableOn z (Ioo 0 1) ∧
      ∫ τ in Ioo 0 1, z τ = ⟪e, (volume.real K)⁻¹ • ∫ x in K, x⟫ := by
  let I : Set ℝ := (fun x => ⟪e, x⟫) '' interior K
  let f : ℝ → ℝ := fun t => volume.real (hSection e K t)
  have hKi : (interior K).Nonempty := interior_nonempty_of_volume_ne_zero hK hK0
  have hIopen : IsOpen I := isOpen_image_inner_interior he K
  have hIconn : IsPreconnected I := (hK.interior.linear_image (innerₛₗ ℝ e)).isPreconnected
  have hIne : I.Nonempty := hKi.image _
  have hf_cont : ContinuousOn f I := continuousOn_volume_real_hSection he hK hKc
  have hf_pos : ∀ t ∈ I, 0 < f t := fun t ht =>
    volume_hSection_pos_of_mem_image_interior he hKc ht
  have hvol_int : volume (interior K) = ∫⁻ t in I, volume (hSection e (interior K) t) := by
    rw [volume_eq_lintegral_hSection he isOpen_interior.measurableSet]
    symm
    refine setLIntegral_eq_of_support_subset fun t ht => ?_
    simp only [Function.mem_support, ne_eq] at ht
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero ht
    refine ⟨(y : E) + t • e, hy, ?_⟩
    have hye : ⟪e, (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    dsimp only
    rw [inner_add_right, hye, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
  have hlint_K : ∫⁻ t in I, volume (hSection e K t) = volume K := by
    apply le_antisymm
    · calc ∫⁻ t in I, volume (hSection e K t)
          ≤ ∫⁻ t, volume (hSection e K t) := setLIntegral_le_lintegral _ _
        _ = volume K := (volume_eq_lintegral_hSection he hKc.measurableSet).symm
    · rw [← volume_interior_eq_of_convex hK, hvol_int]
      refine setLIntegral_mono' hIopen.measurableSet fun t _ => measure_mono ?_
      intro y hy
      exact (interior_subset hy : (y : E) + t • e ∈ K)
  have hf_ofReal : ∀ t ∈ I, ENNReal.ofReal (f t) = volume (hSection e K t) := fun t _ => by
    have hfin : volume (hSection e K t) ≠ ⊤ := by
      rw [hSection_eq_slice he K]
      exact (isCompact_slice (hKc.image (continuous_splitProd he)) t).measure_lt_top.ne
    exact ofReal_measureReal hfin
  have hf_int : IntegrableOn f I volume := by
    refine ⟨hf_cont.aestronglyMeasurable hIopen.measurableSet, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem hIopen.measurableSet
      fun t ht => (hf_pos t ht).le)]
    rw [setLIntegral_congr_fun hIopen.measurableSet hf_ofReal, hlint_K]
    exact hKc.measure_lt_top
  have hf_integral : ∫ t in I, f t = volume.real K := by
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict I)
      (ae_restrict_of_forall_mem hIopen.measurableSet fun t ht => (hf_pos t ht).le)
      (hf_cont.aestronglyMeasurable hIopen.measurableSet)
    rw [h1, setLIntegral_congr_fun hIopen.measurableSet hf_ofReal, hlint_K, measureReal_def]
  obtain ⟨hV_pos, z, hz_img, hz_mono, _, hz_deriv⟩ :=
    exists_cdf_quantile_inverse_on hIopen hIconn hIne hf_cont hf_pos hf_int
  rw [hf_integral] at hV_pos hz_deriv
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : E)
  have hz_bdd : ∀ τ ∈ Ioo 0 1, ‖z τ‖ ≤ R := fun τ hτ => by
    have hmem : z τ ∈ I := hz_img ▸ mem_image_of_mem z hτ
    rcases hmem with ⟨x, hx, hxt⟩
    rw [← hxt, Real.norm_eq_abs]
    calc |⟪e, x⟫| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
      _ = ‖x‖ := by rw [he, one_mul]
      _ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (interior_subset hx)
  have hz_cont : ContinuousOn z (Ioo 0 1) := fun τ hτ =>
    (hz_deriv τ hτ).continuousAt.continuousWithinAt
  have hz_int : IntegrableOn z (Ioo 0 1) := by
    refine (integrableOn_const (C := R) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
      (hz_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioo hz_bdd
  have hmean : ∫ τ in Ioo 0 1, z τ = ⟪e, (volume.real K)⁻¹ • ∫ x in K, x⟫ := by
    set V := volume.real K
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun τ hτ => (hz_deriv τ hτ).hasDerivWithinAt) hz_mono.injOn
      (fun t : ℝ => t * f t / V)
    rw [hz_img] at hcov
    have h_lhs : ∫ τ in Ioo 0 1, z τ = ∫ t in I, t * f t / V := by
      rw [hcov]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
      have hft : 0 < f (z τ) := hf_pos (z τ) (hz_img ▸ mem_image_of_mem z hτ)
      have hpos : 0 < V / f (z τ) := div_pos hV_pos hft
      rw [smul_eq_mul, abs_of_pos hpos]
      field_simp [hV_pos.ne', hft.ne']
    have h_fub : ∫ x in K, ⟪e, x⟫ = ∫ t in I, t * f t := by
      let K' := splitProd he '' K
      have hK'c : IsCompact K' := hKc.image (continuous_splitProd he)
      have hK'm : MeasurableSet K' := hK'c.measurableSet
      have hpull : ∫ x in K, ⟪e, x⟫ = ∫ p in K', p.1 := by
        have h1 := (measurePreserving_splitProd he).setIntegral_preimage_emb
          (measurableEmbedding_splitProd he) (fun p : ℝ × (ℝ ∙ e)ᗮ => p.1) K'
        rw [Set.preimage_image_eq _ (splitProd he).injective] at h1
        exact h1
      have hint_K' : IntegrableOn (fun p : ℝ × (ℝ ∙ e)ᗮ => p.1) K' volume :=
        continuous_fst.continuousOn.integrableOn_compact hK'c
      have hslice_int : ∀ t : ℝ,
          ∫ y : (ℝ ∙ e)ᗮ, K'.indicator (fun p => p.1) (t, y) = t * f t := fun t => by
        have hslice_eq : (fun y : (ℝ ∙ e)ᗮ => K'.indicator (fun p => p.1) (t, y)) =
            (hSection e K t).indicator (fun _ => t) := by
          ext y
          by_cases hy : y ∈ hSection e K t
          · have hy' : (t, y) ∈ K' := by rwa [hSection_eq_slice he K] at hy
            simp [hy, hy']
          · have hy' : (t, y) ∉ K' := by rwa [hSection_eq_slice he K] at hy
            simp [hy, hy']
        rw [hslice_eq, integral_indicator, setIntegral_const, smul_eq_mul, mul_comm]
        rw [hSection_eq_slice he K]
        exact (isCompact_slice hK'c t).measurableSet
      have hprod : ∫ p in K', p.1 = ∫ t : ℝ, t * f t := by
        rw [← integral_indicator hK'm, Measure.volume_eq_prod,
          MeasureTheory.integral_prod _ ((integrable_indicator_iff hK'm).mpr hint_K')]
        exact integral_congr_ae (ae_of_all _ hslice_int)
      have hcompl_zero : ∫⁻ t in Iᶜ, volume (hSection e K t) = 0 := by
        have hadd := lintegral_add_compl (μ := volume)
          (fun t => volume (hSection e K t)) hIopen.measurableSet
        rw [hlint_K, ← volume_eq_lintegral_hSection he hKc.measurableSet] at hadd
        exact (ENNReal.add_right_inj hKc.measure_lt_top.ne).mp (by rw [add_zero]; exact hadd)
      have hmeas_sec : Measurable fun t => volume (hSection e K t) := by
        have : (fun t => volume (hSection e K t)) =
            fun t => volume (Prod.mk t ⁻¹' K') := funext fun t => by
          rw [hSection_eq_slice he K]; rfl
        rw [this]
        exact measurable_measure_prodMk_left hK'm
      have hae_compl : ∀ᵐ t ∂volume.restrict Iᶜ, t * f t = 0 := by
        have hzero := (lintegral_eq_zero_iff hmeas_sec).mp hcompl_zero
        filter_upwards [hzero] with t ht
        simp [f, measureReal_def, ht]
      have hint_full : Integrable (fun t : ℝ => t * f t) volume := by
        have h1 := ((integrable_indicator_iff hK'm).mpr hint_K').integral_prod_left
        exact h1.congr (ae_of_all _ hslice_int)
      have hsplit := integral_add_compl hIopen.measurableSet hint_full
      have hzero_compl : ∫ t in Iᶜ, t * f t = 0 := integral_eq_zero_of_ae hae_compl
      rw [hzero_compl, add_zero] at hsplit
      rw [hpull, hprod, ← hsplit]
    rw [h_lhs, integral_div, ← h_fub, inner_smul_right, div_eq_inv_mul]
    have hint_id : IntegrableOn (fun x : E => x) K volume :=
      continuous_id.continuousOn.integrableOn_compact hKc
    exact congrArg (V⁻¹ * ·) (integral_inner hint_id e)
  exact ⟨z, hz_img, hz_mono, hz_deriv, hz_int, hmean⟩

end HeightQuantiles

/-! ### 3. Kneser–Süss Brunn–Minkowski Equality and Homothety -/

section BrunnMinkowskiEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiplicative Brunn–Minkowski inequality on hyperplane sections. -/
private lemma volume_hSection_rpow_mul_le {e : E} (he : ‖e‖ = 1) {K L : Set E}
    (hKc : IsCompact K) (hLc : IsCompact L) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (s t : ℝ) :
    volume (hSection e K s) ^ (1 - θ) * volume (hSection e L t) ^ θ ≤
      volume (hSection e ((1 - θ) • K + θ • L) ((1 - θ) * s + θ * t)) := by
  have hKsc : IsCompact (hSection e K s) := by
    rw [hSection_eq_slice he K]
    exact isCompact_slice (hKc.image (continuous_splitProd he)) s
  have hLtc : IsCompact (hSection e L t) := by
    rw [hSection_eq_slice he L]
    exact isCompact_slice (hLc.image (continuous_splitProd he)) t
  refine (brunn_minkowski_mul_compact hKsc hLtc hθ₀ hθ₁).trans (measure_mono ?_)
  rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  simp only [hSection, mem_ofPred_eq] at hy₁ hy₂ ⊢
  refine ⟨(1 - θ) • ((y₁ : E) + s • e), smul_mem_smul_set hy₁,
    θ • ((y₂ : E) + t • e), smul_mem_smul_set hy₂, ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul, add_smul]
  abel

/-- **Brunn–Minkowski equality for convex bodies, multiplicative form (Kneser–Süss):**
if `K` and `L` are compact convex sets of positive volume and `0 < θ < 1` with
`volume ((1 - θ) • K + θ • L) ≤ volume K ^ (1 - θ) * volume L ^ θ`, then `L` is a translate of `K`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.{Equality,Homothety}`. -/
theorem exists_eq_vadd_of_volume_le {K L : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hK0 : volume K ≠ 0) (hL : Convex ℝ L) (hLc : IsCompact L) (hL0 : volume L ≠ 0) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hvol : volume ((1 - θ) • K + θ • L) ≤ volume K ^ (1 - θ) * volume L ^ θ) :
    ∃ v : E, L = v +ᵥ K := by
  set v : E := ((volume.real L)⁻¹ • ∫ x in L, x) - ((volume.real K)⁻¹ • ∫ x in K, x)
  have hKi : (interior K).Nonempty := interior_nonempty_of_volume_ne_zero hK hK0
  have hLi : (interior L).Nonempty := interior_nonempty_of_volume_ne_zero hL hL0
  have hKr : 0 < volume.real K := ENNReal.toReal_pos hK0 hKc.measure_lt_top.ne
  have hLr : 0 < volume.real L := ENNReal.toReal_pos hL0 hLc.measure_lt_top.ne
  have himage (e : E) (he : ‖e‖ = 1) :
      (fun x => ⟪e, x⟫) '' interior L = (fun x => ⟪e, x⟫) '' (v +ᵥ interior K) := by
    obtain ⟨zK, hzK_img, hzK_mono, hzK_deriv, hzK_int, hzK_mean⟩ :=
      exists_height_quantile he hK hKc hK0
    obtain ⟨zL, hzL_img, hzL_mono, hzL_deriv, hzL_int, hzL_mean⟩ :=
      exists_height_quantile he hL hLc hL0
    set a : ℝ → ℝ := fun τ => volume.real (hSection e K (zK τ))
    set b : ℝ → ℝ := fun τ => volume.real (hSection e L (zL τ))
    set M := (1 - θ) • K + θ • L
    have ha (τ : ℝ) (hτ : τ ∈ Ioo 0 1) : 0 < a τ :=
      volume_hSection_pos_of_mem_image_interior he hKc (hzK_img ▸ mem_image_of_mem zK hτ)
    have hb (τ : ℝ) (hτ : τ ∈ Ioo 0 1) : 0 < b τ :=
      volume_hSection_pos_of_mem_image_interior he hLc (hzL_img ▸ mem_image_of_mem zL hτ)
    set z : ℝ → ℝ := fun τ => (1 - θ) * zK τ + θ * zL τ
    set z' : ℝ → ℝ := fun τ => (1 - θ) * (volume.real K / a τ) + θ * (volume.real L / b τ)
    have hz' (τ : ℝ) (hτ : τ ∈ Ioo 0 1) : HasDerivAt z (z' τ) τ :=
      ((hzK_deriv τ hτ).const_mul (1 - θ)).add ((hzL_deriv τ hτ).const_mul θ)
    have hzpos (τ : ℝ) (hτ : τ ∈ Ioo 0 1) : 0 < z' τ :=
      add_pos (mul_pos (by linarith) (div_pos hKr (ha τ hτ)))
        (mul_pos hθ₀ (div_pos hLr (hb τ hτ)))
    have hzmono : StrictMonoOn z (Ioo 0 1) := fun s hs t ht hst => by
      have h1 := hzK_mono hs ht hst
      have h2 := hzL_mono hs ht hst
      dsimp only [z]; nlinarith
    set g : ℝ → ℝ := fun τ => z' τ * (a τ ^ (1 - θ) * b τ ^ θ)
    have hpt (τ : ℝ) (hτ : τ ∈ Ioo 0 1) :
        ENNReal.ofReal (g τ) ≤ ENNReal.ofReal |z' τ| * volume (hSection e M (z τ)) := by
      have hKfin : volume (hSection e K (zK τ)) ≠ ⊤ := by
        rw [hSection_eq_slice he K]
        exact (isCompact_slice (hKc.image (continuous_splitProd he)) _).measure_lt_top.ne
      have hLfin : volume (hSection e L (zL τ)) ≠ ⊤ := by
        rw [hSection_eq_slice he L]
        exact (isCompact_slice (hLc.image (continuous_splitProd he)) _).measure_lt_top.ne
      dsimp only [g]
      rw [abs_of_pos (hzpos τ hτ), ENNReal.ofReal_mul (hzpos τ hτ).le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (ha τ hτ).le _),
        ← ENNReal.ofReal_rpow_of_nonneg (ha τ hτ).le (by linarith),
        ← ENNReal.ofReal_rpow_of_nonneg (hb τ hτ).le hθ₀.le,
        ofReal_measureReal hKfin, ofReal_measureReal hLfin]
      exact mul_le_mul_right (volume_hSection_rpow_mul_le he hKc hLc hθ₀ hθ₁ (zK τ) (zL τ)) _
    have hint : ∫⁻ τ in Ioo 0 1, ENNReal.ofReal (g τ) ≤ volume M := by
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun τ hτ => (hz' τ hτ).hasDerivWithinAt) hzmono.injOn
        (fun ζ => volume (hSection e M ζ))]
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      have hMc : IsCompact M := (hKc.smul (1 - θ)).add (hLc.smul θ)
      exact (volume_eq_lintegral_hSection he hMc.measurableSet).symm
    set c := volume.real K ^ (1 - θ) * volume.real L ^ θ
    have hcg (τ : ℝ) (hτ : τ ∈ Ioo 0 1) : c ≤ g τ :=
      geom_mean_le_arith_mean2_weighted_div_mul measureReal_nonneg measureReal_nonneg
        (ha τ hτ) (hb τ hτ) hθ₀.le hθ₁.le
    have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg measureReal_nonneg _)
    have hvol' : volume M ≤ ENNReal.ofReal c := by
      refine hvol.trans_eq ?_
      rw [← ofReal_measureReal hKc.measure_lt_top.ne, ← ofReal_measureReal hLc.measure_lt_top.ne,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by linarith),
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ₀.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _)]
    have hgc : ContinuousOn g (Ioo 0 1) := by
      have hzK_cont : ContinuousOn zK (Ioo 0 1) := fun τ hτ =>
        (hzK_deriv τ hτ).continuousAt.continuousWithinAt
      have hzL_cont : ContinuousOn zL (Ioo 0 1) := fun τ hτ =>
        (hzL_deriv τ hτ).continuousAt.continuousWithinAt
      have hac : ContinuousOn a (Ioo 0 1) :=
        (continuousOn_volume_real_hSection he hK hKc).comp hzK_cont
          (fun τ hτ => hzK_img ▸ mem_image_of_mem zK hτ)
      have hbc : ContinuousOn b (Ioo 0 1) :=
        (continuousOn_volume_real_hSection he hL hLc).comp hzL_cont
          (fun τ hτ => hzL_img ▸ mem_image_of_mem zL hτ)
      refine (((continuousOn_const.div hac fun τ hτ => (ha τ hτ).ne').const_smul (1 - θ)).add
        ((continuousOn_const.div hbc fun τ hτ => (hb τ hτ).ne').const_smul θ)).mul
        ((hac.rpow_const fun τ hτ => Or.inl (ha τ hτ).ne').mul
          (hbc.rpow_const fun τ hτ => Or.inl (hb τ hτ).ne'))
    have hae : g =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c := by
      have hle : ∫⁻ τ in Ioo 0 1, ENNReal.ofReal (g τ) ≤
          ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal c := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
        exact hint.trans hvol'
      have h := ae_eq_of_ae_le_of_lintegral_le
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun τ hτ =>
          ENNReal.ofReal_le_ofReal (hcg τ hτ)))
        (by simp) (ENNReal.measurable_ofReal.comp_aemeasurable
          (hgc.aemeasurable measurableSet_Ioo)) hle
      filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
      exact ((ENNReal.ofReal_eq_ofReal_iff hc (hc.trans (hcg τ hτI))).1 hτ).symm
    have hderiv_eq : ∀ τ ∈ Ioo 0 1, volume.real K / a τ = volume.real L / b τ := fun τ hτ => by
      have hgτ : g τ = c := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hgc continuousOn_const hτ
      by_contra hne
      exact (geom_mean_lt_arith_mean2_weighted_div_mul measureReal_nonneg measureReal_nonneg
        (ha τ hτ) (hb τ hτ) hθ₀ hθ₁ hne).ne' hgτ
    obtain ⟨c₀, hc₀⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
      (fun τ hτ => (hzL_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hzK_deriv τ hτ).differentiableAt.differentiableWithinAt)
      fun τ hτ => by
        rw [(hzL_deriv τ hτ).deriv, (hzK_deriv τ hτ).deriv]
        exact (hderiv_eq τ hτ).symm
    have hcv : c₀ = ⟪e, v⟫ := by
      have h := setIntegral_congr_fun (μ := volume) measurableSet_Ioo hc₀
      rw [integral_add hzK_int (integrable_const c₀), setIntegral_const, hzL_mean, hzK_mean] at h
      simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, one_smul] at h
      dsimp only [v]
      rw [inner_sub_right, measureReal_def, measureReal_def]
      linarith
    rw [← hzL_img, hc₀.image_eq, ← image_image (· + c₀), hzK_img,
      ← image_vadd, image_image, image_image]
    simp only [vadd_eq_add, inner_add_right, hcv, add_comm]
  have hint_eq : interior L = v +ᵥ interior K :=
    Subset.antisymm
      (subset_of_image_inner_subset (hK.interior.vadd v) (isOpen_interior.vadd v)
        hKi.vadd_set fun u hu => (himage u hu).le)
      (subset_of_image_inner_subset hL.interior isOpen_interior hLi
        fun u hu => (himage u hu).ge)
  refine ⟨v, ?_⟩
  rw [← hLc.isClosed.closure_eq, ← hL.closure_interior_eq_closure_of_nonempty_interior hLi,
    hint_eq, closure_vadd, hK.closure_interior_eq_closure_of_nonempty_interior hKi,
    hKc.isClosed.closure_eq]

/-- **Equality cases of multiplicative Brunn–Minkowski for convex bodies:**
for compact convex `K, L` of positive volume and `0 < θ < 1`,
`volume ((1 - θ) • K + θ • L) = volume K ^ (1 - θ) * volume L ^ θ` iff `L` is a translate of `K`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety`. -/
theorem volume_smul_add_smul_eq_iff {K L : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hK0 : volume K ≠ 0) (hL : Convex ℝ L) (hLc : IsCompact L) (hL0 : volume L ≠ 0) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    volume ((1 - θ) • K + θ • L) = volume K ^ (1 - θ) * volume L ^ θ ↔ ∃ v : E, L = v +ᵥ K := by
  refine ⟨fun h => exists_eq_vadd_of_volume_le hK hKc hK0 hL hLc hL0 hθ₀ hθ₁ h.le, ?_⟩
  rintro ⟨v, rfl⟩
  have hθK : θ • (v +ᵥ K) = θ • v +ᵥ θ • K := by
    simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add]
  rw [hθK, add_vadd_comm, ← hK.add_smul (by linarith) hθ₀.le, sub_add_cancel, one_smul,
    measure_vadd, measure_vadd, ← ENNReal.rpow_add _ _ hK0 hKc.measure_lt_top.ne, sub_add_cancel,
    ENNReal.rpow_one]

/-- **Brunn–Minkowski equality for convex bodies, additive form:**
if `A` and `B` are compact convex sets of positive volume and `c, d > 0` satisfy
`volume.real (c • A + d • B) ^ (1 / n) ≤ c * volume.real A ^ (1 / n) + d * volume.real B ^ (1 / n)`,
then `B = v +ᵥ r • A` for some `v : E` and `r > 0`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety`. -/
theorem exists_eq_vadd_smul_of_volume_real_rpow_le {A B : Set E} (hA : Convex ℝ A)
    (hAc : IsCompact A) (hA0 : volume A ≠ 0) (hB : Convex ℝ B) (hBc : IsCompact B)
    (hB0 : volume B ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : volume.real (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      c * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
        d * volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹)) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A := by
  by_cases hn : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact exists_eq_vadd_smul_of_subsingleton (nonempty_of_measure_ne_zero hA0)
      (nonempty_of_measure_ne_zero hB0)
  set n := Module.finrank ℝ E
  have hVA : 0 < volume.real A := ENNReal.toReal_pos hA0 hAc.measure_lt_top.ne
  have hVB : 0 < volume.real B := ENNReal.toReal_pos hB0 hBc.measure_lt_top.ne
  set a := volume.real A ^ (n : ℝ)⁻¹
  set b := volume.real B ^ (n : ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hVA _
  have hb : 0 < b := Real.rpow_pos_of_pos hVB _
  set S := c * a + d * b
  have hS : 0 < S := by positivity
  set θ := d * b / S with hθ
  have hθ₀ : 0 < θ := by positivity
  have hθ₁ : θ < 1 := (div_lt_one hS).2 (lt_add_of_pos_left _ (mul_pos hc ha))
  have h1θ : 1 - θ = c * a / S := by
    rw [eq_div_iff hS.ne', sub_mul, one_mul, div_mul_cancel₀ _ hS.ne']
    ring
  have hunit {X : Set E} (hXc : IsCompact X) (hVX : 0 < volume.real X) :
      volume ((volume.real X ^ (n : ℝ)⁻¹)⁻¹ • X) = 1 := by
    have hr : 0 < volume.real X ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hVX _
    rw [Measure.addHaar_smul_of_nonneg _ (inv_nonneg.mpr hr.le),
      ← ofReal_measureReal hXc.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
      inv_pow, Real.rpow_inv_natCast_pow hVX.le hn, inv_mul_cancel₀ hVX.ne', ENNReal.ofReal_one]
  have hA1 : volume (a⁻¹ • A) = 1 := hunit hAc hVA
  have hB1 : volume (b⁻¹ • B) = 1 := hunit hBc hVB
  have hset : (1 - θ) • a⁻¹ • A + θ • b⁻¹ • B = S⁻¹ • (c • A + d • B) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1θ]
    congr 2
    · field_simp
    · rw [hθ]; field_simp
  have hM : volume ((1 - θ) • a⁻¹ • A + θ • b⁻¹ • B) ≤
      volume (a⁻¹ • A) ^ (1 - θ) * volume (b⁻¹ • B) ^ θ := by
    have hMc : IsCompact (c • A + d • B) := (hAc.smul c).add (hBc.smul d)
    have hle : volume.real (c • A + d • B) ≤ S ^ n := by
      calc volume.real (c • A + d • B) = (volume.real (c • A + d • B) ^ (n : ℝ)⁻¹) ^ n :=
            (Real.rpow_inv_natCast_pow measureReal_nonneg hn).symm
        _ ≤ S ^ n := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) h n
    rw [hA1, hB1, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, hset,
      Measure.addHaar_smul_of_nonneg _ (inv_nonneg.2 hS.le),
      ← ofReal_measureReal hMc.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_one, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hle
  obtain ⟨v, hv⟩ := exists_eq_vadd_of_volume_le (hA.smul a⁻¹) (hAc.smul a⁻¹)
    (hA1 ▸ one_ne_zero) (hB.smul b⁻¹) (hBc.smul b⁻¹) (hB1 ▸ one_ne_zero) hθ₀ hθ₁ hM
  refine ⟨b • v, b / a, div_pos hb ha, ?_⟩
  rw [← smul_inv_smul₀ hb.ne' B, hv]
  simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add, smul_smul,
    div_eq_mul_inv]

/-- **Equality cases of additive Brunn–Minkowski for convex bodies:**
for compact convex `A, B` of positive volume in positive dimension `n` and `c, d > 0`,
`volume.real (c • A + d • B) ^ (1 / n) = c * volume.real A ^ (1 / n) + d * volume.real B ^ (1 / n)`
iff `B` is positively homothetic to `A`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety`. -/
theorem volume_real_smul_add_smul_rpow_eq_iff [Nontrivial E] {A B : Set E}
    (hA : Convex ℝ A) (hAc : IsCompact A) (hA0 : volume A ≠ 0) (hB : Convex ℝ B)
    (hBc : IsCompact B) (hB0 : volume B ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    volume.real (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        c * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          d * volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ↔
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A := by
  refine ⟨fun h => exists_eq_vadd_smul_of_volume_real_rpow_le hA hAc hA0 hB hBc hB0 hc hd h.le, ?_⟩
  rintro ⟨v, r, hr, rfl⟩
  have hscale {k : ℝ} (hk : 0 ≤ k) :
      volume.real (k • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        k * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
    have h1 := addHaar_smul_rpow_inv_finrank (volume : Measure E) hk A
    rw [one_div] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk,
      ← ENNReal.toReal_rpow] at h2
    exact h2
  have hset : c • A + d • (v +ᵥ r • A) = d • v +ᵥ (c + d * r) • A := by
    have hdB : d • (v +ᵥ r • A) = d • v +ᵥ (d * r) • A := by
      simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add, smul_smul]
    rw [hdB, add_vadd_comm, hA.add_smul hc.le (by positivity)]
  have hvadd (w : E) (s : Set E) : volume.real (w +ᵥ s) = volume.real s := by
    rw [measureReal_def, measure_vadd, measureReal_def]
  rw [hset, hvadd, hvadd, hscale (by positivity), hscale hr.le]
  ring

end BrunnMinkowskiEquality

/-! ### 4. Parallel-Body Concavity and Convex-Body Isoperimetric Ball Rigidity -/

section ParallelAndIsoperimetricEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma mul_volume_real_rpow_add_mul_volume_real_rpow_le [Nontrivial E]
    {A B : Set E} (hAc : IsCompact A) (hAne : A.Nonempty) (hBc : IsCompact B) (hBne : B.Nonempty)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * volume.real A ^ (Module.finrank ℝ E : ℝ)⁻¹ +
      q * volume.real B ^ (Module.finrank ℝ E : ℝ)⁻¹ ≤
        volume.real (p • A + q • B) ^ (Module.finrank ℝ E : ℝ)⁻¹ := by
  have hbm := brunn_minkowski_compact (hAc.smul p) hAne.smul_set (hBc.smul q) hBne.smul_set
  rw [addHaar_smul_rpow_inv_finrank volume hp A, addHaar_smul_rpow_inv_finrank volume hq B,
    one_div] at hbm
  have hfin : volume (p • A + q • B) ^ (Module.finrank ℝ E : ℝ)⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ((hAc.smul p).add (hBc.smul q)).measure_lt_top.ne
  have hto := ENNReal.toReal_mono hfin hbm
  have hfinA : ENNReal.ofReal p * volume A ^ (Module.finrank ℝ E : ℝ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hAc.measure_lt_top.ne)
  have hfinB : ENNReal.ofReal q * volume B ^ (Module.finrank ℝ E : ℝ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBc.measure_lt_top.ne)
  rw [ENNReal.toReal_add hfinA hfinB, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
  exact hto

/-- The `1 / n`-th root of parallel convex-body volume `t ↦ volume.real (K + t • L) ^ (1 / n)`
is concave on `t ≥ 0`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel`. -/
theorem concaveOn_volume_real_add_smul_rpow [Nontrivial E] (K L : ConvexBody E) :
    ConcaveOn ℝ (Ici 0) (fun t : ℝ =>
      volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹) := by
  refine ⟨convex_Ici _, fun s hs t ht p q hp hq hpq => ?_⟩
  have h := mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (K.isCompact.add (L.isCompact.smul s)) (K.nonempty.add L.nonempty.smul_set)
    (K.isCompact.add (L.isCompact.smul t)) (K.nonempty.add L.nonempty.smul_set) hp hq
  simpa only [add_smul_interpolation K.convex L.convex hp hq hpq hs ht, smul_eq_mul] using h

/-- The `1 / n`-th root of parallel volume is bounded below by the affine function with
intercept `volume.real K ^ (1 / n)` and slope `volume.real L ^ (1 / n)`. -/
theorem volume_real_rpow_add_mul_le_volume_real_add_smul_rpow [Nontrivial E]
    (K L : ConvexBody E) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (K : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹ +
      t * volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹ ≤
        volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹ := by
  simpa only [one_mul, one_smul] using
    mul_volume_real_rpow_add_mul_volume_real_rpow_le K.isCompact K.nonempty
      L.isCompact L.nonempty zero_le_one ht

/-- The right derivative at zero of `t ↦ volume.real (K + t • L) ^ (1 / n)` attains its
Brunn–Minkowski lower bound iff the profile is affine on `[0, ∞)`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel`. -/
theorem hasDerivWithinAt_volume_real_add_smul_rpow_iff [Nontrivial E] (K L : ConvexBody E) :
    HasDerivWithinAt (fun t : ℝ =>
        volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹)
      (volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹) (Ioi 0) 0 ↔
    ∀ t : ℝ, 0 ≤ t →
      volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹ =
        volume.real (K : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹ +
          t * volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹ := by
  constructor
  · intro hd t ht
    apply le_antisymm _ (volume_real_rpow_add_mul_le_volume_real_add_smul_rpow K L ht)
    obtain rfl | htpos := ht.eq_or_lt
    · simp [zero_smul_set L.nonempty]
    have hconc := concaveOn_volume_real_add_smul_rpow K L
    have htan := hconc.slope_le_of_hasDerivWithinAt_Ioi (by simp) ht htpos hd
    simp only [slope_def_field, zero_smul_set L.nonempty, add_zero, sub_zero] at htan
    linarith [(div_le_iff₀ htpos).1 htan]
  · intro h
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const
      (volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹)).const_add
      (volume.real (K : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹)
    simp only [one_mul] at hd
    exact hd.hasDerivWithinAt.congr (fun t ht => h t ht.le) (h 0 le_rfl)

/-- For convex bodies `K` and `L` of positive volume, the right derivative at zero of
`t ↦ volume.real (K + t • L) ^ (1 / n)` equals `volume.real L ^ (1 / n)` iff `L` is positively
homothetic to `K`.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel`. -/
theorem hasDerivWithinAt_volume_real_add_smul_rpow_iff_exists_eq_vadd_smul [Nontrivial E]
    (K L : ConvexBody E) (hK : volume (K : Set E) ≠ 0) (hL : volume (L : Set E) ≠ 0) :
    HasDerivWithinAt (fun t : ℝ =>
        volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹)
      (volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹) (Ioi 0) 0 ↔
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ (L : Set E) = v +ᵥ r • (K : Set E) := by
  rw [hasDerivWithinAt_volume_real_add_smul_rpow_iff K L]
  have heq {t : ℝ} (ht : 0 < t) := volume_real_smul_add_smul_rpow_eq_iff K.convex K.isCompact
    hK L.convex L.isCompact hL one_pos ht
  simp only [one_smul, one_mul] at heq
  refine ⟨fun h => (heq one_pos).1 (h 1 zero_le_one), fun h t ht => ?_⟩
  obtain rfl | htpos := ht.eq_or_lt
  · simp [zero_smul_set L.nonempty]
  · exact (heq htpos).2 h

/-- **Ball rigidity from the sharp first variation of parallel volume:**
a convex body `K` of positive volume satisfies
`HasDerivWithinAt (t ↦ volume.real (K + t • closedBall 0 1) ^ (1 / n)) (volume.real B₁ ^ (1 / n))`
at `0⁺` iff `K` is a closed Euclidean ball of positive radius.
Adapted from `TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel`. -/
theorem hasDerivWithinAt_volume_real_add_smul_closedBall_rpow_iff_exists_eq_closedBall
    [Nontrivial E] (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    HasDerivWithinAt (fun t : ℝ =>
        volume.real ((K : Set E) + t • closedBall (0 : E) 1) ^ (Module.finrank ℝ E : ℝ)⁻¹)
      (volume.real (closedBall (0 : E) 1) ^ (Module.finrank ℝ E : ℝ)⁻¹) (Ioi 0) 0 ↔
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ (K : Set E) = closedBall c r := by
  let B : ConvexBody E := ⟨closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
    nonempty_closedBall.2 zero_le_one⟩
  have hB : (B : Set E) = closedBall 0 1 := rfl
  rw [← hB, hasDerivWithinAt_volume_real_add_smul_rpow_iff_exists_eq_vadd_smul K B hK
    (hB ▸ (measure_closedBall_pos volume 0 one_pos).ne'), hB]
  constructor
  · rintro ⟨v, r, hr, hvr⟩
    have hrK : r • (K : Set E) = -v +ᵥ closedBall (0 : E) 1 := eq_neg_vadd_iff.2 hvr.symm
    refine ⟨r⁻¹ • -v, r⁻¹, inv_pos.2 hr, ?_⟩
    rw [← inv_smul_smul₀ hr.ne' (K : Set E), hrK, Metric.vadd_closedBall,
      smul_closedBall _ _ zero_le_one]
    simp [abs_of_pos hr]
  · rintro ⟨c, r, hr, hKc⟩
    refine ⟨-(r⁻¹ • c), r⁻¹, inv_pos.2 hr, ?_⟩
    rw [hKc, smul_closedBall _ _ hr.le, Metric.vadd_closedBall]
    simp [abs_of_pos hr, hr.ne']

/-- **Convex-body Euclidean isoperimetric equality (ball rigidity):**
for a convex body `K : ConvexBody E` of positive volume in positive dimension `d = finrank ℝ E`,
equality holds in `ConvexGeom.isoperimetric_inequality` (for lower outer Minkowski content
`minkowskiSurfaceArea`) if and only if `K` is a closed Euclidean ball of positive radius. -/
theorem minkowskiSurfaceArea_eq_isoperimetric_iff_exists_eq_closedBall [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    minkowskiSurfaceArea (K : Set E) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          volume (K : Set E) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
          volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c : E, ∃ r : ℝ, 0 < r ∧ (K : Set E) = Metric.closedBall c r := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let B : ConvexBody E := ⟨closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
    nonempty_closedBall.2 zero_le_one⟩
  have hB : (B : Set E) = closedBall 0 1 := rfl
  have hB0 : volume (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hBfin : volume (closedBall (0 : E) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hKfin : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  constructor
  · intro heq
    set g : ℝ → ℝ := fun t =>
      volume.real ((K : Set E) + t • closedBall (0 : E) 1) ^ (d : ℝ)⁻¹
    have hg0 : g 0 = volume.real (K : Set E) ^ (d : ℝ)⁻¹ := by
      simp [g]
    have hg0_pos : 0 < g 0 := by
      rw [hg0]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hK hKfin) _
    set b := volume.real (closedBall (0 : E) 1) ^ (d : ℝ)⁻¹
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hB0 hBfin) _
    have hconc : ConcaveOn ℝ (Ici 0) g := concaveOn_volume_real_add_smul_rpow K B
    have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 → g 1 - g 0 ≤ (g t - g 0) / t := fun t ht0 ht1 => by
      rcases ht1.eq_or_lt with rfl | htlt
      · simp
      have hs := hconc.slope_anti_adjacent (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show (1 : ℝ) ∈ Ici 0 from zero_le_one) ht0 htlt
      have h1 : (g 1 - g t) / (1 - t) ≤ (g t - g 0) / t := by
        simpa [slope_def_field] using hs
      have h2 := (div_le_iff₀ (sub_pos.mpr htlt)).mp h1
      have h3 : (g t - g 0) / t * (1 - t) = (g t - g 0) / t - (g t - g 0) := by
        field_simp [ht0.ne']
      linarith
    have hg1_le : g 1 ≤ g 0 + b := by
      by_contra hlt
      push Not at hlt
      set ε := (g 1 - g 0 - b) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set L := (d : ℝ) * g 0 ^ (d - 1) * (b + ε)
      have hL_pos : 0 < L := by positivity
      have hRHS_eq :
          (d : ℝ≥0∞) * volume (K : Set E) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
            volume (closedBall (0 : E) 1) ^ (1 / (d : ℝ)) =
          ENNReal.ofReal ((d : ℝ) * g 0 ^ (d - 1) * b) := by
        rw [← ofReal_measureReal hKfin, ← ofReal_measureReal hBfin,
          ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : volume.real (K : Set E) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) = g 0 ^ (d - 1) := by
          rw [hg0, ← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg, inv_mul_eq_div]
        have h2 : volume.real (closedBall (0 : E) 1) ^ (1 / (d : ℝ)) = b := by
          simp [b, one_div]
        rw [h1, h2]
      have hlt_liminf : minkowskiSurfaceArea (K : Set E) < ENNReal.ofReal L := by
        rw [heq, hRHS_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by
          dsimp only [L]
          exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
      have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ),
          (volume ((K : Set E) + t • closedBall (0 : E) 1) - volume (K : Set E)) /
            ENNReal.ofReal t < ENNReal.ofReal L :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_liminf
      have hmem_Ioc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        Ioc_mem_nhdsGT zero_lt_one
      obtain ⟨t, ht_lt, ht_Ioc⟩ := (hfreq.and_eventually hmem_Ioc).exists
      have ht0 : 0 < t := ht_Ioc.1
      have ht1 : t ≤ 1 := ht_Ioc.2
      have hKt_fin : volume ((K : Set E) + t • closedBall (0 : E) 1) ≠ ⊤ :=
        (K.isCompact.add ((isCompact_closedBall (0 : E) 1).smul t)).measure_lt_top.ne
      have hgt_ge : g 0 ≤ g t := by
        have hbm_t := volume_real_rpow_add_mul_le_volume_real_add_smul_rpow K B ht0.le
        rw [hB] at hbm_t
        have hbm_t' : g 0 + t * b ≤ g t := by simpa only [hg0, g, b] using hbm_t
        linarith [mul_nonneg ht0.le hb_pos.le]
      have hdiff_lt : (g t ^ d - g 0 ^ d) / t < L := by
        have hgtd : g t ^ d = volume.real ((K : Set E) + t • closedBall (0 : E) 1) :=
          Real.rpow_inv_natCast_pow measureReal_nonneg hd_ne
        have hg0d : g 0 ^ d = volume.real (K : Set E) := by
          rw [hg0]; exact Real.rpow_inv_natCast_pow measureReal_nonneg hd_ne
        have hquot_eq :
            (volume ((K : Set E) + t • closedBall (0 : E) 1) - volume (K : Set E)) /
              ENNReal.ofReal t = ENNReal.ofReal ((g t ^ d - g 0 ^ d) / t) := by
          rw [hgtd, hg0d, ENNReal.ofReal_div_of_pos ht0,
            ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal hKt_fin,
            ofReal_measureReal hKfin]
        rw [hquot_eq] at ht_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp ht_lt
      have hbin : (d : ℝ) * g 0 ^ (d - 1) * (g t - g 0) ≤ g t ^ d - g 0 ^ d := by
        have h := real_add_pow_ge_linear hg0_pos.le (sub_nonneg.mpr hgt_ge) hd_pos
        rw [add_sub_cancel] at h
        linarith
      have hquot_bound : (d : ℝ) * g 0 ^ (d - 1) * ((g t - g 0) / t) < L := by
        calc (d : ℝ) * g 0 ^ (d - 1) * ((g t - g 0) / t)
            = ((d : ℝ) * g 0 ^ (d - 1) * (g t - g 0)) / t := by ring
          _ ≤ (g t ^ d - g 0 ^ d) / t := div_le_div_of_nonneg_right hbin ht0.le
          _ < L := hdiff_lt
      have hgt_lt : (g t - g 0) / t < b + ε :=
        lt_of_mul_lt_mul_left hquot_bound (by positivity : (0 : ℝ) ≤ (d : ℝ) * g 0 ^ (d - 1))
      have hcontr := (hslope t ht0 ht1).trans_lt hgt_lt
      dsimp only [ε] at hcontr
      linarith
    have hbm_le : volume.real ((1 : ℝ) • (K : Set E) + (1 : ℝ) • closedBall (0 : E) 1) ^
        (d : ℝ)⁻¹ ≤
        1 * volume.real (K : Set E) ^ (d : ℝ)⁻¹ +
          1 * volume.real (closedBall (0 : E) 1) ^ (d : ℝ)⁻¹ := by
      simpa only [one_smul, one_mul, hg0, g, b] using hg1_le
    obtain ⟨v, r, hr, hvr⟩ := exists_eq_vadd_smul_of_volume_real_rpow_le K.convex K.isCompact hK
      (convex_closedBall 0 1) (isCompact_closedBall 0 1) hB0 one_pos one_pos hbm_le
    have hrK : r • (K : Set E) = -v +ᵥ closedBall (0 : E) 1 := eq_neg_vadd_iff.2 hvr.symm
    refine ⟨r⁻¹ • -v, r⁻¹, inv_pos.2 hr, ?_⟩
    rw [← inv_smul_smul₀ hr.ne' (K : Set E), hrK, Metric.vadd_closedBall,
      smul_closedBall _ _ zero_le_one]
    simp [abs_of_pos hr]
  · rintro ⟨c, r, hr, hKc⟩
    rw [hKc, minkowskiSurfaceArea_closedBall c hr]
    have hvol_ball : volume (Metric.closedBall c r) =
        ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (0 : E) 1) := by
      have htr : Metric.closedBall c r = c +ᵥ r • Metric.closedBall (0 : E) 1 := by
        rw [smul_closedBall _ _ zero_le_one, Metric.vadd_closedBall]
        simp [abs_of_pos hr]
      rw [htr, measure_vadd, Measure.addHaar_smul_of_nonneg _ hr.le]
    have hrpow : ENNReal.ofReal (r ^ d) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) =
        ENNReal.ofReal (r ^ (d - 1)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr.le d) (by positivity),
        ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hd_rpos.ne',
        Real.rpow_natCast]
    have hexp : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) + 1 / (d : ℝ) = 1 := by
      rw [← add_div, Nat.cast_sub hd_pos, Nat.cast_one, sub_add_cancel, div_self hd_rpos.ne']
    rw [hvol_ball, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hrpow, mul_assoc, mul_assoc]
    congr 1
    rw [mul_assoc (ENNReal.ofReal (r ^ (d - 1))), ← ENNReal.rpow_add _ _ hB0 hBfin, hexp,
      ENNReal.rpow_one]

/-- **Multiplicative Brunn–Minkowski equality (arbitrary additive Haar measure `μ`):**
for compact convex sets `K, L` of positive `μ`-measure, equality in multiplicative
Brunn–Minkowski holds iff `K` and `L` are translates. -/
theorem addHaar_smul_add_smul_eq_iff (μ : Measure E) [μ.IsAddHaarMeasure]
    {K L : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) (hK0 : μ K ≠ 0)
    (hL : Convex ℝ L) (hLc : IsCompact L) (hL0 : μ L ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    μ ((1 - t) • K + t • L) = μ K ^ (1 - t) * μ L ^ t ↔ ∃ v : E, L = v +ᵥ K := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hK0' : volume K ≠ 0 := fun h => hK0 (by rw [hμ]; simp [h])
  have hL0' : volume L ≠ 0 := fun h => hL0 (by rw [hμ]; simp [h])
  have hc_pow : c ^ (1 - t) * c ^ t = c := by
    rw [← ENNReal.rpow_add_of_nonneg (1 - t) t h1t.le ht0.le, sub_add_cancel, ENNReal.rpow_one]
  rw [hμ]
  simp only [smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ h1t.le,
    ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  have hrhs : c ^ (1 - t) * volume K ^ (1 - t) * (c ^ t * volume L ^ t) =
      c * (volume K ^ (1 - t) * volume L ^ t) := by
    calc
      c ^ (1 - t) * volume K ^ (1 - t) * (c ^ t * volume L ^ t)
        = (c ^ (1 - t) * c ^ t) * (volume K ^ (1 - t) * volume L ^ t) := by ring
      _ = c * (volume K ^ (1 - t) * volume L ^ t) := by rw [hc_pow]
  rw [hrhs, ENNReal.mul_right_inj hc0 hc_top]
  exact volume_smul_add_smul_eq_iff hK hKc hK0' hL hLc hL0' ht0 ht1

/-- **Additive Brunn–Minkowski equality (arbitrary additive Haar measure `μ`):**
for compact convex sets `K, L` of positive `μ`-measure and positive weights `s, t > 0`,
equality in additive Brunn–Minkowski holds iff `K` and `L` are positively homothetic. -/
theorem addHaar_real_smul_add_smul_rpow_eq_iff (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {K L : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) (hK0 : μ K ≠ 0)
    (hL : Convex ℝ L) (hLc : IsCompact L) (hL0 : μ L ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    μ.real (s • K + t • L) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        s * μ.real K ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          t * μ.real L ^ ((Module.finrank ℝ E : ℝ)⁻¹) ↔
      ∃ (v : E) (r : ℝ), 0 < r ∧ L = v +ᵥ r • K := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have hK0' : volume K ≠ 0 := fun h => hK0 (by rw [hμ]; simp [h])
  have hL0' : volume L ≠ 0 := fun h => hL0 (by rw [hμ]; simp [h])
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hcr_pos : 0 < c.toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹) := Real.rpow_pos_of_pos hc_pos _
  have hreal : ∀ S : Set E, μ.real S ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      c.toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹) * volume.real S ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
    fun S => by
      rw [Measure.real, hμ, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        Real.mul_rpow hc_pos.le ENNReal.toReal_nonneg]
      rfl
  simp_rw [hreal]
  have hrhs : s * (c.toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        volume.real K ^ ((Module.finrank ℝ E : ℝ)⁻¹)) +
      t * (c.toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        volume.real L ^ ((Module.finrank ℝ E : ℝ)⁻¹)) =
      c.toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        (s * volume.real K ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          t * volume.real L ^ ((Module.finrank ℝ E : ℝ)⁻¹)) := by ring
  rw [hrhs, mul_right_inj' hcr_pos.ne']
  exact volume_real_smul_add_smul_rpow_eq_iff hK hKc hK0' hL hLc hL0' hs ht

/-- **Isoperimetric ball rigidity (arbitrary additive Haar measure `μ`):**
a convex body `K` of positive `μ`-measure attains equality in `isoperimetric_inequality_addHaar`
iff `K` is a closed Euclidean ball of positive radius. -/
theorem minkowskiSurfaceAreaWith_eq_isoperimetric_iff_exists_eq_closedBall
    (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) :
    minkowskiSurfaceAreaWith μ (K : Set E) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          μ (K : Set E) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
          μ (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ↔
      ∃ (c : E) (r : ℝ), 0 < r ∧ (K : Set E) = Metric.closedBall c r := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have hK' : volume (K : Set E) ≠ 0 := fun h => hK (by rw [hμ]; simp [h])
  have hexp : ((d - 1 : ℕ) : ℝ) / (d : ℝ) + 1 / (d : ℝ) = 1 := by
    rw [← add_div, show ((d - 1 : ℕ) : ℝ) + 1 = d by exact_mod_cast Nat.sub_add_cancel hd_pos,
      div_self hd_rpos.ne']
  have hc_pow : c ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * c ^ (1 / (d : ℝ)) = c := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (Nat.cast_nonneg _) hd_rpos.le)
      (one_div_nonneg.mpr hd_rpos.le), hexp, ENNReal.rpow_one]
  rw [hμ, minkowskiSurfaceAreaWith_smul volume hc0 hc_top, minkowskiSurfaceAreaWith_volume]
  simp only [smul_apply, smul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (Nat.cast_nonneg _) hd_rpos.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hd_rpos.le)]
  have hrhs : (d : ℝ≥0∞) * (c ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        volume (K : Set E) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
      (c ^ (1 / (d : ℝ)) * volume (Metric.closedBall (0 : E) 1) ^ (1 / (d : ℝ))) =
      c * ((d : ℝ≥0∞) * volume (K : Set E) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        volume (Metric.closedBall (0 : E) 1) ^ (1 / (d : ℝ))) := by
    calc
      _ = (c ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * c ^ (1 / (d : ℝ))) *
            ((d : ℝ≥0∞) * volume (K : Set E) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
              volume (Metric.closedBall (0 : E) 1) ^ (1 / (d : ℝ))) := by ring
      _ = _ := by rw [hc_pow]
  rw [hrhs, ENNReal.mul_right_inj hc0 hc_top]
  exact minkowskiSurfaceArea_eq_isoperimetric_iff_exists_eq_closedBall K hK'

end ParallelAndIsoperimetricEquality

/-! ### 5. Right Differentiability of Parallel-Body Volume and Minkowski Content as a Limit -/

section ParallelVolumeRightDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Right differentiability of the `1 / d`-th root of parallel-body volume:**
for any convex bodies `K, L` with `volume K ≠ 0` in positive dimension `d = finrank ℝ E`, the
concave function `t ↦ volume.real (K + t • L) ^ (1 / d)` has a finite nonnegative right derivative
at `0`. -/
theorem exists_hasDerivWithinAt_volume_real_add_smul_rpow [Nontrivial E]
    (K L : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ HasDerivWithinAt (fun t : ℝ =>
        volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹)
      D (Ioi 0) 0 := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  set g : ℝ → ℝ := fun t =>
    volume.real ((K : Set E) + t • (L : Set E)) ^ (d : ℝ)⁻¹
  have hg0 : g 0 = volume.real (K : Set E) ^ (d : ℝ)⁻¹ := by
    simp [g, zero_smul_set L.nonempty]
  have hconc : ConcaveOn ℝ (Ici 0) g := concaveOn_volume_real_add_smul_rpow K L
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_volume_ne_zero K.convex hK
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_sub : closedBall x₀ (r / 2) ⊆ (K : Set E) := fun z hz =>
    interior_subset (hr_sub (by
      rw [mem_ball]
      exact (mem_closedBall.mp hz).trans_lt (half_lt_self hr_pos)))
  set r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr_pos
  obtain ⟨R₀, hR₀⟩ := L.isCompact.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_sub : (L : Set E) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set M : ℝ := (R / r') * g 0
  have hslope_anti : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      (g t₂ - g 0) / t₂ ≤ (g t₁ - g 0) / t₁ := by
    intro t₁ t₂ ht₁ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    have ht₂ : 0 < t₂ := ht₁.trans hlt
    set θ : ℝ := t₁ / t₂
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one ht₂).mpr hlt.le
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hcomb := hconc.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show t₂ ∈ Ici 0 from ht₂.le) h1θ hθ0 (sub_add_cancel 1 θ)
    have harg : (1 - θ) • (0 : ℝ) + θ • t₂ = t₁ := by
      simp only [smul_eq_mul, mul_zero, zero_add, θ]
      exact div_mul_cancel₀ t₁ ht₂.ne'
    rw [harg] at hcomb
    simp only [smul_eq_mul] at hcomb
    have hdiff : θ * (g t₂ - g 0) ≤ g t₁ - g 0 := by linarith
    have hmul : (g t₂ - g 0) / t₂ * t₁ ≤ g t₁ - g 0 := by
      calc
        (g t₂ - g 0) / t₂ * t₁ = (t₁ / t₂) * (g t₂ - g 0) := by ring
        _ ≤ g t₁ - g 0 := hdiff
    exact (le_div_iff₀ ht₁).mpr hmul
  have hslope_nonneg : ∀ {t : ℝ}, 0 < t → 0 ≤ (g t - g 0) / t := by
    intro t ht
    have hge := volume_real_rpow_add_mul_le_volume_real_add_smul_rpow K L ht.le
    have hgt : g 0 ≤ g t := by
      have h0 : 0 ≤ t * volume.real (L : Set E) ^ (d : ℝ)⁻¹ :=
        mul_nonneg ht.le (Real.rpow_nonneg measureReal_nonneg _)
      linarith [hg0 ▸ hge]
    exact div_nonneg (sub_nonneg.mpr hgt) ht.le
  have hslope_le : ∀ {t : ℝ}, 0 < t → (g t - g 0) / t ≤ M := by
    intro t ht
    set α : ℝ := t * R / r'
    have hα : 0 ≤ α := by positivity
    have hsub : (K : Set E) + t • (L : Set E) ⊆ (-(α • x₀)) +ᵥ (1 + α) • (K : Set E) := by
      rintro _ ⟨x, hxK, _, ⟨y, hyL, rfl⟩, rfl⟩
      have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hL_sub hyL
      set z : E := x₀ + (r' / R) • y
      have hzK : z ∈ (K : Set E) := hball_sub (by
        rw [mem_closedBall, dist_eq_norm]
        have hsub_eq : z - x₀ = (r' / R) • y := by simp [z]
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr' hR_pos)]
        calc
          (r' / R) * ‖y‖ ≤ (r' / R) * R := by gcongr
          _ = r' := div_mul_cancel₀ r' hR_pos.ne')
      have h1α : 0 < 1 + α := by linarith
      set w : E := (1 + α)⁻¹ • x + (α / (1 + α)) • z
      have hwK : w ∈ (K : Set E) :=
        K.convex hxK hzK (by positivity) (by positivity) (by field_simp [h1α.ne'])
      refine ⟨(1 + α) • w, ⟨w, hwK, rfl⟩, ?_⟩
      have hcoef : α * (r' / R) = t := by
        dsimp only [α]
        field_simp [hr'.ne', hR_pos.ne']
      have hw_mul : (1 + α) • w = x + α • z := by
        dsimp only [w]
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1α.ne', one_smul,
          mul_div_cancel₀ _ h1α.ne']
      dsimp only
      rw [vadd_eq_add, hw_mul]
      dsimp only [z]
      rw [smul_add, smul_smul, hcoef]
      abel
    have hvol_le : volume ((K : Set E) + t • (L : Set E)) ≤
        ENNReal.ofReal ((1 + α) ^ d) * volume (K : Set E) := by
      calc
        volume ((K : Set E) + t • (L : Set E))
          ≤ volume ((-(α • x₀)) +ᵥ (1 + α) • (K : Set E)) := measure_mono hsub
        _ = volume ((1 + α) • (K : Set E)) := measure_vadd _ _ _
        _ = ENNReal.ofReal ((1 + α) ^ d) * volume (K : Set E) :=
            Measure.addHaar_smul_of_nonneg volume (by linarith) (K : Set E)
    have hreal_le : volume.real ((K : Set E) + t • (L : Set E)) ≤
        (1 + α) ^ d * volume.real (K : Set E) := by
      have hfin : ENNReal.ofReal ((1 + α) ^ d) * volume (K : Set E) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.isCompact.measure_lt_top.ne
      have h := ENNReal.toReal_mono hfin hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) d)] at h
      exact h
    have hgt_le : g t ≤ (1 + α) * g 0 := by
      calc
        g t ≤ ((1 + α) ^ d * volume.real (K : Set E)) ^ (d : ℝ)⁻¹ :=
          Real.rpow_le_rpow measureReal_nonneg hreal_le (by positivity)
        _ = ((1 + α) ^ d) ^ (d : ℝ)⁻¹ * volume.real (K : Set E) ^ (d : ℝ)⁻¹ :=
          Real.mul_rpow (pow_nonneg (by linarith) d) measureReal_nonneg
        _ = (1 + α) * g 0 := by
          rw [hg0, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            mul_inv_cancel₀ hd_rpos.ne', Real.rpow_one]
    rw [div_le_iff₀ ht]
    have hmul : α * g 0 = M * t := by dsimp only [α, M]; ring
    linarith
  set S : Set ℝ := (fun t => (g t - g 0) / t) '' Ioi (0 : ℝ)
  have hSne : S.Nonempty := ⟨(g 1 - g 0) / 1, 1, one_pos, rfl⟩
  have hSbdd : BddAbove S := ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hslope_le ht⟩
  set D : ℝ := sSup S
  have hD_nonneg : 0 ≤ D :=
    (hslope_nonneg one_pos).trans (le_csSup hSbdd ⟨1, one_pos, rfl⟩)
  refine ⟨D, hD_nonneg, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff_set : Ioi (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext t; simp
  rw [hdiff_set, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y, ⟨δ, hδ, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self D hε)
  refine ⟨δ, hδ, fun t ht htdist => ?_⟩
  have ht_pos : 0 < t := ht
  have ht_lt : t < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htdist
    exact htdist
  have h1 : (g δ - g 0) / δ ≤ (g t - g 0) / t := hslope_anti ht_pos ht_lt.le
  have h2 : (g t - g 0) / t ≤ D := le_csSup hSbdd ⟨t, ht_pos, rfl⟩
  have hsl : slope g 0 t = (g t - g 0) / t := by simp [slope_def_field]
  rw [hsl, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Genuine right limit for `minkowskiFirstDiff`:**
for convex bodies `K, L` with `volume K ≠ 0` in positive dimension, the outer difference quotient
`(volume (K + t • L) - volume K) / t` converges (not merely in `liminf`) to the finite value
`minkowskiFirstDiff K L` as `t → 0⁺`, which is also the genuine right derivative of
`t ↦ volume.real (K + t • L)` at `0`. -/
theorem hasDerivWithinAt_volume_real_add_smul [Nontrivial E]
    (K L : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((K : Set E) + t • (L : Set E)))
      (minkowskiFirstDiff (K : Set E) (L : Set E)).toReal (Ioi 0) 0 ∧
    minkowskiFirstDiff (K : Set E) (L : Set E) ≠ ⊤ ∧
    Tendsto (fun t : ℝ => (volume ((K : Set E) + t • (L : Set E)) - volume (K : Set E)) /
        ENNReal.ofReal t)
      (𝓝[>] (0 : ℝ)) (𝓝 (minkowskiFirstDiff (K : Set E) (L : Set E))) := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
  set g : ℝ → ℝ := fun t =>
    volume.real ((K : Set E) + t • (L : Set E)) ^ (d : ℝ)⁻¹
  obtain ⟨D, hD_nn, hD⟩ := exists_hasDerivWithinAt_volume_real_add_smul_rpow K L hK
  have hpow : HasDerivWithinAt (fun t : ℝ => g t ^ d) ((d : ℝ) * g 0 ^ (d - 1) * D) (Ioi 0) 0 := by
    have h := hD.fun_pow d
    simpa only [mul_assoc] using h
  have hcongr : ∀ t : ℝ, 0 ≤ t → g t ^ d = volume.real ((K : Set E) + t • (L : Set E)) :=
    fun _ _ => Real.rpow_inv_natCast_pow measureReal_nonneg hd_ne
  set S : ℝ := (d : ℝ) * g 0 ^ (d - 1) * D
  have hS_nn : 0 ≤ S := by
    have hg0_nn : 0 ≤ g 0 := Real.rpow_nonneg measureReal_nonneg _
    positivity
  have hf_deriv : HasDerivWithinAt (fun t : ℝ => volume.real ((K : Set E) + t • (L : Set E)))
      S (Ioi 0) 0 :=
    hpow.congr (fun t ht => (hcongr t ht.le).symm) (hcongr 0 le_rfl).symm
  have htend_real : Tendsto (fun t : ℝ =>
      (volume.real ((K : Set E) + t • (L : Set E)) - volume.real (K : Set E)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 S) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hf_deriv
    have hdiff_set : Ioi (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by ext t; simp
    rw [hdiff_set] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
    simp [slope_def_field, zero_smul_set L.nonempty]
  have htend_enn : Tendsto (fun t : ℝ =>
      (volume ((K : Set E) + t • (L : Set E)) - volume (K : Set E)) / ENNReal.ofReal t)
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal S)) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto S).comp htend_real
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hKt_fin : volume ((K : Set E) + t • (L : Set E)) ≠ ⊤ :=
      (K.isCompact.add (L.isCompact.smul t)).measure_lt_top.ne
    have hK_fin : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_sub _ measureReal_nonneg,
      ofReal_measureReal hKt_fin, ofReal_measureReal hK_fin]
  have hlim_eq : minkowskiFirstDiff (K : Set E) (L : Set E) = ENNReal.ofReal S :=
    htend_enn.liminf_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hlim_eq, ENNReal.toReal_ofReal hS_nn]
    exact hf_deriv
  · rw [hlim_eq]
    exact ENNReal.ofReal_ne_top
  · rwa [hlim_eq]

/-- For a convex body `K` of positive volume, `minkowskiSurfaceArea K` is finite, equals the
genuine right limit of `(volume (K + t • B₁) - volume K) / t` as `t → 0⁺`, and equals the right
derivative of `t ↦ volume.real (K + t • B₁)` at `0`. -/
theorem hasDerivWithinAt_volume_real_add_smul_closedBall [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((K : Set E) + t • closedBall (0 : E) 1))
      (minkowskiSurfaceArea (K : Set E)).toReal (Ioi 0) 0 ∧
    minkowskiSurfaceArea (K : Set E) ≠ ⊤ ∧
    Tendsto (fun t : ℝ => (volume ((K : Set E) + t • closedBall (0 : E) 1) - volume (K : Set E)) /
        ENNReal.ofReal t)
      (𝓝[>] (0 : ℝ)) (𝓝 (minkowskiSurfaceArea (K : Set E))) := by
  let B : ConvexBody E := ⟨closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
    nonempty_closedBall.2 zero_le_one⟩
  exact hasDerivWithinAt_volume_real_add_smul K B hK

end ParallelVolumeRightDerivative

end

end ConvexGeom
