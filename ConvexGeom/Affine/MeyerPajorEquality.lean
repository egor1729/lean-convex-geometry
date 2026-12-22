/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.MeyerPajor

import ConvexGeom.Volume.BrunnMinkowskiEquality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Equality Case in the Meyer–Pajor Inequality

This module characterizes equality in the Meyer–Pajor Steiner symmetrization inequality
`ConvexGeom.santaloMahlerVolume_le_bodySteinerSymmDir`: if `𝒫*(K) = 𝒫*(S_u K)` for a convex
body `K` with nonempty interior and unit vector `u`, then for an appropriate shift `K₀` of `K`,
every pair of opposite polar slices `sliceP t` and `sliceP (-t)` are translates of `sliceQ t`.

## Main statements

* `ConvexGeom.eq_of_subset_of_volume_eq`: two compact convex sets `A ⊆ B` of equal positive
  volume are equal.
* `ConvexGeom.exists_polar_slices_translate_of_santaloMahlerVolume_eq_bodySteinerSymmDir`:
  slice-translation characterization of equality in Meyer–Pajor.
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

section MeyerPajorEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Strict equality case of `one_le_two_mul_rpow_self`: for `lam ∈ (0, 1)`,
`2 * (lam ^ lam * (1 - lam) ^ (1 - lam)) = 1` implies `lam = 1 / 2`. -/
private lemma eq_half_of_two_mul_rpow_self_eq_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (heq : 2 * (lam ^ lam * (1 - lam) ^ (1 - lam)) = 1) : lam = 1 / 2 := by
  by_contra hne
  have h1lam : 0 < 1 - lam := sub_pos.mpr h1
  have h2lam_pos : 0 < 2 * lam := by positivity
  have h21lam_pos : 0 < 2 * (1 - lam) := by positivity
  have h2lam_ne : (2 * lam)⁻¹ ≠ 1 := fun h => hne (by
    have := congrArg Inv.inv h; rw [inv_inv, inv_one] at this; linarith)
  have hlt1 : Real.log (2 * lam)⁻¹ < (2 * lam)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr h2lam_pos) h2lam_ne
  have hle2 : Real.log (2 * (1 - lam))⁻¹ ≤ (2 * (1 - lam))⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h21lam_pos)
  rw [Real.log_inv] at hlt1 hle2
  have h1' : lam * (1 - (2 * lam)⁻¹) < lam * Real.log (2 * lam) :=
    mul_lt_mul_of_pos_left (by linarith) h0
  have h2' : (1 - lam) * (1 - (2 * (1 - lam))⁻¹) ≤ (1 - lam) * Real.log (2 * (1 - lam)) :=
    mul_le_mul_of_nonneg_left (by linarith) h1lam.le
  have hlhs : lam * (1 - (2 * lam)⁻¹) + (1 - lam) * (1 - (2 * (1 - lam))⁻¹) = 0 := by
    field_simp [h0.ne', h1lam.ne']; ring
  have hrhs : lam * Real.log (2 * lam) + (1 - lam) * Real.log (2 * (1 - lam)) =
      Real.log (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) := by
    rw [Real.log_mul two_ne_zero (mul_pos (Real.rpow_pos_of_pos h0 _)
        (Real.rpow_pos_of_pos h1lam _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos h1lam _).ne',
      Real.log_rpow h0, Real.log_rpow h1lam, Real.log_mul two_ne_zero h0.ne',
      Real.log_mul two_ne_zero h1lam.ne']
    ring
  rw [heq, Real.log_one] at hrhs
  linarith

/-- If two compact convex sets `A ⊆ B` in `E` satisfy `0 < volume A` and `volume A = volume B`,
then `A = B`. -/
lemma eq_of_subset_of_volume_eq {A B : Set E}
    (hA : Convex ℝ A) (hAc : IsCompact A) (hA0 : volume A ≠ 0)
    (hB : Convex ℝ B) (hsub : A ⊆ B) (heq : volume A = volume B) :
    A = B := by
  refine Subset.antisymm hsub fun x hxB => ?_
  by_contra hxA
  obtain ⟨δ, hδ_pos, hballx⟩ :=
    Metric.isOpen_iff.mp hAc.isClosed.isOpen_compl x hxA
  have hA_int_ne : (interior A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hfr : A = frontier A := by rw [frontier, hAc.isClosed.closure_eq, hemp, sdiff_empty]
    exact hA0 (hfr ▸ hA.addHaar_frontier volume)
  obtain ⟨y, hy⟩ := hA_int_ne
  obtain ⟨r, hr_pos, hbally⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  set D : ℝ := dist y x + r + 1
  have hD_pos : 0 < D := by positivity
  set α : ℝ := min (1 / 2) (δ / (4 * D))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set c : E := α • y + (1 - α) • x
  have hball_sub_B : ball c (α * r) ⊆ B := by
    intro z hz
    let w : E := α⁻¹ • (z - (1 - α) • x)
    have hw : w ∈ ball y r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hdiff : w - y = α⁻¹ • (z - c) := by
        dsimp only [w, c]
        rw [smul_sub, smul_sub, smul_add, smul_smul α⁻¹ α, inv_mul_cancel₀ hα_pos.ne', one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos),
        inv_mul_lt_iff₀ hα_pos]
      exact hz
    have hzw : z = α • w + (1 - α) • x := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, sub_add_cancel]
    rw [hzw]
    exact hB (hsub (hbally hw)) hxB hα_pos.le (sub_nonneg.mpr hα_lt1.le) (by ring)
  have hball_disj : Disjoint (ball c (α * r)) A := by
    rw [Set.disjoint_left]
    intro z hz hzA
    have hzx : dist z x < δ := by
      have h1 : dist z c < α * r := mem_ball.mp hz
      have h2 : dist c x = α * dist y x := by
        rw [dist_eq_norm, dist_eq_norm]
        have : c - x = α • (y - x) := by dsimp only [c]; module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      have hα_le : α ≤ δ / (4 * D) := min_le_right _ _
      have hprod : α * D ≤ δ / 4 := by
        have := (le_div_iff₀ (by positivity)).mp hα_le
        linarith
      calc
        dist z x ≤ dist z c + dist c x := dist_triangle z c x
        _ < α * r + α * dist y x := by linarith
        _ = α * (dist y x + r) := by ring
        _ ≤ α * D := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hα_pos.le
        _ ≤ δ / 4 := hprod
        _ < δ := by linarith
    exact hballx (mem_ball.mpr hzx) hzA
  have hpos : 0 < volume (ball c (α * r)) :=
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (mul_pos hα_pos hr_pos)⟩
  have hle : volume A + volume (ball c (α * r)) ≤ volume B := by
    rw [← measure_union hball_disj.symm isOpen_ball.measurableSet]
    exact measure_mono (union_subset hsub hball_sub_B)
  have hAfin : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  rw [heq] at hle
  have h0 : volume (ball c (α * r)) = 0 := by
    have hle' : volume B + volume (ball c (α * r)) ≤ volume B + 0 := by simpa using hle
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left (heq ▸ hAfin)).mp hle')
  exact hpos.ne' h0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: the origin lies in the interior of the orthogonal-split image of the polar body of a
convex body. -/
private lemma zero_mem_interior_orthoSplit_polarBody {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E) :
    ((0 : ℝ), (0 : orthoHyperplane u)) ∈ interior (orthoSplitProd hu '' polarBody (K : Set E)) := by
  have h0pol : (0 : E) ∈ interior (polarBody (K : Set E)) :=
    zero_mem_interior_polarBody_of_isBounded K.isBounded
  have h1 : (orthoSplitHomeomorph hu) '' polarBody (K : Set E) =
      orthoSplitProd hu '' polarBody (K : Set E) := by
    have hf : (orthoSplitHomeomorph hu : E → ℝ × orthoHyperplane u) = orthoSplitProd hu :=
      funext (orthoSplitHomeomorph_coe hu)
    rw [hf]
  rw [← h1, ← (orthoSplitHomeomorph hu).image_interior]
  exact ⟨0, h0pol, by rw [orthoSplitHomeomorph_coe, map_zero]; rfl⟩

/-- Helper: balanced half-space volumes of `polarBody K₀` transfer to `P = Φ '' polarBody K₀`
and express `volume (polarBody K₀)` as twice the positive half-space volume of `P`. -/
private lemma volume_polarBody_eq_two_mul_pos_halfspace {u : E} (hu : ‖u‖ = 1)
    {K₀ : ConvexBody E} (h0K₀ : (0 : E) ∈ interior (K₀ : Set E))
    (hbal : volume.real (polarBody (K₀ : Set E) ∩ {x : E | 0 < ⟪x, u⟫}) =
      volume.real (polarBody (K₀ : Set E) ∩ {x : E | ⟪x, u⟫ < 0})) :
    let P := orthoSplitProd hu '' polarBody (K₀ : Set E)
    volume (P ∩ {p : ℝ × orthoHyperplane u | 0 < p.1}) =
      volume (P ∩ {p : ℝ × orthoHyperplane u | p.1 < 0}) ∧
    volume (polarBody (K₀ : Set E)) =
      2 * volume (P ∩ {p : ℝ × orthoHyperplane u | 0 < p.1}) := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  let P : Set (ℝ × H) := Φ '' polarBody (K₀ : Set E)
  have hPc : IsCompact P :=
    (isCompact_polarBody_of_zero_mem_interior h0K₀).image (continuous_orthoSplitProd hu)
  have hmp : MeasurePreserving Φ volume volume := measurePreserving_orthoSplitProd hu
  have hbal_P : volume (P ∩ {p : ℝ × H | 0 < p.1}) = volume (P ∩ {p : ℝ × H | p.1 < 0}) := by
    have hpre_pos : Φ ⁻¹' (P ∩ {p : ℝ × H | 0 < p.1}) =
        polarBody (K₀ : Set E) ∩ {x : E | 0 < ⟪x, u⟫} := by
      ext x
      simp only [P, mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hx⟩
        have h1 : y = x := Φ.injective hyx
        exact ⟨h1 ▸ hy, by dsimp only [Φ] at hx; rwa [orthoSplitProd_apply hu x] at hx⟩
      · rintro ⟨hx, hxu⟩
        exact ⟨⟨x, hx, rfl⟩, by dsimp only [Φ]; rwa [orthoSplitProd_apply hu x]⟩
    have hpre_neg : Φ ⁻¹' (P ∩ {p : ℝ × H | p.1 < 0}) =
        polarBody (K₀ : Set E) ∩ {x : E | ⟪x, u⟫ < 0} := by
      ext x
      simp only [P, mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hx⟩
        have h1 : y = x := Φ.injective hyx
        exact ⟨h1 ▸ hy, by dsimp only [Φ] at hx; rwa [orthoSplitProd_apply hu x] at hx⟩
      · rintro ⟨hx, hxu⟩
        exact ⟨⟨x, hx, rfl⟩, by dsimp only [Φ]; rwa [orthoSplitProd_apply hu x]⟩
    rw [← hmp.measure_preimage
        (hPc.isClosed.measurableSet.inter
          (isOpen_lt continuous_const continuous_fst).measurableSet).nullMeasurableSet,
      ← hmp.measure_preimage
        (hPc.isClosed.measurableSet.inter
          (isOpen_lt continuous_fst continuous_const).measurableSet).nullMeasurableSet,
      hpre_pos, hpre_neg]
    have hpol_fin : volume (polarBody (K₀ : Set E)) ≠ ⊤ :=
      (isCompact_polarBody_of_zero_mem_interior h0K₀).measure_lt_top.ne
    have hfin1 : volume (polarBody (K₀ : Set E) ∩ {x : E | 0 < ⟪x, u⟫}) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hpol_fin.lt_top).ne
    have hfin2 : volume (polarBody (K₀ : Set E) ∩ {x : E | ⟪x, u⟫ < 0}) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hpol_fin.lt_top).ne
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (by simpa only [Measure.real] using hbal)
  refine ⟨hbal_P, ?_⟩
  have hzero_slice : volume (P ∩ {p : ℝ × H | p.1 = 0}) = 0 := by
    have hsub0 : P ∩ {p : ℝ × H | p.1 = 0} ⊆ ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set H) :=
      fun p hp => ⟨hp.2, trivial⟩
    refine measure_mono_null hsub0 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hunion : P = (P ∩ {p : ℝ × H | 0 < p.1}) ∪ (P ∩ {p : ℝ × H | p.1 < 0}) ∪
      (P ∩ {p : ℝ × H | p.1 = 0}) := by
    ext p; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 0 with hlt | heq0 | hgt
      · exact Or.inl (Or.inr ⟨hp, hlt⟩)
      · exact Or.inr ⟨hp, heq0⟩
      · exact Or.inl (Or.inl ⟨hp, hgt⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hP_vol : volume (polarBody (K₀ : Set E)) = volume P := by
    have hpreP : Φ ⁻¹' P = polarBody (K₀ : Set E) := Set.preimage_image_eq _ Φ.injective
    rw [← hpreP, hmp.measure_preimage hPc.isClosed.measurableSet.nullMeasurableSet]
  have hdrop0 : volume ((P ∩ {p : ℝ × H | 0 < p.1}) ∪ (P ∩ {p : ℝ × H | p.1 < 0}) ∪
      (P ∩ {p : ℝ × H | p.1 = 0})) =
      volume ((P ∩ {p : ℝ × H | 0 < p.1}) ∪ (P ∩ {p : ℝ × H | p.1 < 0})) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [hzero_slice, add_zero]))
      (measure_mono subset_union_left)
  calc
    volume (polarBody (K₀ : Set E)) = volume P := hP_vol
    _ = volume ((P ∩ {p : ℝ × H | 0 < p.1}) ∪ (P ∩ {p : ℝ × H | p.1 < 0})) := by
          conv_lhs => rw [hunion]
          exact hdrop0
    _ = volume (P ∩ {p : ℝ × H | 0 < p.1}) + volume (P ∩ {p : ℝ × H | p.1 < 0}) :=
          measure_union (by
              rw [Set.disjoint_left]; rintro p ⟨_, h1⟩ ⟨_, h2⟩
              dsimp only [mem_ofPred_eq] at h1 h2; linarith)
            (hPc.isClosed.measurableSet.inter
              (isOpen_lt continuous_fst continuous_const).measurableSet)
    _ = 2 * volume (P ∩ {p : ℝ × H | 0 < p.1}) := by rw [← hbal_P, two_mul]

/-- Helper: reflection symmetry of `bodySteinerSymmDir hu K₁` implies that twice the positive
half-space volume of `Φ '' polarBody (S_u K₁)` is at most `volume (polarBody (S_u K₁))`. -/
private lemma two_mul_volume_pos_halfspace_le_polarBody_steinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (K₁ : ConvexBody E)
    (h0S₁ : (0 : E) ∈ interior (bodySteinerSymmDir hu K₁ : Set E)) :
    let KS₁ := bodySteinerSymmDir hu K₁
    let Q := orthoSplitProd hu '' polarBody (KS₁ : Set E)
    2 * volume (Q ∩ {p : ℝ × orthoHyperplane u | 0 < p.1}) ≤ volume (polarBody (KS₁ : Set E)) := by
  let H := orthoHyperplane u
  let Φ := orthoSplitProd hu
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  let Q : Set (ℝ × H) := Φ '' polarBody (KS₁ : Set E)
  have hQc : IsCompact Q :=
    (isCompact_polarBody_of_zero_mem_interior h0S₁).image (continuous_orthoSplitProd hu)
  have hmp : MeasurePreserving Φ volume volume := measurePreserving_orthoSplitProd hu
  let swapH : ℝ × H ≃ₜ ℝ × H := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
  have hmp_neg : MeasurePreserving (swapH : ℝ × H → ℝ × H) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure H))
  have hQ_symm : ∀ p : ℝ × H, p ∈ Q → (-p.1, p.2) ∈ Q := by
    rintro ⟨s, y⟩ ⟨z, hz, hz_eq⟩
    refine ⟨reflectHyperplane hu z, ?_, ?_⟩
    · intro x hx
      have hrefl_mem : reflectHyperplane hu x ∈ (KS₁ : Set E) := by
        have := reflectBody_bodySteinerSymmDir hu K₁
        have h1 : reflectHyperplane hu x ∈ (reflectBody hu KS₁ : Set E) := by
          rw [coe_reflectBody]; exact ⟨x, hx, rfl⟩
        rwa [show KS₁ = bodySteinerSymmDir hu K₁ from rfl, this] at h1
      have hsym_ip : ⟪reflectHyperplane hu z, x⟫ = ⟪z, reflectHyperplane hu x⟫ := by
        rw [reflectHyperplane_apply, reflectHyperplane_apply, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm x u,
          real_inner_comm u x]; ring
      rw [real_inner_comm, hsym_ip, real_inner_comm]
      exact hz (reflectHyperplane hu x) hrefl_mem
    · have h1 := orthoSplitProd_reflectHyperplane hu z
      rw [hz_eq] at h1; exact h1
  have hpre_neg : swapH ⁻¹' (Q ∩ {p : ℝ × H | 0 < p.1}) = Q ∩ {p : ℝ × H | p.1 < 0} := by
    ext ⟨s, y⟩
    simp only [swapH, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    change ((-s, y) ∈ Q ∧ 0 < -s) ↔ ((s, y) ∈ Q ∧ s < 0)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by simpa using hQ_symm (-s, y) h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨hQ_symm (s, y) h1, by linarith⟩
  have hQ_neg_eq : volume (Q ∩ {p : ℝ × H | p.1 < 0}) = volume (Q ∩ {p : ℝ × H | 0 < p.1}) := by
    rw [← hpre_neg, hmp_neg.measure_preimage
      (hQc.isClosed.measurableSet.inter
        (isOpen_lt continuous_const continuous_fst).measurableSet).nullMeasurableSet]
  have hpreQ : Φ ⁻¹' Q = polarBody (KS₁ : Set E) := Set.preimage_image_eq _ Φ.injective
  calc
    2 * volume (Q ∩ {p : ℝ × H | 0 < p.1})
      = volume (Q ∩ {p : ℝ × H | 0 < p.1}) + volume (Q ∩ {p : ℝ × H | p.1 < 0}) := by
          rw [hQ_neg_eq, two_mul]
    _ = volume ((Q ∩ {p : ℝ × H | 0 < p.1}) ∪ (Q ∩ {p : ℝ × H | p.1 < 0})) :=
          (measure_union (by
              rw [Set.disjoint_left]; rintro p ⟨_, h1⟩ ⟨_, h2⟩
              dsimp only [mem_ofPred_eq] at h1 h2; linarith)
            (hQc.isClosed.measurableSet.inter
              (isOpen_lt continuous_fst continuous_const).measurableSet)).symm
    _ ≤ volume Q := measure_mono (union_subset inter_subset_left inter_subset_left)
    _ = volume (polarBody (KS₁ : Set E)) := by
          rw [← hpreQ, hmp.measure_preimage hQc.isClosed.measurableSet.nullMeasurableSet]

/-- Helper: if a strictly increasing `C¹` transport `τ : (0, V2) → (0, M_Q)` satisfies
`1 ≤ τ'(r) * h(τ(r))` pointwise, `τ'(r) * h(τ(r)) - 1` is continuous on `(0, V2)`, and
`∫_{0}^{∞} h ≤ V2`, then the integral equals `V2` and `τ'(r) * h(τ(r)) = 1` for all
`r ∈ (0, V2)`. -/
private lemma harmonicTransport_pointwise_eq_one {V2 M_Q : ℝ} {h τ τ' : ℝ → ℝ}
    (hτ_deriv : ∀ r ∈ Ioo 0 V2, HasDerivAt τ (τ' r) r)
    (hτ'_pos : ∀ r ∈ Ioo 0 V2, 0 < τ' r)
    (hτ_mono : StrictMonoOn τ (Ioo 0 V2))
    (hτ_mem_Ioo : ∀ r ∈ Ioo 0 V2, τ r ∈ Ioo 0 M_Q)
    (hkey_pt : ∀ r ∈ Ioo 0 V2, 1 ≤ τ' r * h (τ r))
    (hcont_diff : ContinuousOn (fun r => τ' r * h (τ r) - 1) (Ioo 0 V2))
    (hle : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) ≤ ENNReal.ofReal V2) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) = ENNReal.ofReal V2 ∧
      ∀ r ∈ Ioo 0 V2, τ' r * h (τ r) = 1 := by
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r hr => (hτ_deriv r hr).hasDerivWithinAt) hτ_mono.injOn
    (fun t => ENNReal.ofReal (h t))
  have himg_sub : τ '' Ioo 0 V2 ⊆ Ioi (0 : ℝ) := fun _ ⟨r, hr, hEq⟩ =>
    hEq ▸ (hτ_mem_Ioo r hr).1
  have hstep1 : ENNReal.ofReal V2 ≤ ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r)) := calc
    ENNReal.ofReal V2 = ∫⁻ _ in Ioo 0 V2, (1 : ℝ≥0∞) := by
      rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
    _ ≤ ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r)) :=
      setLIntegral_mono' measurableSet_Ioo fun r hr =>
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hkey_pt r hr)
  have hstep2 : ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) := calc
    ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r))
      = ∫⁻ r in Ioo 0 V2, ENNReal.ofReal |τ' r| * ENNReal.ofReal (h (τ r)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [abs_of_pos (hτ'_pos r hr), ENNReal.ofReal_mul (hτ'_pos r hr).le]
    _ = ∫⁻ t in τ '' Ioo 0 V2, ENNReal.ofReal (h t) := hcov.symm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) := lintegral_mono_set himg_sub
  have hhalf_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) = ENNReal.ofReal V2 :=
    le_antisymm hle (hstep1.trans hstep2)
  have hlint_eq : ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r)) = ENNReal.ofReal V2 :=
    le_antisymm (hstep2.trans hle) hstep1
  refine ⟨hhalf_eq, ?_⟩
  have hdiff_zero : ∫⁻ r in Ioo 0 V2, ENNReal.ofReal (τ' r * h (τ r) - 1) = 0 := by
    have hadd : ∫⁻ r in Ioo 0 V2, (1 + ENNReal.ofReal (τ' r * h (τ r) - 1)) =
        ENNReal.ofReal V2 := by
      rw [← hlint_eq]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (hkey_pt r hr))]
      ring_nf
    rw [lintegral_add_left measurable_const, setLIntegral_one, Real.volume_Ioo, sub_zero] at hadd
    have hfin : ENNReal.ofReal V2 ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.add_right_inj hfin).mp (by simpa using hadd)
  intro r hr
  by_contra hne
  have hpos : 0 < τ' r * h (τ r) - 1 :=
    lt_of_le_of_ne (sub_nonneg.mpr (hkey_pt r hr)) (Ne.symm (sub_ne_zero.mpr hne))
  have hopen : IsOpen ((Ioo 0 V2) ∩ {x | 0 < τ' x * h (τ x) - 1}) :=
    hcont_diff.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hmeas_pos : 0 < volume ((Ioo 0 V2) ∩ {x | 0 < τ' x * h (τ x) - 1}) :=
    hopen.measure_pos volume ⟨r, hr, hpos⟩
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo 0 V2)), ENNReal.ofReal (τ' x * h (τ x) - 1) = 0 :=
    (lintegral_eq_zero_iff' (hcont_diff.aemeasurable measurableSet_Ioo).ennreal_ofReal |>.mp
      hdiff_zero)
  have hnull : volume ((Ioo 0 V2) ∩ {x | 0 < τ' x * h (τ x) - 1}) = 0 := by
    have h1 := ae_restrict_iff' measurableSet_Ioo |>.mp hae
    rw [ae_iff] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨hx.1, (ENNReal.ofReal_pos.mpr hx.2).ne'⟩
  exact hmeas_pos.ne' hnull

/-- Helper: algebraic equality case for the harmonic transport integrand. If
`f1 ^ lam * g2 ^ (1 - lam) ≤ h_val` with `lam = s2 / (s1 + s2)` and
`2 * (lam ^ 2 * f1⁻¹ + (1 - lam) ^ 2 * g2⁻¹) * h_val = 1`, then `s1 = s2` and
`f1 = g2 = h_val`. -/
private lemma eq_of_harmonicTransport_eq_one {s1 s2 f1 g2 h_val : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hf1 : 0 < f1) (hg2 : 0 < g2)
    (hbm : f1 ^ (s2 / (s1 + s2)) * g2 ^ (1 - s2 / (s1 + s2)) ≤ h_val)
    (heq : 2 * ((s2 / (s1 + s2)) ^ 2 * f1⁻¹ + (s1 / (s1 + s2)) ^ 2 * g2⁻¹) * h_val = 1) :
    s1 = s2 ∧ f1 = h_val ∧ g2 = h_val := by
  have hsum : 0 < s1 + s2 := add_pos hs1 hs2
  set lam : ℝ := s2 / (s1 + s2)
  have hlam0 : 0 < lam := div_pos hs2 hsum
  have hlam1 : lam < 1 := (div_lt_one hsum).mpr (by linarith)
  have h1lam : 1 - lam = s1 / (s1 + s2) := by dsimp only [lam]; field_simp [hsum.ne']; ring
  set dτ : ℝ := 2 * ((s2 / (s1 + s2)) ^ 2 * f1⁻¹ + (s1 / (s1 + s2)) ^ 2 * g2⁻¹)
  have hdτ_pos : 0 < dτ := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted hlam0.le (sub_pos.mpr hlam1).le
    (by positivity : (0 : ℝ) ≤ lam * f1⁻¹)
    (by positivity : (0 : ℝ) ≤ (1 - lam) * g2⁻¹) (by ring)
  rw [Real.mul_rpow hlam0.le (inv_nonneg.mpr hf1.le),
    Real.mul_rpow (sub_pos.mpr hlam1).le (inv_nonneg.mpr hg2.le),
    Real.inv_rpow hf1.le, Real.inv_rpow hg2.le] at hgm
  have htau_eq : dτ = 2 * (lam * (lam * f1⁻¹) + (1 - lam) * ((1 - lam) * g2⁻¹)) := by
    dsimp only [dτ]; rw [← h1lam]; ring
  have h2lam := one_le_two_mul_rpow_self hlam0 hlam1
  have hprod_pos : 0 < f1 ^ lam * g2 ^ (1 - lam) := by positivity
  have hinv_pos : 0 < (f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹ := by positivity
  have hchain1 : (f1 ^ lam * g2 ^ (1 - lam))⁻¹ ≤
      (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) *
        ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹) := by
    rw [mul_inv]; exact le_mul_of_one_le_left hinv_pos.le h2lam
  have hchain2 : (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) *
        ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹) ≤ dτ := by
    rw [htau_eq]
    calc
      _ = 2 * ((lam ^ lam * (f1 ^ lam)⁻¹) *
            ((1 - lam) ^ (1 - lam) * (g2 ^ (1 - lam))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgm (by norm_num)
  have hderiv_eq : dτ = (f1 ^ lam * g2 ^ (1 - lam))⁻¹ := by
    have hge1 : (f1 ^ lam * g2 ^ (1 - lam))⁻¹ ≤ dτ := hchain1.trans hchain2
    have hle1 : dτ ≤ (f1 ^ lam * g2 ^ (1 - lam))⁻¹ := by
      have h1 : dτ * (f1 ^ lam * g2 ^ (1 - lam)) ≤ 1 := calc
        dτ * (f1 ^ lam * g2 ^ (1 - lam))
          ≤ dτ * h_val := mul_le_mul_of_nonneg_left hbm hdτ_pos.le
        _ = 1 := heq
      rw [inv_eq_one_div, le_div_iff₀ hprod_pos]; exact h1
    exact le_antisymm hle1 hge1
  have h2lam_eq : 2 * (lam ^ lam * (1 - lam) ^ (1 - lam)) = 1 := by
    have hle : (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) *
        ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹) ≤
        1 * ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹) := calc
      (2 * (lam ^ lam * (1 - lam) ^ (1 - lam))) * ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹)
        ≤ dτ := hchain2
      _ = 1 * ((f1 ^ lam)⁻¹ * (g2 ^ (1 - lam))⁻¹) := by rw [one_mul, hderiv_eq, mul_inv]
    exact le_antisymm (le_of_mul_le_mul_right hle hinv_pos) h2lam
  have hlam_half : lam = 1 / 2 := eq_half_of_two_mul_rpow_self_eq_one hlam0 hlam1 h2lam_eq
  have hs12 : s1 = s2 := by
    dsimp only [lam] at hlam_half
    have := (div_eq_iff hsum.ne').mp hlam_half
    linarith
  have hbm_eq : f1 ^ (1 / 2 : ℝ) * g2 ^ (1 / 2 : ℝ) = h_val := by
    have h1 : (f1 ^ lam * g2 ^ (1 - lam))⁻¹ * h_val = 1 := by rw [← hderiv_eq, heq]
    have h2 : h_val = f1 ^ lam * g2 ^ (1 - lam) := by
      have := congrArg (fun x => (f1 ^ lam * g2 ^ (1 - lam)) * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_one] at this
      exact this
    rw [h2, hlam_half]; norm_num
  have hfg_eq : f1 = g2 := by
    have htau_val : dτ = (1 / 2 : ℝ) * (f1⁻¹ + g2⁻¹) := by rw [htau_eq, hlam_half]; ring
    rw [htau_val, hlam_half] at hderiv_eq
    norm_num at hderiv_eq
    have hsq : (Real.sqrt f1⁻¹ - Real.sqrt g2⁻¹) ^ 2 = 0 := by
      have hmul : Real.sqrt f1⁻¹ * Real.sqrt g2⁻¹ = (f1 ^ (1 / 2 : ℝ) * g2 ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow hf1.le,
          Real.inv_rpow hg2.le, mul_inv]
      rw [mul_inv] at hmul
      nlinarith [Real.sq_sqrt (inv_nonneg.mpr hf1.le), Real.sq_sqrt (inv_nonneg.mpr hg2.le)]
    have hsqrt_eq : Real.sqrt f1⁻¹ = Real.sqrt g2⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hinv_eq : f1⁻¹ = g2⁻¹ := by
      have := congrArg (· ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt (inv_nonneg.mpr hf1.le), Real.sq_sqrt (inv_nonneg.mpr hg2.le)] at this
    exact inv_injective hinv_eq
  have hfh_eq : f1 = h_val := by
    rw [← hfg_eq, ← Real.rpow_add hf1] at hbm_eq
    norm_num at hbm_eq
    exact hbm_eq
  exact ⟨hs12, hfh_eq, hfg_eq ▸ hfh_eq⟩

/-- Helper: Brunn–Minkowski equality on opposite compact convex slices forces both slices to be
opposite translates of `sliceQ t`. -/
private lemma slice_translate_of_half_sum_subset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    {P Q : Set (ℝ × H)} (hPc : IsCompact P) (hPconv : Convex ℝ P)
    (hQc : IsCompact Q) (hQconv : Convex ℝ Q) {t : ℝ}
    (hf_pos : 0 < volume.real {y : H | (t, y) ∈ P})
    (hfh : volume.real {y : H | (t, y) ∈ P} = volume.real {y : H | (t, y) ∈ Q})
    (hgh : volume.real {y : H | (-t, y) ∈ P} = volume.real {y : H | (t, y) ∈ Q})
    (hslice_sub : (1 / 2 : ℝ) • {y : H | (t, y) ∈ P} +
      (1 / 2 : ℝ) • {y : H | (-t, y) ∈ P} ⊆ {y : H | (t, y) ∈ Q}) :
    ∃ c : H, c +ᵥ {y : H | (t, y) ∈ P} = {y : H | (t, y) ∈ Q} ∧
      (-c) +ᵥ {y : H | (-t, y) ∈ P} = {y : H | (t, y) ∈ Q} := by
  let sP1 : Set H := {y : H | (t, y) ∈ P}
  let sP2 : Set H := {y : H | (-t, y) ∈ P}
  let sQ : Set H := {y : H | (t, y) ∈ Q}
  have hconv1 : Convex ℝ sP1 := fun y₁ hy₁ y₂ hy₂ a b ha hb hab =>
    hPconv hy₁ hy₂ ha hb hab |> fun hmem => by simpa [sP1, ← add_mul, hab] using hmem
  have hconv2 : Convex ℝ sP2 := fun y₁ hy₁ y₂ hy₂ a b ha hb hab =>
    hPconv hy₁ hy₂ ha hb hab |> fun hmem => by
      have h1 : -(a * t) + -(b * t) = -t := by rw [← neg_add, ← add_mul, hab, one_mul]
      simpa [sP2, h1] using hmem
  have hconvQ : Convex ℝ sQ := fun y₁ hy₁ y₂ hy₂ a b ha hb hab =>
    hQconv hy₁ hy₂ ha hb hab |> fun hmem => by simpa [sQ, ← add_mul, hab] using hmem
  have hvol_pos1 : 0 < volume sP1 := (ENNReal.toReal_pos_iff.mp hf_pos).1
  have hvol_pos2 : 0 < volume sP2 := by
    have hpos_r : 0 < volume.real sP2 := by rw [hgh, ← hfh]; exact hf_pos
    exact (ENNReal.toReal_pos_iff.mp hpos_r).1
  have hvol_eq_12 : volume sP1 = volume sQ ∧ volume sP2 = volume sQ := by
    have hfin1 : volume sP1 ≠ ⊤ := (isCompact_slice hPc t).measure_lt_top.ne
    have hfin2 : volume sP2 ≠ ⊤ := (isCompact_slice hPc (-t)).measure_lt_top.ne
    have hfinQ : volume sQ ≠ ⊤ := (isCompact_slice hQc t).measure_lt_top.ne
    exact ⟨(ENNReal.toReal_eq_toReal_iff' hfin1 hfinQ).mp hfh,
      (ENNReal.toReal_eq_toReal_iff' hfin2 hfinQ).mp hgh⟩
  have hbm_le : volume ((1 - (1 / 2 : ℝ)) • sP1 + (1 / 2 : ℝ) • sP2) ≤
      volume sP1 ^ (1 - (1 / 2 : ℝ)) * volume sP2 ^ (1 / 2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hvol_eq_12.1, hvol_eq_12.2,
      ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    exact measure_mono hslice_sub
  obtain ⟨w, hw⟩ := exists_eq_vadd_of_volume_le hconv1 (isCompact_slice hPc t) hvol_pos1.ne'
    hconv2 (isCompact_slice hPc (-t)) hvol_pos2.ne' (by norm_num) (by norm_num) hbm_le
  let c : H := (1 / 2 : ℝ) • w
  have hmid_eq : (1 / 2 : ℝ) • sP1 + (1 / 2 : ℝ) • sP2 = c +ᵥ sP1 := by
    rw [hw]
    ext y; simp only [Set.mem_add, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b,
        hconv1 ha hb (by norm_num) (by norm_num) (by norm_num), ?_⟩
      dsimp only [c]; module
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(1 / 2 : ℝ) • a, ⟨a, ha, rfl⟩, (1 / 2 : ℝ) • (w + a), ⟨w + a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
      dsimp only [c]; module
  have hc_sub : c +ᵥ sP1 ⊆ sQ := hmid_eq ▸ hslice_sub
  have hc_eq : c +ᵥ sP1 = sQ :=
    eq_of_subset_of_volume_eq (hconv1.vadd c) ((isCompact_slice hPc t).vadd c)
      (by rw [measure_vadd]; exact hvol_pos1.ne') hconvQ hc_sub
      (by rw [measure_vadd, hvol_eq_12.1])
  have hc_neg_eq : (-c) +ᵥ sP2 = sQ := by
    rw [hw, vadd_vadd, show -c + w = c by dsimp only [c]; module, hc_eq]
  exact ⟨c, hc_eq, hc_neg_eq⟩

/-- Helper: if `f` and `h` agree on `(0, M_f)`, `h > 0` on `(0, M_Q)`, and
`∫_{0}^{M_f} f = ∫_{0}^{M_Q} h`, with `M_f ≤ M_Q`, then `M_f = M_Q`. -/
private lemma eq_of_le_of_eq_on_Ioo_of_setIntegral_eq {M_f M_Q CQ : ℝ} {f h : ℝ → ℝ}
    (hMf_pos : 0 < M_f) (hMf_le : M_f ≤ M_Q)
    (hQ_meas : Measurable h) (hQ_bdd : ∀ t, 0 ≤ h t ∧ h t ≤ CQ)
    (hQ_pos : ∀ t ∈ Ioo 0 M_Q, 0 < h t)
    (hcongr : ∀ t ∈ Ioo 0 M_f, h t = f t)
    (htot : ∫ t in Ioo 0 M_Q, h t = ∫ t in Ioo 0 M_f, f t) : M_f = M_Q := by
  refine le_antisymm hMf_le ?_
  by_contra hgt; push Not at hgt
  have hsub_int : ∫ t in Ioo 0 M_f, h t = ∫ t in Ioo 0 M_f, f t :=
    setIntegral_congr_fun measurableSet_Ioo hcongr
  have hQ_int_all : IntegrableOn h (Ioo 0 M_Q) volume :=
    (integrableOn_const (C := CQ) (by simp : volume (Ioo (0 : ℝ) M_Q) ≠ ⊤)).mono'
      hQ_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hQ_bdd t).1]; exact (hQ_bdd t).2)
  have hpos_rem : 0 < ∫ t in Ioo M_f M_Q, h t := by
    have hQ_int_on : IntegrableOn h (Ioo M_f M_Q) volume :=
      hQ_int_all.mono_set (Ioo_subset_Ioo_left hMf_pos.le)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => (hQ_bdd t).1) hQ_int_on).mpr ?_
    have hsub : Ioo M_f M_Q ⊆ Function.support h ∩ Ioo M_f M_Q := fun t ht =>
      ⟨(hQ_pos t ⟨hMf_pos.trans ht.1, ht.2⟩).ne', ht⟩
    exact (isOpen_Ioo.measure_pos volume ⟨(M_f + M_Q) / 2, by linarith, by linarith⟩).trans_le
      (measure_mono hsub)
  have hsplit : (∫ t in Ioo 0 M_f, h t) + (∫ t in Ioo M_f M_Q, h t) ≤
      ∫ t in Ioo 0 M_Q, h t := by
    rw [← setIntegral_union (by rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1])
      measurableSet_Ioo (hQ_int_all.mono_set (Ioo_subset_Ioo_right hgt.le))
      (hQ_int_all.mono_set (Ioo_subset_Ioo_left hMf_pos.le))]
    exact setIntegral_mono_set hQ_int_all (ae_of_all _ fun t => (hQ_bdd t).1)
      (Eventually.of_forall (union_subset (Ioo_subset_Ioo_right hgt.le)
        (Ioo_subset_Ioo_left hMf_pos.le)))
  linarith

/-- Helper: slice properties and half-space volume identity for the reflected set
`Pneg = (fun p => (-p.1, p.2)) '' P` of a balanced compact convex set `P ⊆ ℝ × H`. -/
private lemma neg_slice_posSlice_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    {P : Set (ℝ × H)} (hPc : IsCompact P) (hPconv : Convex ℝ P)
    (h0P : ((0 : ℝ), (0 : H)) ∈ interior P)
    (hbal_P : volume (P ∩ {p : ℝ × H | 0 < p.1}) = volume (P ∩ {p : ℝ × H | p.1 < 0})) :
    let Pneg : Set (ℝ × H) := (fun p : ℝ × H => (-p.1, p.2)) '' P
    let M_g : ℝ := sSup (Prod.fst '' Pneg)
    let g : ℝ → ℝ := fun t => volume.real {y : H | (-t, y) ∈ P}
    0 < M_g ∧ (∀ t ∈ Ioo 0 M_g, 0 < g t) ∧ ContinuousOn g (Ioo 0 M_g) ∧
      IntegrableOn g (Ioo 0 M_g) volume ∧
      ∫ t in Ioo 0 M_g, g t = volume.real (P ∩ {p : ℝ × H | 0 < p.1}) := by
  let Pneg : Set (ℝ × H) := (fun p : ℝ × H => (-p.1, p.2)) '' P
  have hPneg_c : IsCompact Pneg := hPc.image (continuous_fst.neg.prodMk continuous_snd)
  have hPneg_conv : Convex ℝ Pneg :=
    hPconv.linear_image ((-LinearMap.fst ℝ ℝ H).prod (LinearMap.snd ℝ ℝ H))
  have h0Pneg : ((0 : ℝ), (0 : H)) ∈ interior Pneg := by
    let eNeg : (ℝ × H) ≃ₜ (ℝ × H) := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
    have h1 : eNeg '' P = Pneg := rfl
    rw [← h1, ← eNeg.image_interior]
    exact ⟨((0 : ℝ), (0 : H)), h0P, by simp [eNeg]⟩
  obtain ⟨hM_g_pos, ⟨Cg, _, hg_bdd⟩, hg_meas, hg_pos, hg_cont, hg_int⟩ :=
    convex_prod_posSlice_properties (H := H) hPneg_c hPneg_conv h0Pneg
  set M_g : ℝ := sSup (Prod.fst '' Pneg)
  let g : ℝ → ℝ := fun t => volume.real {y : H | (-t, y) ∈ P}
  have hg_eq : ∀ t : ℝ, volume.real {y : H | (t, y) ∈ Pneg} = g t := fun t => by
    congr 1; ext y; simp only [Pneg, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨s, w⟩, hsw, heq⟩ => by
        obtain ⟨hs, rfl⟩ := Prod.mk.inj heq; simpa [← hs] using hsw,
      fun h => ⟨(-t, y), h, by simp⟩⟩
  have hg_int_on : IntegrableOn g (Ioo 0 M_g) volume := by
    have hmeas : Measurable g := by simpa [hg_eq] using hg_meas
    have hbdd : ∀ t, 0 ≤ g t ∧ g t ≤ Cg := fun t => by simpa [hg_eq] using hg_bdd t
    exact (integrableOn_const (C := Cg) (by simp : volume (Ioo (0 : ℝ) M_g) ≠ ⊤)).mono'
      hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hbdd t).1]; exact (hbdd t).2)
  have hVg_eq : ∫ t in Ioo 0 M_g, g t = volume.real (P ∩ {p : ℝ × H | 0 < p.1}) := by
    let swapH : ℝ × H ≃ₜ ℝ × H := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl H)
    have hmp_neg : MeasurePreserving (swapH : ℝ × H → ℝ × H) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (MeasurePreserving.id (volume : Measure H))
    have hpre : swapH ⁻¹' (P ∩ {p : ℝ × H | p.1 < 0}) = Pneg ∩ {p : ℝ × H | 0 < p.1} := by
      ext ⟨s, y⟩
      simp only [swapH, Pneg, mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq]
      change ((-s, y) ∈ P ∧ -s < 0) ↔ ((∃ x ∈ P, (-x.1, x.2) = (s, y)) ∧ 0 < s)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨(-s, y), h1, by simp⟩, by linarith⟩
      · rintro ⟨⟨⟨s', y'⟩, h1, h2⟩, h3⟩
        obtain ⟨hs, rfl⟩ := Prod.mk.inj h2; exact ⟨by simpa [← hs] using h1, by linarith⟩
    have h1 : volume (Pneg ∩ {p : ℝ × H | 0 < p.1}) = volume (P ∩ {p : ℝ × H | p.1 < 0}) := by
      rw [← hpre, hmp_neg.measure_preimage
        (hPc.isClosed.measurableSet.inter
          (isOpen_lt continuous_fst continuous_const).measurableSet).nullMeasurableSet]
    have hg_eq' : (fun t => volume.real {y : H | (t, y) ∈ Pneg}) = g := funext hg_eq
    rw [hg_eq'] at hg_int
    rw [hg_int, Measure.real, Measure.real, h1, hbal_P]
  exact ⟨hM_g_pos, by simpa [hg_eq] using hg_pos, by simpa [hg_eq] using hg_cont, hg_int_on, hVg_eq⟩

/-- Helper: continuity of `r ↦ τ'(r) * h(τ(r)) - 1` on `(0, V2)` for the harmonic transport. -/
private lemma continuousOn_harmonicTransport_integrand {V2 M_f M_g M_Q : ℝ}
    {f g h s₁ s₂ : ℝ → ℝ}
    (hs₁_mem : ∀ r ∈ Ioo 0 V2, s₁ r ∈ Ioo 0 M_f)
    (hs₂_mem : ∀ r ∈ Ioo 0 V2, s₂ r ∈ Ioo 0 M_g)
    (hs₁_deriv : ∀ r ∈ Ioo 0 V2, HasDerivAt s₁ (f (s₁ r))⁻¹ r)
    (hs₂_deriv : ∀ r ∈ Ioo 0 V2, HasDerivAt s₂ (g (s₂ r))⁻¹ r)
    (hf_pos : ∀ t ∈ Ioo 0 M_f, 0 < f t) (hf_cont : ContinuousOn f (Ioo 0 M_f))
    (hg_pos : ∀ t ∈ Ioo 0 M_g, 0 < g t) (hg_cont : ContinuousOn g (Ioo 0 M_g))
    (hQ_cont : ContinuousOn h (Ioo 0 M_Q))
    (hτ_deriv : ∀ r ∈ Ioo 0 V2,
      HasDerivAt (fun r => 2 * s₁ r * s₂ r / (s₁ r + s₂ r))
        (2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
          (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹)) r)
    (hτ_mem_Ioo : ∀ r ∈ Ioo 0 V2, 2 * s₁ r * s₂ r / (s₁ r + s₂ r) ∈ Ioo 0 M_Q) :
    ContinuousOn (fun r =>
      2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
        (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹) *
        h (2 * s₁ r * s₂ r / (s₁ r + s₂ r)) - 1) (Ioo 0 V2) := by
  have hs1_cont : ContinuousOn s₁ (Ioo 0 V2) :=
    fun r hr => (hs₁_deriv r hr).continuousAt.continuousWithinAt
  have hs2_cont : ContinuousOn s₂ (Ioo 0 V2) :=
    fun r hr => (hs₂_deriv r hr).continuousAt.continuousWithinAt
  have hτ_cont : ContinuousOn (fun r => 2 * s₁ r * s₂ r / (s₁ r + s₂ r)) (Ioo 0 V2) :=
    fun r hr => (hτ_deriv r hr).continuousAt.continuousWithinAt
  have hsum_ne : ∀ r ∈ Ioo 0 V2, s₁ r + s₂ r ≠ 0 := fun r hr =>
    (add_pos (hs₁_mem r hr).1 (hs₂_mem r hr).1).ne'
  have hτ'_cont : ContinuousOn (fun r =>
      2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
        (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹)) (Ioo 0 V2) := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact ((hs2_cont.div (hs1_cont.add hs2_cont) hsum_ne).pow 2).mul
        ((hf_cont.comp hs1_cont hs₁_mem).inv₀ fun r hr => (hf_pos _ (hs₁_mem r hr)).ne')
    · exact ((hs1_cont.div (hs1_cont.add hs2_cont) hsum_ne).pow 2).mul
        ((hg_cont.comp hs2_cont hs₂_mem).inv₀ fun r hr => (hg_pos _ (hs₂_mem r hr)).ne')
  exact (hτ'_cont.mul (hQ_cont.comp hτ_cont hτ_mem_Ioo)).sub continuousOn_const

/-- Helper: given compact convex `P, Q ⊆ ℝ × H` containing `0` in their interiors, with `P`
balanced across `p.1 = 0`, `vol(Q ∩ {p.1 > 0}) ≤ vol(P ∩ {p.1 > 0})`, and the harmonic slice
inclusion `λ P(s₁) + (1 - λ) P(-s₂) ⊆ Q(2 s₁ s₂ / (s₁ + s₂))`, every pair of opposite slices
`P(t)` and `P(-t)` for `t ∈ (0, M_Q)` are opposite translates of `Q(t)`. -/
private lemma polar_slices_translate_of_harmonic_subset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    {P Q : Set (ℝ × H)}
    (hPc : IsCompact P) (hPconv : Convex ℝ P) (h0P : ((0 : ℝ), (0 : H)) ∈ interior P)
    (hQc : IsCompact Q) (hQconv : Convex ℝ Q) (h0Q : ((0 : ℝ), (0 : H)) ∈ interior Q)
    (hbal_P : volume (P ∩ {p : ℝ × H | 0 < p.1}) = volume (P ∩ {p : ℝ × H | p.1 < 0}))
    (hQ_le_P : volume (Q ∩ {p : ℝ × H | 0 < p.1}) ≤ volume (P ∩ {p : ℝ × H | 0 < p.1}))
    (hslice_incl : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
      (s₂ / (s₁ + s₂)) • {y : H | (s₁, y) ∈ P} +
        (s₁ / (s₁ + s₂)) • {y : H | (-s₂, y) ∈ P} ⊆
      {y : H | (2 * s₁ * s₂ / (s₁ + s₂), y) ∈ Q}) :
    0 < sSup (Prod.fst '' Q) ∧
      ∀ t ∈ Ioo 0 (sSup (Prod.fst '' Q)), ∃ c : H,
        c +ᵥ {y : H | (t, y) ∈ P} = {y : H | (t, y) ∈ Q} ∧
        (-c) +ᵥ {y : H | (-t, y) ∈ P} = {y : H | (t, y) ∈ Q} := by
  let sliceP : ℝ → Set H := fun t => {y : H | (t, y) ∈ P}
  let sliceQ : ℝ → Set H := fun t => {y : H | (t, y) ∈ Q}
  obtain ⟨hM_f_pos, ⟨Cf, _, hf_bdd⟩, hf_meas, hf_pos, hf_cont, hf_int⟩ :=
    convex_prod_posSlice_properties (H := H) hPc hPconv h0P
  obtain ⟨hM_g_pos, hg_pos, hg_cont, hg_int_on, hVg_int⟩ :=
    neg_slice_posSlice_properties hPc hPconv h0P hbal_P
  obtain ⟨hM_Q_pos, ⟨CQ, _, hQ_bdd⟩, hQ_meas, hQ_pos, hQ_cont, hQ_int⟩ :=
    convex_prod_posSlice_properties (H := H) hQc hQconv h0Q
  set M_f : ℝ := sSup (Prod.fst '' P)
  set M_g : ℝ := sSup (Prod.fst '' ((fun p : ℝ × H => (-p.1, p.2)) '' P))
  set M_Q : ℝ := sSup (Prod.fst '' Q)
  let f : ℝ → ℝ := fun t => volume.real (sliceP t)
  let g : ℝ → ℝ := fun t => volume.real (sliceP (-t))
  let h : ℝ → ℝ := fun t => volume.real (sliceQ t)
  have hVg_eq : ∫ t in Ioo 0 M_g, g t = ∫ t in Ioo 0 M_f, f t := by rw [hVg_int, ← hf_int]
  set V2 : ℝ := ∫ t in Ioo 0 M_f, f t
  have hf_int_on : IntegrableOn f (Ioo 0 M_f) volume :=
    (integrableOn_const (C := Cf) (by simp : volume (Ioo (0 : ℝ) M_f) ≠ ⊤)).mono'
      hf_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd t).1]; exact (hf_bdd t).2)
  obtain ⟨hV2_pos, G₁, hG₁_img, _, _, hG₁_deriv⟩ :=
    exists_cdf_quantile_inverse_on isOpen_Ioo isPreconnected_Ioo
      ⟨M_f / 2, by linarith, by linarith⟩ hf_cont hf_pos hf_int_on
  obtain ⟨_, G₂, hG₂_img, _, _, hG₂_deriv⟩ :=
    exists_cdf_quantile_inverse_on isOpen_Ioo isPreconnected_Ioo
      ⟨M_g / 2, by linarith, by linarith⟩ hg_cont hg_pos hg_int_on
  let s₁ : ℝ → ℝ := fun r => G₁ (r / V2)
  let s₂ : ℝ → ℝ := fun r => G₂ (r / V2)
  have hs₁_mem : ∀ r ∈ Ioo 0 V2, s₁ r ∈ Ioo 0 M_f := fun r hr => by
    rw [← hG₁_img]; exact ⟨r / V2, ⟨div_pos hr.1 hV2_pos, (div_lt_one hV2_pos).mpr hr.2⟩, rfl⟩
  have hs₂_mem : ∀ r ∈ Ioo 0 V2, s₂ r ∈ Ioo 0 M_g := fun r hr => by
    rw [← hG₂_img]; exact ⟨r / V2, ⟨div_pos hr.1 hV2_pos, (div_lt_one hV2_pos).mpr hr.2⟩, rfl⟩
  have hs₁_deriv : ∀ r ∈ Ioo 0 V2, HasDerivAt s₁ (f (s₁ r))⁻¹ r := fun r hr => by
    have hτ : r / V2 ∈ Ioo 0 1 := ⟨div_pos hr.1 hV2_pos, (div_lt_one hV2_pos).mpr hr.2⟩
    have hd := (hG₁_deriv (r / V2) hτ).comp r ((hasDerivAt_id r).div_const V2)
    have hmul : (V2 / f (s₁ r)) * (1 / V2) = (f (s₁ r))⁻¹ := by
      have hf0 : f (s₁ r) ≠ 0 := (hf_pos _ (hs₁_mem r hr)).ne'
      field_simp [hV2_pos.ne', hf0]; exact div_self hV2_pos.ne'
    exact hmul ▸ hd
  have hs₂_deriv : ∀ r ∈ Ioo 0 V2, HasDerivAt s₂ (g (s₂ r))⁻¹ r := fun r hr => by
    have hτ : r / V2 ∈ Ioo 0 1 := ⟨div_pos hr.1 hV2_pos, (div_lt_one hV2_pos).mpr hr.2⟩
    have hd := (hG₂_deriv (r / V2) hτ).comp r ((hasDerivAt_id r).div_const V2)
    rw [hVg_eq] at hd
    have hmul : (V2 / g (s₂ r)) * (1 / V2) = (g (s₂ r))⁻¹ := by
      have hg0 : g (s₂ r) ≠ 0 := (hg_pos _ (hs₂_mem r hr)).ne'
      field_simp [hV2_pos.ne', hg0]; exact div_self hV2_pos.ne'
    exact hmul ▸ hd
  let τ : ℝ → ℝ := fun r => 2 * s₁ r * s₂ r / (s₁ r + s₂ r)
  let τ' : ℝ → ℝ := fun r =>
    2 * ((s₂ r / (s₁ r + s₂ r)) ^ 2 * (f (s₁ r))⁻¹ +
      (s₁ r / (s₁ r + s₂ r)) ^ 2 * (g (s₂ r))⁻¹)
  obtain ⟨hτ_deriv, hτ'_pos, hτ_mono⟩ := harmonicTransport_hasDerivAt_and_strictMono
    (f := f) (g := g)
    (fun r hr => (hs₁_mem r hr).1) (fun r hr => (hs₂_mem r hr).1)
    (fun r hr => hf_pos _ (hs₁_mem r hr)) (fun r hr => hg_pos _ (hs₂_mem r hr))
    hs₁_deriv hs₂_deriv
  have hbm_pt : ∀ r ∈ Ioo 0 V2,
      f (s₁ r) ^ (s₂ r / (s₁ r + s₂ r)) * g (s₂ r) ^ (1 - s₂ r / (s₁ r + s₂ r)) ≤ h (τ r) :=
    fun r hr => by
      have hs1 := (hs₁_mem r hr).1
      have hs2 := (hs₂_mem r hr).1
      have hsum : 0 < s₁ r + s₂ r := add_pos hs1 hs2
      have h1lam : 1 - s₂ r / (s₁ r + s₂ r) = s₁ r / (s₁ r + s₂ r) := by
        field_simp [hsum.ne']; ring
      refine brunn_minkowski_slice_real_le (isCompact_slice hPc (s₁ r))
        (isCompact_slice hPc (-s₂ r)) (isCompact_slice hQc (τ r))
        (div_pos hs2 hsum) ((div_lt_one hsum).mpr (by linarith)) ?_
      rw [h1lam]; exact hslice_incl (s₁ r) (s₂ r) hs1 hs2
  have hkey_pt : ∀ r ∈ Ioo 0 V2, 1 ≤ τ' r * h (τ r) := fun r hr => by
    have hs1 := (hs₁_mem r hr).1
    have hs2 := (hs₂_mem r hr).1
    have hsum : 0 < s₁ r + s₂ r := add_pos hs1 hs2
    set lam : ℝ := s₂ r / (s₁ r + s₂ r)
    have h1lam : 1 - lam = s₁ r / (s₁ r + s₂ r) := by dsimp only [lam]; field_simp [hsum.ne']; ring
    have hf1_pos : 0 < f (s₁ r) := hf_pos _ (hs₁_mem r hr)
    have hg2_pos : 0 < g (s₂ r) := hg_pos _ (hs₂_mem r hr)
    have hderiv_lb : (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam))⁻¹ ≤ τ' r := by
      have h1 := harmonicTransport_deriv_ge_inv_geomMean hf1_pos hg2_pos
        (div_pos hs2 hsum) ((div_lt_one hsum).mpr (by linarith))
      rwa [show 2 * (lam ^ 2 * (f (s₁ r))⁻¹ + (1 - lam) ^ 2 * (g (s₂ r))⁻¹) = τ' r by
        dsimp only [τ']; rw [← h1lam]] at h1
    have hprod_pos : 0 < f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam) := by positivity
    calc
      (1 : ℝ) = (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam))⁻¹ *
        (f (s₁ r) ^ lam * g (s₂ r) ^ (1 - lam)) := (inv_mul_cancel₀ hprod_pos.ne').symm
      _ ≤ τ' r * h (τ r) := mul_le_mul hderiv_lb (hbm_pt r hr) hprod_pos.le (hτ'_pos r hr).le
  have hτ_mem_Ioo : ∀ r ∈ Ioo 0 V2, τ r ∈ Ioo 0 M_Q := fun r hr => by
    have hpos : 0 < τ r := by
      have hs1 := (hs₁_mem r hr).1; have hs2 := (hs₂_mem r hr).1; dsimp only [τ]; positivity
    have hmid : (r + V2) / 2 ∈ Ioo 0 V2 := ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    have hlt : τ r < τ ((r + V2) / 2) := hτ_mono hr hmid (by linarith [hr.2])
    have hle_MQ : τ ((r + V2) / 2) ≤ M_Q := by
      have hne_sl : (sliceQ (τ ((r + V2) / 2))).Nonempty := by
        have hpos_v : 0 < h (τ ((r + V2) / 2)) := by
          have hk := hkey_pt _ hmid; have hp := hτ'_pos _ hmid; nlinarith
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [h, hemp] at hpos_v
      obtain ⟨y, hy⟩ := hne_sl
      exact le_csSup (hQc.image continuous_fst).bddAbove ⟨(τ ((r + V2) / 2), y), hy, rfl⟩
    exact ⟨hpos, hlt.trans_le hle_MQ⟩
  have hcont_diff : ContinuousOn (fun r => τ' r * h (τ r) - 1) (Ioo 0 V2) :=
    continuousOn_harmonicTransport_integrand hs₁_mem hs₂_mem hs₁_deriv hs₂_deriv
      hf_pos hf_cont hg_pos hg_cont hQ_cont hτ_deriv hτ_mem_Ioo
  have hhalf_Q : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) =
      volume (Q ∩ {p : ℝ × H | 0 < p.1}) := lintegral_Ioi_slice_eq_volume_pos_halfspace hQc
  have hP_pos_eq : volume (P ∩ {p : ℝ × H | 0 < p.1}) = ENNReal.ofReal V2 := by
    rw [show V2 = volume.real (P ∩ {p : ℝ × H | 0 < p.1}) from hf_int, Measure.real,
      ENNReal.ofReal_toReal ((measure_mono inter_subset_left).trans_lt hPc.measure_lt_top).ne]
  obtain ⟨hQ_half_eq, hpt_eq⟩ := harmonicTransport_pointwise_eq_one
    hτ_deriv hτ'_pos hτ_mono hτ_mem_Ioo hkey_pt hcont_diff
    (by rw [hhalf_Q, ← hP_pos_eq]; exact hQ_le_P)
  have hs12_eq : ∀ r ∈ Ioo 0 V2, s₁ r = s₂ r ∧ f (s₁ r) = h (s₁ r) ∧ g (s₁ r) = h (s₁ r) := by
    intro r hr
    obtain ⟨hs12, hfh, hgh⟩ := eq_of_harmonicTransport_eq_one
      (hs₁_mem r hr).1 (hs₂_mem r hr).1 (hf_pos _ (hs₁_mem r hr))
      (hg_pos _ (hs₂_mem r hr)) (hbm_pt r hr) (hpt_eq r hr)
    have hτ_eq_s1 : τ r = s₁ r := by
      dsimp only [τ]; rw [← hs12]; field_simp [(hs₁_mem r hr).1.ne']; ring
    rw [hτ_eq_s1] at hfh hgh
    exact ⟨hs12, hfh, hs12 ▸ hgh⟩
  have hMf_le : M_f ≤ M_Q := by
    by_contra hgt; push Not at hgt
    have hmem : (M_Q + M_f) / 2 ∈ Ioo 0 M_f := ⟨by linarith, by linarith⟩
    rw [← hG₁_img] at hmem; rcases hmem with ⟨τ₀, hτ₀, hG₁_eq⟩
    have hr : τ₀ * V2 ∈ Ioo 0 V2 :=
      ⟨mul_pos hτ₀.1 hV2_pos, (mul_lt_iff_lt_one_left hV2_pos).mpr hτ₀.2⟩
    have hs1_eq : s₁ (τ₀ * V2) = (M_Q + M_f) / 2 := by
      dsimp only [s₁]; rw [mul_div_cancel_right₀ _ hV2_pos.ne', hG₁_eq]
    have hτ_eq : τ (τ₀ * V2) = s₁ (τ₀ * V2) := by
      dsimp only [τ]; rw [← (hs12_eq _ hr).1]; field_simp [(hs₁_mem _ hr).1.ne']; ring
    have hlt_MQ := (hτ_mem_Ioo _ hr).2
    rw [hτ_eq, hs1_eq] at hlt_MQ; linarith
  have hMf_eq_MQ : M_f = M_Q := eq_of_le_of_eq_on_Ioo_of_setIntegral_eq (f := f) (h := h)
    hM_f_pos hMf_le hQ_meas hQ_bdd hQ_pos (fun t ht => by
      rw [← hG₁_img] at ht; rcases ht with ⟨τ₀, hτ₀, rfl⟩
      have hr : τ₀ * V2 ∈ Ioo 0 V2 :=
        ⟨mul_pos hτ₀.1 hV2_pos, (mul_lt_iff_lt_one_left hV2_pos).mpr hτ₀.2⟩
      have hs1_eq : s₁ (τ₀ * V2) = G₁ τ₀ := by
        dsimp only [s₁]; rw [mul_div_cancel_right₀ _ hV2_pos.ne']
      rw [← hs1_eq]; exact (hs12_eq _ hr).2.1.symm)
    (by rw [hQ_int, Measure.real, ← hhalf_Q, hQ_half_eq, ENNReal.toReal_ofReal hV2_pos.le])
  refine ⟨hM_Q_pos, fun t ht => ?_⟩
  have ht_f : t ∈ Ioo 0 M_f := hMf_eq_MQ ▸ ht
  rw [← hG₁_img] at ht_f; rcases ht_f with ⟨τ₀, hτ₀, rfl⟩
  have hr : τ₀ * V2 ∈ Ioo 0 V2 :=
    ⟨mul_pos hτ₀.1 hV2_pos, (mul_lt_iff_lt_one_left hV2_pos).mpr hτ₀.2⟩
  have hs1_eq : s₁ (τ₀ * V2) = G₁ τ₀ := by dsimp only [s₁]; rw [mul_div_cancel_right₀ _ hV2_pos.ne']
  obtain ⟨_, hfh, hgh⟩ := hs12_eq _ hr
  rw [hs1_eq] at hfh hgh
  have hslice_sub : (1 / 2 : ℝ) • sliceP (G₁ τ₀) + (1 / 2 : ℝ) • sliceP (-G₁ τ₀) ⊆
      sliceQ (G₁ τ₀) := by
    have hsub := hslice_incl (G₁ τ₀) (G₁ τ₀) ht.1 ht.1
    have hlam : G₁ τ₀ / (G₁ τ₀ + G₁ τ₀) = 1 / 2 := by field_simp [ht.1.ne']; ring
    have hτv : 2 * G₁ τ₀ * G₁ τ₀ / (G₁ τ₀ + G₁ τ₀) = G₁ τ₀ := by field_simp [ht.1.ne']; ring
    rwa [hlam, hτv] at hsub
  exact slice_translate_of_half_sum_subset hPc hPconv hQc hQconv
    (hf_pos _ (hMf_eq_MQ ▸ ht)) hfh hgh hslice_sub

/-- **Meyer–Pajor Equality Slice Translation:**
in dimension `d ≥ 2`, if `𝒫*(K) = 𝒫*(S_u K)`, then after translating `K` to a body `K₀` with
`0 ∈ interior K₀` and `0 ∈ interior (S_u K₀)`, the polar slices of `K₀°` at heights `+t` and `-t`
are opposite translates of the `t`-slice of `(S_u K₀)°` for every `t ∈ Ioo 0 M`. -/
theorem exists_polar_slices_translate_of_santaloMahlerVolume_eq_bodySteinerSymmDir
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty)
    (heq : santaloMahlerVolume (volume : Measure E) (K : Set E) =
      santaloMahlerVolume (volume : Measure E) (bodySteinerSymmDir hu K : Set E)) :
    ∃ (z₀ : E) (t₀ : ℝ),
      ⟪z₀, u⟫ = 0 ∧
      let K₀ : ConvexBody E := K + bodySingleton (-z₀ - t₀ • u)
      let KS₁ : ConvexBody E := bodySteinerSymmDir hu K + bodySingleton (-z₀)
      (0 : E) ∈ interior (K₀ : Set E) ∧
      (0 : E) ∈ interior (KS₁ : Set E) ∧
      let Φ := orthoSplitProd hu
      let P : Set (ℝ × orthoHyperplane u) := Φ '' polarBody (K₀ : Set E)
      let Q : Set (ℝ × orthoHyperplane u) := Φ '' polarBody (KS₁ : Set E)
      let M : ℝ := sSup (Prod.fst '' Q)
      0 < M ∧
      ∀ t ∈ Ioo 0 M, ∃ c : orthoHyperplane u,
        c +ᵥ {y : orthoHyperplane u | (t, y) ∈ P} = {y : orthoHyperplane u | (t, y) ∈ Q} ∧
        (-c) +ᵥ {y : orthoHyperplane u | (-t, y) ∈ P} = {y : orthoHyperplane u | (t, y) ∈ Q} := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let H := orthoHyperplane u
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (R := ℝ) (M := H) (by
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × H) :=
      (orthoSplitProd hu).finrank_eq
    rw [Module.finrank_prod, Module.finrank_self] at hdim
    omega)
  let Φ := orthoSplitProd hu
  let KS : ConvexBody E := bodySteinerSymmDir hu K
  obtain ⟨z₀, t₀, hz₀_orth, hKS₁_eq, h0S₁, hK₁_sant, hKS₁_mahler, ht₀_int, hvol_K₀', hbal⟩ :=
    steinerSymmDir_santalo_shift hu hd2 K hne
  let K₁ : ConvexBody E := K + bodySingleton (-z₀)
  let KS₁ : ConvexBody E := bodySteinerSymmDir hu K₁
  let K₀ : ConvexBody E := K + bodySingleton (-z₀ - t₀ • u)
  have hK₀_coe : (K₀ : Set E) = (fun x : E => x - t₀ • u) '' (K₁ : Set E) := by
    ext y
    simp only [K₀, K₁, ConvexBody.coe_add, coe_bodySingleton, Set.mem_add, Set.mem_singleton_iff,
      Set.mem_image]
    constructor
    · rintro ⟨x, hx, _, rfl, rfl⟩
      exact ⟨x + (-z₀), ⟨x, hx, -z₀, rfl, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, rfl⟩
      exact ⟨x, hx, -z₀ - t₀ • u, rfl, by abel⟩
  have h0K₀ : (0 : E) ∈ interior (K₀ : Set E) := by
    rw [hK₀_coe]; exact zero_mem_interior_translate_neg ht₀_int
  have hvol_K₀ : volume (K₀ : Set E) = volume (KS₁ : Set E) := by
    rw [hK₀_coe]; exact hvol_K₀'
  have hvol_K₀_pos : volume (K₀ : Set E) ≠ 0 :=
    ((isOpen_interior.measure_pos volume ⟨0, h0K₀⟩).trans_le (measure_mono interior_subset)).ne'
  have hvol_K₀_fin : volume (K₀ : Set E) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have hpol_eq : volume (polarBody (K₀ : Set E)) = volume (polarBody (KS₁ : Set E)) := by
    have hle := meyer_pajor_polar_volume_le hu hd2 K₁ ht₀_int h0S₁ hbal
    rw [← hK₀_coe] at hle
    have hge : volume (KS₁ : Set E) * volume (polarBody (KS₁ : Set E)) ≤
        volume (K₀ : Set E) * volume (polarBody (K₀ : Set E)) := by
      calc
        volume (KS₁ : Set E) * volume (polarBody (KS₁ : Set E))
          = santaloMahlerVolume (volume : Measure E) (KS : Set E) := hKS₁_mahler
        _ = santaloMahlerVolume (volume : Measure E) (K₁ : Set E) := by rw [hK₁_sant, heq]
        _ ≤ mahlerVolumeAt (volume : Measure E) (K₁ : Set E) (t₀ • u) :=
            santaloMahlerVolume_le_mahlerVolumeAt volume ht₀_int
        _ = volume (K₀ : Set E) * volume (polarBody (K₀ : Set E)) := by
            unfold mahlerVolumeAt mahlerVolume; rw [hK₀_coe]
    rw [← hvol_K₀] at hge
    have hge' : volume (polarBody (KS₁ : Set E)) ≤ volume (polarBody (K₀ : Set E)) :=
      (ENNReal.mul_le_mul_iff_right hvol_K₀_pos hvol_K₀_fin).mp hge
    exact le_antisymm hle hge'
  let P : Set (ℝ × H) := Φ '' polarBody (K₀ : Set E)
  let Q : Set (ℝ × H) := Φ '' polarBody (KS₁ : Set E)
  obtain ⟨hbal_P, hvol_P_eq⟩ := volume_polarBody_eq_two_mul_pos_halfspace hu h0K₀
    (by simpa only [hK₀_coe] using hbal)
  have hQ_le_P : volume (Q ∩ {p : ℝ × H | 0 < p.1}) ≤ volume (P ∩ {p : ℝ × H | 0 < p.1}) := by
    have hle_2 : 2 * volume (Q ∩ {p : ℝ × H | 0 < p.1}) ≤
        2 * volume (P ∩ {p : ℝ × H | 0 < p.1}) := by
      rw [← hvol_P_eq, hpol_eq]
      exact two_mul_volume_pos_halfspace_le_polarBody_steinerSymmDir hu K₁ h0S₁
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle_2
  obtain ⟨hM_Q_pos, htrans⟩ := polar_slices_translate_of_harmonic_subset (H := H) (P := P) (Q := Q)
    ((isCompact_polarBody_of_zero_mem_interior h0K₀).image (continuous_orthoSplitProd hu))
    ((convex_polarBody _).linear_image Φ.toLinearMap)
    (zero_mem_interior_orthoSplit_polarBody hu K₀)
    ((isCompact_polarBody_of_zero_mem_interior h0S₁).image (continuous_orthoSplitProd hu))
    ((convex_polarBody _).linear_image Φ.toLinearMap)
    (zero_mem_interior_orthoSplit_polarBody hu KS₁)
    hbal_P hQ_le_P
    (fun s₁ s₂ hs1 hs2 => by
      have hsub := meyer_pajor_slice_subset hu K₁ t₀ hs1 hs2
      have h1lam : 1 - s₂ / (s₁ + s₂) = s₁ / (s₁ + s₂) := by
        field_simp [(add_pos hs1 hs2).ne']; ring
      dsimp only at hsub
      rw [h1lam] at hsub
      simpa [P, Q, hK₀_coe, Φ, KS₁, coe_bodySteinerSymmDir] using hsub)
  refine ⟨z₀, t₀, hz₀_orth, h0K₀, ?_, ?_, ?_⟩
  · simpa only [KS, ← hKS₁_eq] using h0S₁
  · simpa only [Q, Φ, KS, ← hKS₁_eq] using hM_Q_pos
  · intro t ht
    have ht' : t ∈ Ioo 0 (sSup (Prod.fst '' Q)) := by simpa only [Q, Φ, KS, ← hKS₁_eq] using ht
    obtain ⟨c, hc1, hc2⟩ := htrans t ht'
    exact ⟨c, by simpa only [P, Q, Φ, K₀, KS, ← hKS₁_eq] using hc1,
      by simpa only [P, Q, Φ, K₀, KS, ← hKS₁_eq] using hc2⟩

end MeyerPajorEquality

end

end ConvexGeom
