/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.LowerEnvelope
public import ConvexGeom.Polytope.ParaboloidStability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary Gluing for Piecewise-Affine Paraboloid Approximations

This module implements the finite random-shift grid and `K`-shell pigeonhole gluing theorem
(`exists_boundaryModified_lowerEnvelope`), which replaces any finite lower envelope on a domain
`P₀ ⊇ [0, 1]^m` by a lower envelope supported on `[0, 1]^m` whose irredundant Laguerre sites all
lie in the open unit cube `(0, 1)^m`.

## Main statements

* `ConvexGeom.exists_boundaryModified_lowerEnvelope`: boundary-glued lower envelope with
  interior Laguerre sites, preserved interior values, boundary dominance `‖x‖² ≤ h_star x`,
  controlled vertex overhead, and controlled `L¹` error.

## References

* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*][ludwig1999],
  §2, Lemmas 3–4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace ConvexGeom

section GluingHelpers

private noncomputable def glueShell (m : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  innerCube m (2 * δ) \ innerCube m ((11 / 2) * δ)

private noncomputable def glueExcess {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical exact if y ∈ glueShell m δ then max (lowerEnvelope S y - ‖y‖ ^ 2) 0 else 0

private noncomputable def shiftCell {m : ℕ} (M : ℕ) (u : EuclideanSpace ℝ (Fin m))
    (z : Fin m → Fin M) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Icc (((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ))
    (((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ) + (M : ℝ)⁻¹)}

private def shiftCellValid {m : ℕ} (M : ℕ) (z : Fin m → Fin M) : Prop :=
  ∀ (σ : Fin m → Bool) (i : Fin m), (z i : ℕ) + (if σ i then 1 else 0) < M

private noncomputable def gluedIn {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)) (δ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin m) × ℝ) := by
  classical exact S.filter fun q => q.1 ∈ innerCube m (4 * δ)

private noncomputable def gluedMid {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ))
    (M : ℕ) (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := by
  classical
  exact (Finset.univ.filter fun z : Fin m → Fin M =>
    shiftedGridPt M u (fun i => (z i).val) ∈ glueShell m δ).image fun z =>
    (shiftedGridPt M u (fun i => (z i).val),
      max (‖shiftedGridPt M u (fun i => (z i).val)‖ ^ 2)
        (lowerEnvelope S (shiftedGridPt M u (fun i => (z i).val))))

private noncomputable def gluedOut (m M : ℕ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := by
  classical
  exact (Finset.univ.filter fun z : Fin m → Fin (M + 1) =>
    unshiftedGridPt M (fun i => (z i).val) ∉ innerCube m ((5 / 2) * δ)).image fun z =>
    (unshiftedGridPt M (fun i => (z i).val), ‖unshiftedGridPt M (fun i => (z i).val)‖ ^ 2)

private noncomputable def gluedSet {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ))
    (M : ℕ) (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := by
  classical exact gluedIn S δ ∪ gluedMid S M δ u ∪ gluedOut m M δ

private lemma setIntegral_union_le_of_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} {s t : Set E} (hf : ∀ x, 0 ≤ f x) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ) :
    ∫ x in s ∪ t, f x ∂μ ≤ (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (ht.diff hs) hfs
    (hft.mono_set sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_mono_set hft (ae_of_all _ hf) (ae_of_all _ sdiff_subset))

private lemma le_norm_sub_of_mem_innerCube_not_mem {m : ℕ} {a b : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ innerCube m a) (hx : x ∉ innerCube m b) :
    a - b ≤ ‖y - x‖ := by
  simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hx
  rcases hx with ⟨r, hr | hr⟩
  · have hc := PiLp.norm_apply_le (y - x) r; rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
    linarith [(hy r).1, le_abs_self (y r - x r)]
  · have hc := PiLp.norm_apply_le (y - x) r; rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
    linarith [(hy r).2, neg_le_abs (y r - x r)]

/-- **Steps 1–2 (`K`-shell pigeonhole + random-shift grid averaging):**
picks a shell scale `δ ∈ [3^{-K} δ₀, δ₀ / 3]` and a shift `u ∈ [0, 1]^m` whose shifted-grid
average of `glueExcess S δ` is at most `(∫_I |lowerEnvelope S - q|) / K`. -/
private lemma exists_good_shell_and_shift {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hI_sub : unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))
    {K : ℕ} (hK : 1 ≤ K) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (δ : ℝ) (u : EuclideanSpace ℝ (Fin m)),
      (3 : ℝ)⁻¹ ^ K * δ₀ ≤ δ ∧ δ ≤ δ₀ / 3 ∧ u ∈ unitCube m ∧
      ((M : ℝ)⁻¹ ^ m) *
        ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val) ≤
          (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨n₀, p₀, b₀, hrepr₀, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope
    ((interior_unitCube_nonempty m).mono (interior_mono hI_sub))
  have hh_cont : ContinuousOn (lowerEnvelope S) (unitCube m) :=
    (continuous_piecewiseAffineMax p₀ b₀).continuousOn.congr fun x hx =>
      (hrepr₀ x (hI_sub hx)).symm
  have hh_int : IntegrableOn (fun x => |lowerEnvelope S x - ‖x‖ ^ 2|) (unitCube m) :=
    ((hh_cont.sub (continuous_norm.pow 2).continuousOn).abs).integrableOn_compact
      (isCompact_unitCube m)
  let δf : Fin K → ℝ := fun r => (3 : ℝ)⁻¹ ^ (r.val + 1) * δ₀
  let Bf : Fin K → Set (EuclideanSpace ℝ (Fin m)) := fun r => glueShell m (δf r)
  have hBf_meas : ∀ r : Fin K, MeasurableSet (Bf r) := fun r =>
    (measurableSet_innerCube m _).diff (measurableSet_innerCube m _)
  have hBf_sub : ∀ r : Fin K, Bf r ⊆ unitCube m := fun r =>
    sdiff_subset.trans (innerCube_subset_unitCube (by dsimp only [δf]; positivity))
  have hBf_disj : Pairwise (Function.onFun Disjoint Bf) := fun r₁ r₂ hne => by
    change Disjoint (Bf r₁) (Bf r₂); rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hlt_imp : ∀ {a b : Fin K},
      a.val < b.val → (11 / 2) * δf b ≤ 2 * δf a := fun {a b} hlt => by
      have hpow : (3 : ℝ)⁻¹ ^ (b.val + 1) ≤ (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ (a.val + 1) := by
        rw [← pow_succ']; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      dsimp only [δf]
      nlinarith [hδ₀_pos, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) (a.val + 1)]
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hx₂.2 (innerCube_mono (hlt_imp hlt) hx₁.1)
    · exact hx₁.2 (innerCube_mono (hlt_imp hgt) hx₂.1)
  have hsum_shells : ∑ r : Fin K, ∫ x in Bf r, |lowerEnvelope S x - ‖x‖ ^ 2| ≤
      ∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2| := by
    have hU_int : IntegrableOn (fun x => |lowerEnvelope S x - ‖x‖ ^ 2|) (⋃ r : Fin K, Bf r) :=
      integrableOn_finite_iUnion.mpr fun r => hh_int.mono_set (hBf_sub r)
    have hsum_eq := integral_iUnion_ae (fun r => (hBf_meas r).nullMeasurableSet)
      (fun r₁ r₂ hne => (hBf_disj hne).aedisjoint) hU_int
    rw [tsum_fintype] at hsum_eq; rw [← hsum_eq]
    exact setIntegral_mono_set hh_int (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (iUnion_subset hBf_sub))
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; exact Finset.univ_nonempty
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_le_of_sum_le hK_ne (by
    calc ∑ r : Fin K, ∫ x in Bf r, |lowerEnvelope S x - ‖x‖ ^ 2|
        ≤ ∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2| := hsum_shells
      _ = ∑ _r : Fin K, ((∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne'])
  set δ : ℝ := δf r₀
  set B : Set (EuclideanSpace ℝ (Fin m)) := Bf r₀
  have hδ_ge : (3 : ℝ)⁻¹ ^ K * δ₀ ≤ δ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) r₀.isLt) hδ₀_pos.le
  have hδ_le : δ ≤ δ₀ / 3 := by
    have hpow : (3 : ℝ)⁻¹ ^ (r₀.val + 1) ≤ (3 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at hpow; dsimp only [δ, δf]; nlinarith
  have hg_nn : ∀ y, 0 ≤ glueExcess S δ y := fun y => by unfold glueExcess; split_ifs <;> positivity
  have hg_le : ∀ y, glueExcess S δ y ≤ if y ∈ B then |lowerEnvelope S y - ‖y‖ ^ 2| else 0 :=
    fun y => by
      unfold glueExcess; change (if y ∈ B then max (lowerEnvelope S y - ‖y‖ ^ 2) 0 else 0) ≤ _
      split_ifs
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact le_rfl
  have hmax_cont : ContinuousOn (fun y => max (lowerEnvelope S y - ‖y‖ ^ 2) 0) (unitCube m) :=
    (((continuous_piecewiseAffineMax p₀ b₀).sub (continuous_norm.pow 2)).max
      continuous_const).continuousOn.congr fun y hy => by
      change max (lowerEnvelope S y - ‖y‖ ^ 2) 0 = max (piecewiseAffineMax p₀ b₀ y - ‖y‖ ^ 2) 0
      rw [hrepr₀ y (hI_sub hy)]
  have hg_int : IntegrableOn (glueExcess S δ) (unitCube m) := by
    have h1 := (hmax_cont.integrableOn_compact (μ := volume)
      (isCompact_unitCube m)).indicator (hBf_meas r₀)
    refine h1.congr_fun (fun y _ => ?_) (measurableSet_unitCube m)
    by_cases hy : y ∈ B <;> simp [glueExcess, B, Bf, δ, hy]
  have havg_eq := integral_avg_shiftedGrid hM hg_int
  have havg_le : ∫ u in unitCube m, ((M : ℝ)⁻¹ ^ m) *
        ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val) ≤
      (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ) := by
    rw [havg_eq]
    have h1 : ∫ y in unitCube m, glueExcess S δ y =
        ∫ y in B, max (lowerEnvelope S y - ‖y‖ ^ 2) 0 := by
      have hpt : ∀ y ∈ unitCube m,
          glueExcess S δ y = B.indicator (fun y => max (lowerEnvelope S y - ‖y‖ ^ 2) 0) y :=
        fun y _ => by by_cases hy : y ∈ B <;> simp [glueExcess, B, Bf, δ, hy]
      rw [setIntegral_congr_fun (measurableSet_unitCube m) hpt,
        setIntegral_indicator (hBf_meas r₀), inter_eq_right.mpr (hBf_sub r₀)]
    rw [h1]
    exact (setIntegral_mono_on
      ((hmax_cont.integrableOn_compact (isCompact_unitCube m)).mono_set (hBf_sub r₀))
      (hh_int.mono_set (hBf_sub r₀)) (hBf_meas r₀)
      fun y _ => max_le (le_abs_self _) (abs_nonneg _)).trans hr₀
  have hex_u : ∃ u ∈ unitCube m,
      ((M : ℝ)⁻¹ ^ m) *
        ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val) ≤
          (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ) := by
    by_contra hall; push Not at hall
    set c_avg := (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ)
    set F_u : EuclideanSpace ℝ (Fin m) → ℝ := fun u =>
      ((M : ℝ)⁻¹ ^ m) * ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val)
    have hF_int : IntegrableOn F_u (unitCube m) := by
      obtain ⟨C, hC⟩ := (isCompact_unitCube m).exists_bound_of_continuousOn
        ((hh_cont.sub (continuous_norm.pow 2).continuousOn).abs)
      have hg_meas : Measurable (glueExcess S δ) := by
        have hcont_h : Measurable fun y => max (piecewiseAffineMax p₀ b₀ y - ‖y‖ ^ 2) 0 :=
          (((continuous_piecewiseAffineMax p₀ b₀).sub (continuous_norm.pow 2)).max
            continuous_const).measurable
        have heq_g : glueExcess S δ =
            fun y => if y ∈ B then max (piecewiseAffineMax p₀ b₀ y - ‖y‖ ^ 2) 0 else 0 := by
          funext y; unfold glueExcess
          change (if y ∈ B then max (lowerEnvelope S y - ‖y‖ ^ 2) 0 else 0) = _
          by_cases hy : y ∈ B
          · simp only [hy, ↓reduceIte, hrepr₀ y (hI_sub (hBf_sub r₀ hy))]
          · simp [hy]
        rw [heq_g]; exact Measurable.ite (hBf_meas r₀) hcont_h measurable_const
      have hF_meas : AEStronglyMeasurable F_u (volume.restrict (unitCube m)) :=
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun z _ =>
          (hg_meas.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
            (continuous_const.add (PiLp.continuous_apply 2 _ i)).div_const _)).measurable
          ).aestronglyMeasurable).const_mul _
      have hF_bdd : ∀ u ∈ unitCube m, ‖F_u u‖ ≤ ((M : ℝ)⁻¹ ^ m) * ((M : ℝ) ^ m * max C 0) := by
        intro u _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hM_pos.le) m)
          (Finset.sum_nonneg fun z _ => hg_nn _))]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hM_pos.le) m)
        calc ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val)
            ≤ ∑ _z : Fin m → Fin M, max C 0 := Finset.sum_le_sum fun z _ => by
              have hle_z := hg_le (shiftedGridPt M u fun i => (z i).val)
              split_ifs at hle_z with hmem
              · have hCb := hC _ (hBf_sub r₀ hmem)
                rw [Real.norm_eq_abs, abs_abs] at hCb
                exact hle_z.trans (hCb.trans (le_max_left _ _))
              · exact hle_z.trans (le_max_right _ _)
          _ = (M : ℝ) ^ m * max C 0 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
      exact IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        hF_meas _ (ae_restrict_of_forall_mem (measurableSet_unitCube m) hF_bdd)
    have hsub_pos : 0 < ∫ u in unitCube m, (F_u u - c_avg) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsupp : Function.support (fun u => F_u u - c_avg) ∩ unitCube m = unitCube m := by
          ext u; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          exact fun hu => (sub_pos.mpr (hall u hu)).ne'
        rw [hsupp, volume_unitCube]; exact zero_lt_one
      · exact ae_restrict_of_forall_mem (measurableSet_unitCube m) fun u hu =>
          sub_nonneg.mpr (hall u hu).le
      · exact hF_int.sub (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
    rw [integral_sub hF_int (integrableOn_const
      (by rw [volume_unitCube]; exact ENNReal.one_ne_top)),
      setIntegral_const, smul_eq_mul, volume_real_unitCube, one_mul] at hsub_pos
    linarith
  obtain ⟨u, huI, hu_avg⟩ := hex_u
  exact ⟨δ, u, hδ_ge, hδ_le, huI, hu_avg⟩

/-- **Steps 3–4:** Domain, pointwise properties, and cardinality bound for `gluedSet S M δ u`. -/
private lemma gluedSet_dom_card_props {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    {δ₀ δ_min δ η : ℝ} (hδ_min_pos : 0 < δ_min) (hδ_ge : δ_min ≤ δ)
    (hδ_le : δ ≤ δ₀ / 3) (hδ₀_le : δ₀ ≤ 1 / 12) (hη_nn : 0 ≤ η)
    (hη_bound : ∀ x ∈ innerCube m δ_min, |lowerEnvelope S x - ‖x‖ ^ 2| ≤ η)
    {M : ℕ} (hM : 1 ≤ M) {u : EuclideanSpace ℝ (Fin m)} (huI : u ∈ unitCube m) :
    let S_star := gluedSet S M δ u
    convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) = unitCube m ∧
    (∀ q ∈ S_star, q.1 ∈ unitCube m ∧
      (q.1 ∈ innerCube m (4 * δ_min) ∨ ‖q.1‖ ^ 2 ≤ q.2) ∧ ‖q.1‖ ^ 2 - η ≤ q.2) ∧
    S_star.card ≤ S.card + 4 * m * (Nat.floor (6 * δ₀ * (M : ℝ)) + 2) * (M + 1) ^ (m - 1) := by
  classical
  set S_star := gluedSet S M δ u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ_min_pos hδ_ge
  have hB_sub : glueShell m δ ⊆ unitCube m :=
    sdiff_subset.trans (innerCube_subset_unitCube (by linarith))
  have hS_star_in_I : ∀ q ∈ S_star, q.1 ∈ unitCube m := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1a | h2
      · exact innerCube_subset_unitCube (by linarith) (Finset.mem_filter.mp h1a).2
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
        exact hB_sub (Finset.mem_filter.mp hz).2
    · rcases Finset.mem_image.mp h3 with ⟨z, _, rfl⟩
      intro i; change ((z i : ℕ) : ℝ) / (M : ℝ) ∈ Icc 0 1
      have hle : ((z i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (z i).isLt
      exact ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hle⟩
  have hcorners_out : ∀ v ∈ cubeCorners m, (v, ‖v‖ ^ 2) ∈ gluedOut m M δ := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨σ, _, rfl⟩
    let z : Fin m → Fin (M + 1) := fun i =>
      if σ i then ⟨M, Nat.lt_succ_self M⟩ else ⟨0, Nat.succ_pos M⟩
    have hw : unshiftedGridPt M (fun i => (z i).val) =
        WithLp.toLp 2 (fun i => if σ i then (1 : ℝ) else 0) := by
      ext i; dsimp only [unshiftedGridPt, z]; split_ifs
      · exact div_self hM_pos.ne'
      · simp
    have hnot : unshiftedGridPt M (fun i => (z i).val) ∉ innerCube m ((5 / 2) * δ) := by
      intro hin; have h0 := hin ⟨0, hm⟩; rw [hw] at h0
      change (if σ ⟨0, hm⟩ then (1 : ℝ) else 0) ∈ Icc ((5 / 2) * δ) (1 - (5 / 2) * δ) at h0
      split_ifs at h0 <;> linarith [h0.1, h0.2]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnot⟩, by simp [hw]⟩
  have hdom_star :
      convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) = unitCube m := by
    apply Set.Subset.antisymm
    · exact convexHull_min (fun _ ⟨q, hq, h⟩ => h ▸ hS_star_in_I q hq) (convex_unitCube m)
    · rw [← convexHull_cubeCorners]
      exact convexHull_mono fun v hv => ⟨(v, ‖v‖ ^ 2), Finset.mem_coe.mpr
        (Finset.mem_union_right _ (hcorners_out v (Finset.mem_coe.mp hv))), rfl⟩
  have hS_star_props : ∀ q ∈ S_star, q.1 ∈ unitCube m ∧
      (q.1 ∈ innerCube m (4 * δ_min) ∨ ‖q.1‖ ^ 2 ≤ q.2) ∧ ‖q.1‖ ^ 2 - η ≤ q.2 := by
    intro q hq; refine ⟨hS_star_in_I q hq, ?_, ?_⟩
    · rcases Finset.mem_union.mp hq with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · exact Or.inl (innerCube_mono (by linarith) (Finset.mem_filter.mp h1a).2)
        · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩; exact Or.inr (le_max_left _ _)
      · rcases Finset.mem_image.mp h3 with ⟨z, _, rfl⟩; exact Or.inr le_rfl
    · rcases Finset.mem_union.mp hq with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · have hqS : q ∈ S := (Finset.mem_filter.mp h1a).1
          have hqin : q.1 ∈ innerCube m δ_min :=
            innerCube_mono (by linarith : δ_min ≤ 4 * δ) (Finset.mem_filter.mp h1a).2
          have h1 := (abs_le.mp (hη_bound q.1 hqin)).1
          have h2 : lowerEnvelope S q.1 ≤ q.2 :=
            lowerEnvelope_le_of_mem_convexHull (subset_convexHull ℝ _ hqS)
          linarith
        · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
          have := le_max_left (‖shiftedGridPt M u fun i => (z i).val‖ ^ 2)
            (lowerEnvelope S (shiftedGridPt M u fun i => (z i).val))
          linarith
      · rcases Finset.mem_image.mp h3 with ⟨z, _, rfl⟩; linarith
  have hcard_star : S_star.card ≤
      S.card + 4 * m * (Nat.floor (6 * δ₀ * (M : ℝ)) + 2) * (M + 1) ^ (m - 1) := by
    set L : ℕ := Nat.floor (6 * δ₀ * (M : ℝ)) + 2
    have hL1 : 6 * δ₀ * (M : ℝ) + 1 < (L : ℝ) := by
      dsimp only [L]; push_cast; linarith [Nat.lt_floor_add_one (6 * δ₀ * (M : ℝ))]
    have hZ_mid_sub : (Finset.univ.filter fun z : Fin m → Fin M =>
          shiftedGridPt M u (fun i => (z i).val) ∈ glueShell m δ) ⊆
        Finset.univ.filter fun z : Fin m → Fin M =>
          ∃ r : Fin m, (z r : ℕ) < L ∨ M ≤ (z r : ℕ) + L := fun z hz => by
      have hnot := (Finset.mem_filter.mp hz).2.2
      simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hnot
      rcases hnot with ⟨r, hr | hr⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨r, Or.inl ?_⟩⟩
        change (((z r : ℕ) : ℝ) + u r) / (M : ℝ) < (11 / 2) * δ at hr
        exact_mod_cast (by
          have := (div_lt_iff₀ hM_pos).mp hr; nlinarith [(huI r).1] : ((z r : ℕ) : ℝ) < (L : ℝ))
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨r, Or.inr ?_⟩⟩
        change 1 - (11 / 2) * δ < (((z r : ℕ) : ℝ) + u r) / (M : ℝ) at hr
        exact_mod_cast (by
          have := (lt_div_iff₀ hM_pos).mp hr
          nlinarith [(huI r).2] : (M : ℝ) < ((z r : ℕ) : ℝ) + (L : ℝ)).le
    have hZ_out_sub : (Finset.univ.filter fun z : Fin m → Fin (M + 1) =>
          unshiftedGridPt M (fun i => (z i).val) ∉ innerCube m ((5 / 2) * δ)) ⊆
        Finset.univ.filter fun z : Fin m → Fin (M + 1) =>
          ∃ r : Fin m, (z r : ℕ) < L ∨ (M + 1) ≤ (z r : ℕ) + L := fun z hz => by
      have hnot := (Finset.mem_filter.mp hz).2
      simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hnot
      rcases hnot with ⟨r, hr | hr⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨r, Or.inl ?_⟩⟩
        change ((z r : ℕ) : ℝ) / (M : ℝ) < (5 / 2) * δ at hr
        exact_mod_cast (by
          have := (div_lt_iff₀ hM_pos).mp hr; nlinarith : ((z r : ℕ) : ℝ) < (L : ℝ))
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨r, Or.inr ?_⟩⟩
        change 1 - (5 / 2) * δ < ((z r : ℕ) : ℝ) / (M : ℝ) at hr
        exact_mod_cast (by
          have := (lt_div_iff₀ hM_pos).mp hr
          nlinarith : (M : ℝ) + 1 < ((z r : ℕ) : ℝ) + (L : ℝ)).le
    have hcard_mid : (gluedMid S M δ u).card ≤ 2 * m * L * (M + 1) ^ (m - 1) :=
      ((Finset.card_image_le.trans (Finset.card_le_card hZ_mid_sub)).trans
        card_boundary_grid_le).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ M) _))
    have hcard_out : (gluedOut m M δ).card ≤ 2 * m * L * (M + 1) ^ (m - 1) :=
      (Finset.card_image_le.trans (Finset.card_le_card hZ_out_sub)).trans card_boundary_grid_le
    have hcard_in : (gluedIn S δ).card ≤ S.card := Finset.card_filter_le _ _
    have h1 := (Finset.card_union_le (gluedIn S δ ∪ gluedMid S M δ u) (gluedOut m M δ)).trans
      (Nat.add_le_add_right (Finset.card_union_le (gluedIn S δ) (gluedMid S M δ u)) _)
    change S_star.card ≤ _ at h1; linarith
  exact ⟨hdom_star, hS_star_props, hcard_star⟩

/-- **Step 5:** Interior preservation and outer paraboloid dominance of `gluedSet S M δ u`. -/
private lemma gluedSet_envelope_props {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hI_sub : unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))
    {δ_min δ η : ℝ} (hδ_min_pos : 0 < δ_min) (hδ_ge : δ_min ≤ δ) (hη_nn : 0 ≤ η)
    (hη_bound : ∀ x ∈ innerCube m δ_min, |lowerEnvelope S x - ‖x‖ ^ 2| ≤ η)
    (hη_small : 3 * Real.sqrt (2 * η) < δ_min / 8)
    {M : ℕ} {u : EuclideanSpace ℝ (Fin m)}
    (hdom_star :
      convexHull ℝ (Prod.fst '' (gluedSet S M δ u : Set (EuclideanSpace ℝ (Fin m) × ℝ))) =
        unitCube m)
    (hS_star_lo : ∀ q ∈ gluedSet S M δ u, ‖q.1‖ ^ 2 - η ≤ q.2) :
    let S_star := gluedSet S M δ u
    (∀ x ∈ innerCube m (3 * δ), lowerEnvelope S x ≤ lowerEnvelope S_star x) ∧
    (∀ x ∈ innerCube m (5 * δ), lowerEnvelope S_star x = lowerEnvelope S x) ∧
    (∀ x ∈ unitCube m \ innerCube m (3 * δ), ‖x‖ ^ 2 ≤ lowerEnvelope S_star x) := by
  classical
  set P₀ : Set (EuclideanSpace ℝ (Fin m)) :=
    convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)))
  set S_star := gluedSet S M δ u
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ_min_pos hδ_ge
  have hB_sub : glueShell m δ ⊆ unitCube m :=
    sdiff_subset.trans (innerCube_subset_unitCube (by linarith))
  obtain ⟨n₀, p₀, b₀, hrepr₀, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope
    ((interior_unitCube_nonempty m).mono (interior_mono hI_sub))
  have hh_conv : ConvexOn ℝ P₀ (lowerEnvelope S) := convexOn_lowerEnvelope S
  have hsupp : ∀ x ∈ unitCube m, ∃ j : Fin (n₀ + 1),
      ⟪p₀ j, x⟫ + b₀ j = lowerEnvelope S x ∧
      ∀ y ∈ P₀, ⟪p₀ j, y⟫ + b₀ j ≤ lowerEnvelope S y := fun x hxI => by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin (n₀ + 1) => ⟪p₀ l, x⟫ + b₀ l)
    exact ⟨j, by rw [← hrepr₀ x (hI_sub hxI)]; exact hj.symm,
      fun y hy => by rw [← hrepr₀ y hy]; exact le_piecewiseAffineMax p₀ b₀ j y⟩
  have h_le_hstar : ∀ x ∈ innerCube m (3 * δ), lowerEnvelope S x ≤ lowerEnvelope S_star x := by
    intro x hx
    have hxI : x ∈ unitCube m := innerCube_subset_unitCube (by linarith) hx
    obtain ⟨j, hLx, hL_le_P₀⟩ := hsupp x hxI
    have hsep := (supporting_lt_of_dist_ge hh_conv (δ := δ_min) (ρ := δ / 8) (by positivity)
      hη_nn (by linarith) ((innerCube_subset_unitCube hδ_min_pos.le).trans hI_sub) hη_bound
      hL_le_P₀ (innerCube_mono (by linarith : δ_min + δ / 8 ≤ 3 * δ) hx) hLx).1
    have hL_star : ∀ q ∈ (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
        ⟪p₀ j, q.1⟫ + b₀ j ≤ q.2 := by
      intro q hq
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · have hqS := (Finset.mem_filter.mp h1a).1
          exact (hL_le_P₀ q.1 (subset_convexHull ℝ _ ⟨q, hqS, rfl⟩)).trans
            (lowerEnvelope_le_of_mem_convexHull (subset_convexHull ℝ _ hqS))
        · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
          exact (hL_le_P₀ _ (hI_sub (hB_sub (Finset.mem_filter.mp hz).2))).trans (le_max_right _ _)
      · rcases Finset.mem_image.mp h3 with ⟨z, hz, rfl⟩
        have hdist : δ / 8 ≤ ‖unshiftedGridPt M (fun i => (z i).val) - x‖ := by
          rw [norm_sub_rev]
          linarith [le_norm_sub_of_mem_innerCube_not_mem hx (Finset.mem_filter.mp hz).2]
        linarith [hsep _ hdist]
    linarith [affine_le_lowerEnvelope hL_star (hdom_star.symm ▸ hxI)]
  have hstar_eq_h : ∀ x ∈ innerCube m (5 * δ), lowerEnvelope S_star x = lowerEnvelope S x := by
    intro x hx
    apply le_antisymm ?_ (h_le_hstar x (innerCube_mono (by linarith) hx))
    have hxI : x ∈ unitCube m := innerCube_subset_unitCube (by linarith) hx
    have hmem : (x, lowerEnvelope S x) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)) :=
      mem_convexHull_lowerEnvelope (hI_sub hxI)
    rw [Finset.convexHull_eq] at hmem
    rcases hmem with ⟨w, hw0, hw1, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    obtain ⟨j, hLx, hL_le_P₀⟩ := hsupp x hxI
    have hsep := (supporting_lt_of_dist_ge hh_conv (δ := δ_min) (ρ := δ / 8) (by positivity)
      hη_nn (by linarith) ((innerCube_subset_unitCube hδ_min_pos.le).trans hI_sub) hη_bound
      hL_le_P₀ (innerCube_mono (by linarith : δ_min + δ / 8 ≤ 5 * δ) hx) hLx).2
    have hsupp_in : ∀ q ∈ S, 0 < w q → q ∈ gluedIn S δ := by
      intro q hq hwq
      have hterm_le : ∀ r ∈ S, w r * (⟪p₀ j, r.1⟫ + b₀ j) ≤ w r * r.2 := fun r hr =>
        mul_le_mul_of_nonneg_left
          ((hL_le_P₀ r.1 (subset_convexHull ℝ _ ⟨r, hr, rfl⟩)).trans
            (lowerEnvelope_le_of_mem_convexHull (subset_convexHull ℝ _ hr))) (hw0 r hr)
      have hsum_eq : ∑ r ∈ S, w r * (⟪p₀ j, r.1⟫ + b₀ j) = ∑ r ∈ S, w r * r.2 := by
        have h1 : ∑ r ∈ S, w r • r.1 = x := by
          have := congrArg Prod.fst hcm; simpa [Prod.fst_sum] using this
        have h2 : ∑ r ∈ S, w r * r.2 = lowerEnvelope S x := by
          have := congrArg Prod.snd hcm; simpa [Prod.snd_sum] using this
        rw [h2, ← hLx, ← h1, inner_sum]
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, inner_smul_right]
      have hq_eq : w q * (⟪p₀ j, q.1⟫ + b₀ j) = w q * q.2 := by
        by_contra hne
        linarith [Finset.sum_lt_sum hterm_le ⟨q, hq, lt_of_le_of_ne (hterm_le q hq) hne⟩]
      have hLq_eq : ⟪p₀ j, q.1⟫ + b₀ j = lowerEnvelope S q.1 := by
        have h1 : ⟪p₀ j, q.1⟫ + b₀ j = q.2 := mul_left_cancel₀ hwq.ne' hq_eq
        have h2 := hL_le_P₀ q.1 (subset_convexHull ℝ _ ⟨q, hq, rfl⟩)
        have h3 : lowerEnvelope S q.1 ≤ q.2 :=
          lowerEnvelope_le_of_mem_convexHull (subset_convexHull ℝ _ hq)
        linarith
      have hdist_lt : ‖q.1 - x‖ < δ / 8 := by
        by_contra hge; push Not at hge
        exact (hsep q.1 (subset_convexHull ℝ _ ⟨q, hq, rfl⟩) hge).ne hLq_eq
      refine Finset.mem_filter.mpr ⟨hq, fun r => ?_⟩
      have hab := abs_lt.mp ((show |q.1 r - x r| ≤ ‖q.1 - x‖ by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q.1 - x) r).trans_lt hdist_lt)
      exact ⟨by linarith [(hx r).1, hab.1], by linarith [(hx r).2, hab.2]⟩
    have hw_zero : ∀ q ∈ S, q ∉ gluedIn S δ → w q = 0 := fun q hq hnot =>
      le_antisymm (by by_contra hpos; push Not at hpos; exact hnot (hsupp_in q hq hpos)) (hw0 q hq)
    have hw_sum_in : ∑ q ∈ gluedIn S δ, w q = 1 :=
      (Finset.sum_subset (Finset.filter_subset _ _) hw_zero).trans hw1
    have hcm_in : (gluedIn S δ).centerMass w id = (x, lowerEnvelope S x) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum_in, ← hcm]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => by
        simp [hw_zero q hq hnot]
    exact lowerEnvelope_le_of_mem_convexHull (hcm_in ▸ (convex_convexHull ℝ _).centerMass_mem
      (fun q hq => hw0 q (Finset.mem_filter.mp hq).1) (by linarith)
      fun q hq => subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ hq))))
  have hq_le_hstar : ∀ x ∈ unitCube m \ innerCube m (3 * δ),
      ‖x‖ ^ 2 ≤ lowerEnvelope S_star x := by
    intro x ⟨hxI, hxnot⟩
    have hT_le : ∀ q ∈ (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
        ⟪(2 : ℝ) • x, q.1⟫ + (-‖x‖ ^ 2) ≤ q.2 := by
      intro q hq
      have hident : ⟪(2 : ℝ) • x, q.1⟫ + (-‖x‖ ^ 2) = ‖q.1‖ ^ 2 - ‖q.1 - x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_left]; simp [real_inner_comm]; ring
      rw [hident]
      have hq' := Finset.mem_coe.mp hq
      rcases Finset.mem_union.mp hq' with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · have hdist : δ ≤ ‖q.1 - x‖ := by
            linarith [le_norm_sub_of_mem_innerCube_not_mem (Finset.mem_filter.mp h1a).2 hxnot]
          have hη_lt : η < δ ^ 2 := by
            have hs : Real.sqrt (2 * η) < δ / 24 := by linarith
            have hsq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [Real.sq_sqrt (by linarith)] at hsq; nlinarith
          have hdist_sq : δ ^ 2 ≤ ‖q.1 - x‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hdist 2
          linarith [hS_star_lo q hq']
        · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
          have := le_max_left (‖shiftedGridPt M u fun i => (z i).val‖ ^ 2)
            (lowerEnvelope S (shiftedGridPt M u fun i => (z i).val))
          nlinarith [sq_nonneg ‖shiftedGridPt M u (fun i => (z i).val) - x‖]
      · rcases Finset.mem_image.mp h3 with ⟨z, _, rfl⟩
        nlinarith [sq_nonneg ‖unshiftedGridPt M (fun i => (z i).val) - x‖]
    have hTx := affine_le_lowerEnvelope hT_le (hdom_star.symm ▸ hxI)
    have hTxx : ⟪(2 : ℝ) • x, x⟫ + (-‖x‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
    linarith
  exact ⟨h_le_hstar, hstar_eq_h, hq_le_hstar⟩

/-- Multilinear Bernoulli upper bound on a grid cell `[a_i, a_i + M⁻¹]`. -/
private lemma lowerEnvelope_le_bern_cell {m M : ℕ} (hM : 1 ≤ M)
    {S_star : Finset (EuclideanSpace ℝ (Fin m) × ℝ)} (a : Fin m → ℝ) (v : (Fin m → Bool) → ℝ)
    (hv_mem : ∀ σ : Fin m → Bool,
      (WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0),
        ‖WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0)‖ ^ 2 + v σ) ∈ S_star)
    (x : EuclideanSpace ℝ (Fin m)) (hx : ∀ i, x i ∈ Icc (a i) (a i + (M : ℝ)⁻¹)) :
    lowerEnvelope S_star x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) +
      ∑ σ : Fin m → Bool, bernWeight (fun i => (M : ℝ) * (x i - a i)) σ * v σ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let t : Fin m → ℝ := fun i => (M : ℝ) * (x i - a i)
  have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨mul_nonneg hM_pos.le (sub_nonneg.mpr (hx i).1),
     (mul_le_mul_of_nonneg_left (by linarith [(hx i).2]) hM_pos.le).trans_eq
       (mul_inv_cancel₀ hM_pos.ne')⟩
  let w : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) := fun σ =>
    WithLp.toLp 2 fun i => a i + if σ i then (M : ℝ)⁻¹ else 0
  have hsum_w : ∑ σ : Fin m → Bool, bernWeight t σ • w σ = x := by
    ext i
    rw [show (∑ σ : Fin m → Bool, bernWeight t σ • w σ) i =
        ∑ σ : Fin m → Bool, (bernWeight t σ • w σ) i from by
      change (WithLp.ofLp (∑ σ : Fin m → Bool, bernWeight t σ • w σ)) i = _
      simp [Finset.sum_apply]]
    have hcoord : ∀ σ : Fin m → Bool, (bernWeight t σ • w σ) i =
        bernWeight t σ * (if σ i then a i + (M : ℝ)⁻¹ else a i) := fun σ => by
      change bernWeight t σ * (a i + if σ i then (M : ℝ)⁻¹ else 0) = _; split_ifs <;> ring
    simp_rw [hcoord, sum_bernWeight_coord]; dsimp only [t]; field_simp [hM_pos.ne']; ring
  have hsum_sq : ∑ σ : Fin m → Bool, bernWeight t σ * ‖w σ‖ ^ 2 ≤
      ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord_sq : ∀ i : Fin m,
        ∑ σ : Fin m → Bool, bernWeight t σ * (w σ i) ^ 2 ≤
          (x i) ^ 2 + 1 / (4 * (M : ℝ) ^ 2) := fun i => by
      have hpt : ∀ σ : Fin m → Bool, bernWeight t σ * (w σ i) ^ 2 =
          bernWeight t σ * (if σ i then (a i + (M : ℝ)⁻¹) ^ 2 else (a i) ^ 2) := fun σ => by
        change bernWeight t σ * (a i + if σ i then (M : ℝ)⁻¹ else 0) ^ 2 = _; split_ifs <;> ring
      simp_rw [hpt, sum_bernWeight_coord]
      have hdiff : t i * (a i + (M : ℝ)⁻¹) ^ 2 + (1 - t i) * (a i) ^ 2 - (x i) ^ 2 =
          t i * (1 - t i) / (M : ℝ) ^ 2 := by
        have hxi : x i = a i + t i * (M : ℝ)⁻¹ := by dsimp only [t]; field_simp [hM_pos.ne']; ring
        rw [hxi]; field_simp [hM_pos.ne']; ring
      have hvar : t i * (1 - t i) ≤ 1 / 4 := by nlinarith [sq_nonneg (t i - 1 / 2)]
      have hdiv : t i * (1 - t i) / (M : ℝ) ^ 2 ≤ 1 / (4 * (M : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (by positivity)]
        nlinarith [sq_pos_of_pos hM_pos]
      linarith
    exact (Finset.sum_le_sum fun i _ => hcoord_sq i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring)
  have hmem_ch : (x, ∑ σ : Fin m → Bool, bernWeight t σ * (‖w σ‖ ^ 2 + v σ)) ∈
      convexHull ℝ (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ)) := by
    have hcm : Finset.univ.centerMass (bernWeight t) (fun σ => (w σ, ‖w σ‖ ^ 2 + v σ)) =
        (x, ∑ σ : Fin m → Bool, bernWeight t σ * (‖w σ‖ ^ 2 + v σ)) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ (sum_bernWeight t)]
      exact Prod.ext (by simpa [Prod.fst_sum] using hsum_w) (by simp [Prod.snd_sum])
    exact hcm ▸ (convex_convexHull ℝ _).centerMass_mem (fun σ _ => bernWeight_nonneg ht σ)
      (by rw [sum_bernWeight]; exact zero_lt_one)
      fun σ _ => subset_convexHull ℝ _ (Finset.mem_coe.mpr (hv_mem σ))
  have hle := lowerEnvelope_le_of_mem_convexHull hmem_ch
  simp_rw [mul_add, Finset.sum_add_distrib] at hle; linarith

/-- **Step 6:** Multilinear Bernoulli upper bounds on `lowerEnvelope (gluedSet S M δ u)` in the
outer unshifted region `I \ I_{9/4 δ}` and the shifted collar `I_{9/4 δ} \ I_{5 δ}`. -/
private lemma gluedSet_bern_upper_bounds {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    {δ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hM_step : (1 : ℝ) / (M : ℝ) < δ / 16)
    {u : EuclideanSpace ℝ (Fin m)} (huI : u ∈ unitCube m) :
    let S_star := gluedSet S M δ u
    (∀ x ∈ unitCube m \ innerCube m ((9 / 4) * δ),
      lowerEnvelope S_star x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2)) ∧
    (∀ (z : Fin m → Fin M) (x : EuclideanSpace ℝ (Fin m)),
      x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ) →
      x ∈ shiftCell M u z → shiftCellValid M z →
      lowerEnvelope S_star x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) +
        ∑ σ : Fin m → Bool,
          bernWeight (fun i => (M : ℝ) * (x i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ *
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)) ∧
    (∀ x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ),
      ∃ z : Fin m → Fin M, x ∈ shiftCell M u z ∧ shiftCellValid M z) := by
  classical
  set S_star := gluedSet S M δ u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep' : (M : ℝ)⁻¹ < δ / 16 := by rw [← one_div]; exact hM_step
  have hδ_pos : 0 < δ := by have : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos; linarith
  have hC2_ub : ∀ x ∈ unitCube m \ innerCube m ((9 / 4) * δ),
      lowerEnvelope S_star x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
    intro x ⟨hxI, hxnot⟩
    let z : Fin m → Fin M := fun i =>
      if hlt : Nat.floor ((M : ℝ) * x i) < M then ⟨Nat.floor ((M : ℝ) * x i), hlt⟩
      else ⟨M - 1, by omega⟩
    let a : Fin m → ℝ := fun i => ((z i : ℕ) : ℝ) / (M : ℝ)
    have hxa : ∀ i, x i ∈ Icc (a i) (a i + (M : ℝ)⁻¹) := fun i => by
      dsimp only [a, z]
      have hx0 : 0 ≤ (M : ℝ) * x i := mul_nonneg hM_pos.le (hxI i).1
      have hx1 : (M : ℝ) * x i ≤ (M : ℝ) := by nlinarith [(hxI i).2]
      split_ifs with hlt
      · refine ⟨(div_le_iff₀' hM_pos).mpr (Nat.floor_le hx0), ?_⟩
        rw [show ((Nat.floor ((M : ℝ) * x i) : ℕ) : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ =
          (((Nat.floor ((M : ℝ) * x i) : ℕ) : ℝ) + 1) / (M : ℝ) by field_simp [hM_pos.ne'],
          le_div_iff₀' hM_pos]
        exact (Nat.lt_floor_add_one _).le
      · push Not at hlt
        have hge : (M : ℝ) ≤ (M : ℝ) * x i := le_trans (by exact_mod_cast hlt) (Nat.floor_le hx0)
        have hMm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
        refine ⟨(div_le_iff₀' hM_pos).mpr (by linarith), ?_⟩
        rw [show ((M - 1 : ℕ) : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ =
          (((M - 1 : ℕ) : ℝ) + 1) / (M : ℝ) by field_simp [hM_pos.ne'], le_div_iff₀' hM_pos]
        linarith
    have hv_mem : ∀ σ : Fin m → Bool,
        (WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0),
          ‖WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0)‖ ^ 2 + (0 : ℝ)) ∈
          S_star := fun σ => by
      let z' : Fin m → Fin (M + 1) := fun i =>
        ⟨(z i : ℕ) + if σ i then 1 else 0, by have := (z i).isLt; split_ifs <;> omega⟩
      have hw : unshiftedGridPt M (fun i => (z' i).val) =
          WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0) := by
        ext i; dsimp only [unshiftedGridPt, z', a]
        split_ifs
        · push_cast; field_simp [hM_pos.ne']
        · simp
      have hnot_out : unshiftedGridPt M (fun i => (z' i).val) ∉ innerCube m ((5 / 2) * δ) := by
        simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hxnot ⊢
        rcases hxnot with ⟨r, hr | hr⟩
        · refine ⟨r, Or.inl ?_⟩
          rw [hw]; change a r + (if σ r then (M : ℝ)⁻¹ else 0) < (5 / 2) * δ
          have hxr := (hxa r).1; split_ifs <;> linarith
        · refine ⟨r, Or.inr ?_⟩
          rw [hw]; change 1 - (5 / 2) * δ < a r + (if σ r then (M : ℝ)⁻¹ else 0)
          have hxr := (hxa r).2; split_ifs <;> linarith
      rw [add_zero]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ z', hnot_out⟩, by simp [hw]⟩)
    simpa using lowerEnvelope_le_bern_cell hM a (fun _ => 0) hv_mem x hxa
  have hC1_cell_ub : ∀ (z : Fin m → Fin M) (x : EuclideanSpace ℝ (Fin m)),
      x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ) →
      x ∈ shiftCell M u z → shiftCellValid M z →
      lowerEnvelope S_star x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) +
        ∑ σ : Fin m → Bool,
          bernWeight (fun i => (M : ℝ) * (x i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ *
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) := by
    intro z x ⟨hxin, hxnot⟩ hxz hz_succ
    let a : Fin m → ℝ := fun i => (((z i : ℕ) : ℝ) + u i) / (M : ℝ)
    have hxa : ∀ i, x i ∈ Icc (a i) (a i + (M : ℝ)⁻¹) := fun i => by
      simpa [a, add_div] using hxz i
    have hw_in_B : ∀ σ : Fin m → Bool,
        shiftedGridPt M u (fun i => (z i : ℕ) + if σ i then 1 else 0) ∈ glueShell m δ := fun σ => by
      have hdiff : ∀ i,
          |shiftedGridPt M u (fun j => (z j : ℕ) + if σ j then 1 else 0) i - x i| ≤
            (M : ℝ)⁻¹ := fun i => by
        change |((((z i : ℕ) + if σ i then 1 else 0 : ℕ) : ℝ) + u i) / (M : ℝ) - x i| ≤ (M : ℝ)⁻¹
        have h1 := (hxa i).1; have h2 := (hxa i).2; dsimp only [a] at h1 h2
        have hadd : (((z i : ℕ) : ℝ) + 1 + u i) / (M : ℝ) =
            (((z i : ℕ) : ℝ) + u i) / (M : ℝ) + (M : ℝ)⁻¹ := by field_simp [hM_pos.ne']; ring
        rw [abs_le]
        split_ifs <;> push_cast <;> (try simp only [add_zero]) <;> exact ⟨by linarith, by linarith⟩
      refine ⟨fun i => ?_, ?_⟩
      · have hd := abs_le.mp (hdiff i)
        exact ⟨by linarith [(hxin i).1, hd.1], by linarith [(hxin i).2, hd.2]⟩
      · simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hxnot ⊢
        rcases hxnot with ⟨r, hr | hr⟩
        · exact ⟨r, Or.inl (by linarith [(abs_le.mp (hdiff r)).2])⟩
        · exact ⟨r, Or.inr (by linarith [(abs_le.mp (hdiff r)).1])⟩
    have hv_mem : ∀ σ : Fin m → Bool,
        (WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0),
          ‖WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0)‖ ^ 2 +
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)) ∈
          S_star := fun σ => by
      let z' : Fin m → Fin M := fun i => ⟨(z i : ℕ) + if σ i then 1 else 0, hz_succ σ i⟩
      have hw : shiftedGridPt M u (fun i => (z' i).val) =
          WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0) := by
        ext i; dsimp only [shiftedGridPt, z', a]
        split_ifs <;> push_cast <;> field_simp [hM_pos.ne'] <;> ring
      have hval : ‖shiftedGridPt M u (fun i => (z' i).val)‖ ^ 2 +
            glueExcess S δ (shiftedGridPt M u fun i => (z' i).val) =
          max (‖shiftedGridPt M u (fun i => (z' i).val)‖ ^ 2)
            (lowerEnvelope S (shiftedGridPt M u fun i => (z' i).val)) := by
        have hB' : shiftedGridPt M u (fun i => (z' i).val) ∈ glueShell m δ := hw_in_B σ
        unfold glueExcess; simp only [hB', ↓reduceIte]
        rcases le_total (lowerEnvelope S (shiftedGridPt M u fun i => (z' i).val))
            (‖shiftedGridPt M u (fun i => (z' i).val)‖ ^ 2) with hle | hle
        · rw [max_eq_right (sub_nonpos.mpr hle), add_zero, max_eq_left hle]
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right hle]; ring
      change (WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0),
        ‖WithLp.toLp 2 (fun i => a i + if σ i then (M : ℝ)⁻¹ else 0)‖ ^ 2 +
          glueExcess S δ (shiftedGridPt M u fun i => (z' i).val)) ∈ S_star
      rw [← hw, hval]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ z', hw_in_B σ⟩, rfl⟩))
    exact lowerEnvelope_le_bern_cell hM a _ hv_mem x hxa
  have hC1_ex : ∀ x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ),
      ∃ z : Fin m → Fin M, x ∈ shiftCell M u z ∧ shiftCellValid M z := by
    intro x hx
    have hδM : 16 < δ * (M : ℝ) := by have := (div_lt_iff₀ hM_pos).mp hM_step; linarith
    have hval_ge : ∀ i : Fin m, 0 ≤ (M : ℝ) * x i - u i := fun i => by
      have h1 := (hx.1 i).1; have hu2 := (huI i).2; nlinarith
    have hval_lt : ∀ i : Fin m, (M : ℝ) * x i - u i + 1 < (M : ℝ) := fun i => by
      have h2 := (hx.1 i).2; have hu1 := (huI i).1; nlinarith
    let z : Fin m → Fin M := fun i =>
      ⟨Nat.floor ((M : ℝ) * x i - u i), by
        have hfl : ((Nat.floor ((M : ℝ) * x i - u i) : ℕ) : ℝ) < (M : ℝ) :=
          (Nat.floor_le (hval_ge i)).trans_lt (by linarith [hval_lt i])
        exact_mod_cast hfl⟩
    have hz_succ : shiftCellValid M z := fun σ i => by
      have hfl : ((z i : ℕ) : ℝ) + 1 < (M : ℝ) :=
        (add_le_add (Nat.floor_le (hval_ge i)) le_rfl).trans_lt (hval_lt i)
      have hlt : (z i : ℕ) + 1 < M := by exact_mod_cast hfl
      split_ifs <;> omega
    have hxz : x ∈ shiftCell M u z := fun i => by
      dsimp only [z]
      have h1 := Nat.floor_le (hval_ge i)
      have h2 := (Nat.lt_floor_add_one ((M : ℝ) * x i - u i)).le
      have hadd : ((Nat.floor ((M : ℝ) * x i - u i) : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ) +
          (M : ℝ)⁻¹ = (((Nat.floor ((M : ℝ) * x i - u i) : ℕ) : ℝ) + u i + 1) / (M : ℝ) := by
        field_simp [hM_pos.ne']
      rw [← add_div]
      refine ⟨(div_le_iff₀' hM_pos).mpr (by linarith), ?_⟩
      rw [add_div, hadd, le_div_iff₀' hM_pos]; linarith
    exact ⟨z, hxz, hz_succ⟩
  exact ⟨hC2_ub, hC1_cell_ub, hC1_ex⟩

/-- Bundled pointwise bounds for the boundary-glued envelope `gluedSet S M δ u`. -/
private structure GluedEnvelopeBounds {m : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)) (M : ℕ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : Prop where
  le_hstar : ∀ x ∈ innerCube m (3 * δ),
    lowerEnvelope S x ≤ lowerEnvelope (gluedSet S M δ u) x
  eq_h : ∀ x ∈ innerCube m (5 * δ),
    lowerEnvelope (gluedSet S M δ u) x = lowerEnvelope S x
  q_le_hstar : ∀ x ∈ unitCube m \ innerCube m (3 * δ),
    ‖x‖ ^ 2 ≤ lowerEnvelope (gluedSet S M δ u) x
  C2_ub : ∀ x ∈ unitCube m \ innerCube m ((9 / 4) * δ),
    lowerEnvelope (gluedSet S M δ u) x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2)
  C1_cell_ub : ∀ (z : Fin m → Fin M) (x : EuclideanSpace ℝ (Fin m)),
    x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ) →
    x ∈ shiftCell M u z → shiftCellValid M z →
    lowerEnvelope (gluedSet S M δ u) x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) +
      ∑ σ : Fin m → Bool,
        bernWeight (fun i => (M : ℝ) * (x i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ *
          glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)
  C1_ex : ∀ x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ),
    ∃ z : Fin m → Fin M, x ∈ shiftCell M u z ∧ shiftCellValid M z

/-- On the unshifted `M`-grid cell containing a non-grid outer point `x₂ ∈ I \ I_{3/2 δ}`,
`lowerEnvelope (gluedSet S M δ u)` agrees with the quadratic-interpolating affine function
`y ↦ ⟪2 • c_z, y⟫ + d_z` with interior center `2 * c_z r ∈ Ioo 0 2`. -/
private lemma gluedSet_eq_gridCell_affine {m M : ℕ} (hM : 1 ≤ M)
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)} {δ η : ℝ} (hδ_pos : 0 < δ)
    (hM_step : (1 : ℝ) / (M : ℝ) < δ / 16)
    (hM_quad : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < δ ^ 2 / 16)
    {u x₂ : EuclideanSpace ℝ (Fin m)}
    (hdom_star :
      convexHull ℝ (Prod.fst '' (gluedSet S M δ u : Set (EuclideanSpace ℝ (Fin m) × ℝ))) =
        unitCube m)
    (hS_star_props : ∀ q ∈ gluedSet S M δ u, ‖q.1‖ ^ 2 - η ≤ q.2)
    (hx₂_I : x₂ ∈ unitCube m) (hx₂_not : x₂ ∉ innerCube m ((3 / 2) * δ))
    (hx₂_notZ : ∀ i : Fin m, ¬∃ k : ℤ, (M : ℝ) * x₂ i = (k : ℝ)) :
    ∃ (c_z : EuclideanSpace ℝ (Fin m)) (d_z : ℝ) (a_z b_z : Fin m → ℝ),
      (∀ r, 2 * c_z r ∈ Ioo (0 : ℝ) 2) ∧ (∀ i, x₂ i ∈ Ioo (a_z i) (b_z i)) ∧
      (∀ y : EuclideanSpace ℝ (Fin m), (∀ i, y i ∈ Icc (a_z i) (b_z i)) →
        lowerEnvelope (gluedSet S M δ u) y = ⟪(2 : ℝ) • c_z, y⟫ + d_z) := by
  classical
  set S_star := gluedSet S M δ u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep' : (M : ℝ)⁻¹ < δ / 16 := by rw [← one_div]; exact hM_step
  have hx₂_pos : ∀ i, 0 < x₂ i ∧ x₂ i < 1 := fun i =>
    ⟨lt_of_le_of_ne (hx₂_I i).1 fun h0 => hx₂_notZ i ⟨0, by simp [← h0]⟩,
     lt_of_le_of_ne (hx₂_I i).2 fun h1 => hx₂_notZ i ⟨(M : ℤ), by simp [h1]⟩⟩
  let z : Fin m → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * x₂ i), by
      have hlt : ((Nat.floor ((M : ℝ) * x₂ i) : ℕ) : ℝ) < (M : ℝ) :=
        (Nat.floor_le (mul_nonneg hM_pos.le (hx₂_pos i).1.le)).trans_lt
          (by nlinarith [(hx₂_pos i).2])
      exact_mod_cast hlt⟩
  let a_z : Fin m → ℝ := fun i => ((z i : ℕ) : ℝ) / (M : ℝ)
  let b_z : Fin m → ℝ := fun i => (((z i : ℕ) : ℝ) + 1) / (M : ℝ)
  let c_z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => (a_z i + b_z i) / 2
  let d_z : ℝ := -∑ i : Fin m, a_z i * b_z i
  have hba : ∀ i, b_z i = a_z i + (M : ℝ)⁻¹ := fun i => by
    dsimp only [a_z, b_z]; field_simp [hM_pos.ne']
  have hx₂_open : ∀ i, x₂ i ∈ Ioo (a_z i) (b_z i) := fun i => by
    dsimp only [a_z, b_z, z]
    refine ⟨(div_lt_iff₀' hM_pos).mpr
      (lt_of_le_of_ne (Nat.floor_le (mul_nonneg hM_pos.le (hx₂_pos i).1.le)) fun heq =>
        hx₂_notZ i ⟨(Nat.floor ((M : ℝ) * x₂ i) : ℤ), by exact_mod_cast heq.symm⟩),
      (lt_div_iff₀' hM_pos).mpr (Nat.lt_floor_add_one _)⟩
  have hLz_prod : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖y‖ ^ 2 - (⟪(2 : ℝ) • c_z, y⟫ + d_z) = ∑ i : Fin m, (y i - a_z i) * (y i - b_z i) := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, RCLike.conj_to_real, d_z, Real.norm_eq_abs, sq_abs]
    rw [sub_add_eq_sub_sub, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change (y i) ^ 2 - 2 * (y i * ((a_z i + b_z i) / 2)) + a_z i * b_z i = _; ring
  have hLz_norm : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖y‖ ^ 2 - (⟪(2 : ℝ) • c_z, y⟫ + d_z) = ‖y - c_z‖ ^ 2 - (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
    intro y; rw [hLz_prod y, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin m, (y i - a_z i) * (y i - b_z i) =
        ‖(y - c_z) i‖ ^ 2 - 1 / (4 * (M : ℝ) ^ 2) := fun i => by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      change (y i - a_z i) * (y i - b_z i) =
        (y i - (a_z i + b_z i) / 2) ^ 2 - 1 / (4 * (M : ℝ) ^ 2)
      have hsq : (b_z i - a_z i) ^ 2 / 4 = 1 / (4 * (M : ℝ) ^ 2) := by
        rw [hba i, add_sub_cancel_left, inv_pow]; ring
      linarith [show (y i - a_z i) * (y i - b_z i) =
        (y i - (a_z i + b_z i) / 2) ^ 2 - (b_z i - a_z i) ^ 2 / 4 by ring]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hLz_le_star : ∀ q ∈ (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
      ⟪(2 : ℝ) • c_z, q.1⟫ + d_z ≤ q.2 := by
    intro q hq; have hq' := Finset.mem_coe.mp hq
    rcases Finset.mem_union.mp hq' with h1 | h3
    · have hq_2δ : q.1 ∈ innerCube m (2 * δ) := by
        rcases Finset.mem_union.mp h1 with h1a | h2
        · exact innerCube_mono (by linarith) (Finset.mem_filter.mp h1a).2
        · rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.mp hw).2.1
      have hnot_x₂ := hx₂_not
      simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hnot_x₂
      have hinv_nn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hM_pos.le
      have hdist : δ / 4 ≤ ‖q.1 - c_z‖ := by
        rcases hnot_x₂ with ⟨i₀, hi₀ | hi₀⟩
        · have hc := PiLp.norm_apply_le (q.1 - c_z) i₀
          rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
          have hcz_le : c_z i₀ ≤ x₂ i₀ + (M : ℝ)⁻¹ := by
            change (a_z i₀ + b_z i₀) / 2 ≤ x₂ i₀ + (M : ℝ)⁻¹; linarith [(hx₂_open i₀).1, hba i₀]
          linarith [(hq_2δ i₀).1, le_abs_self (q.1 i₀ - c_z i₀)]
        · have hc := PiLp.norm_apply_le (q.1 - c_z) i₀
          rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
          have hcz_ge : x₂ i₀ - (M : ℝ)⁻¹ ≤ c_z i₀ := by
            change x₂ i₀ - (M : ℝ)⁻¹ ≤ (a_z i₀ + b_z i₀) / 2; linarith [(hx₂_open i₀).2, hba i₀]
          linarith [(hq_2δ i₀).2, neg_le_abs (q.1 i₀ - c_z i₀)]
      have hdist_sq : (δ / 4) ^ 2 ≤ ‖q.1 - c_z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
      linarith [hS_star_props q hq', hLz_norm q.1]
    · rcases Finset.mem_image.mp h3 with ⟨w, _, rfl⟩
      have hprod_nn : 0 ≤ ∑ i : Fin m,
          (unshiftedGridPt M (fun i => (w i).val) i - a_z i) *
            (unshiftedGridPt M (fun i => (w i).val) i - b_z i) :=
        Finset.sum_nonneg fun i _ => by
          change 0 ≤ (((w i : ℕ) : ℝ) / (M : ℝ) - ((z i : ℕ) : ℝ) / (M : ℝ)) *
            (((w i : ℕ) : ℝ) / (M : ℝ) - (((z i : ℕ) : ℝ) + 1) / (M : ℝ))
          rcases le_or_gt (w i : ℕ) (z i : ℕ) with hle | hgt
          · have h1 : ((w i : ℕ) : ℝ) ≤ ((z i : ℕ) : ℝ) := by exact_mod_cast hle
            exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr (div_le_div_of_nonneg_right h1 hM_pos.le))
              (sub_nonpos.mpr (div_le_div_of_nonneg_right (by linarith) hM_pos.le))
          · have h1 : ((z i : ℕ) : ℝ) + 1 ≤ ((w i : ℕ) : ℝ) := by exact_mod_cast hgt
            exact mul_nonneg
              (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hM_pos.le))
              (sub_nonneg.mpr (div_le_div_of_nonneg_right h1 hM_pos.le))
      linarith [hLz_prod (unshiftedGridPt M fun i => (w i).val)]
  refine ⟨c_z, d_z, a_z, b_z, fun r => ?_, hx₂_open, fun y hy => ?_⟩
  · rw [show 2 * c_z r = (((z r : ℕ) : ℝ) + (((z r : ℕ) : ℝ) + 1)) / (M : ℝ) from by
      change 2 * ((((z r : ℕ) : ℝ) / (M : ℝ) + (((z r : ℕ) : ℝ) + 1) / (M : ℝ)) / 2) = _; ring]
    have hz_lt : ((z r : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (z r).isLt
    exact ⟨by positivity, (div_lt_iff₀ hM_pos).mpr (by linarith)⟩
  · have hyI : y ∈ unitCube m := fun i =>
      ⟨(div_nonneg (Nat.cast_nonneg _) hM_pos.le).trans (hy i).1,
       (hy i).2.trans ((div_le_one hM_pos).mpr (by exact_mod_cast (z i).isLt))⟩
    apply le_antisymm ?_ (affine_le_lowerEnvelope hLz_le_star (hdom_star.symm ▸ hyI))
    let t : Fin m → ℝ := fun i => (M : ℝ) * (y i - a_z i)
    have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨mul_nonneg hM_pos.le (sub_nonneg.mpr (hy i).1),
       (mul_le_mul_of_nonneg_left (by linarith [(hy i).2, hba i]) hM_pos.le).trans_eq
         (mul_inv_cancel₀ hM_pos.ne')⟩
    let wc : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) := fun σ =>
      WithLp.toLp 2 fun i => if σ i then b_z i else a_z i
    have hwc_in : ∀ σ : Fin m → Bool, (wc σ, ‖wc σ‖ ^ 2) ∈ S_star := fun σ => by
      let z' : Fin m → Fin (M + 1) := fun i =>
        ⟨(z i : ℕ) + if σ i then 1 else 0, by have := (z i).isLt; split_ifs <;> omega⟩
      have hw : unshiftedGridPt M (fun i => (z' i).val) = wc σ := by
        ext i; dsimp only [unshiftedGridPt, z', wc, a_z, b_z]; split_ifs <;> push_cast <;> simp
      have hnot_out : unshiftedGridPt M (fun i => (z' i).val) ∉ innerCube m ((5 / 2) * δ) := by
        have hnot_x₂ := hx₂_not
        simp only [innerCube, mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hnot_x₂ ⊢
        rcases hnot_x₂ with ⟨i₀, hi₀ | hi₀⟩
        · refine ⟨i₀, Or.inl ?_⟩
          rw [hw]; change (if σ i₀ then b_z i₀ else a_z i₀) < (5 / 2) * δ
          have h1 := (hx₂_open i₀).1; have hb := hba i₀; split_ifs <;> linarith
        · refine ⟨i₀, Or.inr ?_⟩
          rw [hw]; change 1 - (5 / 2) * δ < (if σ i₀ then b_z i₀ else a_z i₀)
          have h2 := (hx₂_open i₀).2; have hb := hba i₀; split_ifs <;> linarith
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ z', hnot_out⟩, by simp [hw]⟩)
    have hwc_Lz : ∀ σ : Fin m → Bool, ‖wc σ‖ ^ 2 = ⟪(2 : ℝ) • c_z, wc σ⟫ + d_z := fun σ => by
      have h0 : ∑ i : Fin m, (wc σ i - a_z i) * (wc σ i - b_z i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          change ((if σ i then b_z i else a_z i) - a_z i) *
            ((if σ i then b_z i else a_z i) - b_z i) = 0
          split_ifs <;> ring
      linarith [hLz_prod (wc σ)]
    have hsum_wc : ∑ σ : Fin m → Bool, bernWeight t σ • wc σ = y := by
      ext i
      rw [show (∑ σ : Fin m → Bool, bernWeight t σ • wc σ) i =
          ∑ σ : Fin m → Bool, bernWeight t σ * (if σ i then b_z i else a_z i) from by
        change (WithLp.ofLp (∑ σ : Fin m → Bool, bernWeight t σ • wc σ)) i = _
        simp [Finset.sum_apply, wc], sum_bernWeight_coord]
      dsimp only [t, a_z, b_z]; field_simp [hM_pos.ne']; ring
    have hcm_y : Finset.univ.centerMass (bernWeight t) (fun σ => (wc σ, ‖wc σ‖ ^ 2)) =
        (y, ⟪(2 : ℝ) • c_z, y⟫ + d_z) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ (sum_bernWeight t)]
      apply Prod.ext
      · simpa [Prod.fst_sum] using hsum_wc
      · rw [Prod.snd_sum]; change ∑ σ : Fin m → Bool, bernWeight t σ * ‖wc σ‖ ^ 2 = _
        simp_rw [hwc_Lz, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernWeight, one_mul]
        rw [← hsum_wc, inner_sum]
        congr 1; exact Finset.sum_congr rfl fun σ _ => (inner_smul_right _ _ _).symm
    exact lowerEnvelope_le_of_mem_convexHull (hcm_y ▸ (convex_convexHull ℝ _).centerMass_mem
      (fun σ _ => bernWeight_nonneg ht σ) (by rw [sum_bernWeight]; exact zero_lt_one)
      fun σ _ => subset_convexHull ℝ _ (Finset.mem_coe.mpr (hwc_in σ)))

/-- **Steps 8–9:** Every irredundant Laguerre site `p j / 2` of `gluedSet S M δ u` lies in
`(0, 1)^m`, i.e., `p j r ∈ Ioo 0 2`. -/
private lemma gluedSet_sites_in_open_cube {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    {δ_min δ η : ℝ} (hδ_min_pos : 0 < δ_min) (hδ_ge : δ_min ≤ δ) (hη_nn : 0 ≤ η)
    (hη_bound : ∀ x ∈ innerCube m δ_min, |lowerEnvelope S x - ‖x‖ ^ 2| ≤ η)
    {M : ℕ} (hM : 1 ≤ M) (hM_step : (1 : ℝ) / (M : ℝ) < δ / 16)
    (hM_quad : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < δ ^ 2 / 16)
    {u : EuclideanSpace ℝ (Fin m)}
    {n : ℕ} {p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)} {b : Fin (n + 1) → ℝ}
    (hdom_star :
      convexHull ℝ (Prod.fst '' (gluedSet S M δ u : Set (EuclideanSpace ℝ (Fin m) × ℝ))) =
        unitCube m)
    (hS_star_props : ∀ q ∈ gluedSet S M δ u, ‖q.1‖ ^ 2 - η ≤ q.2)
    (hb : GluedEnvelopeBounds S M δ u)
    (hrepr_star : ∀ x ∈ unitCube m,
      piecewiseAffineMax p b x = lowerEnvelope (gluedSet S M δ u) x)
    (hint_cell : ∀ j : Fin (n + 1), (interior (unitCube m ∩ laguerreCell p b j)).Nonempty) :
    ∀ (j : Fin (n + 1)) (r : Fin m), p j r ∈ Ioo (0 : ℝ) 2 := by
  classical
  rcases hb with ⟨h_le_hstar, hstar_eq_h, hq_le_hstar, hC2_ub, hC1_cell_ub, hC1_ex⟩
  set S_star := gluedSet S M δ u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ_min_pos hδ_ge
  have hstar_linfty : ∀ y ∈ innerCube m δ,
      |lowerEnvelope S_star y - ‖y‖ ^ 2| ≤ η + (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
    intro y hy
    have hyI : y ∈ unitCube m := innerCube_subset_unitCube hδ_pos.le hy
    have hy_min : y ∈ innerCube m δ_min := innerCube_mono hδ_ge hy
    have hlo : -(η + (m : ℝ) / (4 * (M : ℝ) ^ 2)) ≤ lowerEnvelope S_star y - ‖y‖ ^ 2 := by
      have h3 : (0 : ℝ) ≤ (m : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
      by_cases hy3 : y ∈ innerCube m (3 * δ)
      · linarith [h_le_hstar y hy3, (abs_le.mp (hη_bound y hy_min)).1]
      · linarith [hq_le_hstar y ⟨hyI, hy3⟩]
    have hup : lowerEnvelope S_star y - ‖y‖ ^ 2 ≤ η + (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
      have h3 : (0 : ℝ) ≤ (m : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
      by_cases hy5 : y ∈ innerCube m (5 * δ)
      · rw [hstar_eq_h y hy5]; linarith [(abs_le.mp (hη_bound y hy_min)).2]
      · by_cases hy94 : y ∈ innerCube m ((9 / 4) * δ)
        · obtain ⟨z, hyz, hz_succ⟩ := hC1_ex y ⟨hy94, hy5⟩
          have hub := hC1_cell_ub z y ⟨hy94, hy5⟩ hyz hz_succ
          have ht : ∀ i,
              (M : ℝ) * (y i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ)) ∈ Icc (0 : ℝ) 1 := fun i => by
            have h1 := (hyz i).1; have h2 := (hyz i).2; rw [← add_div] at h1 h2
            exact ⟨mul_nonneg hM_pos.le (sub_nonneg.mpr h1),
              (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le).trans_eq
                (mul_inv_cancel₀ hM_pos.ne')⟩
          have hsum_le : ∑ σ : Fin m → Bool,
              bernWeight (fun i => (M : ℝ) * (y i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ *
                glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) ≤
              η := by
            calc _ ≤ ∑ σ : Fin m → Bool,
                bernWeight (fun i => (M : ℝ) * (y i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ * η :=
                Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (by
                  unfold glueExcess; split_ifs with hmem
                  · exact max_le ((abs_le.mp (hη_bound _ (innerCube_mono
                      (by linarith : δ_min ≤ 2 * δ) hmem.1))).2) hη_nn
                  · exact hη_nn) (bernWeight_nonneg ht σ)
              _ = η := by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
          linarith
        · linarith [hC2_ub y ⟨hyI, hy94⟩]
    exact abs_le.mpr ⟨hlo, hup⟩
  intro j
  obtain ⟨x₁, hx₁⟩ := hint_cell j
  by_cases hx₁_in : x₁ ∈ innerCube m ((3 / 2) * δ)
  · have hx₁_cell : x₁ ∈ unitCube m ∩ laguerreCell p b j := interior_subset hx₁
    have hLx₁ : ⟪p j, x₁⟫ + b j = lowerEnvelope S_star x₁ := by
      rw [← hrepr_star x₁ hx₁_cell.1, piecewiseAffineMax_eq_on_laguerreCell hx₁_cell.2]
    have hL_le : ∀ y ∈ innerCube m δ, ⟪p j, y⟫ + b j ≤ lowerEnvelope S_star y := fun y hy => by
      rw [← hrepr_star y (innerCube_subset_unitCube hδ_pos.le hy)]
      exact le_piecewiseAffineMax p b j y
    set η' := η + (m : ℝ) / (4 * (M : ℝ) ^ 2)
    have hsqrt_lt : Real.sqrt (2 * η') < δ / 2 :=
      (Real.sqrt_lt' (half_pos hδ_pos)).mpr (by dsimp only [η']; nlinarith)
    have hsubg := norm_subgradient_sub_le (half_pos hδ_pos) (by dsimp only [η']; positivity)
      hsqrt_lt.le hstar_linfty hL_le
      (by simpa [show δ + δ / 2 = (3 / 2) * δ by ring] using hx₁_in) hLx₁
    intro r
    have hab := abs_lt.mp ((show |(2 : ℝ)⁻¹ * p j r - x₁ r| ≤ ‖(2 : ℝ)⁻¹ • p j - x₁‖ by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le ((2 : ℝ)⁻¹ • p j - x₁) r).trans_lt
      (hsubg.trans_lt hsqrt_lt))
    exact ⟨by linarith [(hx₁_in r).1, hab.1], by linarith [(hx₁_in r).2, hab.2]⟩
  · have hU_open : IsOpen (interior (unitCube m ∩ laguerreCell p b j) \
        innerCube m ((3 / 2) * δ)) := isOpen_interior.sdiff (isClosed_innerCube m _)
    obtain ⟨r_ball, hr_ball, hball⟩ := Metric.isOpen_iff.mp hU_open x₁ ⟨hx₁, hx₁_in⟩
    let ε_nudge : ℝ := min (r_ball / (2 * (m : ℝ) + 1)) (1 / (4 * (M : ℝ)))
    have hε_nudge : 0 < ε_nudge := lt_min (by positivity) (by positivity)
    have hex_x₂ : ∃ x₂ : EuclideanSpace ℝ (Fin m),
        x₂ ∈ Metric.ball x₁ r_ball ∧ ∀ i : Fin m, ¬∃ k : ℤ, (M : ℝ) * x₂ i = (k : ℝ) := by
      have hcoord : ∀ i : Fin m, ∃ y : ℝ, |y - x₁ i| < ε_nudge ∧
          ¬∃ k : ℤ, (M : ℝ) * y = (k : ℝ) := fun i => by
        by_cases h1 : ∃ k : ℤ, (M : ℝ) * x₁ i = (k : ℝ)
        · rcases h1 with ⟨k, hk⟩
          refine ⟨x₁ i + ε_nudge / 2, by
            rw [add_sub_cancel_left, abs_of_pos (half_pos hε_nudge)]; linarith, ?_⟩
          rintro ⟨k', hk'⟩
          have hdiff : ((k' - k : ℤ) : ℝ) = (M : ℝ) * (ε_nudge / 2) := by push_cast; linarith
          have h0 : 0 < (M : ℝ) * (ε_nudge / 2) := by positivity
          have hlt1 : (M : ℝ) * (ε_nudge / 2) < 1 := by
            have := min_le_right (r_ball / (2 * (m : ℝ) + 1)) (1 / (4 * (M : ℝ)))
            have h2' : (M : ℝ) * (1 / (4 * (M : ℝ))) = 1 / 4 := by field_simp [hM_pos.ne']
            nlinarith
          have hpos_int : (0 : ℤ) < k' - k := by exact_mod_cast (hdiff ▸ h0)
          have hlt1_int : k' - k < (1 : ℤ) := by exact_mod_cast (hdiff ▸ hlt1)
          omega
        · exact ⟨x₁ i, by simpa using hε_nudge, h1⟩
      choose y hy_dist hy_not using hcoord
      refine ⟨WithLp.toLp 2 y, ?_, hy_not⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 y - x₁‖ ^ 2 < r_ball ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ε_nudge ≤ r_ball / (2 * (m : ℝ) + 1) := min_le_left _ _
        have hden : 0 < (2 * (m : ℝ) + 1) ^ 2 := by positivity
        have h3 : ε_nudge ^ 2 ≤ r_ball ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ hε_nudge.le h1 2
        have h4 : (m : ℝ) * (r_ball ^ 2 / (2 * (m : ℝ) + 1) ^ 2) ≤ r_ball ^ 2 / 2 := by
          have h2 : (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 / 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
          rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [sq_nonneg r_ball]
        calc ∑ i : Fin m, ‖(WithLp.toLp 2 y - x₁) i‖ ^ 2
            ≤ ∑ _i : Fin m, ε_nudge ^ 2 := Finset.sum_le_sum fun i _ => by
              change |y i - x₁ i| ^ 2 ≤ ε_nudge ^ 2
              nlinarith [abs_nonneg (y i - x₁ i), (hy_dist i).le]
          _ = (m : ℝ) * ε_nudge ^ 2 := by simp
          _ < r_ball ^ 2 := by nlinarith [sq_pos_of_pos hr_ball]
      nlinarith [norm_nonneg (WithLp.toLp 2 y - x₁)]
    obtain ⟨x₂, hx₂_ball, hx₂_notZ⟩ := hex_x₂
    have hx₂_U := hball hx₂_ball
    obtain ⟨c_z, d_z, a_z, b_z, hc_z, hx₂_open, hstar_eq_Lz⟩ := gluedSet_eq_gridCell_affine hM
      hδ_pos hM_step hM_quad hdom_star hS_star_props (interior_subset hx₂_U.1).1 hx₂_U.2 hx₂_notZ
    have hopen_cell : IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ∈ Ioo (a_z i) (b_z i)} := by
      rw [show {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ∈ Ioo (a_z i) (b_z i)} =
          ⋂ i : Fin m, (fun y : EuclideanSpace ℝ (Fin m) => y i) ⁻¹' Ioo (a_z i) (b_z i) by
        ext y; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hopen_cell) x₂
      ⟨hx₂_U.1, hx₂_open⟩
    intro r
    let e_r : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single r (1 : ℝ)
    let y_r : EuclideanSpace ℝ (Fin m) := x₂ + (r₂ / 2) • e_r
    have hy_r_mem := hball₂ (show y_r ∈ Metric.ball x₂ r₂ by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [y_r]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr₂),
        EuclideanSpace.orthonormal_single.1 r, mul_one]; linarith)
    have hEq_at : ∀ y, y ∈ unitCube m ∩ laguerreCell p b j → (∀ i, y i ∈ Ioo (a_z i) (b_z i)) →
        ⟪p j, y⟫ + b j = ⟪(2 : ℝ) • c_z, y⟫ + d_z := fun y hy1 hy2 => by
      have h1 := hrepr_star y hy1.1; rw [piecewiseAffineMax_eq_on_laguerreCell hy1.2] at h1
      rw [h1, hstar_eq_Lz y fun i => ⟨(hy2 i).1.le, (hy2 i).2.le⟩]
    have hdiff : ⟪p j, y_r - x₂⟫ = ⟪(2 : ℝ) • c_z, y_r - x₂⟫ := by
      rw [inner_sub_right, inner_sub_right]
      linarith [hEq_at x₂ (interior_subset hx₂_U.1) hx₂_open,
        hEq_at y_r (interior_subset hy_r_mem.1) hy_r_mem.2]
    rw [show y_r - x₂ = (r₂ / 2) • e_r by dsimp only [y_r]; abel, inner_smul_right,
      inner_smul_right, show ⟪p j, e_r⟫ = p j r by
        dsimp only [e_r]; rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp,
      show ⟪(2 : ℝ) • c_z, e_r⟫ = 2 * c_z r by
        dsimp only [e_r]; rw [inner_smul_left, real_inner_comm, EuclideanSpace.inner_single_left]
        simp] at hdiff
    rw [mul_left_cancel₀ (half_pos hr₂).ne' hdiff]; exact hc_z r

/-- `L¹` positive-excess bound on the shifted collar `I_{9/4 δ} \ I_{5 δ}` by summing over valid
shifted `M`-grid cells. -/
private lemma gluedSet_collar_l1_bound {m K M : ℕ} (hM : 1 ≤ M)
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)} {δ : ℝ} (hδ_pos : 0 < δ)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu_avg : ((M : ℝ)⁻¹ ^ m) *
      ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val) ≤
        (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ))
    (hpos_int : IntegrableOn (fun x => max (lowerEnvelope (gluedSet S M δ u) x - ‖x‖ ^ 2) 0)
      (unitCube m))
    (hC1_cell_ub : ∀ (z : Fin m → Fin M) (x : EuclideanSpace ℝ (Fin m)),
      x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ) →
      x ∈ shiftCell M u z → shiftCellValid M z →
      lowerEnvelope (gluedSet S M δ u) x ≤ ‖x‖ ^ 2 + (m : ℝ) / (4 * (M : ℝ) ^ 2) +
        ∑ σ : Fin m → Bool,
          bernWeight (fun i => (M : ℝ) * (x i - (((z i : ℕ) : ℝ) + u i) / (M : ℝ))) σ *
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0))
    (hC1_ex : ∀ x ∈ innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ),
      ∃ z : Fin m → Fin M, x ∈ shiftCell M u z ∧ shiftCellValid M z) :
    ∫ x in innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ),
        max (lowerEnvelope (gluedSet S M δ u) x - ‖x‖ ^ 2) 0 ≤
      (m : ℝ) / (4 * (M : ℝ) ^ 2) +
        (2 : ℝ) ^ m * ((∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ)) := by
  classical
  set S_star := gluedSet S M δ u
  set R₁ := innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hg_nn : ∀ y, 0 ≤ glueExcess S δ y := fun y => by unfold glueExcess; split_ifs <;> positivity
  have hR₁_sub : R₁ ⊆ unitCube m := sdiff_subset.trans (innerCube_subset_unitCube (by linarith))
  have hR₁_meas : MeasurableSet R₁ :=
    (measurableSet_innerCube m _).diff (measurableSet_innerCube m _)
  have hsc_vol : ∀ z : Fin m → Fin M,
      volume (shiftCell M u z) = ENNReal.ofReal ((M : ℝ)⁻¹ ^ m) := fun z => by
    have hpre : shiftCell M u z =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹'
          Icc (fun i : Fin m => ((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ))
            (fun i : Fin m => ((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ) + (M : ℝ)⁻¹) := by
      ext x; simp [shiftCell, Pi.le_def, forall_and]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hM_pos.le)]
  have hsc_meas : ∀ z : Fin m → Fin M, MeasurableSet (shiftCell M u z) := fun z => by
    rw [show shiftCell M u z = ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) => x i) ⁻¹'
        Icc (((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ))
          (((z i : ℕ) : ℝ) / (M : ℝ) + u i / (M : ℝ) + (M : ℝ)⁻¹) by ext x; simp [shiftCell]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  let Z_good : Finset (Fin m → Fin M) := Finset.univ.filter (shiftCellValid M)
  have hR₁_cov : R₁ ⊆ ⋃ z ∈ Z_good, (R₁ ∩ shiftCell M u z) := fun x hx => by
    obtain ⟨z, hxz, hz_succ⟩ := hC1_ex x hx
    exact mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_succ⟩, hx, hxz⟩
  have hR₁_cell : ∀ z ∈ Z_good,
      ∫ x in R₁ ∩ shiftCell M u z, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 ≤
        ((M : ℝ)⁻¹ ^ m) * ((m : ℝ) / (4 * (M : ℝ) ^ 2) +
          ∑ σ : Fin m → Bool,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)) := by
    intro z hz
    have hpt_z : ∀ x ∈ R₁ ∩ shiftCell M u z,
        max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 ≤ (m : ℝ) / (4 * (M : ℝ) ^ 2) +
          ∑ σ : Fin m → Bool,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) := by
      intro x ⟨hxR₁, hxz⟩
      have hub := hC1_cell_ub z x hxR₁ hxz (Finset.mem_filter.mp hz).2
      let a : Fin m → ℝ := fun i => (((z i : ℕ) : ℝ) + u i) / (M : ℝ)
      have hxa : ∀ i, x i ∈ Icc (a i) (a i + (M : ℝ)⁻¹) := fun i => by
        simpa [a, add_div] using hxz i
      have ht : ∀ i, (M : ℝ) * (x i - a i) ∈ Icc (0 : ℝ) 1 := fun i =>
        ⟨mul_nonneg hM_pos.le (sub_nonneg.mpr (hxa i).1),
         (mul_le_mul_of_nonneg_left (by linarith [(hxa i).2]) hM_pos.le).trans_eq
           (mul_inv_cancel₀ hM_pos.ne')⟩
      have hbw_le1 : ∀ σ : Fin m → Bool, bernWeight (fun i => (M : ℝ) * (x i - a i)) σ ≤ 1 :=
        fun σ => Finset.prod_le_one₀ (fun i _ => by split_ifs <;> linarith [(ht i).1, (ht i).2])
          (fun i _ => by split_ifs <;> linarith [(ht i).1, (ht i).2])
      have hsum_g : ∑ σ : Fin m → Bool,
          bernWeight (fun i => (M : ℝ) * (x i - a i)) σ *
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) ≤
          ∑ σ : Fin m → Bool,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) :=
        Finset.sum_le_sum fun σ _ =>
          (mul_le_mul_of_nonneg_right (hbw_le1 σ) (hg_nn _)).trans_eq (one_mul _)
      exact max_le (by linarith) (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg_nn _))
    have hfin_z : volume (R₁ ∩ shiftCell M u z) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hsc_vol z]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_right)
    have hvol_z : volume.real (R₁ ∩ shiftCell M u z) ≤ (M : ℝ)⁻¹ ^ m :=
      (measureReal_mono inter_subset_right
        (by rw [hsc_vol z]; exact ENNReal.ofReal_ne_top)).trans_eq
        (by rw [Measure.real, hsc_vol z,
          ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hM_pos.le) m)])
    have h1 := setIntegral_mono_on (hpos_int.mono_set (inter_subset_left.trans hR₁_sub))
      (integrableOn_const hfin_z) (hR₁_meas.inter (hsc_meas z)) hpt_z
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hvol_z
      (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg_nn _)))
  have hsubadd : ∫ x in R₁, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 ≤
      ∑ z ∈ Z_good, ∫ x in R₁ ∩ shiftCell M u z, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 := by
    have hint_biUnion : ∀ S_idx : Finset (Fin m → Fin M),
        IntegrableOn (fun x => max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0)
          (⋃ z ∈ S_idx, (R₁ ∩ shiftCell M u z)) := fun S_idx => by
      rw [show (⋃ z ∈ S_idx, (R₁ ∩ shiftCell M u z)) = ⋃ z : S_idx, (R₁ ∩ shiftCell M u z.val) by
        ext x; simp]
      exact integrableOn_finite_iUnion.mpr fun _ =>
        hpos_int.mono_set (inter_subset_left.trans hR₁_sub)
    refine (setIntegral_mono_set (hint_biUnion Z_good) (ae_of_all _ fun _ => le_max_right _ _)
      (ae_of_all _ hR₁_cov)).trans ?_
    induction Z_good using Finset.induction_on with
    | empty => simp
    | insert z₀ S' hz₀ ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hz₀]
      have hunion := setIntegral_union_le_of_nonneg (fun _ => le_max_right _ _)
        (hR₁_meas.inter (hsc_meas z₀))
        (S'.measurableSet_biUnion fun z _ => hR₁_meas.inter (hsc_meas z))
        (hpos_int.mono_set (inter_subset_left.trans hR₁_sub)) (hint_biUnion S')
      linarith
  have hsum_ub : ∑ z ∈ Z_good,
        ((M : ℝ)⁻¹ ^ m) * ((m : ℝ) / (4 * (M : ℝ) ^ 2) +
          ∑ σ : Fin m → Bool,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)) ≤
      (m : ℝ) / (4 * (M : ℝ) ^ 2) +
        (2 : ℝ) ^ m * (((M : ℝ)⁻¹ ^ m) *
          ∑ w : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (w i).val)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hpart1 : ∑ _z ∈ Z_good, ((M : ℝ)⁻¹ ^ m) * ((m : ℝ) / (4 * (M : ℝ) ^ 2)) ≤
        (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcard_le : (Z_good.card : ℝ) ≤ (M : ℝ) ^ m := by
        simpa [Fintype.card_fun, Fintype.card_fin] using
          (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ Z_good)
      have hmul1 : (Z_good.card : ℝ) * ((M : ℝ)⁻¹ ^ m) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (inv_nonneg.mpr hM_pos.le) m)).trans_eq
          (by rw [← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow])
      exact (mul_le_mul_of_nonneg_right hmul1 (by positivity)).trans_eq (one_mul _)
    have hpart2 : ∑ z ∈ Z_good, ((M : ℝ)⁻¹ ^ m) *
          ∑ σ : Fin m → Bool,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) ≤
        (2 : ℝ) ^ m * (((M : ℝ)⁻¹ ^ m) *
          ∑ w : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (w i).val)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hM_pos.le) m)
      have hσ_le : ∀ σ : Fin m → Bool,
          ∑ z ∈ Z_good,
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) ≤
            ∑ w : Fin m → Fin M,
              glueExcess S δ (shiftedGridPt M u fun i => (w i).val) := fun σ => by
        let f_σ : {z : Fin m → Fin M // z ∈ Z_good} → (Fin m → Fin M) := fun z i =>
          ⟨(z.val i : ℕ) + if σ i then 1 else 0, (Finset.mem_filter.mp z.property).2 σ i⟩
        have hinj : Function.Injective f_σ := fun z₁ z₂ heq => by
          apply Subtype.ext; funext i
          have hi := congrArg (fun w : Fin m → Fin M => (w i : ℕ)) heq
          dsimp only [f_σ] at hi; exact Fin.ext (by omega)
        rw [show ∑ z ∈ Z_good,
              glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0) =
            ∑ w ∈ Z_good.attach.image f_σ,
              glueExcess S δ (shiftedGridPt M u fun i => (w i).val) by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simpa [f_σ] using (Finset.sum_attach Z_good fun z =>
            glueExcess S δ (shiftedGridPt M u fun i => (z i : ℕ) + if σ i then 1 else 0)).symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hg_nn _
      exact (Finset.sum_le_sum fun σ _ => hσ_le σ).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
    linarith
  exact (hsubadd.trans (Finset.sum_le_sum hR₁_cell)).trans (hsum_ub.trans (by
    nlinarith [hu_avg, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]))

/-- **Step 10:** `L¹` approximation error bound for `piecewiseAffineMax p b = lowerEnvelope S_star`
on `unitCube m`. -/
private lemma gluedSet_l1_error_bound {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hI_sub : unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))
    {K : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) {M : ℕ} (hM : 1 ≤ M)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu_avg : ((M : ℝ)⁻¹ ^ m) *
      ∑ z : Fin m → Fin M, glueExcess S δ (shiftedGridPt M u fun i => (z i).val) ≤
        (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ))
    {n : ℕ} {p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)} {b : Fin (n + 1) → ℝ}
    (hrepr_star : ∀ x ∈ unitCube m,
      piecewiseAffineMax p b x = lowerEnvelope (gluedSet S M δ u) x)
    (hb : GluedEnvelopeBounds S M δ u) :
    ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤
      (1 + (2 : ℝ) ^ m / (K : ℝ)) *
        (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) +
        (m : ℝ) / (2 * (M : ℝ) ^ 2) := by
  classical
  rcases hb with ⟨h_le_hstar, hstar_eq_h, hq_le_hstar, hC2_ub, hC1_cell_ub, hC1_ex⟩
  set S_star := gluedSet S M δ u
  obtain ⟨n₀, p₀, b₀, hrepr₀, _, _⟩ := exists_piecewiseAffineMax_eq_lowerEnvelope
    ((interior_unitCube_nonempty m).mono (interior_mono hI_sub))
  have hh_int : IntegrableOn (fun x => |lowerEnvelope S x - ‖x‖ ^ 2|) (unitCube m) :=
    (((continuous_piecewiseAffineMax p₀ b₀).sub (continuous_norm.pow 2)).abs.continuousOn.congr
      fun x hx => by
        change |lowerEnvelope S x - ‖x‖ ^ 2| = |piecewiseAffineMax p₀ b₀ x - ‖x‖ ^ 2|
        rw [hrepr₀ x (hI_sub hx)]).integrableOn_compact (isCompact_unitCube m)
  have hstar_int : IntegrableOn (fun x => |lowerEnvelope S_star x - ‖x‖ ^ 2|) (unitCube m) :=
    (((continuous_piecewiseAffineMax p b).sub (continuous_norm.pow 2)).abs.continuousOn.congr
      fun x hx => by
        change |lowerEnvelope S_star x - ‖x‖ ^ 2| = |piecewiseAffineMax p b x - ‖x‖ ^ 2|
        rw [hrepr_star x hx]).integrableOn_compact (isCompact_unitCube m)
  have hpos_int : IntegrableOn (fun x => max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0) (unitCube m) :=
    ((((continuous_piecewiseAffineMax p b).sub (continuous_norm.pow 2)).max
      continuous_const).continuousOn.congr fun x hx => by
        change max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 = max (piecewiseAffineMax p b x - ‖x‖ ^ 2) 0
        rw [hrepr_star x hx]).integrableOn_compact (isCompact_unitCube m)
  rw [setIntegral_congr_fun (measurableSet_unitCube m) fun x hx => by rw [hrepr_star x hx]]
  set A₁ := innerCube m (5 * δ); set A₂ := innerCube m (3 * δ) \ innerCube m (5 * δ)
  set A₃ := unitCube m \ innerCube m (3 * δ)
  have hA₁_sub : A₁ ⊆ unitCube m := innerCube_subset_unitCube (by linarith)
  have hA₂_sub : A₂ ⊆ unitCube m := sdiff_subset.trans (innerCube_subset_unitCube (by linarith))
  have hA₃_sub : A₃ ⊆ unitCube m := sdiff_subset
  have hpart : unitCube m = A₁ ∪ A₂ ∪ A₃ := by
    ext x; simp only [A₁, A₂, A₃, mem_union, Set.mem_sdiff]
    exact ⟨fun hx => if h3 : x ∈ innerCube m (3 * δ) then
        if h5 : x ∈ innerCube m (5 * δ) then Or.inl (Or.inl h5) else Or.inl (Or.inr ⟨h3, h5⟩)
      else Or.inr ⟨hx, h3⟩,
      fun h => h.elim (fun h12 => h12.elim (fun h => hA₁_sub h) (fun h => hA₂_sub h))
        (fun h => hA₃_sub h)⟩
  have hdisj12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hdisj12_3 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun _ h12 h3 =>
    h12.elim (fun h1 => h3.2 (innerCube_mono (by linarith) h1)) fun h2 => h3.2 h2.1
  have hsplit : ∫ x in unitCube m, |lowerEnvelope S_star x - ‖x‖ ^ 2| =
      (∫ x in A₁, |lowerEnvelope S_star x - ‖x‖ ^ 2|) +
        (∫ x in A₂, |lowerEnvelope S_star x - ‖x‖ ^ 2|) +
        (∫ x in A₃, |lowerEnvelope S_star x - ‖x‖ ^ 2|) := by
    conv_lhs => rw [hpart]
    rw [setIntegral_union hdisj12_3 ((measurableSet_unitCube m).diff (measurableSet_innerCube m _))
        (hstar_int.mono_set (union_subset hA₁_sub hA₂_sub)) (hstar_int.mono_set hA₃_sub),
      setIntegral_union hdisj12 ((measurableSet_innerCube m _).diff (measurableSet_innerCube m _))
        (hstar_int.mono_set hA₁_sub) (hstar_int.mono_set hA₂_sub)]
  have hI1 : ∫ x in A₁, |lowerEnvelope S_star x - ‖x‖ ^ 2| =
      ∫ x in A₁, |lowerEnvelope S x - ‖x‖ ^ 2| :=
    setIntegral_congr_fun (measurableSet_innerCube m _) fun x hx => by rw [hstar_eq_h x hx]
  have hI2 : ∫ x in A₂, |lowerEnvelope S_star x - ‖x‖ ^ 2| ≤
      (∫ x in A₂, |lowerEnvelope S x - ‖x‖ ^ 2|) +
        ∫ x in A₂, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 := by
    rw [← integral_add (hh_int.mono_set hA₂_sub) (hpos_int.mono_set hA₂_sub)]
    refine setIntegral_mono_on (hstar_int.mono_set hA₂_sub)
      ((hh_int.mono_set hA₂_sub).add (hpos_int.mono_set hA₂_sub))
      ((measurableSet_innerCube m _).diff (measurableSet_innerCube m _)) fun x hx => ?_
    have hle := h_le_hstar x hx.1
    rcases le_total (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg, max_eq_right hneg, add_zero]
      linarith [neg_abs_le (lowerEnvelope S x - ‖x‖ ^ 2)]
    · rw [abs_of_nonneg hpos, max_eq_left hpos]; linarith [abs_nonneg (lowerEnvelope S x - ‖x‖ ^ 2)]
  have hI3 : ∫ x in A₃, |lowerEnvelope S_star x - ‖x‖ ^ 2| =
      ∫ x in A₃, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 :=
    setIntegral_congr_fun ((measurableSet_unitCube m).diff (measurableSet_innerCube m _))
      fun x hx => by
        have hnn := sub_nonneg.mpr (hq_le_hstar x hx)
        rw [abs_of_nonneg hnn, max_eq_left hnn]
  have hA12_le : (∫ x in A₁, |lowerEnvelope S x - ‖x‖ ^ 2|) +
        (∫ x in A₂, |lowerEnvelope S x - ‖x‖ ^ 2|) ≤
      ∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2| := by
    rw [← setIntegral_union hdisj12
      ((measurableSet_innerCube m _).diff (measurableSet_innerCube m _))
      (hh_int.mono_set hA₁_sub) (hh_int.mono_set hA₂_sub)]
    exact setIntegral_mono_set hh_int (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (union_subset hA₁_sub hA₂_sub))
  have hsdiff_split : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (innerCube m a \ innerCube m b) ∪ (unitCube m \ innerCube m a) =
        unitCube m \ innerCube m b := fun {a b} ha hab => by
    ext x; simp only [mem_union, Set.mem_sdiff]
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨innerCube_subset_unitCube ha h1, h2⟩)
        (fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 (innerCube_mono hab h3)⟩),
      fun ⟨h1, h2⟩ => if ha' : x ∈ innerCube m a then Or.inl ⟨ha', h2⟩ else Or.inr ⟨h1, ha'⟩⟩
  have hA23_eq : (∫ x in A₂, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0) +
        (∫ x in A₃, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0) =
      ∫ x in unitCube m \ innerCube m (5 * δ), max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 := by
    have hdisj23 : Disjoint A₂ A₃ := Set.disjoint_left.mpr fun _ h2 h3 => h3.2 h2.1
    rw [← hsdiff_split (by linarith : (0 : ℝ) ≤ 3 * δ) (by linarith : 3 * δ ≤ 5 * δ),
      setIntegral_union hdisj23
      ((measurableSet_unitCube m).diff (measurableSet_innerCube m _))
      (hpos_int.mono_set hA₂_sub) (hpos_int.mono_set hA₃_sub)]
  set R₁ := innerCube m ((9 / 4) * δ) \ innerCube m (5 * δ)
  set R₂ := unitCube m \ innerCube m ((9 / 4) * δ)
  have hR₁_sub : R₁ ⊆ unitCube m := sdiff_subset.trans (innerCube_subset_unitCube (by linarith))
  have hR₂_sub : R₂ ⊆ unitCube m := sdiff_subset
  have hR12_eq : unitCube m \ innerCube m (5 * δ) = R₁ ∪ R₂ :=
    (hsdiff_split (by linarith) (by linarith)).symm
  have hR₂_int : ∫ x in R₂, max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 ≤
      (m : ℝ) / (4 * (M : ℝ) ^ 2) := by
    have h1 := setIntegral_mono_on (hpos_int.mono_set hR₂_sub)
      (integrableOn_const (C := (m : ℝ) / (4 * (M : ℝ) ^ 2))
        (ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
          (measure_mono hR₂_sub)))
      ((measurableSet_unitCube m).diff (measurableSet_innerCube m _))
      (fun x hx => max_le (by linarith [hC2_ub x hx]) (by positivity))
    rw [setIntegral_const, smul_eq_mul] at h1
    have hvol : volume.real R₂ ≤ 1 := by
      rw [← volume_real_unitCube]
      exact measureReal_mono hR₂_sub (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    exact h1.trans (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) / (4 * (M : ℝ) ^ 2) by positivity])
  have hR₁_int := gluedSet_collar_l1_bound hM hδ_pos hu_avg hpos_int hC1_cell_ub hC1_ex
  have hR12_int : ∫ x in unitCube m \ innerCube m (5 * δ),
        max (lowerEnvelope S_star x - ‖x‖ ^ 2) 0 ≤
      (m : ℝ) / (2 * (M : ℝ) ^ 2) +
        (2 : ℝ) ^ m * ((∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ)) := by
    have hdisjR : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
    rw [hR12_eq, setIntegral_union hdisjR
      ((measurableSet_unitCube m).diff (measurableSet_innerCube m _))
      (hpos_int.mono_set hR₁_sub) (hpos_int.mono_set hR₂_sub)]
    linarith [show (m : ℝ) / (4 * (M : ℝ) ^ 2) + (m : ℝ) / (4 * (M : ℝ) ^ 2) =
      (m : ℝ) / (2 * (M : ℝ) ^ 2) by ring]
  linarith [show (1 + (2 : ℝ) ^ m / (K : ℝ)) * (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) =
    (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) +
      (2 : ℝ) ^ m * ((∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) / (K : ℝ)) by ring]

end GluingHelpers

public section

section BoundaryGluing

/-- **Boundary-Modified Lower Envelope (Random-Shift Grid + `K`-Shell Pigeonhole):**
Given any finite lifted set `S ⊆ ℝ^m × ℝ` whose projection covers `unitCube m` and whose lower
envelope `h = lowerEnvelope S` is within `η` of `‖·‖²` on `innerCube m (3^{-K} δ₀)`, produces
a modified finite lifted set `S_star` on `unitCube m` and an exact irredundant representation
`piecewiseAffineMax p b = lowerEnvelope S_star` on `unitCube m` such that:
* all Laguerre sites `p j / 2` lie in `(0, 1)^m`,
* `h_star = h` on `innerCube m (2 * δ₀)`,
* `‖x‖² ≤ h_star x` on `unitCube m \ innerCube m (3 * 3^{-K} δ₀)`,
* `S_star.card ≤ S.card + 4 * m * (⌊6 * δ₀ * M⌋ + 2) * (M + 1) ^ (m - 1)`,
* `∫_I |h_star - q| ≤ (1 + 2^m / K) * ∫_I |h - q| + m / (2 * M²)`. -/
theorem exists_boundaryModified_lowerEnvelope {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hI_sub : unitCube m ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))))
    {K : ℕ} (hK : 1 ≤ K) {δ₀ η : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 12)
    (hη_nn : 0 ≤ η)
    (hη_bound : ∀ x ∈ innerCube m ((3 : ℝ)⁻¹ ^ K * δ₀),
      |lowerEnvelope S x - ‖x‖ ^ 2| ≤ η)
    (hη_small : 3 * Real.sqrt (2 * η) < (3 : ℝ)⁻¹ ^ K * δ₀ / 8)
    {M : ℕ} (hM : 1 ≤ M)
    (hM_step : (1 : ℝ) / (M : ℝ) < (3 : ℝ)⁻¹ ^ K * δ₀ / 16)
    (hM_quad : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < ((3 : ℝ)⁻¹ ^ K * δ₀) ^ 2 / 16) :
    ∃ (S_star : Finset (EuclideanSpace ℝ (Fin m) × ℝ))
      (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ),
      convexHull ℝ (Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ))) = unitCube m ∧
      (∀ x ∈ unitCube m, piecewiseAffineMax p b x = lowerEnvelope S_star x) ∧
      (∀ j r, p j r ∈ Ioo (0 : ℝ) 2) ∧
      (laguerreVertices (cubeHalfspaces m) p b : Set (EuclideanSpace ℝ (Fin m))) ⊆
        Prod.fst '' (S_star : Set (EuclideanSpace ℝ (Fin m) × ℝ)) ∧
      S_star.card ≤ S.card + 4 * m * (Nat.floor (6 * δ₀ * (M : ℝ)) + 2) * (M + 1) ^ (m - 1) ∧
      (laguerreVertices (cubeHalfspaces m) p b).card ≤ S_star.card ∧
      (∀ x ∈ innerCube m (2 * δ₀),
        piecewiseAffineMax p b x = lowerEnvelope S x) ∧
      (∀ x ∈ unitCube m \ innerCube m (3 * ((3 : ℝ)⁻¹ ^ K * δ₀)),
        ‖x‖ ^ 2 ≤ piecewiseAffineMax p b x) ∧
      (∀ q ∈ S_star, q.1 ∈ unitCube m ∧
        (q.1 ∈ innerCube m (4 * ((3 : ℝ)⁻¹ ^ K * δ₀)) ∨ ‖q.1‖ ^ 2 ≤ q.2) ∧
        ‖q.1‖ ^ 2 - η ≤ q.2) ∧
      ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| ≤
        (1 + (2 : ℝ) ^ m / (K : ℝ)) *
          (∫ x in unitCube m, |lowerEnvelope S x - ‖x‖ ^ 2|) +
          (m : ℝ) / (2 * (M : ℝ) ^ 2) := by
  classical
  set δ_min : ℝ := (3 : ℝ)⁻¹ ^ K * δ₀
  have hδ_min_pos : 0 < δ_min := by positivity
  obtain ⟨δ, u, hδ_ge, hδ_le, huI, hu_avg⟩ :=
    exists_good_shell_and_shift hI_sub hK hδ₀_pos hM
  have hδ_ge' : δ_min ≤ δ := hδ_ge
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ_min_pos hδ_ge'
  obtain ⟨hdom_star, hS_star_props, hcard_star⟩ :=
    gluedSet_dom_card_props hm hδ_min_pos hδ_ge' hδ_le hδ₀_le hη_nn hη_bound hM huI
  obtain ⟨h_le_hstar, hstar_eq_h, hq_le_hstar⟩ :=
    gluedSet_envelope_props hI_sub hδ_min_pos hδ_ge' hη_nn hη_bound hη_small hdom_star
      fun q hq => (hS_star_props q hq).2.2
  have hM_step_δ : (1 : ℝ) / (M : ℝ) < δ / 16 := hM_step.trans_le (by linarith)
  have hM_quad_δ : (m : ℝ) / (4 * (M : ℝ) ^ 2) + η < δ ^ 2 / 16 :=
    hM_quad.trans_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ_min_pos.le hδ_ge' 2)
      (by norm_num))
  obtain ⟨hC2_ub, hC1_cell_ub, hC1_ex⟩ := gluedSet_bern_upper_bounds hM hM_step_δ huI
  obtain ⟨n, p, b, hrepr_star, hint_cell, hverts_sub, hverts_card⟩ :=
    exists_piecewiseAffineMax_eq_lowerEnvelope_hPolyhedron
      (H := cubeHalfspaces m) (hdom_star.trans (hPolyhedron_cubeHalfspaces m).symm)
      (by rw [hPolyhedron_cubeHalfspaces]; exact interior_unitCube_nonempty m)
  rw [hPolyhedron_cubeHalfspaces] at hrepr_star hint_cell
  have hbounds : GluedEnvelopeBounds S M δ u :=
    ⟨h_le_hstar, hstar_eq_h, hq_le_hstar, hC2_ub, hC1_cell_ub, hC1_ex⟩
  have hp_int := gluedSet_sites_in_open_cube hδ_min_pos hδ_ge' hη_nn hη_bound hM hM_step_δ hM_quad_δ
    hdom_star (fun q hq => (hS_star_props q hq).2.2) hbounds hrepr_star hint_cell
  have herr_bound := gluedSet_l1_error_bound hI_sub hδ_pos hM hu_avg hrepr_star hbounds
  refine ⟨gluedSet S M δ u, n, p, b, hdom_star, hrepr_star, hp_int, hverts_sub, hcard_star,
    hverts_card, fun x hx => ?_, fun x hx => ?_, hS_star_props, herr_bound⟩
  · have hx5 : x ∈ innerCube m (5 * δ) := innerCube_mono (by linarith : 5 * δ ≤ 2 * δ₀) hx
    rw [hrepr_star x (innerCube_subset_unitCube (by linarith) hx5), hstar_eq_h x hx5]
  · have hx3 : x ∈ unitCube m \ innerCube m (3 * δ) :=
      ⟨hx.1, fun h3 => hx.2 (innerCube_mono (by linarith : 3 * δ_min ≤ 3 * δ) h3)⟩
    rw [hrepr_star x hx.1]
    exact hq_le_hstar x hx3

end BoundaryGluing

end

end ConvexGeom
