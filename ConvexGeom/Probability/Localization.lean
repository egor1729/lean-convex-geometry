/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.LogConcaveWeak

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Localization Theorem for Log-Concave Probability Measures

This module proves the Lovász–Simonovits / Fradelizi–Guédon **Localization Theorem** reducing
integral inequalities for compactly supported log-concave probability measures in a
finite-dimensional real inner product space `E` to 1-dimensional log-concave probability measures
supported on compact line segments.

## Main statements

* `ConvexGeom.localization_theorem`: **Lovász–Simonovits / Fradelizi–Guédon Localization Theorem**
  for compactly supported log-concave probability measures and continuous functions `f, g : E → ℝ`.
* `ConvexGeom.localization_theorem_nonpos`: needle-reduction form of the localization theorem.

## Proof architecture

Instead of appealing to Krein–Milman on a locally convex space of signed measures, we maximize
first `μ ↦ ∫ f dμ` over the compact set of log-concave probability measures supported on `K`
satisfying `∫ g dμ ≥ 0`, and then maximize the strictly convex functional
`Ψ(μ) = ‖∫ x dμ‖²` over the compact argmax face. If a maximizer `μ*` is not supported on a 1D
affine line, a 2D pancake-splitting IVT argument splits `μ* = (1/2) μ⁺ + (1/2) μ⁻` along a
median hyperplane preserving `∫ g` with strictly distinct barycenters, contradicting the
maximality of `Ψ(μ*)` by the parallelogram identity.

## References

* [L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*]
  [lovaszsimonovits1993].
* [M. Fradelizi and O. Guédon, *The extreme points of subsets of $s$-concave probabilities and a
  geometric localization theorem*][fradeliziguedon2004].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ConvexGeom

public section

/-! ### 3. Affine Support and Balanced Half-Space Splitting -/

section HalfSpaceSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The linear subspace of directions `v ∈ E` along which `x ↦ ⟪x, v⟫` is `μ`-a.e. constant. -/
private def constFuncSubspace (μ : Measure E) : Submodule ℝ E where
  carrier := {v : E | ∃ c : ℝ, ∀ᵐ x ∂μ, ⟪x, v⟫ = c}
  zero_mem' := ⟨0, Eventually.of_forall fun x => inner_zero_right x⟩
  add_mem' := by
    rintro v₁ v₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [inner_add_right, hx₁, hx₂]
  smul_mem' := by
    rintro a v ⟨c, hv⟩
    refine ⟨a * c, ?_⟩
    filter_upwards [hv] with x hx
    rw [real_inner_smul_right, hx]

/-- If a log-concave probability measure `μ` is not supported on any 1D affine line, there exist
orthonormal vectors `e₁, e₂ ∈ E` such that every hyperplane normal to `cos θ • e₁ + sin θ • e₂`
has `μ`-measure zero. -/
private lemma exists_orthonormal_pair_null_hyperplanes {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ)
    (hnot1D : ∀ a b : E, μ (affineSpan ℝ ({a, b} : Set E) : Set E)ᶜ ≠ 0) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ∀ θ c : ℝ, μ {x : E | ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫ = c} = 0 := by
  let V : Submodule ℝ E := constFuncSubspace μ
  let bV := Module.finBasis ℝ V
  have hconst : ∀ i : Fin (Module.finrank ℝ V), ∃ c : ℝ, ∀ᵐ x ∂μ, ⟪x, (bV i : E)⟫ = c :=
    fun i => (bV i).property
  choose cV hcV using hconst
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin (Module.finrank ℝ V), ⟪x, (bV i : E)⟫ = cV i :=
    ae_all_iff.mpr hcV
  have hne : ∃ x₀ : E, ∀ i : Fin (Module.finrank ℝ V), ⟪x₀, (bV i : E)⟫ = cV i := by
    by_contra hnone
    push Not at hnone
    have hempty : {x : E | ∀ i, ⟪x, (bV i : E)⟫ = cV i} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; obtain ⟨i, hi⟩ := hnone x; exact hi (h i)
    have h0 : μ {x : E | ∀ i, ⟪x, (bV i : E)⟫ = cV i}ᶜ = 0 := ae_iff.mp hall
    rw [hempty, compl_empty, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨x₀, hx₀⟩ := hne
  have hae_orth : ∀ᵐ x ∂μ, x - x₀ ∈ Vᗮ := by
    filter_upwards [hall] with x hx
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv_span : (⟨v, hv⟩ : V) = ∑ i, bV.repr ⟨v, hv⟩ i • bV i := (bV.sum_repr ⟨v, hv⟩).symm
    have hv_eq : v = ∑ i, bV.repr ⟨v, hv⟩ i • (bV i : E) := by
      have hval := congrArg Subtype.val hv_span
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
    rw [hv_eq, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm, inner_sub_left, hx i, hx₀ i, sub_self, mul_zero]
  have hdim : 2 ≤ Module.finrank ℝ Vᗮ := by
    by_contra hlt
    push Not at hlt
    have hcases : Module.finrank ℝ Vᗮ = 0 ∨ Module.finrank ℝ Vᗮ = 1 := by omega
    rcases hcases with h0 | h1
    · have hbot : Vᗮ = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hae0 : ∀ᵐ x ∂μ, x ∈ (affineSpan ℝ ({x₀, x₀} : Set E) : Set E) := by
        filter_upwards [hae_orth] with x hx
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at hx
        subst hx
        exact subset_affineSpan ℝ _ (by simp)
      exact hnot1D x₀ x₀ (ae_iff.mp hae0)
    · let bO := Module.finBasis ℝ Vᗮ
      let w : E := (bO ⟨0, by omega⟩ : E)
      have hae1 : ∀ᵐ x ∂μ, x ∈ (affineSpan ℝ ({x₀, x₀ + w} : Set E) : Set E) := by
        filter_upwards [hae_orth] with x hx
        have hrepr : (⟨x - x₀, hx⟩ : Vᗮ) = ∑ i, bO.repr ⟨x - x₀, hx⟩ i • bO i :=
          (bO.sum_repr ⟨x - x₀, hx⟩).symm
        let t : ℝ := bO.repr ⟨x - x₀, hx⟩ ⟨0, by omega⟩
        have hx_eq : x - x₀ = t • w := by
          have hval := congrArg Subtype.val hrepr
          simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
          have hcard : ∀ i : Fin (Module.finrank ℝ Vᗮ), i = ⟨0, by omega⟩ := fun i =>
            Fin.ext (by omega)
          rw [Finset.sum_eq_single ⟨0, by omega⟩
            (fun i _ hi => absurd (hcard i) hi)
            (fun h => absurd (Finset.mem_univ _) h)] at hval
          exact hval
        have hx_line : x = AffineMap.lineMap x₀ (x₀ + w) t := by
          rw [AffineMap.lineMap_apply_module, smul_add, sub_smul, one_smul]
          calc
            x = x₀ + (x - x₀) := by abel
            _ = x₀ + t • w := by rw [hx_eq]
            _ = x₀ - t • x₀ + (t • x₀ + t • w) := by abel
        rw [hx_line]
        exact AffineMap.lineMap_mem_affineSpan_pair t x₀ (x₀ + w)
      exact hnot1D x₀ (x₀ + w) (ae_iff.mp hae1)
  let onb := stdOrthonormalBasis ℝ Vᗮ
  let i₀ : Fin (Module.finrank ℝ Vᗮ) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ Vᗮ) := ⟨1, by omega⟩
  have hne_idx : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let e₁ : E := (onb i₀ : E)
  let e₂ : E := (onb i₁ : E)
  have he₁_norm : ‖e₁‖ = 1 := onb.orthonormal.1 i₀
  have he₂_norm : ‖e₂‖ = 1 := onb.orthonormal.1 i₁
  have he_orth : ⟪e₁, e₂⟫ = 0 := by
    simpa [e₁, e₂] using onb.orthonormal.2 hne_idx
  refine ⟨e₁, e₂, he₁_norm, he₂_norm, he_orth, fun θ c => ?_⟩
  let u : E := Real.cos θ • e₁ + Real.sin θ • e₂
  have hu_mem : u ∈ Vᗮ := Submodule.add_mem _ (Submodule.smul_mem _ _ (onb i₀).property)
    (Submodule.smul_mem _ _ (onb i₁).property)
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁_norm, he₂_norm, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero,
      add_zero, Real.cos_sq_add_sin_sq]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hu_norm_sq; exact zero_ne_one hu_norm_sq
  have hu_notV : u ∉ V := by
    intro huV
    have h0 : ⟪u, u⟫ = 0 := (Submodule.mem_orthogonal V u).mp hu_mem u huV
    exact hu_ne (inner_self_eq_zero.mp h0)
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ u
  have hℓ_eq : ∀ x : E, ℓ x = ⟪x, u⟫ := fun x => by
    simp [ℓ, innerSL_apply_apply, real_inner_comm]
  rcases measure_hyperplane_eq_zero_or_compl_eq_zero hμ ℓ c with h0 | hc0
  · simpa only [hℓ_eq] using h0
  · exfalso
    apply hu_notV
    refine ⟨c, ?_⟩
    rw [ae_iff]
    simpa only [hℓ_eq] using hc0

omit [FiniteDimensional ℝ E] in
private lemma halfSpace_cdf_strictMono {μ : ProbabilityMeasure E}
    (hμ_lc : IsLogConcaveMeasure (μ : Measure E)) (v : E) {a b : ℝ} (hab : a < b)
    (ha : 0 < (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ a})
    (hb : (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ b} < 1) :
    (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ a} < (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ b} := by
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ v
  have hℓm : Measurable (ℓ : E → ℝ) := ℓ.continuous.measurable
  have hℓeq : ∀ x : E, ℓ x = ⟪x, v⟫ := fun x => by
    simp [ℓ, innerSL_apply_apply, real_inner_comm]
  let ν := (μ : Measure E).map ℓ
  have hν_lc : IsLogConcaveMeasure ν := hμ_lc.map_linearMap (L := ℓ.toLinearMap) hℓm
  have hν_a : 0 < ν (Iic a) := by
    rw [Measure.map_apply hℓm measurableSet_Iic]
    change 0 < (μ : Measure E) {x : E | ℓ x ≤ a}
    simp_rw [hℓeq]
    exact (ENNReal.toReal_pos_iff.mp ha).1
  have hν_b : 0 < ν (Ioi b) := by
    rw [Measure.map_apply hℓm measurableSet_Ioi]
    change 0 < (μ : Measure E) {x : E | b < ℓ x}
    simp_rw [hℓeq]
    have hm_b : MeasurableSet {x : E | ⟪x, v⟫ ≤ b} :=
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hcompl : {x : E | b < ⟪x, v⟫} = {x : E | ⟪x, v⟫ ≤ b}ᶜ := by ext x; simp
    rw [hcompl, measure_compl hm_b (measure_ne_top _ _), measure_univ]
    have hlt1 : (μ : Measure E) {x : E | ⟪x, v⟫ ≤ b} < 1 := by
      rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      exact hb
    exact tsub_pos_of_lt hlt1
  have hpos_oo : 0 < ν (Ioo a b) := measure_Ioo_pos_of_Iic_pos_of_Ioi_pos hν_lc hab hν_a hν_b
  rw [Measure.map_apply hℓm measurableSet_Ioo] at hpos_oo
  have hdisj : Disjoint {x : E | ⟪x, v⟫ ≤ a} {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2.1
  have hsub : {x : E | ⟪x, v⟫ ≤ a} ∪ {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} ⊆ {x : E | ⟪x, v⟫ ≤ b} := by
    rintro x (hx | hx)
    · exact hx.trans hab.le
    · exact hx.2.le
  have hm_oo : MeasurableSet {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} := by
    have heq : {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} = {x : E | a < ⟪x, v⟫} ∩ {x : E | ⟪x, v⟫ < b} :=
      rfl
    rw [heq]
    exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet.inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hpos_oo' : 0 < (μ : Measure E).real {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    convert hpos_oo.ne' using 2; ext x; simp [hℓeq]
  have hadd : (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ a} +
      (μ : Measure E).real {x : E | a < ⟪x, v⟫ ∧ ⟪x, v⟫ < b} ≤
      (μ : Measure E).real {x : E | ⟪x, v⟫ ≤ b} := by
    rw [← measureReal_union hdisj hm_oo]
    exact measureReal_mono hsub
  linarith

omit [FiniteDimensional ℝ E] in
private lemma exists_continuous_halfSpace_median
    {K : Set E} (hKc : IsCompact K)
    {μ : ProbabilityMeasure E} (hμ_lc : IsLogConcaveMeasure (μ : Measure E))
    (hμ_supp : (μ : Measure E) Kᶜ = 0)
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he_orth : ⟪e₁, e₂⟫ = 0)
    (hnull : ∀ θ c : ℝ,
      (μ : Measure E) {x : E | ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫ = c} = 0) :
    ∃ m : ℝ → ℝ, Continuous m ∧
      (∀ θ, (μ : Measure E).real {x : E | ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫ ≤ m θ} = 1 / 2) ∧
      m Real.pi = -m 0 := by
  let u : ℝ → E := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
  have hu_cont : Continuous u :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero,
        add_zero, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (u θ)]
  obtain ⟨R, hR_pos, hKR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    refine ⟨max R 1, by positivity, fun x hx => ?_⟩
    exact (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)
  let F : ℝ → ℝ → ℝ := fun θ c => (μ : Measure E).real {x : E | ⟪x, u θ⟫ ≤ c}
  have hF_eq_int : ∀ θ c, F θ c = ∫ x, ({x : E | ⟪x, u θ⟫ ≤ c}).indicator (fun _ => (1 : ℝ)) x
      ∂(μ : Measure E) := fun θ c => by
    have hm : MeasurableSet {x : E | ⟪x, u θ⟫ ≤ c} :=
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
    change F θ c = ∫ x, ({x : E | ⟪x, u θ⟫ ≤ c}).indicator 1 x ∂(μ : Measure E)
    rw [integral_indicator_one hm]
  have hF_cont_seq : ∀ (θ : ℝ) (c : ℝ) (θs cs : ℕ → ℝ),
      Tendsto θs atTop (𝓝 θ) → Tendsto cs atTop (𝓝 c) →
      Tendsto (fun n => F (θs n) (cs n)) atTop (𝓝 (F θ c)) := by
    intro θ c θs cs hθs hcs
    simp_rw [hF_eq_int]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => aestronglyMeasurable_const.indicator
        (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet)
      (integrable_const 1) (fun n => Eventually.of_forall fun x => by
        by_cases h : x ∈ {x : E | ⟪x, u (θs n)⟫ ≤ cs n} <;> simp [h]) ?_
    have hae_ne : ∀ᵐ x ∂(μ : Measure E), ⟪x, u θ⟫ ≠ c := by
      rw [ae_iff]; simpa only [not_not] using hnull θ c
    filter_upwards [hae_ne] with x hx
    have hinner_lim : Tendsto (fun n => ⟪x, u (θs n)⟫ - cs n) atTop (𝓝 (⟪x, u θ⟫ - c)) :=
      ((continuous_const.inner hu_cont).continuousAt.tendsto.comp hθs).sub hcs
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : ∀ᶠ n in atTop, ⟪x, u (θs n)⟫ - cs n < 0 :=
        hinner_lim.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
      have hev_eq : ∀ᶠ n in atTop,
          ({y : E | ⟪y, u (θs n)⟫ ≤ cs n}).indicator (fun _ => (1 : ℝ)) x = 1 := by
        filter_upwards [hev] with n hn
        exact indicator_of_mem (show ⟪x, u (θs n)⟫ ≤ cs n by linarith) _
      rw [indicator_of_mem (show ⟪x, u θ⟫ ≤ c from hlt.le)]
      exact tendsto_const_nhds.congr' (by filter_upwards [hev_eq] with n hn; exact hn.symm)
    · have hev : ∀ᶠ n in atTop, 0 < ⟪x, u (θs n)⟫ - cs n :=
        hinner_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))
      have hev_eq : ∀ᶠ n in atTop,
          ({y : E | ⟪y, u (θs n)⟫ ≤ cs n}).indicator (fun _ => (1 : ℝ)) x = 0 := by
        filter_upwards [hev] with n hn
        exact indicator_of_notMem (show ¬ ⟪x, u (θs n)⟫ ≤ cs n by linarith) _
      rw [indicator_of_notMem (show ¬ ⟪x, u θ⟫ ≤ c by linarith)]
      exact tendsto_const_nhds.congr' (by filter_upwards [hev_eq] with n hn; exact hn.symm)
  have hF_cont_c : ∀ θ, Continuous (F θ) := fun θ =>
    SeqContinuous.continuous fun cs c hcs => hF_cont_seq θ c (fun _ => θ) cs tendsto_const_nhds hcs
  have hF_cont_θ : ∀ c, Continuous (fun θ => F θ c) := fun c =>
    SeqContinuous.continuous fun θs θ hθs => hF_cont_seq θ c θs (fun _ => c) hθs tendsto_const_nhds
  have hF_mono : ∀ θ, Monotone (F θ) := fun θ c₁ c₂ hle =>
    measureReal_mono (fun x hx => hx.trans hle)
  have hF_low : ∀ θ, F θ (-(R + 1)) = 0 := fun θ => by
    have hsub : {x : E | ⟪x, u θ⟫ ≤ -(R + 1)} ⊆ Kᶜ := fun x hx hxK => by
      simp only [mem_ofPred_eq] at hx
      have habs : |⟪x, u θ⟫| ≤ R :=
        (abs_real_inner_le_norm x (u θ)).trans (by rw [hu_norm θ, mul_one]; exact hKR x hxK)
      linarith [(abs_le.mp habs).1]
    dsimp only [F, Measure.real]
    rw [measure_mono_null hsub hμ_supp, ENNReal.toReal_zero]
  have hF_high : ∀ θ, F θ (R + 1) = 1 := fun θ => by
    have hsub : {x : E | ⟪x, u θ⟫ ≤ R + 1}ᶜ ⊆ Kᶜ := fun x hx hxK => by
      apply hx
      change ⟪x, u θ⟫ ≤ R + 1
      have habs : |⟪x, u θ⟫| ≤ R :=
        (abs_real_inner_le_norm x (u θ)).trans (by rw [hu_norm θ, mul_one]; exact hKR x hxK)
      linarith [(abs_le.mp habs).2]
    have hm : MeasurableSet {x : E | ⟪x, u θ⟫ ≤ R + 1} :=
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
    have h1 : (μ : Measure E) {x : E | ⟪x, u θ⟫ ≤ R + 1} = 1 := by
      have hsum := measure_add_measure_compl hm (μ := (μ : Measure E))
      rw [measure_mono_null hsub hμ_supp, add_zero, measure_univ] at hsum; exact hsum
    dsimp only [F, Measure.real]; rw [h1, ENNReal.toReal_one]
  have hex_med : ∀ θ : ℝ, ∃ c : ℝ, F θ c = 1 / 2 := fun θ => by
    have hmem : (1 / 2 : ℝ) ∈ Icc (F θ (-(R + 1))) (F θ (R + 1)) := by
      rw [hF_low θ, hF_high θ]; constructor <;> norm_num
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc (by linarith : -(R + 1) ≤ R + 1)
      (hF_cont_c θ).continuousOn hmem
    exact ⟨c, hc⟩
  choose m hm using hex_med
  have hF_strict : ∀ θ {a b : ℝ}, a < b → 0 < F θ a → F θ b < 1 → F θ a < F θ b :=
    fun θ {_ _} hab ha hb => halfSpace_cdf_strictMono hμ_lc (u θ) hab ha hb
  have hm_uniq : ∀ {θ c : ℝ}, F θ c = 1 / 2 → c = m θ := fun {θ c} hc => by
    rcases lt_trichotomy c (m θ) with hlt | heq | hgt
    · exfalso
      have := hF_strict θ hlt (by linarith) (by rw [hm θ]; norm_num)
      linarith [hm θ]
    · exact heq
    · exfalso
      have := hF_strict θ hgt (by rw [hm θ]; norm_num) (by linarith)
      linarith [hm θ]
  have hm_cont : Continuous m := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    have hlt_left : F θ (m θ - ε) < 1 / 2 := by
      by_cases h0 : F θ (m θ - ε) = 0
      · linarith
      · have hpos : 0 < F θ (m θ - ε) :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hlt := hF_strict θ (a := m θ - ε) (b := m θ) (by linarith) hpos
          (by rw [hm θ]; norm_num)
        rwa [hm θ] at hlt
    have hlt_right : 1 / 2 < F θ (m θ + ε) := by
      by_cases h1 : F θ (m θ + ε) = 1
      · linarith
      · have hle1 : F θ (m θ + ε) ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (μ : Measure E)))).trans_eq
            ENNReal.toReal_one
        have hlt := hF_strict θ (a := m θ) (b := m θ + ε) (by linarith)
          (by rw [hm θ]; norm_num) (lt_of_le_of_ne hle1 h1)
        rwa [hm θ] at hlt
    have hU₁ : {θ' : ℝ | F θ' (m θ - ε) < 1 / 2} ∈ 𝓝 θ :=
      (isOpen_lt (hF_cont_θ (m θ - ε)) continuous_const).mem_nhds hlt_left
    have hU₂ : {θ' : ℝ | 1 / 2 < F θ' (m θ + ε)} ∈ 𝓝 θ :=
      (isOpen_lt continuous_const (hF_cont_θ (m θ + ε))).mem_nhds hlt_right
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    refine ⟨δ, hδ_pos, fun θ' hθ' => ?_⟩
    obtain ⟨h1, h2⟩ := hδ hθ'
    change F θ' (m θ - ε) < 1 / 2 at h1
    change 1 / 2 < F θ' (m θ + ε) at h2
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra hle
      have hmono := hF_mono θ' (show m θ' ≤ m θ - ε by linarith)
      linarith [hm θ']
    · by_contra hge
      have hmono := hF_mono θ' (show m θ + ε ≤ m θ' by linarith)
      linarith [hm θ']
  have hm_pi : m Real.pi = -m 0 := by
    have hu_pi : u Real.pi = -u 0 := by
      simp [u, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    refine (hm_uniq ?_).symm
    have hset : {x : E | ⟪x, u Real.pi⟫ ≤ -m 0} = {x : E | m 0 ≤ ⟪x, u 0⟫} := by
      ext x; simp [hu_pi, inner_neg_right]
    have hcompl : {x : E | ⟪x, u 0⟫ < m 0} = {x : E | m 0 ≤ ⟪x, u 0⟫}ᶜ := by ext x; simp
    have hae_eq : ({x : E | ⟪x, u 0⟫ < m 0} : Set E) =ᵐ[(μ : Measure E)]
        {x : E | ⟪x, u 0⟫ ≤ m 0} := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun x hx =>
          (hx.2 (show ⟪x, u 0⟫ ≤ m 0 from le_of_lt hx.1)).elim) (measure_empty (μ := _)),
        measure_mono_null (fun x ⟨h1, h2⟩ => le_antisymm h1 (not_lt.mp h2)) (hnull 0 (m 0))⟩
    have hm0 : MeasurableSet {x : E | m 0 ≤ ⟪x, u 0⟫} :=
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hsum := measureReal_add_measureReal_compl (μ := (μ : Measure E)) hm0
    rw [← hcompl, measureReal_congr hae_eq] at hsum
    have huniv : (μ : Measure E).real Set.univ = 1 := by simp [Measure.real]
    rw [huniv] at hsum
    have hF0 : (μ : Measure E).real {x : E | ⟪x, u 0⟫ ≤ m 0} = 1 / 2 := hm 0
    dsimp only [F]; rw [hset]; linarith
  exact ⟨m, hm_cont, hm, hm_pi⟩

omit [FiniteDimensional ℝ E] in
private lemma exists_balanced_halfSpace_angle
    {K : Set E} (hKc : IsCompact K) {g : E → ℝ} (hg : Continuous g)
    {μ : ProbabilityMeasure E} (hμ_supp : (μ : Measure E) Kᶜ = 0)
    {e₁ e₂ : E}
    (hnull : ∀ θ c : ℝ,
      (μ : Measure E) {x : E | ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫ = c} = 0)
    {m : ℝ → ℝ} (hm_cont : Continuous m) (hm_pi : m Real.pi = -m 0) :
    let u : ℝ → E := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
    ∃ θ₀ : ℝ,
      (∫ x in {x : E | m θ₀ ≤ ⟪x, u θ₀⟫}, g x ∂(μ : Measure E)) =
        (∫ x in {x : E | ⟪x, u θ₀⟫ ≤ m θ₀}, g x ∂(μ : Measure E)) := by
  intro u
  have hu_cont : Continuous u :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty, measure_univ] at hμ_supp
    exact one_ne_zero hμ_supp
  obtain ⟨Mg, hMg_nonneg, hMg⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |g x| ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hK_ne (continuous_abs.comp hg).continuousOn
    exact ⟨|g x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  have hμ_ae_K : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hμ_supp
  let Hpos : ℝ → Set E := fun θ => {x : E | m θ ≤ ⟪x, u θ⟫}
  let Hneg : ℝ → Set E := fun θ => {x : E | ⟪x, u θ⟫ ≤ m θ}
  have hHpos_m : ∀ θ, MeasurableSet (Hpos θ) := fun θ =>
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hHneg_m : ∀ θ, MeasurableSet (Hneg θ) := fun θ =>
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  let Φ : ℝ → ℝ := fun θ =>
    (∫ x in Hpos θ, g x ∂(μ : Measure E)) - (∫ x in Hneg θ, g x ∂(μ : Measure E))
  have hΦ_cont : Continuous Φ := by
    have hcont_ind : ∀ (sign : ℝ), Continuous (fun θ : ℝ =>
        ∫ x, {y : E | 0 ≤ sign * (⟪y, u θ⟫ - m θ)}.indicator g x ∂(μ : Measure E)) := by
      intro sign
      refine SeqContinuous.continuous fun θs θ hθs => ?_
      refine tendsto_integral_of_dominated_convergence (fun _ => Mg)
        (fun n => (hg.aestronglyMeasurable.indicator
          (isClosed_le continuous_const
            (continuous_const.mul ((continuous_id.inner continuous_const).sub
              continuous_const))).measurableSet))
        (integrable_const Mg) (fun n => by
          filter_upwards [hμ_ae_K] with x hx
          by_cases h : x ∈ {y : E | 0 ≤ sign * (⟪y, u (θs n)⟫ - m (θs n))}
          · rw [indicator_of_mem h, Real.norm_eq_abs]; exact hMg x hx
          · rw [indicator_of_notMem h, norm_zero]; exact hMg_nonneg) ?_
      by_cases hs : sign = 0
      · subst hs; simp
      have hae_ne : ∀ᵐ x ∂(μ : Measure E), ⟪x, u θ⟫ ≠ m θ := by
        rw [ae_iff]; simpa only [not_not] using hnull θ (m θ)
      filter_upwards [hae_ne] with x hx
      have hlim_val : Tendsto (fun n => sign * (⟪x, u (θs n)⟫ - m (θs n))) atTop
          (𝓝 (sign * (⟪x, u θ⟫ - m θ))) :=
        tendsto_const_nhds.mul
          (((continuous_const.inner hu_cont).continuousAt.tendsto.comp hθs).sub
            (hm_cont.continuousAt.tendsto.comp hθs))
      have hne0 : sign * (⟪x, u θ⟫ - m θ) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hx)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hev : ∀ᶠ n in atTop, sign * (⟪x, u (θs n)⟫ - m (θs n)) < 0 :=
          hlim_val.eventually (Iio_mem_nhds hlt)
        have heq : ∀ᶠ n in atTop,
            {y : E | 0 ≤ sign * (⟪y, u (θs n)⟫ - m (θs n))}.indicator g x = 0 := by
          filter_upwards [hev] with n hn
          exact indicator_of_notMem (show ¬ 0 ≤ sign * (⟪x, u (θs n)⟫ - m (θs n)) by linarith) _
        rw [indicator_of_notMem (show ¬ 0 ≤ sign * (⟪x, u θ⟫ - m θ) by linarith)]
        exact tendsto_const_nhds.congr' (by filter_upwards [heq] with n hn; exact hn.symm)
      · have hev : ∀ᶠ n in atTop, 0 < sign * (⟪x, u (θs n)⟫ - m (θs n)) :=
          hlim_val.eventually (Ioi_mem_nhds hgt)
        have heq : ∀ᶠ n in atTop,
            {y : E | 0 ≤ sign * (⟪y, u (θs n)⟫ - m (θs n))}.indicator g x = g x := by
          filter_upwards [hev] with n hn
          exact indicator_of_mem (show 0 ≤ sign * (⟪x, u (θs n)⟫ - m (θs n)) from hn.le) _
        rw [indicator_of_mem (show 0 ≤ sign * (⟪x, u θ⟫ - m θ) from hgt.le)]
        exact tendsto_const_nhds.congr' (by filter_upwards [heq] with n hn; exact hn.symm)
    have hΦ_eq : Φ = (fun θ => ∫ x, {y : E | 0 ≤ (1 : ℝ) * (⟪y, u θ⟫ - m θ)}.indicator g x
          ∂(μ : Measure E)) -
        (fun θ => ∫ x, {y : E | 0 ≤ (-1 : ℝ) * (⟪y, u θ⟫ - m θ)}.indicator g x
          ∂(μ : Measure E)) := by
      ext θ
      simp only [Φ, Pi.sub_apply, one_mul, neg_one_mul, sub_nonneg, neg_sub]
      rw [← integral_indicator (hHpos_m θ), ← integral_indicator (hHneg_m θ)]
    rw [hΦ_eq]
    exact (hcont_ind 1).sub (hcont_ind (-1))
  have hΦ_pi : Φ Real.pi = -Φ 0 := by
    have hu_pi : u Real.pi = -u 0 := by
      simp [u, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    have h1 : Hpos Real.pi = Hneg 0 := by
      ext x; simp [Hpos, Hneg, hu_pi, hm_pi, inner_neg_right]
    have h2 : Hneg Real.pi = Hpos 0 := by
      ext x; simp [Hpos, Hneg, hu_pi, hm_pi, inner_neg_right]
    dsimp only [Φ]; rw [h1, h2]; ring
  have hex_zero : ∃ θ₀ ∈ Icc (0 : ℝ) Real.pi, Φ θ₀ = 0 := by
    rcases le_total (Φ 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hΦ_cont.continuousOn
        ⟨hle, by rw [hΦ_pi]; linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hΦ_cont.continuousOn
        ⟨by rw [hΦ_pi]; linarith, hge⟩
  obtain ⟨θ₀, _, hΦ0⟩ := hex_zero
  exact ⟨θ₀, sub_eq_zero.mp hΦ0⟩

private lemma inner_barycenter_gt_of_restrict_halfSpace
    {K : Set E} (hKc : IsCompact K) {μ : ProbabilityMeasure E}
    {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    (hnull_c : (μ : Measure E) {x : E | ⟪x, v⟫ = c} = 0)
    (hμ_supp : (μ : Measure E) Kᶜ = 0)
    (hμ_ge : ∀ᵐ x ∂(μ : Measure E), c ≤ ⟪x, v⟫) :
    c < ⟪∫ x, x ∂(μ : Measure E), v⟫ := by
  obtain ⟨R, _, hKR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, fun x hx =>
      (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)⟩
  have haeK : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hμ_supp
  have hid_int : Integrable (fun x : E => x) (μ : Measure E) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable R
      (by filter_upwards [haeK] with x hx; exact hKR x hx)
  have hint_u : Integrable (fun x : E => ⟪x, v⟫) (μ : Measure E) := by
    refine Integrable.of_bound (continuous_id.inner continuous_const).aestronglyMeasurable R ?_
    filter_upwards [haeK] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm x v).trans (by rw [hv, mul_one]; exact hKR x hx)
  have hint_eq : ⟪∫ x, x ∂(μ : Measure E), v⟫ = ∫ x, ⟪x, v⟫ ∂(μ : Measure E) := by
    rw [real_inner_comm, ← integral_inner hid_int v]
    simp_rw [real_inner_comm]
  rw [hint_eq]
  have hpos_diff : 0 < ∫ x, (⟪x, v⟫ - c) ∂(μ : Measure E) := by
    have hnonneg : ∀ᵐ x ∂(μ : Measure E), 0 ≤ ⟪x, v⟫ - c := by
      filter_upwards [hμ_ge] with x hx; exact sub_nonneg.mpr hx
    have hnot_zero : ¬ (∀ᵐ x ∂(μ : Measure E), ⟪x, v⟫ - c = 0) := by
      intro hz
      have hm_eq : MeasurableSet {x : E | ⟪x, v⟫ = c} :=
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
      have h1' : (μ : Measure E) {x : E | ⟪x, v⟫ = c}ᶜ = 0 := by
        change (μ : Measure E) {x : E | ¬ ⟪x, v⟫ = c} = 0
        rw [← ae_iff]; filter_upwards [hz] with x hx; exact sub_eq_zero.mp hx
      have hsum := measure_add_measure_compl hm_eq (μ := (μ : Measure E))
      rw [hnull_c, h1', zero_add, measure_univ] at hsum
      exact zero_ne_one hsum
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq0 => hnot_zero ?_
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_u.sub (integrable_const _))).mp heq0.symm
  rw [integral_sub hint_u (integrable_const _), integral_const, probReal_univ,
    one_smul] at hpos_diff
  linarith

/-- **Balanced half-space split:** a compactly supported log-concave probability measure not
supported on any 1D affine line splits as `μ = (1/2) μ⁺ + (1/2) μ⁻` into two compactly supported
log-concave probability measures with the same `g`-integral and strictly distinct barycenters. -/
private lemma exists_balanced_halfSpace_split
    {K : Set E} (hKc : IsCompact K)
    {g : E → ℝ} (hg : Continuous g)
    {μ : ProbabilityMeasure E}
    (hμ_lc : IsLogConcaveMeasure (μ : Measure E))
    (hμ_supp : (μ : Measure E) Kᶜ = 0)
    (hnot1D : ∀ a b : E, (μ : Measure E) (affineSpan ℝ ({a, b} : Set E) : Set E)ᶜ ≠ 0) :
    ∃ (μ₁ μ₂ : ProbabilityMeasure E),
      IsLogConcaveMeasure (μ₁ : Measure E) ∧
      IsLogConcaveMeasure (μ₂ : Measure E) ∧
      (μ₁ : Measure E) Kᶜ = 0 ∧
      (μ₂ : Measure E) Kᶜ = 0 ∧
      (∫ x, g x ∂μ₁) = (∫ x, g x ∂μ) ∧
      (∫ x, g x ∂μ₂) = (∫ x, g x ∂μ) ∧
      (∀ h : E → ℝ, Continuous h →
        ∫ x, h x ∂μ = (2 : ℝ)⁻¹ * ∫ x, h x ∂μ₁ + (2 : ℝ)⁻¹ * ∫ x, h x ∂μ₂) ∧
      (∫ x, x ∂(μ : Measure E) =
        (2 : ℝ)⁻¹ • ∫ x, x ∂(μ₁ : Measure E) + (2 : ℝ)⁻¹ • ∫ x, x ∂(μ₂ : Measure E)) ∧
      (∫ x, x ∂(μ₁ : Measure E) ≠ ∫ x, x ∂(μ₂ : Measure E)) := by
  obtain ⟨e₁, e₂, he₁, he₂, he_orth, hnull⟩ :=
    exists_orthonormal_pair_null_hyperplanes hμ_lc hnot1D
  let u : ℝ → E := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
  have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero,
        add_zero, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (u θ)]
  obtain ⟨m, hm_cont, hm, hm_pi⟩ :=
    exists_continuous_halfSpace_median hKc hμ_lc hμ_supp he₁ he₂ he_orth hnull
  obtain ⟨θ₀, hΦ0⟩ := exists_balanced_halfSpace_angle hKc hg hμ_supp hnull hm_cont hm_pi
  set S₁ : Set E := {x : E | m θ₀ ≤ ⟪x, u θ₀⟫}
  set S₂ : Set E := {x : E | ⟪x, u θ₀⟫ ≤ m θ₀}
  have hS₁m : MeasurableSet S₁ :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hS₂m : MeasurableSet S₂ :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hS₁conv : Convex ℝ S₁ := by
    intro x hx y hy a b ha hb hab
    simp only [S₁, mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      show (a + b) * m θ₀ = m θ₀ by rw [hab, one_mul]]
  have hS₂conv : Convex ℝ S₂ := by
    intro x hx y hy a b ha hb hab
    simp only [S₂, mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      show (a + b) * m θ₀ = m θ₀ by rw [hab, one_mul]]
  have hS₂_meas : (μ : Measure E) S₂ = (2 : ℝ≥0∞)⁻¹ := by
    have hreal : (μ : Measure E).real S₂ = 1 / 2 := hm θ₀
    have hne : (μ : Measure E) S₂ ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, show ((μ : Measure E) S₂).toReal = 1 / 2 from hreal,
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hS_inter : (μ : Measure E) (S₁ ∩ S₂) = 0 := by
    have hsub : S₁ ∩ S₂ ⊆ {x : E | ⟪x, u θ₀⟫ = m θ₀} := fun x ⟨h1, h2⟩ => le_antisymm h2 h1
    exact measure_mono_null hsub (hnull θ₀ (m θ₀))
  have hS_union : S₁ ∪ S₂ = Set.univ := by
    ext x; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total (m θ₀) ⟪x, u θ₀⟫
  have hS₁_meas : (μ : Measure E) S₁ = (2 : ℝ≥0∞)⁻¹ := by
    have hadd := measure_union_add_inter S₁ hS₂m (μ := (μ : Measure E))
    rw [hS_union, hS_inter, add_zero, measure_univ, hS₂_meas] at hadd
    have htwo : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    exact (ENNReal.add_left_inj hne).mp (hadd.symm.trans htwo.symm)
  have hprob₁ : IsProbabilityMeasure ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hS₁_meas,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hprob₂ : IsProbabilityMeasure ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hS₂_meas,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let μ₁ : ProbabilityMeasure E := ⟨(2 : ℝ≥0∞) • (μ : Measure E).restrict S₁, hprob₁⟩
  let μ₂ : ProbabilityMeasure E := ⟨(2 : ℝ≥0∞) • (μ : Measure E).restrict S₂, hprob₂⟩
  have hμ₁_lc : IsLogConcaveMeasure (μ₁ : Measure E) :=
    IsLogConcaveMeasure.smul (IsLogConcaveMeasure.restrict_convex hμ_lc hS₁m hS₁conv) 2
  have hμ₂_lc : IsLogConcaveMeasure (μ₂ : Measure E) :=
    IsLogConcaveMeasure.smul (IsLogConcaveMeasure.restrict_convex hμ_lc hS₂m hS₂conv) 2
  have hμ₁_supp : (μ₁ : Measure E) Kᶜ = 0 := by
    change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) Kᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hKc.isClosed.measurableSet.compl,
      measure_mono_null Set.inter_subset_left hμ_supp, mul_zero]
  have hμ₂_supp : (μ₂ : Measure E) Kᶜ = 0 := by
    change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) Kᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hKc.isClosed.measurableSet.compl,
      measure_mono_null Set.inter_subset_left hμ_supp, mul_zero]
  have hsplit_real : ∀ {φ : E → ℝ}, Integrable φ (μ : Measure E) →
      ∫ x, φ x ∂(μ : Measure E) =
        (2 : ℝ)⁻¹ * ∫ x, φ x ∂(μ₁ : Measure E) + (2 : ℝ)⁻¹ * ∫ x, φ x ∂(μ₂ : Measure E) := by
    intro φ hφ
    have h1 : ∫ x, φ x ∂(μ : Measure E) =
        (∫ x in S₁, φ x ∂(μ : Measure E)) + (∫ x in S₂, φ x ∂(μ : Measure E)) := by
      rw [← setIntegral_union₀ hS_inter hS₂m.nullMeasurableSet hφ.integrableOn hφ.integrableOn,
        hS_union, setIntegral_univ]
    have hm1 : ∫ x, φ x ∂(μ₁ : Measure E) = 2 * ∫ x in S₁, φ x ∂(μ : Measure E) := by
      change ∫ x, φ x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) = _
      rw [integral_smul_measure]; simp
    have hm2 : ∫ x, φ x ∂(μ₂ : Measure E) = 2 * ∫ x in S₂, φ x ∂(μ : Measure E) := by
      change ∫ x, φ x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) = _
      rw [integral_smul_measure]; simp
    rw [hm1, hm2, h1]; ring
  have hsplit_vec : ∀ {φ : E → E}, Integrable φ (μ : Measure E) →
      ∫ x, φ x ∂(μ : Measure E) =
        (2 : ℝ)⁻¹ • ∫ x, φ x ∂(μ₁ : Measure E) + (2 : ℝ)⁻¹ • ∫ x, φ x ∂(μ₂ : Measure E) := by
    intro φ hφ
    have h1 : ∫ x, φ x ∂(μ : Measure E) =
        (∫ x in S₁, φ x ∂(μ : Measure E)) + (∫ x in S₂, φ x ∂(μ : Measure E)) := by
      rw [← setIntegral_union₀ hS_inter hS₂m.nullMeasurableSet hφ.integrableOn hφ.integrableOn,
        hS_union, setIntegral_univ]
    have hm1 : ∫ x, φ x ∂(μ₁ : Measure E) = (2 : ℝ) • ∫ x in S₁, φ x ∂(μ : Measure E) := by
      change ∫ x, φ x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) = _
      rw [integral_smul_measure]; simp
    have hm2 : ∫ x, φ x ∂(μ₂ : Measure E) = (2 : ℝ) • ∫ x in S₂, φ x ∂(μ : Measure E) := by
      change ∫ x, φ x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) = _
      rw [integral_smul_measure]; simp
    rw [hm1, hm2, smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul, h1]
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty, measure_univ] at hμ_supp
    exact one_ne_zero hμ_supp
  have hμ_ae_K : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hμ_supp
  have hcont_int : ∀ {h : E → ℝ}, Continuous h → Integrable h (μ : Measure E) := by
    intro h hh
    obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hK_ne (continuous_abs.comp hh).continuousOn
    refine Integrable.of_bound hh.aestronglyMeasurable |h x₀| ?_
    filter_upwards [hμ_ae_K] with x hx
    simpa [Real.norm_eq_abs] using hx₀ hx
  have hg₁ : ∫ x, g x ∂μ₁ = ∫ x, g x ∂μ := by
    have hsum := hsplit_real (hcont_int hg)
    have hm1 : ∫ x, g x ∂μ₁ = 2 * ∫ x in S₁, g x ∂(μ : Measure E) := by
      change ∫ x, g x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) = _
      rw [integral_smul_measure]; simp
    have hm2 : ∫ x, g x ∂μ₂ = 2 * ∫ x in S₂, g x ∂(μ : Measure E) := by
      change ∫ x, g x ∂((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) = _
      rw [integral_smul_measure]; simp
    linarith
  have hg₂ : ∫ x, g x ∂μ₂ = ∫ x, g x ∂μ := by
    have hsum := hsplit_real (hcont_int hg); linarith
  have hid_int : Integrable (fun x : E => x) (μ : Measure E) := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (max R 1) ?_
    filter_upwards [hμ_ae_K] with x hx
    exact (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)
  have hbary_ne : ∫ x, x ∂(μ₁ : Measure E) ≠ ∫ x, x ∂(μ₂ : Measure E) := by
    intro heq
    have hm_eq : MeasurableSet {x : E | ⟪x, u θ₀⟫ = m θ₀} :=
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hnull₁ : (μ₁ : Measure E) {x : E | ⟪x, u θ₀⟫ = m θ₀} = 0 := by
      change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) {x : E | ⟪x, u θ₀⟫ = m θ₀} = 0
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hm_eq,
        measure_mono_null Set.inter_subset_left (hnull θ₀ (m θ₀)), mul_zero]
    have hnull₂ : (μ₂ : Measure E) {x : E | ⟪x, -u θ₀⟫ = -m θ₀} = 0 := by
      have heq_set : {x : E | ⟪x, -u θ₀⟫ = -m θ₀} = {x : E | ⟪x, u θ₀⟫ = m θ₀} := by
        ext x; simp [inner_neg_right]
      rw [heq_set]
      change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) {x : E | ⟪x, u θ₀⟫ = m θ₀} = 0
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hm_eq,
        measure_mono_null Set.inter_subset_left (hnull θ₀ (m θ₀)), mul_zero]
    have hge₁ : ∀ᵐ x ∂(μ₁ : Measure E), m θ₀ ≤ ⟪x, u θ₀⟫ := by
      rw [ae_iff]
      change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₁) S₁ᶜ = 0
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS₁m.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hge₂ : ∀ᵐ x ∂(μ₂ : Measure E), -m θ₀ ≤ ⟪x, -u θ₀⟫ := by
      have hsub : ∀ᵐ x ∂(μ₂ : Measure E), x ∈ S₂ := by
        rw [ae_iff]
        change ((2 : ℝ≥0∞) • (μ : Measure E).restrict S₂) S₂ᶜ = 0
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS₂m.compl,
          Set.compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hsub] with x hx
      rw [inner_neg_right]; exact neg_le_neg hx
    have h1 := inner_barycenter_gt_of_restrict_halfSpace hKc (hu_norm θ₀) (m θ₀)
      hnull₁ hμ₁_supp hge₁
    have h2 := inner_barycenter_gt_of_restrict_halfSpace hKc
      (by rw [norm_neg]; exact hu_norm θ₀) (-m θ₀) hnull₂ hμ₂_supp hge₂
    rw [inner_neg_right] at h2
    rw [heq] at h1
    linarith
  exact ⟨μ₁, μ₂, hμ₁_lc, hμ₂_lc, hμ₁_supp, hμ₂_supp, hg₁, hg₂,
    fun h hh => hsplit_real (hcont_int hh), hsplit_vec hid_int, hbary_ne⟩

end HalfSpaceSplit

/-! ### 4. Lovász–Simonovits / Fradelizi–Guédon Localization Theorem -/

section LocalizationTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Clamp a continuous real function to `[-M, M]` to form a `BoundedContinuousFunction`. -/
private noncomputable def clampBCF (f : E → ℝ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) :
    BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-M) (min M (f x)))
    (continuous_const.max (continuous_const.min hf))
    M
    (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma clampBCF_eq_of_abs_le (f : E → ℝ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    {x : E} (hx : |f x| ≤ M) : clampBCF f hf hM x = f x := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  change max (-M) (min M (f x)) = f x
  rw [min_eq_right h2, max_eq_right h1]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integral_clampBCF_eq {K : Set E} {f : E → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hMf : ∀ x ∈ K, |f x| ≤ M)
    {μ : ProbabilityMeasure E} (hsupp : (μ : Measure E) Kᶜ = 0) :
    ∫ x, clampBCF f hf hM x ∂μ = ∫ x, f x ∂μ := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with x hx
  exact clampBCF_eq_of_abs_le f hf hM (hMf x hx)

private lemma exists_needle_of_supported_on_affineSpan_pair
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μs : ProbabilityMeasure E} (hμs_lc : IsLogConcaveMeasure (μs : Measure E))
    (hμs_supp : (μs : Measure E) Kᶜ = 0) {a₀ b₀ : E}
    (hline : (μs : Measure E) (affineSpan ℝ ({a₀, b₀} : Set E) : Set E)ᶜ = 0) :
    ∃ (x₀ v : E) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (a b : ℝ),
      a ≤ b ∧
      IsLogConcaveMeasure ν ∧
      ν (Icc a b)ᶜ = 0 ∧
      (∀ t ∈ Icc a b, x₀ + t • v ∈ K) ∧
      (∫ t, g (x₀ + t • v) ∂ν = ∫ x, g x ∂μs) ∧
      (∫ t, f (x₀ + t • v) ∂ν = ∫ x, f x ∂μs) := by
  obtain ⟨R, _, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, fun x hx =>
      (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)⟩
  by_cases hab_eq : b₀ = a₀
  · subst b₀
    have ha₀_mem : a₀ ∈ K := by
      by_contra hnot
      have hsub : (affineSpan ℝ ({a₀, a₀} : Set E) : Set E) ⊆ Kᶜ := by
        intro x hx
        have hx' : x = a₀ := by simpa using hx
        rwa [hx']
      have h0 : (μs : Measure E) (affineSpan ℝ ({a₀, a₀} : Set E) : Set E) = 0 :=
        measure_mono_null hsub hμs_supp
      have hsum := measure_add_measure_compl
        (AffineSubspace.isClosed_of_finiteDimensional
          (affineSpan ℝ ({a₀, a₀} : Set E))).measurableSet
        (μ := (μs : Measure E))
      rw [h0, hline, zero_add, measure_univ] at hsum
      exact zero_ne_one hsum
    have hdirac : (μs : Measure E) = Measure.dirac a₀ := by
      ext s hs
      have hae : ∀ᵐ x ∂(μs : Measure E), x = a₀ := by
        rw [ae_iff]
        have heq : {x : E | ¬ x = a₀} = (affineSpan ℝ ({a₀, a₀} : Set E) : Set E)ᶜ := by
          ext x; simp
        rwa [heq]
      by_cases hmem : a₀ ∈ s
      · rw [Measure.dirac_apply' a₀ hs, indicator_of_mem hmem]
        have hcs : (μs : Measure E) sᶜ = 0 := by
          change (μs : Measure E) {x | ¬ x ∈ s} = 0
          rw [← ae_iff]; filter_upwards [hae] with x hx; rwa [hx]
        have hsum := measure_add_measure_compl hs (μ := (μs : Measure E))
        rw [hcs, add_zero, measure_univ] at hsum; exact hsum
      · rw [Measure.dirac_apply' a₀ hs, indicator_of_notMem hmem]
        have hsub : s ⊆ {x : E | ¬ x = a₀} := fun x hx hxa => hmem (hxa ▸ hx)
        exact measure_mono_null hsub (ae_iff.mp hae)
    have hlc_dirac : IsLogConcaveMeasure (Measure.dirac (0 : ℝ)) := by
      intro A B hA hB t ht0 ht1
      by_cases h0A : (0 : ℝ) ∈ A <;> by_cases h0B : (0 : ℝ) ∈ B
      · have h0AB : (0 : ℝ) ∈ (1 - t) • A + t • B := by
          refine ⟨(1 - t) • 0, Set.smul_mem_smul_set h0A, t • 0, Set.smul_mem_smul_set h0B,
            by simp⟩
        simp only [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
          indicator_of_mem h0A, indicator_of_mem h0B, Pi.one_apply, ENNReal.one_rpow, mul_one]
        exact le_trans (by simp) (measure_mono (Set.singleton_subset_iff.mpr h0AB))
      · rw [Measure.dirac_apply' _ hB, indicator_of_notMem h0B,
          ENNReal.zero_rpow_of_pos ht0, mul_zero]; exact zero_le
      · rw [Measure.dirac_apply' _ hA, indicator_of_notMem h0A,
          ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1), zero_mul]; exact zero_le
      · rw [Measure.dirac_apply' _ hA, indicator_of_notMem h0A,
          ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1), zero_mul]; exact zero_le
    refine ⟨a₀, 0, Measure.dirac 0, inferInstance, 0, 0, le_rfl, hlc_dirac, ?_, ?_, ?_, ?_⟩
    · rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem]; simp
    · intro t _; simp [ha₀_mem]
    · simp only [smul_zero, add_zero, integral_dirac, hdirac]
    · simp only [smul_zero, add_zero, integral_dirac, hdirac]
  · let v : E := ‖b₀ - a₀‖⁻¹ • (b₀ - a₀)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab_eq))]
    let proj : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x => ⟪x - a₀, v⟫
        linear := (innerSL ℝ v).toLinearMap
        map_vadd' := fun p w => by
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            add_sub_assoc, inner_add_left, real_inner_comm v w] }
    have hproj_cont : Continuous proj :=
      (continuous_id.sub continuous_const).inner continuous_const
    let γ : ℝ → E := fun t => a₀ + t • v
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hline_eq : (affineSpan ℝ ({a₀, b₀} : Set E) : Set E) = Set.range γ := by
      ext x
      constructor
      · intro hx
        rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
        obtain ⟨s, rfl⟩ := hx
        refine ⟨s * ‖b₀ - a₀‖, ?_⟩
        dsimp only [γ, v]
        rw [AffineMap.lineMap_apply_module, smul_smul,
          mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab_eq)), mul_one]
        rw [smul_sub, sub_smul, one_smul]; abel
      · rintro ⟨t, rfl⟩
        rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨t * ‖b₀ - a₀‖⁻¹, ?_⟩
        dsimp only [γ, v]
        rw [AffineMap.lineMap_apply_module, smul_smul, smul_sub, sub_smul, one_smul]; abel
    have hγ_proj : ∀ x ∈ Set.range γ, γ (proj x) = x := by
      rintro x ⟨t, rfl⟩
      simp [γ, proj, real_inner_smul_left, hv_norm]
    let ν : Measure ℝ := (μs : Measure E).map proj
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hproj_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hν_lc : IsLogConcaveMeasure ν := hμs_lc.map_affineMap hproj_cont.measurable
    let T : Set ℝ := γ ⁻¹' K
    have hT_closed : IsClosed T := hKc.isClosed.preimage hγ_cont
    have hT_bdd : Bornology.IsBounded T := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R + ‖a₀‖, fun t ht => ?_⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have h1 : ‖t • v‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      have h2 : ‖a₀ + t • v‖ ≤ R := hKR _ ht
      have h3 : ‖t • v‖ ≤ ‖a₀ + t • v‖ + ‖a₀‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (a₀ + t • v) a₀
      linarith
    have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
    have hT_conv : Convex ℝ T := by
      intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ
      change a₀ + (α * t₁ + β * t₂) • v ∈ K
      have hcomb : a₀ + (α * t₁ + β * t₂) • v = α • (a₀ + t₁ • v) + β • (a₀ + t₂ • v) := by
        have ha₀ : a₀ = α • a₀ + β • a₀ := by rw [← add_smul, hαβ, one_smul]
        rw [add_smul, mul_smul, mul_smul, smul_add, smul_add]
        nth_rw 1 [ha₀]; abel
      rw [hcomb]
      exact hKconv ht₁ ht₂ hα hβ hαβ
    have hν_T : ν Tᶜ = 0 := by
      rw [Measure.map_apply hproj_cont.measurable hT_closed.measurableSet.compl]
      have hsub : proj ⁻¹' Tᶜ ⊆ Kᶜ ∪ (Set.range γ)ᶜ := by
        intro x hx
        by_cases hr : x ∈ Set.range γ
        · left
          intro hxK
          apply hx
          change γ (proj x) ∈ K
          rwa [hγ_proj x hr]
        · exact Or.inr hr
      have hrange0 : (μs : Measure E) (Set.range γ)ᶜ = 0 := by rwa [← hline_eq]
      exact measure_mono_null hsub
        (le_antisymm ((measure_union_le _ _).trans (by rw [hμs_supp, hrange0, add_zero])) zero_le)
    have hT_ne : T.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, compl_empty, measure_univ] at hν_T
      exact one_ne_zero hν_T
    obtain ⟨a, haT, ha_min⟩ := hT_comp.exists_isMinOn hT_ne continuousOn_id
    obtain ⟨b, hbT, hb_max⟩ := hT_comp.exists_isMaxOn hT_ne continuousOn_id
    have hab : a ≤ b := ha_min hbT
    have hT_eq : T = Icc a b := by
      refine Subset.antisymm (fun t ht => ⟨ha_min ht, hb_max ht⟩) ?_
      exact hT_conv.ordConnected.out haT hbT
    have hmap_int : ∀ {φ : E → ℝ}, Continuous φ →
        ∫ t, φ (γ t) ∂ν = ∫ x, φ x ∂(μs : Measure E) := fun {φ} hφ => by
      dsimp only [ν]
      rw [integral_map (f := fun t => φ (γ t)) hproj_cont.measurable.aemeasurable
        (hφ.comp hγ_cont).aestronglyMeasurable]
      refine integral_congr_ae ?_
      have hae_r : ∀ᵐ x ∂(μs : Measure E), x ∈ Set.range γ := by
        rw [ae_iff]
        change (μs : Measure E) (Set.range γ)ᶜ = 0
        rwa [← hline_eq]
      filter_upwards [hae_r] with x hx
      rw [hγ_proj x hx]
    refine ⟨a₀, v, ν, hν_prob, a, b, hab, hν_lc, ?_, ?_, hmap_int hg, hmap_int hf⟩
    · rwa [← hT_eq]
    · intro t ht; rw [← hT_eq] at ht; exact ht

/-- **Lovász–Simonovits / Fradelizi–Guédon Localization Theorem:**
given a compact convex set `K ⊆ E`, continuous functions `f, g : E → ℝ`, and a log-concave
probability measure `μ₀` supported on `K` with `∫ g dμ₀ ≥ 0`, there exists a 1-dimensional
log-concave probability measure `ν` supported on a compact interval `[a, b]` and an affine line
`γ(t) = x₀ + t • v` mapping `[a, b]` into `K` such that `∫ g(γ(t)) dν ≥ 0` and
`∫ f dμ₀ ≤ ∫ f(γ(t)) dν`. -/
theorem localization_theorem
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hμ₀_lc : IsLogConcaveMeasure μ₀) (hμ₀_supp : μ₀ Kᶜ = 0)
    (hμ₀_g : 0 ≤ ∫ x, g x ∂μ₀) :
    ∃ (x₀ v : E) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (a b : ℝ),
      a ≤ b ∧
      IsLogConcaveMeasure ν ∧
      ν (Icc a b)ᶜ = 0 ∧
      (∀ t ∈ Icc a b, x₀ + t • v ∈ K) ∧
      0 ≤ ∫ t, g (x₀ + t • v) ∂ν ∧
      ∫ x, f x ∂μ₀ ≤ ∫ t, f (x₀ + t • v) ∂ν := by
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty, measure_univ] at hμ₀_supp
    exact one_ne_zero hμ₀_supp
  obtain ⟨Mf, hMf0, hMf⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |f x| ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hK_ne (continuous_abs.comp hf).continuousOn
    exact ⟨|f x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  obtain ⟨Mg, hMg0, hMg⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |g x| ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hK_ne (continuous_abs.comp hg).continuousOn
    exact ⟨|g x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  obtain ⟨R, hR0, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, fun x hx =>
      (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)⟩
  let fB : BoundedContinuousFunction E ℝ := clampBCF f hf hMf0
  let gB : BoundedContinuousFunction E ℝ := clampBCF g hg hMg0
  let S_K : Set (ProbabilityMeasure E) := {μ | (μ : Measure E) Kᶜ = 0}
  have hSK_comp : IsCompact S_K := by
    have heq : S_K = {μ : ProbabilityMeasure E | ∀ _ : ℕ, μ Kᶜ ≤ 0} := by
      ext μ
      simp only [S_K, mem_ofPred_eq, nonpos_iff_eq_zero, forall_const]
      constructor
      · intro h
        rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact h
      · intro h
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h, ENNReal.coe_zero]
    rw [heq]
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      tendsto_const_nhds (fun _ => hKc) (Or.inl inferInstance)
  let Fset : Set (ProbabilityMeasure E) :=
    S_K ∩ {μ | IsLogConcaveMeasure (μ : Measure E)} ∩ {μ | 0 ≤ ∫ x, gB x ∂μ}
  have hF_comp : IsCompact Fset := by
    have hcl_g : IsClosed {μ : ProbabilityMeasure E | 0 ≤ ∫ x, gB x ∂μ} :=
      isClosed_le continuous_const
        (ProbabilityMeasure.continuous_integral gB)
    exact (hSK_comp.inter_right isClosed_setOf_isLogConcaveMeasure).inter_right hcl_g
  let p₀ : ProbabilityMeasure E := ⟨μ₀, inferInstance⟩
  have hp₀_mem : p₀ ∈ Fset := by
    refine ⟨⟨hμ₀_supp, hμ₀_lc⟩, ?_⟩
    change 0 ≤ ∫ x, gB x ∂p₀
    dsimp only [gB]
    rw [integral_clampBCF_eq (μ := p₀) hg hMg0 hMg hμ₀_supp]
    exact hμ₀_g
  have hIf_cont : Continuous (fun μ : ProbabilityMeasure E => ∫ x, fB x ∂μ) :=
    ProbabilityMeasure.continuous_integral fB
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := hF_comp.exists_isMaxOn ⟨p₀, hp₀_mem⟩ hIf_cont.continuousOn
  set M_opt : ℝ := ∫ x, fB x ∂p₁
  let F1 : Set (ProbabilityMeasure E) := Fset ∩ {μ | ∫ x, fB x ∂μ = M_opt}
  have hF1_comp : IsCompact F1 :=
    hF_comp.inter_right (isClosed_eq hIf_cont continuous_const)
  let onb := stdOrthonormalBasis ℝ E
  let coordB : Fin (Module.finrank ℝ E) → BoundedContinuousFunction E ℝ := fun i =>
    clampBCF (fun x => ⟪x, onb i⟫) (continuous_id.inner continuous_const) hR0
  let Ψ : ProbabilityMeasure E → ℝ := fun μ =>
    ∑ i : Fin (Module.finrank ℝ E), (∫ x, coordB i x ∂μ) ^ 2
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum Finset.univ fun i _ =>
      (ProbabilityMeasure.continuous_integral (coordB i)).pow 2
  obtain ⟨μs, hμs_mem, hμs_max⟩ := hF1_comp.exists_isMaxOn ⟨p₁, hp₁_mem, rfl⟩ hΨ_cont.continuousOn
  have hΨ_eq : ∀ μ : ProbabilityMeasure E, (μ : Measure E) Kᶜ = 0 →
      Ψ μ = ‖∫ x, x ∂(μ : Measure E)‖ ^ 2 := fun μ hsupp => by
    have haeK : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hsupp
    have hid_int : Integrable (fun x : E => x) (μ : Measure E) :=
      Integrable.of_bound continuous_id.aestronglyMeasurable R
        (by filter_upwards [haeK] with x hx; exact hKR x hx)
    have hcoord : ∀ i : Fin (Module.finrank ℝ E),
        ∫ x, coordB i x ∂μ = ⟪∫ x, x ∂(μ : Measure E), onb i⟫ := fun i => by
      dsimp only [coordB]
      rw [integral_clampBCF_eq (f := fun x => ⟪x, onb i⟫) (continuous_id.inner continuous_const) hR0
        (fun x hx => by
          calc
            |⟪x, onb i⟫| ≤ ‖x‖ * ‖onb i‖ := abs_real_inner_le_norm x (onb i)
            _ = ‖x‖ := by rw [onb.orthonormal.1 i, mul_one]
            _ ≤ R := hKR x hx) hsupp]
      rw [real_inner_comm, ← integral_inner hid_int (onb i)]
      simp_rw [real_inner_comm]
    dsimp only [Ψ]
    simp_rw [hcoord]
    exact onb.sum_sq_inner_left (∫ x, x ∂(μ : Measure E))
  have h1D : ∃ a b : E, (μs : Measure E) (affineSpan ℝ ({a, b} : Set E) : Set E)ᶜ = 0 := by
    by_contra hnot1D
    push Not at hnot1D
    obtain ⟨μ₁, μ₂, hlc₁, hlc₂, hsupp₁, hsupp₂, hg₁, hg₂, hsplit_h, hbary_mid, hbary_ne⟩ :=
      exists_balanced_halfSpace_split hKc hg hμs_mem.1.1.2 hμs_mem.1.1.1 hnot1D
    have hμ₁_F : μ₁ ∈ Fset := by
      refine ⟨⟨hsupp₁, hlc₁⟩, ?_⟩
      change 0 ≤ ∫ x, gB x ∂μ₁
      dsimp only [gB]
      rw [integral_clampBCF_eq hg hMg0 hMg hsupp₁, hg₁,
        ← integral_clampBCF_eq hg hMg0 hMg hμs_mem.1.1.1]
      exact hμs_mem.1.2
    have hμ₂_F : μ₂ ∈ Fset := by
      refine ⟨⟨hsupp₂, hlc₂⟩, ?_⟩
      change 0 ≤ ∫ x, gB x ∂μ₂
      dsimp only [gB]
      rw [integral_clampBCF_eq hg hMg0 hMg hsupp₂, hg₂,
        ← integral_clampBCF_eq hg hMg0 hMg hμs_mem.1.1.1]
      exact hμs_mem.1.2
    have hf_split : ∫ x, fB x ∂μs =
        (2 : ℝ)⁻¹ * ∫ x, fB x ∂μ₁ + (2 : ℝ)⁻¹ * ∫ x, fB x ∂μ₂ := by
      dsimp only [fB]
      rw [integral_clampBCF_eq hf hMf0 hMf hμs_mem.1.1.1,
        integral_clampBCF_eq hf hMf0 hMf hsupp₁,
        integral_clampBCF_eq hf hMf0 hMf hsupp₂]
      exact hsplit_h f hf
    have hf₁_le : ∫ x, fB x ∂μ₁ ≤ M_opt := hp₁_max hμ₁_F
    have hf₂_le : ∫ x, fB x ∂μ₂ ≤ M_opt := hp₁_max hμ₂_F
    have hf_eq : ∫ x, fB x ∂μs = M_opt := hμs_mem.2
    have hμ₁_F1 : μ₁ ∈ F1 := ⟨hμ₁_F, by change ∫ x, fB x ∂μ₁ = M_opt; linarith⟩
    have hμ₂_F1 : μ₂ ∈ F1 := ⟨hμ₂_F, by change ∫ x, fB x ∂μ₂ = M_opt; linarith⟩
    set c₀ := ∫ x, x ∂(μs : Measure E)
    set c₁ := ∫ x, x ∂(μ₁ : Measure E)
    set c₂ := ∫ x, x ∂(μ₂ : Measure E)
    have hpara : ‖c₀‖ ^ 2 + (4 : ℝ)⁻¹ * ‖c₁ - c₂‖ ^ 2 =
        (2 : ℝ)⁻¹ * ‖c₁‖ ^ 2 + (2 : ℝ)⁻¹ * ‖c₂‖ ^ 2 := by
      have h1 : c₀ = (2 : ℝ)⁻¹ • (c₁ + c₂) := by rw [smul_add]; exact hbary_mid
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_pow]
      have hpar := parallelogram_law_with_norm ℝ c₁ c₂
      have hsq : ‖c₁ + c₂‖ ^ 2 + ‖c₁ - c₂‖ ^ 2 = 2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
        simpa [sq] using hpar
      linarith
    have hdiff_pos : 0 < ‖c₁ - c₂‖ ^ 2 := by
      have : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbary_ne)
      positivity
    have hΨ₁_le : ‖c₁‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by
      rw [← hΨ_eq μ₁ hsupp₁, ← hΨ_eq μs hμs_mem.1.1.1]; exact hμs_max hμ₁_F1
    have hΨ₂_le : ‖c₂‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by
      rw [← hΨ_eq μ₂ hsupp₂, ← hΨ_eq μs hμs_mem.1.1.1]; exact hμs_max hμ₂_F1
    linarith
  obtain ⟨a₀, b₀, hline⟩ := h1D
  have hμs_supp : (μs : Measure E) Kᶜ = 0 := hμs_mem.1.1.1
  have hμs_lc : IsLogConcaveMeasure (μs : Measure E) := hμs_mem.1.1.2
  have hμs_g : 0 ≤ ∫ x, g x ∂μs := by
    rw [← integral_clampBCF_eq hg hMg0 hMg hμs_supp]; exact hμs_mem.1.2
  have hμs_f : ∫ x, f x ∂μ₀ ≤ ∫ x, f x ∂μs := by
    change ∫ x, f x ∂(p₀ : Measure E) ≤ ∫ x, f x ∂μs
    rw [← integral_clampBCF_eq (μ := p₀) hf hMf0 hMf hμ₀_supp,
      ← integral_clampBCF_eq hf hMf0 hMf hμs_supp]
    change ∫ x, fB x ∂p₀ ≤ ∫ x, fB x ∂μs
    have h1 : ∫ x, fB x ∂p₀ ≤ M_opt := hp₁_max hp₀_mem
    have h2 : ∫ x, fB x ∂μs = M_opt := hμs_mem.2
    linarith
  obtain ⟨x₀, v, ν, hprob, a, b, hab, hlc, hsupp, hmem, hg_eq, hf_eq⟩ :=
    exists_needle_of_supported_on_affineSpan_pair hKc hKconv hf hg hμs_lc hμs_supp hline
  exact ⟨x₀, v, ν, hprob, a, b, hab, hlc, hsupp, hmem, hg_eq.symm ▸ hμs_g, hf_eq.symm ▸ hμs_f⟩

/-- Needle-reduction corollary of the localization theorem: if every 1-dimensional log-concave
probability measure supported on a compact segment in `K` with `∫ g ≥ 0` satisfies `∫ f ≤ 0`,
then every compactly supported log-concave probability measure `μ₀` on `K` with `∫ g dμ₀ ≥ 0`
satisfies `∫ f dμ₀ ≤ 0`. -/
theorem localization_theorem_nonpos
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hμ₀_lc : IsLogConcaveMeasure μ₀) (hμ₀_supp : μ₀ Kᶜ = 0)
    (hμ₀_g : 0 ≤ ∫ x, g x ∂μ₀)
    (hneedle : ∀ (x₀ v : E) (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ),
      a ≤ b → IsLogConcaveMeasure ν → ν (Icc a b)ᶜ = 0 →
      (∀ t ∈ Icc a b, x₀ + t • v ∈ K) →
      0 ≤ ∫ t, g (x₀ + t • v) ∂ν →
      ∫ t, f (x₀ + t • v) ∂ν ≤ 0) :
    ∫ x, f x ∂μ₀ ≤ 0 := by
  obtain ⟨x₀, v, ν, hprob, a, b, hab, hlc, hsupp, hmem, hgν, hfν⟩ :=
    localization_theorem hKc hKconv hf hg hμ₀_lc hμ₀_supp hμ₀_g
  exact hfν.trans (hneedle x₀ v ν a b hab hlc hsupp hmem hgν)

end LocalizationTheorem

end

end ConvexGeom
