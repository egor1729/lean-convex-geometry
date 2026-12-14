/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.CarberyWright1D
public import ConvexGeom.Probability.Localization

/-!
# Multivariate Carbery–Wright Anticoncentration Inequality

This file lifts the one-dimensional Carbery–Wright inequality (`ConvexGeom.carbery_wright_1d`)
to arbitrary finite-dimensional Euclidean spaces `E` via the Lovász–Simonovits / Fradelizi–Guédon
localization theorem (`ConvexGeom.localization_theorem_nonpos`).

## Main Definitions

* `ConvexGeom.HasLineDegreeLe`: coordinate-free predicate saying that `p : E → ℝ` restricts to a
  univariate polynomial of degree at most `k` along every affine line `t ↦ x + t • v`.

## Main Results

* `ConvexGeom.carbery_wright_compact`: multivariate Carbery–Wright inequality for compactly
  supported log-concave probability measures.
* `ConvexGeom.carbery_wright`: general multivariate Carbery–Wright inequality for any log-concave
  probability measure `μ` and continuous `p` with `HasLineDegreeLe p k` and `Integrable p μ`.
* `ConvexGeom.carbery_wright_normalized`: normalized sublevel form
  `μ.real {|p| ≤ ε * ∫ |p|} ≤ carberyWrightConst * k * ε^(1/k)`.
* `ConvexGeom.carbery_wright_l2`: `L²` Carbery–Wright corollary applied to `p ^ 2`.

## References

* A. Carbery and J. Wright, *Distributional and L^q norm inequalities for polynomials over convex
  bodies in R^n*, Math. Res. Lett. 8 (2001), 233–248.
* S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  AMS, 2015, Chapter 2.
-/

public section

namespace ConvexGeom

open MeasureTheory Metric Set Filter Topology Polynomial
open scoped ENNReal RealInnerProductSpace Pointwise

/-- Coordinate-free polynomial-degree predicate: `p : E → ℝ` has *line degree at most `k`* if its
restriction to every affine line `t ↦ x + t • v` agrees with a real univariate polynomial of
degree at most `k`. -/
@[expose]
def HasLineDegreeLe {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E → ℝ) (k : ℕ) : Prop :=
  ∀ x v : E, ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ t : ℝ, p (x + t • v) = P.eval t

lemma HasLineDegreeLe.const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (k : ℕ) :
    HasLineDegreeLe (fun _ : E => c) k := fun _ _ =>
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

lemma HasLineDegreeLe.linearMap {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ) :
    HasLineDegreeLe f 1 := fun x v =>
  ⟨Polynomial.C (f x) + Polynomial.C (f v) * Polynomial.X,
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))),
    fun t => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_add, map_smul, smul_eq_mul]
      ring⟩

lemma HasLineDegreeLe.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : E → ℝ} {k : ℕ} (hp : HasLineDegreeLe p k) (hq : HasLineDegreeLe q k) :
    HasLineDegreeLe (fun x => p x + q x) k := fun x v => by
  obtain ⟨P, hP, hPe⟩ := hp x v
  obtain ⟨Q, hQ, hQe⟩ := hq x v
  exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ),
    fun t => by simp [hPe t, hQe t]⟩

lemma HasLineDegreeLe.mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : E → ℝ} {k₁ k₂ : ℕ} (hp : HasLineDegreeLe p k₁) (hq : HasLineDegreeLe q k₂) :
    HasLineDegreeLe (fun x => p x * q x) (k₁ + k₂) := fun x v => by
  obtain ⟨P, hP, hPe⟩ := hp x v
  obtain ⟨Q, hQ, hQe⟩ := hq x v
  exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ),
    fun t => by simp [hPe t, hQe t]⟩

lemma HasLineDegreeLe.sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} {k : ℕ} (hp : HasLineDegreeLe p k) :
    HasLineDegreeLe (fun x => p x ^ 2) (2 * k) := fun x v => by
  obtain ⟨P, hP, hPe⟩ := hp x v
  refine ⟨P ^ 2, ?_, fun t => by simp [hPe t]⟩
  rw [pow_two]
  exact Polynomial.natDegree_mul_le.trans (by omega)

section Multivariate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Multivariate Carbery–Wright Inequality (compactly supported case):**
proved directly from `carbery_wright_1d` and `localization_theorem_nonpos`. -/
theorem carbery_wright_compact
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ_lc : IsLogConcaveMeasure μ) (hμ_supp : μ Kᶜ = 0)
    {p : E → ℝ} (hp_cont : Continuous p) {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set E₀ : ℝ := ∫ x, |p x| ∂μ
  have hE₀_nonneg : 0 ≤ E₀ := integral_nonneg fun _ => abs_nonneg _
  by_cases hE₀_zero : E₀ = 0
  · rw [hE₀_zero, Real.zero_rpow (one_div_pos.mpr hk_pos).ne', mul_zero]
    have hC := carberyWrightConst_pos; positivity
  have hE₀_pos : 0 < E₀ := lt_of_le_of_ne hE₀_nonneg (Ne.symm hE₀_zero)
  have hstep_η : ∀ η : ℝ, 0 < η →
      μ.real {x : E | |p x| ≤ t} * E₀ ^ (1 / (k : ℝ)) ≤
        carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := by
    intro η hη
    let ψ : E → ℝ := fun x => max 0 (min 1 ((t + η - |p x|) / η))
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_abs.comp hp_cont)).div_const η))
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun _ => le_max_left _ _
    have hψ_le1 : ∀ x, ψ x ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
    have hψ_one : ∀ x, |p x| ≤ t → ψ x = 1 := fun x hx => by
      dsimp only [ψ]
      have hge1 : 1 ≤ (t + η - |p x|) / η := (one_le_div hη).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have hψ_zero : ∀ x, t + η < |p x| → ψ x = 0 := fun x hx => by
      dsimp only [ψ]
      have hle0 : (t + η - |p x|) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    let f : E → ℝ := fun x =>
      ψ x * E₀ ^ (1 / (k : ℝ)) - carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ))
    let g : E → ℝ := fun x => |p x| - E₀
    have hf_cont : Continuous f := (hψ_cont.mul continuous_const).sub continuous_const
    have hg_cont : Continuous g := (continuous_abs.comp hp_cont).sub continuous_const
    have hp_int : Integrable (fun x => |p x|) μ := by
      have hK_ne : K.Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
        rw [hempty, compl_empty, measure_univ] at hμ_supp; exact one_ne_zero hμ_supp
      obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hK_ne (continuous_abs.comp hp_cont).continuousOn
      refine Integrable.of_bound (continuous_abs.comp hp_cont).aestronglyMeasurable |p x₀| ?_
      have hae : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hμ_supp
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx₀ hx
    have hμ_g : 0 ≤ ∫ x, g x ∂μ := by
      dsimp only [g]
      rw [integral_sub hp_int (integrable_const _), integral_const, probReal_univ, one_smul]
      exact sub_nonneg.mpr le_rfl
    have hloc : ∫ x, f x ∂μ ≤ 0 := by
      refine localization_theorem_nonpos hKc hKconv hf_cont hg_cont hμ_lc hμ_supp hμ_g ?_
      intro x₀ v ν _ a b hab hν_lc hν_supp _ hgν
      obtain ⟨P, hPdeg, hPeval⟩ := hp_deg x₀ v
      have hP_int_ν : Integrable (fun s => |P.eval s|) ν := by
        obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩
          (continuous_abs.comp P.continuous).continuousOn
        refine Integrable.of_bound (continuous_abs.comp P.continuous).aestronglyMeasurable
          |P.eval s₀| ?_
        have hae : ∀ᵐ s ∂ν, s ∈ Icc a b := by rw [ae_iff]; exact hν_supp
        filter_upwards [hae] with s hs
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hs₀ hs
      have hE₀_le_Eν : E₀ ≤ ∫ s, |P.eval s| ∂ν := by
        have hrew : (fun s => g (x₀ + s • v)) = fun s => |P.eval s| - E₀ := by
          ext s; simp [g, hPeval s]
        rw [hrew, integral_sub hP_int_ν (integrable_const _), integral_const,
          probReal_univ, one_smul] at hgν
        linarith
      have hline_cont : Continuous (fun s : ℝ => x₀ + s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hψν_int : Integrable (fun s => ψ (x₀ + s • v)) ν :=
        Integrable.of_bound (hψ_cont.comp hline_cont).aestronglyMeasurable 1
          (Eventually.of_forall fun _ => by rw [Real.norm_of_nonneg (hψ_nonneg _)]; exact hψ_le1 _)
      have hψ_le_meas : ∫ s, ψ (x₀ + s • v) ∂ν ≤ ν.real {s : ℝ | |P.eval s| ≤ t + η} := by
        have hm : MeasurableSet {s : ℝ | |P.eval s| ≤ t + η} :=
          (isClosed_le (continuous_abs.comp P.continuous) continuous_const).measurableSet
        rw [← integral_indicator_one hm]
        refine integral_mono hψν_int ((integrable_const (1 : ℝ)).indicator hm) fun s => ?_
        by_cases hs : |P.eval s| ≤ t + η
        · rw [indicator_of_mem hs, Pi.one_apply]; exact hψ_le1 _
        · rw [indicator_of_notMem hs]
          have hgt : t + η < |p (x₀ + s • v)| := by rw [hPeval s]; exact lt_of_not_ge hs
          rw [hψ_zero _ hgt]
      have hcw := carbery_wright_1d hν_lc hab hν_supp hk P hPdeg (by linarith : 0 ≤ t + η)
      have hf_eval : ∫ s, f (x₀ + s • v) ∂ν =
          (∫ s, ψ (x₀ + s • v) ∂ν) * E₀ ^ (1 / (k : ℝ)) -
            carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := by
        dsimp only [f]
        rw [integral_sub (hψν_int.mul_const _) (integrable_const _), integral_mul_const,
          integral_const, probReal_univ, one_smul]
      rw [hf_eval, sub_nonpos]
      calc (∫ s, ψ (x₀ + s • v) ∂ν) * E₀ ^ (1 / (k : ℝ))
          ≤ ν.real {s : ℝ | |P.eval s| ≤ t + η} * (∫ s, |P.eval s| ∂ν) ^ (1 / (k : ℝ)) :=
            mul_le_mul hψ_le_meas
              (Real.rpow_le_rpow hE₀_pos.le hE₀_le_Eν (one_div_pos.mpr hk_pos).le)
              (by positivity) measureReal_nonneg
        _ ≤ carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := hcw
    have hψ_int : Integrable ψ μ :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hψ_nonneg x)]; exact hψ_le1 x)
    have hf_eval : ∫ x, f x ∂μ = (∫ x, ψ x ∂μ) * E₀ ^ (1 / (k : ℝ)) -
        carberyWrightConst * k * (t + η) ^ (1 / (k : ℝ)) := by
      dsimp only [f]
      rw [integral_sub (hψ_int.mul_const _) (integrable_const _), integral_mul_const,
        integral_const, probReal_univ, one_smul]
    rw [hf_eval, sub_nonpos] at hloc
    have hmeas_le : μ.real {x : E | |p x| ≤ t} ≤ ∫ x, ψ x ∂μ := by
      have hm : MeasurableSet {x : E | |p x| ≤ t} :=
        (isClosed_le (continuous_abs.comp hp_cont) continuous_const).measurableSet
      rw [← integral_indicator_one hm]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) hψ_int fun x => ?_
      by_cases hx : |p x| ≤ t
      · rw [indicator_of_mem hx, Pi.one_apply, hψ_one x hx]
      · rw [indicator_of_notMem hx]; exact hψ_nonneg x
    exact (mul_le_mul_of_nonneg_right hmeas_le (by positivity)).trans hloc
  have hlim_rhs : Tendsto
      (fun n : ℕ => carberyWrightConst * k * (t + ((n : ℝ) + 1)⁻¹) ^ (1 / (k : ℝ)))
      atTop (𝓝 (carberyWrightConst * k * t ^ (1 / (k : ℝ)))) := by
    have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_lim : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add hinv0
    exact tendsto_const_nhds.mul (ht_lim.rpow_const (Or.inr (one_div_pos.mpr hk_pos).le))
  exact ge_of_tendsto hlim_rhs
    (Eventually.of_forall fun n => hstep_η ((n : ℝ) + 1)⁻¹ (by positivity))

/-- **Carbery–Wright Anticoncentration Inequality:** for any log-concave probability measure `μ`
on a finite-dimensional Euclidean space `E`, any continuous `p : E → ℝ` of line degree at most
`k` (`1 ≤ k`) that is `μ`-integrable, and any `t ≥ 0`,
`μ.real {|p| ≤ t} * (∫ |p| ∂μ)^(1/k) ≤ carberyWrightConst * k * t^(1/k)`. -/
theorem carbery_wright
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p μ)
    {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let B : ℕ → Set E := fun n => closedBall (0 : E) ((n : ℝ) + 1)
  have hB_mono : Monotone B := fun m n hmn =>
    closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hB_union : ⋃ n : ℕ, B n = Set.univ := by
    ext x; simp only [mem_iUnion, B, mem_closedBall_zero_iff, mem_univ, iff_true]
    exact ⟨⌊‖x‖⌋₊, (Nat.lt_floor_add_one ‖x‖).le⟩
  have hμB_lim : Tendsto (fun n : ℕ => μ (B n)) atTop (𝓝 1) := by
    rw [← measure_univ (μ := μ), ← hB_union]
    exact tendsto_measure_iUnion_atTop hB_mono
  have hμB_real_lim : Tendsto (fun n : ℕ => μ.real (B n)) atTop (𝓝 1) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hμB_lim
    rwa [ENNReal.toReal_one] at h
  set S : Set E := {x : E | |p x| ≤ t}
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_abs.comp hp_cont) continuous_const).measurableSet
  have hSB_lim : Tendsto (fun n : ℕ => μ.real (S ∩ B n)) atTop (𝓝 (μ.real S)) := by
    have hmono : Monotone (fun n => S ∩ B n) := fun m n hmn =>
      Set.inter_subset_inter_right S (hB_mono hmn)
    have hunion : ⋃ n : ℕ, (S ∩ B n) = S := by rw [← Set.inter_iUnion, hB_union, Set.inter_univ]
    have hlim_enn : Tendsto (fun n : ℕ => μ (S ∩ B n)) atTop (𝓝 (μ (⋃ n, S ∩ B n))) :=
      tendsto_measure_iUnion_atTop hmono
    rw [hunion] at hlim_enn
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ S)).tendsto.comp hlim_enn
  have hint_lim : Tendsto (fun n : ℕ => ∫ x in B n, |p x| ∂μ) atTop (𝓝 (∫ x, |p x| ∂μ)) := by
    have hrew : ∀ n, ∫ x in B n, |p x| ∂μ = ∫ x, (B n).indicator (fun y => |p y|) x ∂μ :=
      fun n => (integral_indicator isClosed_closedBall.measurableSet).symm
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x => |p x|)
      (fun n => (continuous_abs.comp hp_cont).aestronglyMeasurable.indicator
        isClosed_closedBall.measurableSet)
      hp_int.norm (fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ B n
        · rw [indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg _)]
        · rw [indicator_of_notMem hx, norm_zero]; exact abs_nonneg _)
      (Eventually.of_forall fun x => by
        have hx_ev : ∀ᶠ n : ℕ in atTop, x ∈ B n := by
          filter_upwards [Filter.eventually_ge_atTop ⌊‖x‖⌋₊] with n hn
          simp only [B, mem_closedBall_zero_iff]
          have h1 : (⌊‖x‖⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith [Nat.lt_floor_add_one ‖x‖]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [hx_ev] with n hn
          exact (indicator_of_mem hn (fun y => |p y|)).symm))
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < μ (B n) :=
    hμB_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      ((μ.real (B n))⁻¹ * μ.real (S ∩ B n)) *
        ((μ.real (B n))⁻¹ * ∫ x in B n, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
        carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
    filter_upwards [hev_pos] with n hn_pos
    let μn : Measure E := (μ (B n))⁻¹ • μ.restrict (B n)
    have hne0 : μ (B n) ≠ 0 := hn_pos.ne'
    have hnetop : μ (B n) ≠ ⊤ := measure_ne_top _ _
    have hprob : IsProbabilityMeasure μn := ⟨by
      dsimp only [μn]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hne0 hnetop]⟩
    have hlc : IsLogConcaveMeasure μn :=
      IsLogConcaveMeasure.smul
        (IsLogConcaveMeasure.restrict_convex hμ_lc isClosed_closedBall.measurableSet
          (convex_closedBall 0 _)) _
    have hsupp : μn (B n)ᶜ = 0 := by
      dsimp only [μn]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply isClosed_closedBall.measurableSet.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hcw := carbery_wright_compact (isCompact_closedBall (0 : E) _) (convex_closedBall 0 _)
      hlc hsupp hp_cont hk hp_deg ht
    have hmeas_eq : μn.real S = (μ.real (B n))⁻¹ * μ.real (S ∩ B n) := by
      dsimp only [μn, Measure.real]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hSm, ENNReal.toReal_mul,
        ENNReal.toReal_inv]
    have hint_eq : ∫ x, |p x| ∂μn = (μ.real (B n))⁻¹ * ∫ x in B n, |p x| ∂μ := by
      dsimp only [μn]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
    rwa [hmeas_eq, hint_eq] at hcw
  have hlim_lhs : Tendsto
      (fun n : ℕ => ((μ.real (B n))⁻¹ * μ.real (S ∩ B n)) *
        ((μ.real (B n))⁻¹ * ∫ x in B n, |p x| ∂μ) ^ (1 / (k : ℝ)))
      atTop (𝓝 (μ.real S * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)))) := by
    have hinv_lim : Tendsto (fun n : ℕ => (μ.real (B n))⁻¹) atTop (𝓝 1) := by
      simpa using hμB_real_lim.inv₀ one_ne_zero
    have h1 : Tendsto (fun n : ℕ => (μ.real (B n))⁻¹ * μ.real (S ∩ B n)) atTop (𝓝 (μ.real S)) := by
      simpa using hinv_lim.mul hSB_lim
    have h2 : Tendsto (fun n : ℕ => (μ.real (B n))⁻¹ * ∫ x in B n, |p x| ∂μ)
        atTop (𝓝 (∫ x, |p x| ∂μ)) := by
      simpa using hinv_lim.mul hint_lim
    exact h1.mul (h2.rpow_const (Or.inr (one_div_pos.mpr hk_pos).le))
  exact le_of_tendsto hlim_lhs hev_bound

/-- Normalized form of Carbery–Wright: when `0 < ∫ |p| ∂μ`,
`μ.real {|p| ≤ ε * ∫ |p| ∂μ} ≤ carberyWrightConst * k * ε ^ (1 / k)`. -/
theorem carbery_wright_normalized
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p μ)
    {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k)
    (hE_pos : 0 < ∫ x, |p x| ∂μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x : E | |p x| ≤ ε * ∫ y, |p y| ∂μ} ≤
      carberyWrightConst * k * ε ^ (1 / (k : ℝ)) := by
  have hcw := carbery_wright hμ_lc hp_cont hp_int hk hp_deg (mul_nonneg hε hE_pos.le)
  rw [Real.mul_rpow hε hE_pos.le, ← mul_assoc] at hcw
  exact le_of_mul_le_mul_right hcw (Real.rpow_pos_of_pos hE_pos _)

/-- **`L²` Carbery–Wright Corollary:** applied to `p ^ 2` (of line degree `≤ 2 * k`),
`μ.real {|p| ≤ t} * (∫ p^2 ∂μ) ^ (1 / (2k)) ≤ 2 * carberyWrightConst * k * t ^ (1 / k)`. -/
theorem carbery_wright_l2
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp2_int : Integrable (fun x => p x ^ 2) μ)
    {k : ℕ} (hk : 1 ≤ k) (hp_deg : HasLineDegreeLe p k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, p x ^ 2 ∂μ) ^ (1 / (2 * (k : ℝ))) ≤
      2 * carberyWrightConst * k * t ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcw := carbery_wright (p := fun x => p x ^ 2) hμ_lc (hp_cont.pow 2) hp2_int
    (k := 2 * k) (by omega) hp_deg.sq (sq_nonneg t)
  have hset : {x : E | |p x ^ 2| ≤ t ^ 2} = {x : E | |p x| ≤ t} := by
    ext x
    simp only [mem_ofPred_eq, abs_pow, sq_le_sq, abs_of_nonneg ht, abs_abs]
  have hint_eq : ∫ x, |p x ^ 2| ∂μ = ∫ x, p x ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (sq_nonneg _))
  have ht_pow : (t ^ 2) ^ (1 / ((2 * k : ℕ) : ℝ)) = t ^ (1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
    congr 1; push_cast; field_simp [hk_pos.ne']
  rw [hset, hint_eq, ht_pow] at hcw
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast] at hcw
  linarith

end Multivariate

end ConvexGeom
