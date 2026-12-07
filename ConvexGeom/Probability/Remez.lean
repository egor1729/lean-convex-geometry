/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# 1D Remez Inequality and Exterior Polynomial Growth

This file proves the **one-dimensional Remez inequality** and an accompanying **exterior
polynomial growth bound** via elementary Lagrange interpolation at well-separated nodes.

## Main Results

* `ConvexGeom.remez_inequality_1d`: for any real polynomial `P` of degree at most `k` (`1 ≤ k`),
  interval `[a, b]` (`a < b`), and measurable subset `S ⊆ [a, b]` of positive Lebesgue measure,
  `|P(x)| ≤ (6 e (b - a) / volume.real S) ^ k * sup_S |P|` for all `x ∈ [a, b]`.
* `ConvexGeom.polynomial_exterior_growth_1d`: for a degree-`≤ k` polynomial `P` (`1 ≤ k`) bounded
  by `M` on `[a, b]` (`a < b`),
  `|P(x)| ≤ (2 e) ^ k * (1 + dist(x, [a, b]) / (b - a)) ^ k * M` for all `x ∈ ℝ`.
-/

public section

namespace ConvexGeom

open MeasureTheory Metric Set Polynomial

private lemma prod_range_add_one_eq_factorial (n : ℕ) :
    ∏ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_nat_dist_eq_factorial (k : ℕ) (j : Fin (k + 1)) :
    ∏ i ∈ Finset.univ.erase j, |(j : ℝ) - (i : ℝ)| =
      (j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ) := by
  have hsplit : Finset.univ.erase j =
      (Finset.univ.filter fun i : Fin (k + 1) => i.1 < j.1) ∪
        (Finset.univ.filter fun i : Fin (k + 1) => j.1 < i.1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    · rintro (hlt | hgt)
      · exact Fin.ne_of_lt hlt
      · exact (Fin.ne_of_lt hgt).symm
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (k + 1) => i.1 < j.1)
      (Finset.univ.filter fun i : Fin (k + 1) => j.1 < i.1) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  rw [hsplit, Finset.prod_union hdisj]
  have hleft :
      ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.1 < j.1), |(j : ℝ) - (i : ℝ)| =
        (j.1.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial j.1]
    refine Finset.prod_bij (fun i _ => j.1 - 1 - i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨j.1 - 1 - r, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))]
      have hreal : ((j.1 - 1 - i.1 + 1 : ℕ) : ℝ) + (i.1 : ℝ) = (j.1 : ℝ) := by
        exact_mod_cast (show j.1 - 1 - i.1 + 1 + i.1 = j.1 by omega)
      linarith
  have hright :
      ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j.1 < i.1), |(j : ℝ) - (i : ℝ)| =
        ((k - j.1).factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial (k - j.1)]
    refine Finset.prod_bij (fun i _ => i.1 - j.1 - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨j.1 + 1 + r, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hi.le))]
      have hreal : ((i.1 - j.1 - 1 + 1 : ℕ) : ℝ) + (j.1 : ℝ) = (i.1 : ℝ) := by
        exact_mod_cast (show i.1 - j.1 - 1 + 1 + j.1 = i.1 by omega)
      linarith
  rw [hleft, hright]

private lemma sum_inv_factorial_mul_factorial (k : ℕ) :
    ∑ j : Fin (k + 1), ((j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ))⁻¹ =
      (2 : ℝ) ^ k / (k.factorial : ℝ) := by
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk_ne, Finset.sum_mul]
  have hterm : ∀ j : Fin (k + 1),
      ((j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ))⁻¹ * (k.factorial : ℝ) =
        (Nat.choose k j.1 : ℝ) := fun j => by
    have hmul : (Nat.choose k j.1 : ℝ) * ((j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ)) =
        (k.factorial : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp j.2)
    have hd_ne : (j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [← hmul, mul_comm (Nat.choose k j.1 : ℝ), inv_mul_cancel_left₀ hd_ne]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose k j : ℝ)) (k + 1)]
  exact_mod_cast Nat.sum_range_choose k

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (fun _ _ => by positivity) hmem).trans hsum

private lemma eval_abs_le_of_separated_nodes {k : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {t : Fin (k + 1) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : Fin (k + 1), c * |(j : ℝ) - (i : ℝ)| ≤ |t j - t i|)
    {M : ℝ} (hM : ∀ j : Fin (k + 1), |P.eval (t j)| ≤ M)
    {x R : ℝ} (hR : 0 ≤ R) (hxR : ∀ i : Fin (k + 1), |x - t i| ≤ R) :
    |P.eval x| ≤ (2 * R / c) ^ k / (k.factorial : ℝ) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, Nat.succ_pos k⟩)
  have ht_inj : Set.InjOn t (Finset.univ : Finset (Fin (k + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have hji : (j : ℝ) ≠ (i : ℝ) := by exact_mod_cast (Fin.val_ne_of_ne hne).symm
    have hpos : 0 < c * |(j : ℝ) - (i : ℝ)| := mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr hji))
    have hle := hsep i j
    rw [hij, sub_self, abs_zero] at hle
    linarith
  have hdeg_lt : P.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  have hinterp := Lagrange.eq_interpolate (v := t) (s := Finset.univ) ht_inj hdeg_lt
  have heval : P.eval x = ∑ j : Fin (k + 1), P.eval (t j) *
      ∏ i ∈ Finset.univ.erase j, ((x - t i) * (t j - t i)⁻¹) := by
    conv_lhs => rw [hinterp]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Lagrange.basisDivisor, mul_comm]
  rw [heval]
  calc
    |∑ j : Fin (k + 1), P.eval (t j) *
        ∏ i ∈ Finset.univ.erase j, ((x - t i) * (t j - t i)⁻¹)|
      ≤ ∑ j : Fin (k + 1), |P.eval (t j) *
          ∏ i ∈ Finset.univ.erase j, ((x - t i) * (t j - t i)⁻¹)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (k + 1), M * ((R / c) ^ k *
          ((j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul (hM j) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM0
        have hprod_le :
            ∏ i ∈ Finset.univ.erase j, |(x - t i) * (t j - t i)⁻¹| ≤
              ∏ i ∈ Finset.univ.erase j, (R / c * |(j : ℝ) - (i : ℝ)|⁻¹) := by
          gcongr with i hi
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hji_pos : 0 < |(j : ℝ) - (i : ℝ)| :=
            abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hne).symm))
          rw [abs_mul, abs_inv]
          have hinv : |t j - t i|⁻¹ ≤ (c * |(j : ℝ) - (i : ℝ)|)⁻¹ :=
            inv_anti₀ (mul_pos hc hji_pos) (hsep i j)
          calc
            |x - t i| * |t j - t i|⁻¹ ≤ R * (c * |(j : ℝ) - (i : ℝ)|)⁻¹ :=
              mul_le_mul (hxR i) hinv (inv_nonneg.mpr (abs_nonneg _)) hR
            _ = R / c * |(j : ℝ) - (i : ℝ)|⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring
        refine hprod_le.trans ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, Finset.prod_inv_distrib, prod_nat_dist_eq_factorial k j]
    _ = (2 * R / c) ^ k / (k.factorial : ℝ) * M := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_inv_factorial_mul_factorial k]
        rw [mul_div_assoc, mul_pow, div_pow]; ring

/-- **1D Remez Inequality:** for a real polynomial `P` of degree at most `k` (`1 ≤ k`), an
interval `[a, b]` (`a < b`), and a measurable subset `S ⊆ [a, b]` of positive Lebesgue measure,
`|P(x)| ≤ (6 e (b - a) / volume.real S) ^ k * M` for all `x ∈ [a, b]`. -/
theorem remez_inequality_1d {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Icc a b)
    (hSpos : 0 < volume.real S) {M : ℝ} (hM : ∀ x ∈ S, |P.eval x| ≤ M) :
    ∀ x ∈ Icc a b, |P.eval x| ≤ (6 * Real.exp 1 * (b - a) / volume.real S) ^ k * M := by
  set L : ℝ := volume.real S
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hSsub)
  let F : ℝ → ℝ := fun t => volume.real (S ∩ Icc a t)
  have hF_diff : ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ →
      F t₂ - F t₁ = volume.real (S ∩ Ioc t₁ t₂) := by
    intro t₁ t₂ ht₁ h12
    have hunion : S ∩ Icc a t₁ ∪ S ∩ Ioc t₁ t₂ = S ∩ Icc a t₂ := by
      ext y; simp only [mem_union, mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨hS, ha, h1⟩ | ⟨hS, h1, h2⟩)
        · exact ⟨hS, ha, h1.trans h12⟩
        · exact ⟨hS, ht₁.trans h1.le, h2⟩
      · rintro ⟨hS, ha, h2⟩
        rcases le_or_gt y t₁ with hle | hgt
        · exact Or.inl ⟨hS, ha, hle⟩
        · exact Or.inr ⟨hS, hgt, h2⟩
    have hdisj : Disjoint (S ∩ Icc a t₁) (S ∩ Ioc t₁ t₂) :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2.2 h2.2.1
    have hfin1 : volume (S ∩ Icc a t₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left)
    have hfin2 : volume (S ∩ Ioc t₁ t₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left)
    have hadd : F t₁ + volume.real (S ∩ Ioc t₁ t₂) = F t₂ := by
      dsimp only [F, Measure.real]
      rw [← ENNReal.toReal_add hfin1 hfin2,
        ← measure_union hdisj (hSm.inter measurableSet_Ioc), hunion]
    linarith
  have hF_mono_lip : ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ →
      0 ≤ F t₂ - F t₁ ∧ F t₂ - F t₁ ≤ t₂ - t₁ := by
    intro t₁ t₂ ht₁ h12
    rw [hF_diff ht₁ h12]
    refine ⟨measureReal_nonneg, ?_⟩
    have hle : volume.real (S ∩ Ioc t₁ t₂) ≤ volume.real (Ioc t₁ t₂) :=
      measureReal_mono inter_subset_right
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rwa [Real.volume_real_Ioc_of_le h12] at hle
  have hF_cont : ContinuousOn F (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε, hε, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total t s with hts | hst
    · have ⟨h0, hle⟩ := hF_mono_lip ht.1 hts
      rw [abs_of_nonneg (by linarith : 0 ≤ F s - F t)]
      exact hle.trans_lt (by rwa [abs_of_nonneg (by linarith)] at hdist)
    · have ⟨h0, hle⟩ := hF_mono_lip hs.1 hst
      rw [abs_sub_comm, abs_of_nonneg h0]
      exact hle.trans_lt (by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hdist)
  have hFa : F a = 0 := by
    have hsub : S ∩ Icc a a ⊆ {a} := fun y hy => le_antisymm hy.2.2 hy.2.1
    dsimp only [F, Measure.real]
    rw [measure_mono_null hsub Real.volume_singleton, ENNReal.toReal_zero]
  have hFb : F b = L := by dsimp only [F, L]; rw [inter_eq_left.mpr hSsub]
  have hex_node : ∀ j : Fin (k + 1), ∃ t ∈ S,
      (2 * (j.1 : ℝ)) / (2 * (k : ℝ) + 1) * L ≤ F t ∧
        F t ≤ (2 * (j.1 : ℝ) + 1) / (2 * (k : ℝ) + 1) * L := by
    intro j
    have hden : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    set y : ℝ := (2 * (j.1 : ℝ)) / (2 * (k : ℝ) + 1) * L
    set z : ℝ := (2 * (j.1 : ℝ) + 1) / (2 * (k : ℝ) + 1) * L
    have hj_le : (j.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hy0 : 0 ≤ y := by positivity
    have hyz : y < z :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hden) hSpos
    have hzL : z ≤ L := by
      dsimp only [z]
      calc (2 * (j.1 : ℝ) + 1) / (2 * (k : ℝ) + 1) * L ≤ 1 * L :=
            mul_le_mul_of_nonneg_right ((div_le_one hden).mpr (by linarith)) hSpos.le
        _ = L := one_mul L
    obtain ⟨u, huI, hFu⟩ := intermediate_value_Icc hab.le hF_cont
      (show y ∈ Icc (F a) (F b) by rw [hFa, hFb]; exact ⟨hy0, hyz.le.trans hzL⟩)
    obtain ⟨v, hvI, hFv⟩ := intermediate_value_Icc hab.le hF_cont
      (show z ∈ Icc (F a) (F b) by rw [hFa, hFb]; exact ⟨hy0.trans hyz.le, hzL⟩)
    have huv : u < v := by
      by_contra hle; push Not at hle
      linarith [(hF_mono_lip hvI.1 hle).1]
    have hpos_int : 0 < volume.real (S ∩ Ioc u v) := by
      rw [← hF_diff huI.1 huv.le, hFu, hFv]; linarith
    have hne : (S ∩ Ioc u v).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hpos_int; exact lt_irrefl 0 hpos_int
    obtain ⟨t, htS, htu, htv⟩ := hne
    exact ⟨t, htS, by linarith [(hF_mono_lip huI.1 htu.le).1],
      by linarith [(hF_mono_lip (huI.1.trans htu.le) htv).1]⟩
  choose t htS ht_lo ht_hi using hex_node
  have hc_pos : 0 < L / (2 * (k : ℝ) + 1) := div_pos hSpos (by positivity)
  have hsep : ∀ i j : Fin (k + 1),
      (L / (2 * (k : ℝ) + 1)) * |(j : ℝ) - (i : ℝ)| ≤ |t j - t i| := by
    intro i j
    have haux : ∀ p q : Fin (k + 1), p.1 < q.1 →
        (L / (2 * (k : ℝ) + 1)) * ((q.1 : ℝ) - (p.1 : ℝ)) ≤ t q - t p := by
      intro p q hpq
      have hden : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have hgap : (L / (2 * (k : ℝ) + 1)) * ((q.1 : ℝ) - (p.1 : ℝ)) ≤ F (t q) - F (t p) := by
        have h1 : (1 : ℝ) ≤ (q.1 : ℝ) - (p.1 : ℝ) := by
          have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast (show p.1 + 1 ≤ q.1 from hpq)
          linarith
        have hnum : (q.1 : ℝ) - (p.1 : ℝ) ≤ 2 * (q.1 : ℝ) - (2 * (p.1 : ℝ) + 1) := by linarith
        have hdiv := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le) hSpos.le
        have hring : (2 * (q.1 : ℝ) - (2 * (p.1 : ℝ) + 1)) / (2 * (k : ℝ) + 1) * L =
            2 * (q.1 : ℝ) / (2 * (k : ℝ) + 1) * L -
              (2 * (p.1 : ℝ) + 1) / (2 * (k : ℝ) + 1) * L := by ring
        have hsub : (2 * (q.1 : ℝ) - (2 * (p.1 : ℝ) + 1)) / (2 * (k : ℝ) + 1) * L ≤
            F (t q) - F (t p) := by linarith [ht_lo q, ht_hi p]
        calc L / (2 * (k : ℝ) + 1) * ((q.1 : ℝ) - (p.1 : ℝ)) =
              ((q.1 : ℝ) - (p.1 : ℝ)) / (2 * (k : ℝ) + 1) * L := by ring
          _ ≤ F (t q) - F (t p) := hdiv.trans hsub
      have hlt_t : t p ≤ t q := by
        by_contra hgt; push Not at hgt
        have hpos_g : 0 < F (t q) - F (t p) :=
          lt_of_lt_of_le (mul_pos hc_pos (sub_pos.mpr (Nat.cast_lt.mpr hpq))) hgap
        linarith [(hF_mono_lip (hSsub (htS q)).1 hgt.le).1]
      exact hgap.trans (hF_mono_lip (hSsub (htS p)).1 hlt_t).2
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
      exact (haux i j hlt).trans (le_abs_self _)
    · rw [heq, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
    · rw [abs_sub_comm (j : ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le)),
        abs_sub_comm (t j)]
      exact (haux j i hgt).trans (le_abs_self _)
  intro x hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (htS ⟨0, Nat.succ_pos k⟩))
  have hlag := eval_abs_le_of_separated_nodes (x := x) P hdeg hc_pos hsep
    (fun j => hM (t j) (htS j)) (sub_nonneg.mpr hab.le) (fun i => by
      have hi := hSsub (htS i)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hi.1, hi.2])
  refine hlag.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have h2k1 : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hratio : 2 * (b - a) / (L / (2 * (k : ℝ) + 1)) =
      (2 * (k : ℝ) + 1) * (2 * (b - a) / L) := by rw [div_div_eq_mul_div]; ring
  rw [hratio, mul_pow, mul_div_assoc]
  have hpow_le : (2 * (k : ℝ) + 1) ^ k ≤ 3 ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2k1 k
  calc
    (2 * (k : ℝ) + 1) ^ k * ((2 * (b - a) / L) ^ k / (k.factorial : ℝ))
      ≤ (3 ^ k * (k : ℝ) ^ k) * ((2 * (b - a) / L) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (6 * (b - a) / L) ^ k := by
        rw [show (6 * (b - a) / L) = 3 * (2 * (b - a) / L) by ring, mul_pow]; ring
    _ ≤ Real.exp (k : ℝ) * (6 * (b - a) / L) ^ k :=
        mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp k) (by positivity)
    _ = (6 * Real.exp 1 * (b - a) / L) ^ k := by
        rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one],
          ← mul_pow]; congr 1; ring

/-- **Exterior polynomial growth:** for a degree-`≤ k` polynomial `P` (`1 ≤ k`) bounded by `M`
on `[a, b]` (`a < b`), its growth outside `[a, b]` satisfies
`|P(x)| ≤ (2 e)^k * (1 + dist(x, [a, b]) / (b - a))^k * M`. -/
theorem polynomial_exterior_growth_1d {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ k) {a b : ℝ} (hab : a < b) {M : ℝ}
    (hM : ∀ y ∈ Icc a b, |P.eval y| ≤ M) (x : ℝ) :
    |P.eval x| ≤
      (2 * Real.exp 1) ^ k * (1 + max 0 (max (a - x) (x - b)) / (b - a)) ^ k * M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  let t : Fin (k + 1) → ℝ := fun j => a + (j.1 : ℝ) / (k : ℝ) * (b - a)
  have ht_mem : ∀ j : Fin (k + 1), t j ∈ Icc a b := fun j => by
    have hj : (j.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hfrac : (j.1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hj
    constructor <;> dsimp only [t]
    · nlinarith [div_nonneg (Nat.cast_nonneg j.1) hk_pos.le]
    · nlinarith
  have hc_pos : 0 < (b - a) / (k : ℝ) := div_pos hba hk_pos
  have hsep : ∀ i j : Fin (k + 1),
      ((b - a) / (k : ℝ)) * |(j : ℝ) - (i : ℝ)| ≤ |t j - t i| := fun i j => by
    have heq : t j - t i = ((b - a) / (k : ℝ)) * ((j : ℝ) - (i : ℝ)) := by dsimp only [t]; ring
    rw [heq, abs_mul, abs_of_pos hc_pos]
  set d : ℝ := max 0 (max (a - x) (x - b))
  have hd0 : 0 ≤ d := le_max_left _ _
  have hxR : ∀ i : Fin (k + 1), |x - t i| ≤ (b - a) + d := fun i => by
    have hi := ht_mem i
    have hax : a - x ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have hxb : x - b ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
  have hlag := eval_abs_le_of_separated_nodes (x := x) P hdeg hc_pos hsep
    (fun j => hM (t j) (ht_mem j)) (by linarith) hxR
  refine hlag.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have hratio : 2 * ((b - a) + d) / ((b - a) / (k : ℝ)) =
      2 * (k : ℝ) * (1 + d / (b - a)) := by field_simp [hba.ne', hk_pos.ne']
  rw [hratio, mul_pow, mul_pow, mul_div_assoc]
  calc
    2 ^ k * (k : ℝ) ^ k * ((1 + d / (b - a)) ^ k / (k.factorial : ℝ))
      = 2 ^ k * (1 + d / (b - a)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ 2 ^ k * (1 + d / (b - a)) ^ k * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp k) (by positivity)
    _ = (2 * Real.exp 1) ^ k * (1 + d / (b - a)) ^ k := by
        rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one],
          mul_pow]; ring

end ConvexGeom
