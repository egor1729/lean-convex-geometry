/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.LowerEnvelope

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local Paraboloid Approximation: Submultiplicativity, Mirroring, and Gruber's Delone Limit

This module establishes the localization machinery for quadratic approximation on `[0, 1]^m`
(`m ≥ 1`) via mirrored `k`-subdivisions:

1. **Submultiplicative sequence convergence (`tendsto_rpow_mul_of_antitone_submul`):**
   if `e : ℕ → ℝ≥0∞` is antitone, eventually finite, and satisfies `k^2 * e (n * k^m) ≤ e n` for
   all `n, k ≥ 1`, then `N ↦ N^{2/m} e(N)` converges to a finite limit `ENNReal.ofReal L`.
2. **Mirrored `k`-subdivision of `[0, 1]^m` and the Reflection Principle:**
   reflection-alternating affine isometries `mirrorMap hk α : ℝ^m ≃ᵃ[ℝ] ℝ^m` (`α : Fin m → Fin k`)
   that tile `[0, 1]^m` face-to-face and satisfy `‖y - Φ_α(a)‖² ≤ ‖y - Φ_β(a)‖²` for `y ∈ Q_α`,
   with strict inequality outside `Q_β` when `a ∈ (0, 1)^m`.
3. **Gruber's local Delone limit (`tendsto_delErr`):**
   for every `m ≥ 1`, `N^{2/m} delErr m N` converges to a finite limit `delConst m`.
4. **Interior-site Laguerre–Delone limit (`tendsto_ldelErrInterior`):**
   restricting `ldelErr m N` to affine maxima with interior sites `p_j / 2 ∈ (0, 1)^m`,
   `N^{2/m} ldelErrInterior m N` converges to a finite limit.

## References

* [P. M. Gruber, *Asymptotic estimates for best and stepwise approximation of convex bodies I*,
  Forum Math. 5 (1993), 281–297][gruber1993].
* [M. Ludwig, *Asymptotic approximation of smooth convex bodies by general polytopes*,
  Mathematika 46 (1999), 103–125][ludwig1999], §2.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ConvexGeom

public section

/-! ### 1. General Submultiplicative Convergence in `ℝ≥0∞` -/

section SubmultiplicativeLimit

/-- **Submultiplicativity Convergence Lemma:**
If `m ≥ 1` and `e : ℕ → ℝ≥0∞` is antitone, finite at some `N₀ ≥ 1`, and satisfies
`(k : ℝ≥0∞) ^ 2 * e (n * k ^ m) ≤ e n` for all `n ≥ 1, k ≥ 1`, then the normalized sequence
`N ↦ (N : ℝ≥0∞) ^ (2 / m) * e N` converges to `ENNReal.ofReal L` for some finite `L ≥ 0`. -/
theorem tendsto_rpow_mul_of_antitone_submul {m : ℕ} (hm : 1 ≤ m) {e : ℕ → ℝ≥0∞}
    (hanti : Antitone e) (hfin : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ e N₀ ≠ ⊤)
    (hsub : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ((k : ℝ≥0∞) ^ 2) * e (n * k ^ m) ≤ e n) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * e N) atTop
        (𝓝 (ENNReal.ofReal L)) := by
  let f : ℕ → ℝ≥0∞ := fun N => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * e N
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / (m : ℝ) := div_pos two_pos hm_pos
  -- Step 1: For every `n ≥ 1`, `limsup f atTop ≤ f n`.
  have hlimsup_le : ∀ n : ℕ, 1 ≤ n → limsup f atTop ≤ f n := by
    intro n hn
    by_cases htop : f n = ⊤
    · rw [htop]; exact le_top
    -- First show `limsup f atTop ≤ ((K + 1) / K)^2 * f n` for every `K ≥ 1`.
    have hstep : ∀ K : ℕ, 1 ≤ K →
        limsup f atTop ≤ (((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞)) ^ 2 * f n := by
      intro K hK
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_ge_atTop (n * K ^ m)] with N hN
      have hex : ∃ j : ℕ, N < n * (j + 1) ^ m := by
        refine ⟨N, ?_⟩
        have h1 : N + 1 ≤ (N + 1) ^ m := Nat.le_self_pow (by omega : m ≠ 0) (N + 1)
        have h2 : (N + 1) ^ m ≤ n * (N + 1) ^ m := Nat.le_mul_of_pos_left _ hn
        omega
      let k : ℕ := Nat.find hex
      have hk_gt : N < n * (k + 1) ^ m := Nat.find_spec hex
      have hk_ge_K : K ≤ k := by
        by_contra hlt
        push Not at hlt
        have hk1 : k + 1 ≤ K := hlt
        have hpow : (k + 1) ^ m ≤ K ^ m := Nat.pow_le_pow_left hk1 m
        have hmul : n * (k + 1) ^ m ≤ n * K ^ m := Nat.mul_le_mul_left n hpow
        omega
      have hk_pos : 1 ≤ k := hK.trans hk_ge_K
      have hk_le : n * k ^ m ≤ N := by
        have hpred : k - 1 < k := by omega
        have hnot := Nat.find_min hex hpred
        rw [Nat.sub_add_cancel hk_pos] at hnot
        exact not_lt.mp hnot
      have heN : e N ≤ e (n * k ^ m) := hanti hk_le
      have hN_rpow : (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) ≤
          (n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ((k : ℝ≥0∞) + 1) ^ 2 := by
        have h1 : (N : ℝ≥0∞) ≤ ((n * (k + 1) ^ m : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hk_gt.le
        have h2 := ENNReal.rpow_le_rpow h1 hexp_pos.le
        refine h2.trans_eq ?_
        push_cast
        rw [ENNReal.mul_rpow_of_nonneg _ _ hexp_pos.le,
          ← ENNReal.rpow_natCast ((k : ℝ≥0∞) + 1) m, ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ hm_pos.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast]
      have hk_ne0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
      have hk_sq_ne0 : (k : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne0
      have hk_sq_top : (k : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hk_top
      have hrat_mono : ((k : ℝ≥0∞) + 1) / (k : ℝ≥0∞) ≤ ((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞) := by
        have hK_ne0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hK_top : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
        rw [ENNReal.add_div, ENNReal.add_div, ENNReal.div_self hk_ne0 hk_top,
          ENNReal.div_self hK_ne0 hK_top]
        gcongr
      have hcancel : (((k : ℝ≥0∞) + 1) / (k : ℝ≥0∞)) ^ 2 * (k : ℝ≥0∞) ^ 2 =
          ((k : ℝ≥0∞) + 1) ^ 2 := by
        rw [← mul_pow, ENNReal.div_mul_cancel hk_ne0 hk_top]
      calc
        f N = (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * e N := rfl
        _ ≤ ((n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ((k : ℝ≥0∞) + 1) ^ 2) * e (n * k ^ m) :=
            mul_le_mul' hN_rpow heN
        _ = (n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) *
              ((((k : ℝ≥0∞) + 1) / (k : ℝ≥0∞)) ^ 2 * ((k : ℝ≥0∞) ^ 2 * e (n * k ^ m))) := by
            rw [← mul_assoc ((((k : ℝ≥0∞) + 1) / (k : ℝ≥0∞)) ^ 2), hcancel, mul_assoc]
        _ ≤ (n : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ((((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞)) ^ 2 * e n) := by
            gcongr
            exact hsub n k hn hk_pos
        _ = (((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞)) ^ 2 * f n := by dsimp only [f]; ring
    -- Let `K → ∞`: `((K + 1) / K)^2 * f n → f n`.
    have htend_rat : Tendsto (fun K : ℕ => (((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞)) ^ 2 * f n) atTop
        (𝓝 (f n)) := by
      have hreal : Tendsto (fun K : ℕ => (((K : ℝ) + 1) / (K : ℝ)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun K : ℕ => (1 : ℝ) + 1 / (K : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
        rw [add_zero] at h1
        have h2 := h1.pow 2
        rw [one_pow] at h2
        refine h2.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hK']
      have henn : Tendsto (fun K : ℕ => (((K : ℝ≥0∞) + 1) / (K : ℝ≥0∞)) ^ 2) atTop (𝓝 1) := by
        have h0 := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
        rw [ENNReal.ofReal_one] at h0
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        dsimp only [Function.comp_apply]
        rw [ENNReal.ofReal_pow (div_nonneg (by linarith) hK'.le),
          ENNReal.ofReal_div_of_pos hK', ENNReal.ofReal_add (Nat.cast_nonneg K) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      simpa [one_mul] using ENNReal.Tendsto.mul_const henn (Or.inr htop)
    exact ge_of_tendsto htend_rat ((Filter.eventually_ge_atTop 1).mono hstep)
  -- Step 2: `limsup f ≤ liminf f` and `limsup f < ⊤`.
  have hle_liminf : limsup f atTop ≤ liminf f atTop :=
    le_liminf_of_le (by isBoundedDefault) ((Filter.eventually_ge_atTop 1).mono hlimsup_le)
  have heq : liminf f atTop = limsup f atTop := le_antisymm (liminf_le_limsup) hle_liminf
  obtain ⟨N₀, hN₀, hN₀_fin⟩ := hfin
  have hfn₀_fin : f N₀ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_pos.le (ENNReal.natCast_ne_top N₀))
      hN₀_fin
  have htop : limsup f atTop ≠ ⊤ := ne_top_of_le_ne_top hfn₀_fin (hlimsup_le N₀ hN₀)
  refine ⟨(limsup f atTop).toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal htop]
  exact tendsto_of_liminf_eq_limsup heq rfl

end SubmultiplicativeLimit

/-! ### 2. Mirrored `k`-Subdivision of `[0, 1]^m` and the Reflection Principle -/

section MirroredSubdivision

/-- 1D mirrored coordinate map on `[0, 1] → [a / k, (a + 1) / k]`: preserves orientation for even
`a` and reverses orientation for odd `a`. -/
@[expose]
noncomputable def mirrorCoord1D (k a : ℕ) (t : ℝ) : ℝ :=
  ((a : ℝ) + if a % 2 = 0 then t else 1 - t) / (k : ℝ)

lemma mirrorCoord1D_mem_Icc {k a : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mirrorCoord1D k a t ∈ Icc ((a : ℝ) / (k : ℝ)) (((a : ℝ) + 1) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold mirrorCoord1D
  constructor <;> rw [div_le_div_iff_of_pos_right hk_pos] <;> split_ifs <;> linarith [ht.1, ht.2]

lemma mirrorCoord1D_mem_Ioo {k a : ℕ} (hk : 1 ≤ k) (ha : a < k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mirrorCoord1D k a t ∈ Ioo (0 : ℝ) 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha1 : (a : ℝ) + 1 ≤ k := by exact_mod_cast ha
  unfold mirrorCoord1D
  constructor
  · exact div_pos (by split_ifs <;> linarith [ht.1, ht.2]) hk_pos
  · rw [div_lt_one hk_pos]; split_ifs <;> linarith [ht.1, ht.2]

/-- **1D Reflection Principle:** for `y ∈ [a / k, (a + 1) / k]` and `u ∈ [0, 1]`, `y` is at least
as close to `mirrorCoord1D k a u` as to `mirrorCoord1D k b u` for every `b : ℕ`. -/
lemma sq_sub_mirrorCoord1D_le {k a b : ℕ} (hk : 1 ≤ k) {y u : ℝ}
    (hy : y ∈ Icc ((a : ℝ) / (k : ℝ)) (((a : ℝ) + 1) / (k : ℝ))) (hu : u ∈ Icc (0 : ℝ) 1) :
    (y - mirrorCoord1D k a u) ^ 2 ≤ (y - mirrorCoord1D k b u) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set Y : ℝ := (k : ℝ) * y
  have hY1 : (a : ℝ) ≤ Y := (div_le_iff₀' hk_pos).mp hy.1
  have hY2 : Y ≤ (a : ℝ) + 1 := (le_div_iff₀' hk_pos).mp hy.2
  let φ : ℕ → ℝ := fun c => (c : ℝ) + if c % 2 = 0 then u else 1 - u
  have hscale : ∀ c : ℕ, (y - mirrorCoord1D k c u) ^ 2 = (Y - φ c) ^ 2 / (k : ℝ) ^ 2 := fun c => by
    dsimp only [Y, φ, mirrorCoord1D]
    field_simp [hk_pos.ne']
  rw [hscale a, hscale b]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hφ_in : ∀ c : ℕ, (c : ℝ) ≤ φ c ∧ φ c ≤ (c : ℝ) + 1 := fun c => by
    dsimp only [φ]; split_ifs <;> constructor <;> linarith [hu.1, hu.2]
  have hYa_le : |Y - φ a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hφ_in a).1, (hφ_in a).2]
  have hYa_sq : (Y - φ a) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Y - φ a), sq_abs (Y - φ a)]
  by_cases hba : b = a
  · subst hba; exact le_rfl
  · by_cases h1 : b = a + 1
    · subst h1
      have hmod : (a + 1) % 2 = 0 ↔ a % 2 ≠ 0 := by omega
      dsimp only [φ]
      by_cases hae : a % 2 = 0
      · have hbo : (a + 1) % 2 ≠ 0 := by omega
        simp only [hae, hbo, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        nlinarith [hu.1, hu.2]
      · have hbe : (a + 1) % 2 = 0 := by omega
        simp only [hae, hbe, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        nlinarith [hu.1, hu.2]
    · by_cases h2 : a = b + 1
      · subst h2
        push_cast at hY1 hY2
        dsimp only [φ]
        by_cases hbe : b % 2 = 0
        · have hao : (b + 1) % 2 ≠ 0 := by omega
          simp only [hbe, hao, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          nlinarith [hu.1, hu.2]
        · have hae : (b + 1) % 2 = 0 := by omega
          simp only [hbe, hae, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          nlinarith [hu.1, hu.2]
      · rcases lt_or_gt_of_ne hba with hlt | hgt
        · have hgap : (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : b + 2 ≤ a)
          have hdist : 1 ≤ Y - φ b := by linarith [(hφ_in b).2]
          nlinarith
        · have hgap : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
          have hdist : 1 ≤ φ b - Y := by linarith [(hφ_in b).1]
          nlinarith

/-- **Strict 1D Reflection Principle:** if `y ∈ [a / k, (a + 1) / k]`, `y ∉ [b / k, (b + 1) / k]`,
and `u ∈ (0, 1)`, then `(y - mirrorCoord1D k a u)^2 < (y - mirrorCoord1D k b u)^2`. -/
lemma sq_sub_mirrorCoord1D_lt {k a b : ℕ} (hk : 1 ≤ k) {y u : ℝ}
    (hy : y ∈ Icc ((a : ℝ) / (k : ℝ)) (((a : ℝ) + 1) / (k : ℝ)))
    (hyb : y ∉ Icc ((b : ℝ) / (k : ℝ)) (((b : ℝ) + 1) / (k : ℝ))) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (y - mirrorCoord1D k a u) ^ 2 < (y - mirrorCoord1D k b u) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set Y : ℝ := (k : ℝ) * y
  have hY1 : (a : ℝ) ≤ Y := (div_le_iff₀' hk_pos).mp hy.1
  have hY2 : Y ≤ (a : ℝ) + 1 := (le_div_iff₀' hk_pos).mp hy.2
  have hYb : Y < (b : ℝ) ∨ (b : ℝ) + 1 < Y := by
    simp only [mem_Icc, not_and_or, not_le] at hyb
    rcases hyb with h | h
    · exact Or.inl ((lt_div_iff₀' hk_pos).mp h)
    · exact Or.inr ((div_lt_iff₀' hk_pos).mp h)
  let φ : ℕ → ℝ := fun c => (c : ℝ) + if c % 2 = 0 then u else 1 - u
  have hscale : ∀ c : ℕ, (y - mirrorCoord1D k c u) ^ 2 = (Y - φ c) ^ 2 / (k : ℝ) ^ 2 := fun c => by
    dsimp only [Y, φ, mirrorCoord1D]; field_simp [hk_pos.ne']
  rw [hscale a, hscale b]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hk_pos)
  have hφ_in : ∀ c : ℕ, (c : ℝ) < φ c ∧ φ c < (c : ℝ) + 1 := fun c => by
    dsimp only [φ]; split_ifs <;> constructor <;> linarith [hu.1, hu.2]
  have hYa_lt : (Y - φ a) ^ 2 < 1 := by
    have h1 : |Y - φ a| < 1 := by
      rw [abs_lt]; constructor <;> linarith [(hφ_in a).1, (hφ_in a).2]
    nlinarith [abs_nonneg (Y - φ a), sq_abs (Y - φ a)]
  have hba : b ≠ a := fun h => by subst h; exact hyb hy
  by_cases h1 : b = a + 1
  · subst h1
    have hY_lt : Y < (a : ℝ) + 1 := by
      rcases hYb with h | h
      · exact_mod_cast h
      · push_cast at h; linarith
    dsimp only [φ]
    by_cases hae : a % 2 = 0
    · have hbo : (a + 1) % 2 ≠ 0 := by omega
      simp only [hae, hbo, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      nlinarith [hu.1, hu.2]
    · have hbe : (a + 1) % 2 = 0 := by omega
      simp only [hae, hbe, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      nlinarith [hu.1, hu.2]
  · by_cases h2 : a = b + 1
    · subst h2
      push_cast at hY1 hY2
      have hY_gt : (b : ℝ) + 1 < Y := by
        rcases hYb with h | h
        · linarith
        · exact h
      dsimp only [φ]
      by_cases hbe : b % 2 = 0
      · have hao : (b + 1) % 2 ≠ 0 := by omega
        simp only [hbe, hao, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        nlinarith [hu.1, hu.2]
      · have hae : (b + 1) % 2 = 0 := by omega
        simp only [hbe, hae, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        nlinarith [hu.1, hu.2]
    · rcases lt_or_gt_of_ne hba with hlt | hgt
      · have hgap : (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : b + 2 ≤ a)
        have hdist : 1 < Y - φ b := by linarith [(hφ_in b).2]
        nlinarith
      · have hgap : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
        have hdist : 1 < φ b - Y := by linarith [(hφ_in b).1]
        nlinarith

/-- The mirrored affine equivalence `Φ_α : ℝ^m ≃ᵃ[ℝ] ℝ^m` mapping `[0, 1]^m` onto the subcube
`∏ r, [α r / k, (α r + 1) / k]`. -/
@[expose]
noncomputable def mirrorMap {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k) :
    EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let sgn : Fin m → ℝ := fun r => if (α r : ℕ) % 2 = 0 then (1 : ℝ) else -1
  let lin : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x => WithLp.toLp 2 fun r => (sgn r / (k : ℝ)) * x r
      invFun := fun y => WithLp.toLp 2 fun r => (sgn r * (k : ℝ)) * y r
      left_inv := fun x => by
        ext r
        have hs : sgn r * sgn r = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change sgn r * (k : ℝ) * (sgn r / (k : ℝ) * x r) = x r
        calc
          sgn r * (k : ℝ) * (sgn r / (k : ℝ) * x r)
            = (sgn r * sgn r) * ((k : ℝ) / (k : ℝ)) * x r := by ring
          _ = x r := by rw [hs, div_self hk0, one_mul, one_mul]
      right_inv := fun y => by
        ext r
        have hs : sgn r * sgn r = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change sgn r / (k : ℝ) * (sgn r * (k : ℝ) * y r) = y r
        calc
          sgn r / (k : ℝ) * (sgn r * (k : ℝ) * y r)
            = (sgn r * sgn r) * ((k : ℝ) / (k : ℝ)) * y r := by ring
          _ = y r := by rw [hs, div_self hk0, one_mul, one_mul]
      map_add' := fun x y => by
        ext r
        change sgn r / (k : ℝ) * (x r + y r) =
          sgn r / (k : ℝ) * x r + sgn r / (k : ℝ) * y r
        ring
      map_smul' := fun c x => by
        ext r
        change sgn r / (k : ℝ) * (c * x r) = c * (sgn r / (k : ℝ) * x r)
        ring }
  let shift : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun r => ((α r : ℝ) + if (α r : ℕ) % 2 = 0 then (0 : ℝ) else 1) / (k : ℝ)
  lin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin m)) shift)

lemma mirrorMap_apply {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k)
    (x : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    mirrorMap hk α x r = mirrorCoord1D k (α r).val (x r) := by
  dsimp [mirrorMap, mirrorCoord1D]
  rw [AffineEquiv.constVAdd_apply, vadd_eq_add, PiLp.add_apply]
  by_cases h : (α r : ℕ) % 2 = 0 <;> simp [h] <;> ring

lemma mirrorMap_image_convexHull {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    mirrorMap hk α '' convexHull ℝ s = convexHull ℝ (mirrorMap hk α '' s) :=
  AffineMap.image_convexHull (mirrorMap hk α).toAffineMap s

/-- The `α`-th subcube `∏ r, [α r / k, (α r + 1) / k]` in the `k`-subdivision of `[0, 1]^m`. -/
@[expose]
def mirrorCube {m k : ℕ} (α : Fin m → Fin k) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ r : Fin m, y r ∈ Icc (((α r : ℕ) : ℝ) / (k : ℝ)) ((((α r : ℕ) : ℝ) + 1) / (k : ℝ))}

lemma mirrorMap_image_unitCube {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k) :
    mirrorMap hk α '' unitCube m = mirrorCube α := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  ext y
  simp only [mem_image, mirrorCube, Set.mem_ofPred_eq, mem_unitCube]
  constructor
  · rintro ⟨x, hx, rfl⟩ r
    rw [mirrorMap_apply]
    exact mirrorCoord1D_mem_Icc hk (hx r)
  · intro hy
    refine ⟨(mirrorMap hk α).symm y, fun r => ?_, (mirrorMap hk α).apply_symm_apply y⟩
    have hEq := mirrorMap_apply hk α ((mirrorMap hk α).symm y) r
    rw [(mirrorMap hk α).apply_symm_apply] at hEq
    have h1 := (hy r).1
    have h2 := (hy r).2
    rw [hEq, mirrorCoord1D] at h1 h2
    rw [div_le_div_iff_of_pos_right hk_pos] at h1 h2
    split_ifs at h1 h2 <;> constructor <;> linarith

lemma mirrorCube_subset_unitCube {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k) :
    mirrorCube α ⊆ unitCube m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  intro y hy r
  have ha1 : ((α r : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (α r).isLt
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (hy r).1,
    (hy r).2.trans ((div_le_one hk_pos).mpr ha1)⟩

lemma iUnion_mirrorCube {m k : ℕ} (hk : 1 ≤ k) :
    (⋃ α : Fin m → Fin k, mirrorCube α) = unitCube m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply Set.Subset.antisymm
  · exact iUnion_subset fun α => mirrorCube_subset_unitCube hk α
  · intro y hy
    let α : Fin m → Fin k := fun r =>
      if h : Nat.floor ((k : ℝ) * y r) < k then ⟨Nat.floor ((k : ℝ) * y r), h⟩
      else ⟨k - 1, by omega⟩
    refine mem_iUnion.mpr ⟨α, fun r => ?_⟩
    have hy0 : 0 ≤ (k : ℝ) * y r := mul_nonneg hk_pos.le (hy r).1
    have hy1 : (k : ℝ) * y r ≤ k := by nlinarith [(hy r).2]
    dsimp only [α]
    split_ifs with hlt
    · constructor
      · rw [div_le_iff₀' hk_pos]; exact Nat.floor_le hy0
      · rw [le_div_iff₀' hk_pos]; exact (Nat.lt_floor_add_one _).le
    · push Not at hlt
      have hge : (k : ℝ) ≤ (k : ℝ) * y r :=
        le_trans (by exact_mod_cast hlt) (Nat.floor_le hy0)
      have hkm1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      constructor
      · rw [div_le_iff₀' hk_pos]; linarith [hkm1]
      · rw [le_div_iff₀' hk_pos]; linarith [hkm1]

lemma norm_mirrorMap_sub_sq {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖mirrorMap hk α x - mirrorMap hk α y‖ ^ 2 = ((k : ℝ)⁻¹ ^ 2) * ‖x - y‖ ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
    mirrorMap_apply, mirrorCoord1D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> field_simp [hk0] <;> ring

lemma mirrorMap_symm_eq_on_inter {m k : ℕ} (hk : 1 ≤ k) {α β : Fin m → Fin k}
    {y : EuclideanSpace ℝ (Fin m)} (hyα : y ∈ mirrorCube α) (hyβ : y ∈ mirrorCube β) :
    (mirrorMap hk α).symm y = (mirrorMap hk β).symm y := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  ext r
  have hEqα := mirrorMap_apply hk α ((mirrorMap hk α).symm y) r
  have hEqβ := mirrorMap_apply hk β ((mirrorMap hk β).symm y) r
  rw [(mirrorMap hk α).apply_symm_apply] at hEqα
  rw [(mirrorMap hk β).apply_symm_apply] at hEqβ
  have hA := hyα r
  have hB := hyβ r
  set xα := (mirrorMap hk α).symm y r
  set xβ := (mirrorMap hk β).symm y r
  by_cases hab : α r = β r
  · rw [hab] at hEqα
    have hmul := congrArg ((k : ℝ) * ·) (hEqα.symm.trans hEqβ)
    simp only [mirrorCoord1D] at hmul
    rw [mul_div_cancel₀ _ hk_pos.ne', mul_div_cancel₀ _ hk_pos.ne'] at hmul
    split_ifs at hmul <;> linarith
  · have hne : (α r : ℕ) ≠ (β r : ℕ) := fun h => hab (Fin.ext h)
    have hA1 : ((α r : ℕ) : ℝ) ≤ (k : ℝ) * y r := (div_le_iff₀' hk_pos).mp hA.1
    have hA2 : (k : ℝ) * y r ≤ ((α r : ℕ) : ℝ) + 1 := (le_div_iff₀' hk_pos).mp hA.2
    have hB1 : ((β r : ℕ) : ℝ) ≤ (k : ℝ) * y r := (div_le_iff₀' hk_pos).mp hB.1
    have hB2 : (k : ℝ) * y r ≤ ((β r : ℕ) : ℝ) + 1 := (le_div_iff₀' hk_pos).mp hB.2
    have hEqα' : (k : ℝ) * y r =
        ((α r : ℕ) : ℝ) + if (α r : ℕ) % 2 = 0 then xα else 1 - xα := by
      have := congrArg ((k : ℝ) * ·) hEqα
      simpa [mirrorCoord1D, mul_div_cancel₀ _ hk_pos.ne'] using this
    have hEqβ' : (k : ℝ) * y r =
        ((β r : ℕ) : ℝ) + if (β r : ℕ) % 2 = 0 then xβ else 1 - xβ := by
      have := congrArg ((k : ℝ) * ·) hEqβ
      simpa [mirrorCoord1D, mul_div_cancel₀ _ hk_pos.ne'] using this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hba : (β r : ℕ) = (α r : ℕ) + 1 := by
        by_contra h
        have h2 : ((α r : ℕ) : ℝ) + 2 ≤ (β r : ℕ) := by
          exact_mod_cast (by omega : (α r).val + 2 ≤ (β r).val)
        linarith
      have hky : (k : ℝ) * y r = ((α r : ℕ) : ℝ) + 1 := by
        have hba' : ((β r : ℕ) : ℝ) = ((α r : ℕ) : ℝ) + 1 := by exact_mod_cast hba
        linarith
      rw [hky] at hEqα' hEqβ'
      rw [hba] at hEqβ'
      by_cases hae : (α r : ℕ) % 2 = 0
      · have hbo : ((α r : ℕ) + 1) % 2 ≠ 0 := by omega
        simp only [hae, hbo, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hEqα' hEqβ'
        linarith
      · have hbe : ((α r : ℕ) + 1) % 2 = 0 := by omega
        simp only [hae, hbe, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hEqα' hEqβ'
        linarith
    · have hab' : (α r : ℕ) = (β r : ℕ) + 1 := by
        by_contra h
        have h2 : ((β r : ℕ) : ℝ) + 2 ≤ (α r : ℕ) := by
          exact_mod_cast (by omega : (β r).val + 2 ≤ (α r).val)
        linarith
      have hky : (k : ℝ) * y r = ((β r : ℕ) : ℝ) + 1 := by
        have hab'' : ((α r : ℕ) : ℝ) = ((β r : ℕ) : ℝ) + 1 := by exact_mod_cast hab'
        linarith
      rw [hky] at hEqα' hEqβ'
      rw [hab'] at hEqα'
      by_cases hbe : (β r : ℕ) % 2 = 0
      · have hao : ((β r : ℕ) + 1) % 2 ≠ 0 := by omega
        simp only [hbe, hao, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hEqα' hEqβ'
        linarith
      · have hae : ((β r : ℕ) + 1) % 2 = 0 := by omega
        simp only [hbe, hae, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hEqα' hEqβ'
        linarith

lemma isExtreme_preimage_mirrorCube_inter {m k : ℕ} (hk : 1 ≤ k) (α β : Fin m → Fin k) :
    IsExtreme ℝ (unitCube m) ((mirrorMap hk α).symm '' (mirrorCube α ∩ mirrorCube β)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, ⟨hyα, _⟩, rfl⟩
    rw [← mirrorMap_image_unitCube hk α] at hyα
    rcases hyα with ⟨z, hz, hzy⟩
    rwa [← hzy, (mirrorMap hk α).symm_apply_apply]
  · rintro x₁ hx₁ x₂ hx₂ x ⟨y, ⟨hyα, hyβ⟩, rfl⟩ ⟨s, t, hs, ht, hst, hxcomb⟩
    have hy_eq : y = s • mirrorMap hk α x₁ + t • mirrorMap hk α x₂ := by
      have h := congrArg (mirrorMap hk α) hxcomb
      rw [(mirrorMap hk α).apply_symm_apply] at h
      have hcomb := (mirrorMap hk α).toAffineMap.apply_lineMap x₁ x₂ t
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hcomb
      have hs_eq : 1 - t = s := by linarith
      rw [hs_eq] at hcomb
      change mirrorMap hk α (s • x₁ + t • x₂) =
        s • mirrorMap hk α x₁ + t • mirrorMap hk α x₂ at hcomb
      rw [← h, hcomb]
    have hx₁_cube : mirrorMap hk α x₁ ∈ mirrorCube α := by
      rw [← mirrorMap_image_unitCube hk α]; exact ⟨x₁, hx₁, rfl⟩
    have hx₂_cube : mirrorMap hk α x₂ ∈ mirrorCube α := by
      rw [← mirrorMap_image_unitCube hk α]; exact ⟨x₂, hx₂, rfl⟩
    refine ⟨mirrorMap hk α x₁, ⟨hx₁_cube, fun r => ?_⟩, (mirrorMap hk α).symm_apply_apply x₁⟩
    by_cases hab : α r = β r
    · rw [← hab]; exact hx₁_cube r
    · have hne : (α r : ℕ) ≠ (β r : ℕ) := fun h => hab (Fin.ext h)
      have hA1 := (hyα r).1; have hA2 := (hyα r).2
      have hB1 := (hyβ r).1; have hB2 := (hyβ r).2
      have h1_lo := (hx₁_cube r).1; have h1_hi := (hx₁_cube r).2
      have h2_lo := (hx₂_cube r).1; have h2_hi := (hx₂_cube r).2
      have hyr : y r = s * mirrorMap hk α x₁ r + t * mirrorMap hk α x₂ r := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z r) hy_eq
        simpa using this
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hba : (β r : ℕ) = (α r : ℕ) + 1 := by
          by_contra h
          have h2 : (((α r : ℕ) : ℝ) + 2) / (k : ℝ) ≤ ((β r : ℕ) : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : (α r).val + 2 ≤ (β r).val))
              hk_pos.le
          have h3 : (((α r : ℕ) : ℝ) + 1) / (k : ℝ) < (((α r : ℕ) : ℝ) + 2) / (k : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hk_pos
          linarith
        have hba' : ((β r : ℕ) : ℝ) / (k : ℝ) = (((α r : ℕ) : ℝ) + 1) / (k : ℝ) := by
          congr 1; exact_mod_cast hba
        have hy_end : y r = (((α r : ℕ) : ℝ) + 1) / (k : ℝ) := le_antisymm hA2 (hba' ▸ hB1)
        have hx₁_end : mirrorMap hk α x₁ r = (((α r : ℕ) : ℝ) + 1) / (k : ℝ) := by
          by_contra hne'
          have hlt' : mirrorMap hk α x₁ r < (((α r : ℕ) : ℝ) + 1) / (k : ℝ) :=
            lt_of_le_of_ne h1_hi hne'
          have h1s := mul_lt_mul_of_pos_left hlt' hs
          have h2t := mul_le_mul_of_nonneg_left h2_hi ht.le
          have hsc : s * ((((α r : ℕ) : ℝ) + 1) / (k : ℝ)) +
              t * ((((α r : ℕ) : ℝ) + 1) / (k : ℝ)) = (((α r : ℕ) : ℝ) + 1) / (k : ℝ) := by
            rw [← add_mul, hst, one_mul]
          linarith
        rw [hx₁_end, ← hba']
        exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
      · have hab' : (α r : ℕ) = (β r : ℕ) + 1 := by
          by_contra h
          have h2 : (((β r : ℕ) : ℝ) + 2) / (k : ℝ) ≤ ((α r : ℕ) : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : (β r).val + 2 ≤ (α r).val))
              hk_pos.le
          have h3 : (((β r : ℕ) : ℝ) + 1) / (k : ℝ) < (((β r : ℕ) : ℝ) + 2) / (k : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hk_pos
          linarith
        have hab'' : ((α r : ℕ) : ℝ) / (k : ℝ) = (((β r : ℕ) : ℝ) + 1) / (k : ℝ) := by
          congr 1; exact_mod_cast hab'
        have hy_end : y r = ((α r : ℕ) : ℝ) / (k : ℝ) := le_antisymm (hab'' ▸ hB2) hA1
        have hx₁_end : mirrorMap hk α x₁ r = ((α r : ℕ) : ℝ) / (k : ℝ) := by
          by_contra hne'
          have hgt' : ((α r : ℕ) : ℝ) / (k : ℝ) < mirrorMap hk α x₁ r :=
            lt_of_le_of_ne h1_lo (Ne.symm hne')
          have h1s := mul_lt_mul_of_pos_left hgt' hs
          have h2t := mul_le_mul_of_nonneg_left h2_lo ht.le
          have hsc : s * (((α r : ℕ) : ℝ) / (k : ℝ)) + t * (((α r : ℕ) : ℝ) / (k : ℝ)) =
              ((α r : ℕ) : ℝ) / (k : ℝ) := by
            rw [← add_mul, hst, one_mul]
          linarith
        rw [hx₁_end, hab'']
        exact ⟨div_le_div_of_nonneg_right (by linarith) hk_pos.le, le_rfl⟩

/-- **`m`-Dimensional Reflection Principle:** for `y ∈ mirrorCube α`, `β : Fin m → Fin k`, and
`a ∈ unitCube m`, `‖y - Φ_α(a)‖² ≤ ‖y - Φ_β(a)‖²`. -/
theorem norm_sub_mirrorMap_sq_le {m k : ℕ} (hk : 1 ≤ k) {α β : Fin m → Fin k}
    {y a : EuclideanSpace ℝ (Fin m)} (hy : y ∈ mirrorCube α) (ha : a ∈ unitCube m) :
    ‖y - mirrorMap hk α a‖ ^ 2 ≤ ‖y - mirrorMap hk β a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, mirrorMap_apply]
  exact Finset.sum_le_sum fun r _ => sq_sub_mirrorCoord1D_le hk (hy r) (ha r)

/-- **Strict `m`-Dimensional Reflection Principle:** if `y ∈ mirrorCube α`, `y ∉ mirrorCube β`,
and `a ∈ (0, 1)^m`, then `‖y - Φ_α(a)‖² < ‖y - Φ_β(a)‖²`. -/
theorem norm_sub_mirrorMap_sq_lt {m k : ℕ} (hk : 1 ≤ k) {α β : Fin m → Fin k}
    {y a : EuclideanSpace ℝ (Fin m)} (hy : y ∈ mirrorCube α) (hyβ : y ∉ mirrorCube β)
    (ha : ∀ r : Fin m, a r ∈ Ioo (0 : ℝ) 1) :
    ‖y - mirrorMap hk α a‖ ^ 2 < ‖y - mirrorMap hk β a‖ ^ 2 := by
  simp only [mirrorCube, Set.mem_ofPred_eq, not_forall] at hyβ
  obtain ⟨r₀, hr₀⟩ := hyβ
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, mirrorMap_apply]
  exact Finset.sum_lt_sum
    (fun r _ => sq_sub_mirrorCoord1D_le hk (hy r) ⟨(ha r).1.le, (ha r).2.le⟩)
    ⟨r₀, Finset.mem_univ r₀, sq_sub_mirrorCoord1D_lt hk (hy r₀) hr₀ (ha r₀)⟩

lemma measurableSet_mirrorCube {m k : ℕ} (α : Fin m → Fin k) :
    MeasurableSet (mirrorCube α) := by
  have heq : mirrorCube α =
      ⋂ r : Fin m, (fun y : EuclideanSpace ℝ (Fin m) => y r) ⁻¹'
        Icc (((α r : ℕ) : ℝ) / (k : ℝ)) ((((α r : ℕ) : ℝ) + 1) / (k : ℝ)) := by
    ext y; simp [mirrorCube]
  rw [heq]
  exact MeasurableSet.iInter fun r =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ r).measurable

lemma pairwise_aedisjoint_mirrorCube {m k : ℕ} (hk : 1 ≤ k) :
    Pairwise (Function.onFun (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (mirrorCube (k := k))) := by
  intro α β hne
  have hcoord : ∃ r : Fin m, α r ≠ β r := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨r, hr⟩ := hcoord
  have hr_ne : (α r : ℕ) ≠ (β r : ℕ) := fun h => hr (Fin.ext h)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  -- The intersection lies in a single coordinate hyperplane `{y | y r = c}` (or is empty).
  let c : ℝ := if (α r : ℕ) < (β r : ℕ) then (((α r : ℕ) : ℝ) + 1) / (k : ℝ)
    else ((α r : ℕ) : ℝ) / (k : ℝ)
  have hsub : mirrorCube α ∩ mirrorCube β ⊆ {y : EuclideanSpace ℝ (Fin m) | y r = c} := by
    rintro y ⟨hyα, hyβ⟩
    change y r = c
    dsimp only [c]
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have h1 : (((α r : ℕ) : ℝ) + 1) / (k : ℝ) ≤ ((β r : ℕ) : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hk_pos.le
      exact le_antisymm (hyα r).2 (h1.trans (hyβ r).1)
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have h1 : (((β r : ℕ) : ℝ) + 1) / (k : ℝ) ≤ ((α r : ℕ) : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hk_pos.le
      exact le_antisymm ((hyβ r).2.trans h1) (hyα r).1
  have hnull : volume {y : EuclideanSpace ℝ (Fin m) | y r = c} = 0 := by
    have hpre : {y : EuclideanSpace ℝ (Fin m) | y r = c} =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹' {x : Fin m → ℝ | x r = c} := rfl
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      (isClosed_eq (continuous_apply r) continuous_const).measurableSet.nullMeasurableSet]
    let H : AffineSubspace ℝ (Fin m → ℝ) :=
      { carrier := {x : Fin m → ℝ | x r = c}
        smul_vsub_vadd_mem' := fun s p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          change s * (p₁ r - p₂ r) + p₃ r = c
          change p₁ r = c at hp₁; change p₂ r = c at hp₂; change p₃ r = c at hp₃
          rw [hp₁, hp₂, hp₃]; ring }
    have hH_ne : H ≠ ⊤ := fun htop => by
      have hmem : (fun _ : Fin m => c + 1) ∈ H := htop ▸ AffineSubspace.mem_top _ _ _
      change c + 1 = c at hmem; linarith
    exact Measure.addHaar_affineSubspace volume H hH_ne
  exact measure_mono_null hsub hnull

/-- Lebesgue volume of the image of a set under an affine equivalence on `ℝ^m`. -/
private lemma volume_image_affineEquiv {m : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    volume (Ψ '' A) =
      ENNReal.ofReal |LinearMap.det (Ψ.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| *
        volume A := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Ψ.linear.toLinearMap
  have hshift : Ψ '' A = (fun z => Ψ 0 + z) '' (L '' A) := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨L y, ⟨y, hy, rfl⟩, ?_⟩
      have h := Ψ.map_vadd (0 : EuclideanSpace ℝ (Fin m)) y
      simpa [L, vadd_eq_add, add_comm] using h.symm
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      have h := Ψ.map_vadd (0 : EuclideanSpace ℝ (Fin m)) y
      simpa [L, vadd_eq_add, add_comm] using h
  have htrans : (fun z => Ψ 0 + z) '' (L '' A) = (fun z => -Ψ 0 + z) ⁻¹' (L '' A) := by
    ext z; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, neg_add_cancel_left],
      fun hz => ⟨-Ψ 0 + z, hz, add_neg_cancel_left _ _⟩⟩
  rw [hshift, htrans, measure_preimage_add, Measure.addHaar_image_linearMap]

/-- Change of variables for integrating over a mirrored subcube `mirrorCube α`. -/
theorem setIntegral_mirrorCube {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ y in mirrorCube α, f y =
      ((k : ℝ)⁻¹ ^ m) * ∫ x in unitCube m, f (mirrorMap hk α x) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Φ := mirrorMap hk α
  have hdet : |LinearMap.det (Φ.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| = (k : ℝ)⁻¹ ^ m := by
    let b := EuclideanSpace.basisFun (Fin m) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hlin : ∀ (x : EuclideanSpace ℝ (Fin m)) (r : Fin m),
        (Φ.linear x) r = ((if (α r : ℕ) % 2 = 0 then (1 : ℝ) else -1) / (k : ℝ)) * x r :=
      fun x r => by
        have h := Φ.map_vadd (0 : EuclideanSpace ℝ (Fin m)) x
        have hr := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z r) h
        dsimp only [Φ] at hr ⊢
        simp only [vadd_eq_add, add_zero, PiLp.add_apply, PiLp.zero_apply,
          mirrorMap_apply, mirrorCoord1D] at hr
        by_cases hmod : (α r : ℕ) % 2 = 0 <;>
          simp only [hmod, ↓reduceIte] at hr ⊢ <;>
          field_simp [hk_pos.ne'] at hr ⊢ <;> linarith
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis
        (Φ.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) =
        Matrix.diagonal fun r : Fin m =>
          (if (α r : ℕ) % 2 = 0 then (1 : ℝ) else -1) / (k : ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, Matrix.diagonal_apply]
      change (Φ.linear (b j)) i = _
      rw [hlin]
      by_cases hij : i = j
      · subst hij; simp [b, EuclideanSpace.basisFun_apply]
      · simp [b, EuclideanSpace.basisFun_apply, hij]
    rw [hdiag, Matrix.det_diagonal, Finset.abs_prod]
    have hterm : ∀ r : Fin m,
        |(if (α r : ℕ) % 2 = 0 then (1 : ℝ) else -1) / (k : ℝ)| = (k : ℝ)⁻¹ := fun r => by
      rw [abs_div, abs_of_pos hk_pos]
      split_ifs <;> simp [one_div]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_inv : |LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| =
      (k : ℝ) ^ m := by
    have hmul : LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) *
        LinearMap.det (Φ.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) = 1 := by
      rw [← LinearMap.det_comp]
      have hid : (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _).comp
          (Φ.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) = LinearMap.id :=
        LinearMap.ext fun x => Φ.linear.symm_apply_apply x
      rw [hid, LinearMap.det_id]
    have habs : |LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| *
        (k : ℝ)⁻¹ ^ m = 1 := by
      rw [← hdet, ← abs_mul, hmul, abs_one]
    calc
      |LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)|
        = |LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| *
            ((k : ℝ)⁻¹ ^ m * (k : ℝ) ^ m) := by
            rw [← mul_pow, inv_mul_cancel₀ hk_pos.ne', one_pow, mul_one]
      _ = (|LinearMap.det (Φ.symm.linear : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)| *
            (k : ℝ)⁻¹ ^ m) * (k : ℝ) ^ m := by ring
      _ = (k : ℝ) ^ m := by rw [habs, one_mul]
  have hmap : Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin m))) =
      ENNReal.ofReal ((k : ℝ) ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    ext A hA
    have hpre : Φ ⁻¹' A = Φ.symm '' A := (Equiv.image_symm_eq_preimage Φ.toEquiv A).symm
    rw [Measure.map_apply (AffineEquiv.continuous_of_finiteDimensional Φ).measurable hA,
      smul_apply, smul_eq_mul, hpre, volume_image_affineEquiv Φ.symm A, hdet_inv]
  let Φe : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    Φ.toContinuousAffineEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving Φe
      (ENNReal.ofReal ((k : ℝ)⁻¹ ^ m) • (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨Φe.measurable, ?_⟩
    rw [Measure.map_smul _ Φe.measurable.aemeasurable,
      show Measure.map (Φe : EuclideanSpace ℝ (Fin m) → _) volume =
        Measure.map Φ volume from rfl, hmap, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hk_pos.le) m),
      ← mul_pow, inv_mul_cancel₀ hk_pos.ne', one_pow, ENNReal.ofReal_one, one_smul]
  have hpre_cube : Φe ⁻¹' mirrorCube α = unitCube m := by
    rw [← mirrorMap_image_unitCube hk α]
    exact Set.preimage_image_eq _ Φ.injective
  have hset := hmp.setIntegral_preimage_emb Φe.measurableEmbedding f (mirrorCube α)
  rw [hpre_cube, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hk_pos.le) m), smul_eq_mul] at hset
  exact hset.symm

/-- Integral over `unitCube m` splits into the sum of integrals over the `k^m` subcubes
`mirrorCube α`. -/
lemma setIntegral_unitCube_eq_sum_mirrorCube {m k : ℕ} (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : IntegrableOn f (unitCube m)) :
    ∫ y in unitCube m, f y = ∑ α : Fin m → Fin k, ∫ y in mirrorCube α, f y := by
  rw [← iUnion_mirrorCube hk]
  have hfi : IntegrableOn f (⋃ α : Fin m → Fin k, mirrorCube α) := by
    rwa [iUnion_mirrorCube hk]
  rw [integral_iUnion_ae (fun α => (measurableSet_mirrorCube α).nullMeasurableSet)
    (pairwise_aedisjoint_mirrorCube hk) hfi, tsum_fintype]

end MirroredSubdivision

/-! ### 3. Gruber's Local Delone Limit (`gruber_local`) -/

section GruberLocal

/-- The finite Delone paraboloid approximation error on `[0, 1]^m`:
$$e_N^{\mathrm{del}}([0,1]^m)
  = \inf \Bigl\{ \int_{[0,1]^m} (\mathcal{I}_{\mathcal{T}} q - q)\,dx :
    \mathcal{T} \text{ conformingly triangulates } [0,1]^m,\;
    \#\mathcal{T}^{(0)} \le N \Bigr\}.$$ -/
@[expose]
noncomputable def delErr (m N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : Finset (Finset (EuclideanSpace ℝ (Fin m))))
    (_ : IsConformingTriangulation (unitCube m) T)
    (_ : (triangVertices T).card ≤ N),
    ENNReal.ofReal (∫ x in unitCube m, triangInterpGap T x)

/-- The asymptotic Delone constant `del_m = lim_{N → ∞} N^{2/m} e_N^{del}([0, 1]^m)`. -/
@[expose]
noncomputable def delConst (m : ℕ) : ℝ :=
  (limUnder atTop fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N).toReal

lemma delErr_antitone (m : ℕ) : Antitone (delErr m) := by
  intro N₁ N₂ hN
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun hcard => ?_
  exact iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le (hcard.trans hN) le_rfl))

lemma delErr_ne_top_pow_two (m : ℕ) : delErr m (2 ^ m) ≠ ⊤ := by
  have hint :
      (interior (convexHull ℝ (cubeCorners m : Set (EuclideanSpace ℝ (Fin m))))).Nonempty := by
    rw [convexHull_cubeCorners]; exact interior_unitCube_nonempty m
  obtain ⟨T, hT, hV⟩ := exists_conforming_triangulation_convexHull hint
  rw [convexHull_cubeCorners] at hT
  have hcard : (triangVertices T).card ≤ 2 ^ m :=
    (Finset.card_le_card hV).trans (card_cubeCorners_le m)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le hcard le_rfl)))

/-- `interpGap` scales by `k^{-2}` under `mirrorMap hk α`. -/
private lemma interpGap_image_mirrorMap {m k : ℕ} (hk : 1 ≤ k) (α : Fin m → Fin k)
    {σ : Finset (EuclideanSpace ℝ (Fin m))} (hcard : σ.card = m + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin m)))
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))) :
    let σ' : Finset (EuclideanSpace ℝ (Fin m)) := by classical exact σ.image (mirrorMap hk α)
    interpGap σ' (mirrorMap hk α x) = ((k : ℝ)⁻¹ ^ 2) * interpGap σ x := by
  classical
  intro σ'
  let Φ := mirrorMap hk α
  have hcard' : σ'.card = m + 1 := (Finset.card_image_of_injective σ Φ.injective).trans hcard
  have hσ' : AffineIndependent ℝ ((↑) : σ' → EuclideanSpace ℝ (Fin m)) := by
    let e_v : σ ≃ σ' :=
      { toFun := fun v => ⟨Φ v.val, Finset.mem_image_of_mem Φ v.property⟩
        invFun := fun w => ⟨Φ.symm w.val, by
          rcases Finset.mem_image.mp w.property with ⟨v, hv, hvw⟩
          rwa [← hvw, Φ.symm_apply_apply]⟩
        left_inv := fun v => Subtype.ext (Φ.symm_apply_apply v.val)
        right_inv := fun w => Subtype.ext (Φ.apply_symm_apply w.val) }
    have hcomp : AffineIndependent ℝ (fun v : σ => Φ (v : EuclideanSpace ℝ (Fin m))) :=
      (AffineMap.affineIndependent_iff Φ.toAffineMap Φ.injective).mpr hσ
    have heq : ((↑) : σ' → EuclideanSpace ℝ (Fin m)) =
        (fun v : σ => Φ (v : EuclideanSpace ℝ (Fin m))) ∘ e_v.symm := by
      funext w
      exact (Φ.apply_symm_apply w.val).symm
    rw [heq]
    exact hcomp.comp_embedding e_v.symm.toEmbedding
  -- Use barycentric coordinates on `σ` and push forward by `Φ`.
  set v : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun i => (simplexEnum σ hcard i : _)
  have hx' : x ∈ simplexBaryMap v '' solidSimplex m := by
    rw [image_solidSimplex_simplexBaryMap, range_simplexEnum]; exact hx
  rcases hx' with ⟨y, _, rfl⟩
  have hnd' : IsNondegSimplex σ' :=
    isNondegSimplex_of_card (by rw [finrank_euclideanSpace_fin]; exact hcard') hσ'
  let v' : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun i => Φ (v i)
  have hv'_mem : ∀ i,
    v' i ∈ σ' := fun i => Finset.mem_image_of_mem Φ (simplexEnum σ hcard i).property
  have hv'_inj : Function.Injective v' := fun i j hij =>
    (simplexEnum σ hcard).injective (Subtype.ext (Φ.injective hij))
  let e' : Fin (m + 1) ≃ σ' :=
    Equiv.ofBijective (fun i => ⟨v' i, hv'_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => hv'_inj (congrArg Subtype.val h), by simp [hcard']⟩)
  set B' := hnd'.basis
  set w' : σ' → ℝ := fun s => baryCoords m y (e'.symm s)
  have hw' : ∑ s : σ', w' s = 1 := by
    rw [← sum_baryCoords m y]
    exact (e'.sum_comp (fun s => baryCoords m y (e'.symm s))).symm.trans (by simp)
  have hΦ_apply : ∀ z : EuclideanSpace ℝ (Fin m), Φ z = Φ 0 + Φ.linear z := fun z => by
    have h := Φ.map_vadd (0 : EuclideanSpace ℝ (Fin m)) z
    simpa [vadd_eq_add, add_comm] using h
  have hΦ_bary : Φ (simplexBaryMap v y) = simplexBaryMap v' y := by
    dsimp only [simplexBaryMap, v']
    rw [hΦ_apply, map_sum]
    simp_rw [map_smul]
    calc
      Φ 0 + ∑ i : Fin (m + 1), baryCoords m y i • Φ.linear (v i)
        = (∑ i : Fin (m + 1), baryCoords m y i) • Φ 0 +
            ∑ i : Fin (m + 1), baryCoords m y i • Φ.linear (v i) := by
            rw [sum_baryCoords, one_smul]
      _ = ∑ i : Fin (m + 1), baryCoords m y i • Φ 0 +
            ∑ i : Fin (m + 1), baryCoords m y i • Φ.linear (v i) := by
            rw [Finset.sum_smul]
      _ = ∑ i : Fin (m + 1), baryCoords m y i • (Φ 0 + Φ.linear (v i)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm
      _ = ∑ i : Fin (m + 1), baryCoords m y i • Φ (v i) := by
            exact Finset.sum_congr rfl fun i _ => by rw [← hΦ_apply]
  have hΦ_comb : Φ (simplexBaryMap v y) = Finset.univ.affineCombination ℝ B' w' := by
    rw [hΦ_bary, Finset.affineCombination_eq_linear_combination _ _ _ hw', simplexBaryMap,
      ← e'.sum_comp (fun s => w' s • B' s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w', Equiv.symm_apply_apply]
    rfl
  have hcoord' : ∀ s : σ', B'.coord s (Φ (simplexBaryMap v y)) = w' s := fun s => by
    rw [hΦ_comb]; exact B'.coord_apply_combination_of_mem (Finset.mem_univ s) hw'
  have hgap' : interpGap σ' (Φ (simplexBaryMap v y)) = simplexQuadGap v' (baryCoords m y) := by
    rw [interpGap]; simp only [hnd', ↓reduceDIte]
    simp_rw [show hnd'.basis = B' from rfl, hcoord']
    rw [simplexQuadGap, ← e'.sum_comp (fun s => w' s * ‖(s : EuclideanSpace ℝ (Fin m))‖ ^ 2),
      hΦ_bary]
    simp [w', e', simplexBaryMap]
  rw [hgap', interpGap_simplexBaryMap finrank_euclideanSpace_fin hcard hσ y,
    simplexQuadGap_eq_half_sum_sq v' (sum_baryCoords m y),
    simplexQuadGap_eq_half_sum_sq v (sum_baryCoords m y)]
  have hterm : ∀ i j : Fin (m + 1),
      baryCoords m y i * baryCoords m y j * ‖v' i - v' j‖ ^ 2 =
        ((k : ℝ)⁻¹ ^ 2) * (baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2) := fun i j => by
    dsimp only [v']; rw [norm_mirrorMap_sub_sq hk α]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Submultiplicativity of `delErr` via mirrored `k`-subdivisions:
`(k : ℝ≥0∞) ^ 2 * delErr m (n * k ^ m) ≤ delErr m n`. -/
theorem delErr_submul {m n k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ≥0∞) ^ 2) * delErr m (n * k ^ m) ≤ delErr m n := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun hcard => ?_
  let T' : Finset (Finset (EuclideanSpace ℝ (Fin m))) :=
    Finset.univ.biUnion fun α : Fin m → Fin k => T.image fun σ => σ.image (mirrorMap hk α)
  -- Verify `T'` is a conforming triangulation of `unitCube m`.
  have hT'_card : ∀ τ ∈ T', τ.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨α, _, hτα⟩
    rcases Finset.mem_image.mp hτα with ⟨σ, hσ, rfl⟩
    rw [Finset.card_image_of_injective _ (mirrorMap hk α).injective]
    exact hT.card_eq σ hσ
  have hT'_ind : ∀ τ ∈ T', AffineIndependent ℝ ((↑) : τ → EuclideanSpace ℝ (Fin m)) := by
    intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨α, _, hτα⟩
    rcases Finset.mem_image.mp hτα with ⟨σ, hσ, rfl⟩
    let Φ := mirrorMap hk α
    let σ' := σ.image Φ
    let e_v : σ ≃ σ' :=
      { toFun := fun v => ⟨Φ v.val, Finset.mem_image_of_mem Φ v.property⟩
        invFun := fun w => ⟨Φ.symm w.val, by
          rcases Finset.mem_image.mp w.property with ⟨v, hv, hvw⟩
          rwa [← hvw, Φ.symm_apply_apply]⟩
        left_inv := fun v => Subtype.ext (Φ.symm_apply_apply v.val)
        right_inv := fun w => Subtype.ext (Φ.apply_symm_apply w.val) }
    have hcomp : AffineIndependent ℝ (fun v : σ => Φ (v : EuclideanSpace ℝ (Fin m))) :=
      (AffineMap.affineIndependent_iff Φ.toAffineMap Φ.injective).mpr (hT.affineIndependent σ hσ)
    have heq : ((↑) : σ' → EuclideanSpace ℝ (Fin m)) =
        (fun v : σ => Φ (v : EuclideanSpace ℝ (Fin m))) ∘ e_v.symm := by
      funext w
      exact (Φ.apply_symm_apply w.val).symm
    change AffineIndependent ℝ ((↑) : σ' → EuclideanSpace ℝ (Fin m))
    rw [heq]
    exact hcomp.comp_embedding e_v.symm.toEmbedding
  have hT'_cov : (⋃ τ ∈ T', convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin m)))) = unitCube m := by
    rw [← iUnion_mirrorCube hk]
    ext y
    simp only [T', mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨α, σ, hσ, rfl⟩, hy⟩
      refine ⟨α, ?_⟩
      rw [Finset.coe_image, ← mirrorMap_image_convexHull hk α] at hy
      rw [← mirrorMap_image_unitCube hk α]
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hT.convexHull_subset hσ hx, rfl⟩
    · rintro ⟨α, hy⟩
      rw [← mirrorMap_image_unitCube hk α] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [← hT.iUnion_eq] at hx
      rcases mem_iUnion₂.mp hx with ⟨σ, hσ, hxσ⟩
      refine ⟨σ.image (mirrorMap hk α), ⟨α, σ, hσ, rfl⟩, ?_⟩
      rw [Finset.coe_image, ← mirrorMap_image_convexHull hk α]
      exact ⟨x, hxσ, rfl⟩
  have hT'_inter : ∀ τ₁ ∈ T', ∀ τ₂ ∈ T',
      convexHull ℝ (τ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
          convexHull ℝ (τ₂ : Set (EuclideanSpace ℝ (Fin m))) =
        convexHull ℝ ((τ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
          (τ₂ : Set (EuclideanSpace ℝ (Fin m)))) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    rcases Finset.mem_biUnion.mp hτ₁ with ⟨α, _, hτ₁α⟩
    rcases Finset.mem_image.mp hτ₁α with ⟨σ₁, hσ₁, rfl⟩
    rcases Finset.mem_biUnion.mp hτ₂ with ⟨β, _, hτ₂β⟩
    rcases Finset.mem_image.mp hτ₂β with ⟨σ₂, hσ₂, rfl⟩
    let Φα := mirrorMap hk α
    let Φβ := mirrorMap hk β
    set F : Set (EuclideanSpace ℝ (Fin m)) := mirrorCube α ∩ mirrorCube β
    set F₀ : Set (EuclideanSpace ℝ (Fin m)) := Φα.symm '' F
    have hF₀_ext : IsExtreme ℝ (unitCube m) F₀ := isExtreme_preimage_mirrorCube_inter hk α β
    have hF₀_conv : Convex ℝ F₀ := by
      have hconv_cube : ∀ γ : Fin m → Fin k, Convex ℝ (mirrorCube γ) := fun γ => by
        rw [← mirrorMap_image_unitCube hk γ]
        exact (convex_unitCube m).affine_image (mirrorMap hk γ).toAffineMap
      exact ((hconv_cube α).inter (hconv_cube β)).affine_image Φα.symm.toAffineMap
    have hpre_eq : Φα.symm '' (convexHull ℝ ((σ₁.image Φα : Finset _) : Set _) ∩
        convexHull ℝ ((σ₂.image Φβ : Finset _) : Set _)) =
        (convexHull ℝ (σ₁ : Set _) ∩ convexHull ℝ (σ₂ : Set _)) ∩ F₀ := by
      rw [Finset.coe_image, Finset.coe_image, ← mirrorMap_image_convexHull hk α,
        ← mirrorMap_image_convexHull hk β]
      ext x
      simp only [mem_image, mem_inter_iff]
      constructor
      · rintro ⟨y, ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂y⟩⟩, hxy⟩
        have hyα : Φα x₁ ∈ mirrorCube α := by
          rw [← mirrorMap_image_unitCube hk α]; exact ⟨x₁, hT.convexHull_subset hσ₁ hx₁, rfl⟩
        have hyβ : Φα x₁ ∈ mirrorCube β := by
          rw [← hx₂y, ← mirrorMap_image_unitCube hk β]
          exact ⟨x₂, hT.convexHull_subset hσ₂ hx₂, rfl⟩
        have hx_eq₁ : x = x₁ := by rw [← hxy, Φα.symm_apply_apply]
        have hx_eq₂ : x = x₂ := by
          rw [← hxy, mirrorMap_symm_eq_on_inter hk hyα hyβ, ← hx₂y, Φβ.symm_apply_apply]
        exact ⟨⟨hx_eq₁ ▸ hx₁, hx_eq₂ ▸ hx₂⟩, ⟨Φα x₁, ⟨hyα, hyβ⟩, hxy⟩⟩
      · rintro ⟨⟨hx₁, hx₂⟩, ⟨y, ⟨hyα, hyβ⟩, rfl⟩⟩
        have hΦα_y : Φα (Φα.symm y) = y := Φα.apply_symm_apply y
        have hΦβ_y : Φβ (Φα.symm y) = y := by
          rw [mirrorMap_symm_eq_on_inter hk hyα hyβ, Φβ.apply_symm_apply]
        exact ⟨y, ⟨⟨Φα.symm y, hx₁, hΦα_y⟩, ⟨Φα.symm y, hx₂, hΦβ_y⟩⟩, rfl⟩
    have hpre_verts : Φα.symm '' (((σ₁.image Φα : Finset _) : Set _) ∩
        ((σ₂.image Φβ : Finset _) : Set _)) = ((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩ F₀ := by
      ext x
      simp only [mem_image, mem_inter_iff, Finset.coe_image]
      constructor
      · rintro ⟨y, ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hv₂y⟩⟩, hxy⟩
        have hyα : Φα v₁ ∈ mirrorCube α := by
          rw [← mirrorMap_image_unitCube hk α]
          exact ⟨v₁, hT.convexHull_subset hσ₁ (subset_convexHull ℝ _ hv₁), rfl⟩
        have hyβ : Φα v₁ ∈ mirrorCube β := by
          rw [← hv₂y, ← mirrorMap_image_unitCube hk β]
          exact ⟨v₂, hT.convexHull_subset hσ₂ (subset_convexHull ℝ _ hv₂), rfl⟩
        have hx_eq₁ : x = v₁ := by rw [← hxy, Φα.symm_apply_apply]
        have hx_eq₂ : x = v₂ := by
          rw [← hxy, mirrorMap_symm_eq_on_inter hk hyα hyβ, ← hv₂y, Φβ.symm_apply_apply]
        exact ⟨⟨hx_eq₁ ▸ hv₁, hx_eq₂ ▸ hv₂⟩, ⟨Φα v₁, ⟨hyα, hyβ⟩, hxy⟩⟩
      · rintro ⟨⟨hv₁, hv₂⟩, ⟨y, ⟨hyα, hyβ⟩, rfl⟩⟩
        have hΦα_y : Φα (Φα.symm y) = y := Φα.apply_symm_apply y
        have hΦβ_y : Φβ (Φα.symm y) = y := by
          rw [mirrorMap_symm_eq_on_inter hk hyα hyβ, Φβ.apply_symm_apply]
        exact ⟨y, ⟨⟨Φα.symm y, hv₁, hΦα_y⟩, ⟨Φα.symm y, hv₂, hΦβ_y⟩⟩, rfl⟩
    have hch_ext : IsExtreme ℝ (convexHull ℝ ((σ₁ : Set _) ∩ (σ₂ : Set _)))
        (convexHull ℝ ((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩ F₀) := by
      refine ⟨inter_subset_left, ?_⟩
      rintro a ha b hb z ⟨_, hzF⟩ hopen
      have haI : a ∈ unitCube m := hT.convexHull_subset hσ₁
        (convexHull_mono inter_subset_left ha)
      have hbI : b ∈ unitCube m := hT.convexHull_subset hσ₁
        (convexHull_mono inter_subset_left hb)
      exact ⟨ha, hF₀_ext.left_mem_of_mem_openSegment haI hbI hzF hopen⟩
    have hmid : (convexHull ℝ (σ₁ : Set _) ∩ convexHull ℝ (σ₂ : Set _)) ∩ F₀ =
        convexHull ℝ (((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩ F₀) := by
      rw [hT.inter_eq σ₁ hσ₁ σ₂ hσ₂]
      have h1 := (convexHull_inter_eq_of_isExtreme hch_ext
        ((convex_convexHull ℝ _).inter hF₀_conv)).symm
      have h2 : ((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩
          (convexHull ℝ ((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩ F₀) =
          ((σ₁ : Set _) ∩ (σ₂ : Set _)) ∩ F₀ := by
        ext z
        exact ⟨fun ⟨hz, _, hzF⟩ => ⟨hz, hzF⟩,
          fun ⟨hz, hzF⟩ => ⟨hz, subset_convexHull ℝ _ hz, hzF⟩⟩
      rwa [h2] at h1
    have hfinal := congrArg (Φα '' ·) (hpre_eq.trans (hmid.trans (by rw [← hpre_verts])))
    rw [mirrorMap_image_convexHull hk α] at hfinal
    dsimp only [Φα] at hfinal
    simp only [image_image, (mirrorMap hk α).apply_symm_apply, image_id'] at hfinal
    exact hfinal
  have hT' : IsConformingTriangulation (unitCube m) T' :=
    ⟨hT'_card, hT'_ind, hT'_cov, hT'_inter⟩
  -- Vertex count bound: `#triangVertices T' ≤ n * k^m`.
  have hT'_verts : (triangVertices T').card ≤ n * k ^ m := by
    have hsub : triangVertices T' ⊆
        Finset.univ.biUnion fun α : Fin m → Fin k => (triangVertices T).image (mirrorMap hk α) := by
      intro v hv
      rcases mem_triangVertices.mp hv with ⟨τ, hτ, hvτ⟩
      rcases Finset.mem_biUnion.mp hτ with ⟨α, _, hτα⟩
      rcases Finset.mem_image.mp hτα with ⟨σ, hσ, rfl⟩
      rcases Finset.mem_image.mp hvτ with ⟨u, hu, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_image_of_mem _ (subset_triangVertices hσ hu)⟩
    calc
      (triangVertices T').card
        ≤ (Finset.univ.biUnion fun α : Fin m → Fin k =>
            (triangVertices T).image (mirrorMap hk α)).card := Finset.card_le_card hsub
      _ ≤ ∑ α : Fin m → Fin k, ((triangVertices T).image (mirrorMap hk α)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _α : Fin m → Fin k, (triangVertices T).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = k ^ m * (triangVertices T).card := by simp
      _ ≤ k ^ m * n := Nat.mul_le_mul_left _ hcard
      _ = n * k ^ m := Nat.mul_comm _ _
  -- Error scaling: `∫_I triangInterpGap T' = k^{-2} * ∫_I triangInterpGap T`.
  have hint_T' : ∫ y in unitCube m, triangInterpGap T' y =
      ((k : ℝ)⁻¹ ^ 2) * ∫ x in unitCube m, triangInterpGap T x := by
    have hsub_int : ∀ α : Fin m → Fin k,
        ∫ y in mirrorCube α, triangInterpGap T' y =
          ((k : ℝ)⁻¹ ^ m) * (((k : ℝ)⁻¹ ^ 2) * ∫ x in unitCube m, triangInterpGap T x) := by
      intro α
      rw [setIntegral_mirrorCube hk α]
      congr 1
      -- Split `unitCube m` into simplices `σ ∈ T`.
      have hae_σ : ∀ σ ∈ T,
          (fun x => triangInterpGap T' (mirrorMap hk α x)) =ᵐ[volume.restrict
            (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m))))]
          (fun x => ((k : ℝ)⁻¹ ^ 2) * interpGap σ x) := by
        intro σ hσ
        let σ' := σ.image (mirrorMap hk α)
        have hσ'T' : σ' ∈ T' :=
          Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finset.mem_image_of_mem _ hσ⟩
        have hnull' : volume {y | y ∈ convexHull ℝ (σ' : Set _) ∧
            triangInterpGap T' y ≠ interpGap σ' y} = 0 := by
          have hae := hT'.triangInterpGap_ae_eq hσ'T'
          rw [ae_iff] at hae
          convert hae using 2; ext y; simp
        -- Pull back the null set by the affine equivalence `mirrorMap hk α`.
        have hnull_pre : volume ((mirrorMap hk α) ⁻¹'
            {y | y ∈ convexHull ℝ (σ' : Set _) ∧ triangInterpGap T' y ≠ interpGap σ' y}) = 0 := by
          have hpre : (mirrorMap hk α) ⁻¹'
              {y | y ∈ convexHull ℝ (σ' : Set _) ∧ triangInterpGap T' y ≠ interpGap σ' y} =
              (mirrorMap hk α).symm ''
                {y | y ∈ convexHull ℝ (σ' : Set _) ∧ triangInterpGap T' y ≠ interpGap σ' y} :=
            (Equiv.image_symm_eq_preimage (mirrorMap hk α).toEquiv _).symm
          rw [hpre, volume_image_affineEquiv (mirrorMap hk α).symm, hnull', mul_zero]
        change ∀ᵐ x ∂volume.restrict (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))), _
        rw [ae_restrict_iff' (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet]
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull_pre] with x hxnot hxσ
        have hxσ' : mirrorMap hk α x ∈ convexHull ℝ (σ' : Set _) := by
          dsimp only [σ']
          rw [Finset.coe_image, ← mirrorMap_image_convexHull hk α]
          exact ⟨x, hxσ, rfl⟩
        have heq1 : triangInterpGap T' (mirrorMap hk α x) = interpGap σ' (mirrorMap hk α x) := by
          by_contra hne
          exact hxnot ⟨hxσ', hne⟩
        rw [heq1]
        exact interpGap_image_mirrorMap hk α
          (by simpa [finrank_euclideanSpace_fin] using hT.card_eq σ hσ)
          (hT.affineIndependent σ hσ) hxσ
      rw [hT.setIntegral_eq_sum fun σ hσ =>
          (((continuous_interpGap σ).continuousOn.integrableOn_compact
            (σ.finite_toSet.isCompact_convexHull ℝ)).const_mul _).congr (hae_σ σ hσ).symm,
        hT.setIntegral_triangInterpGap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [integral_congr_ae (hae_σ σ hσ), integral_const_mul]
    have hint_all : IntegrableOn (triangInterpGap T') (unitCube m) := by
      rw [← hT'.iUnion_eq]
      have hcov : (⋃ τ ∈ T', convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin m)))) =
          ⋃ τ : T', convexHull ℝ (τ.val : Set (EuclideanSpace ℝ (Fin m))) := by ext x; simp
      rw [hcov]
      refine integrableOn_finite_iUnion.mpr fun τ => ?_
      have hae : triangInterpGap T' =ᵐ[volume.restrict (convexHull ℝ (τ.val : Set _))]
          interpGap τ.val :=
        (ae_restrict_iff'
          (τ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet).mpr
          (hT'.triangInterpGap_ae_eq τ.property)
      exact ((continuous_interpGap τ.val).continuousOn.integrableOn_compact
        (τ.val.finite_toSet.isCompact_convexHull ℝ)).congr_fun_ae hae.symm
    rw [setIntegral_unitCube_eq_sum_mirrorCube hk hint_all]
    simp_rw [hsub_int, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hmul : (k : ℝ) ^ m * (k : ℝ)⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hk_pos.ne', one_pow]
    calc
      (k : ℝ) ^ m * ((k : ℝ)⁻¹ ^ m * ((k : ℝ)⁻¹ ^ 2 * ∫ x in unitCube m, triangInterpGap T x))
        = ((k : ℝ) ^ m * (k : ℝ)⁻¹ ^ m) *
            ((k : ℝ)⁻¹ ^ 2 * ∫ x in unitCube m, triangInterpGap T x) := by ring
      _ = (k : ℝ)⁻¹ ^ 2 * ∫ x in unitCube m, triangInterpGap T x := by rw [hmul, one_mul]
  have hle : delErr m (n * k ^ m) ≤ ENNReal.ofReal (∫ y in unitCube m, triangInterpGap T' y) :=
    iInf_le_of_le T' (iInf_le_of_le hT' (iInf_le_of_le hT'_verts le_rfl))
  calc
    ((k : ℝ≥0∞) ^ 2) * delErr m (n * k ^ m)
      ≤ ((k : ℝ≥0∞) ^ 2) * ENNReal.ofReal (∫ y in unitCube m, triangInterpGap T' y) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal ((k : ℝ) ^ 2) *
          ENNReal.ofReal (((k : ℝ)⁻¹ ^ 2) * ∫ x in unitCube m, triangInterpGap T x) := by
        rw [hint_T', ENNReal.ofReal_pow hk_pos.le, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (((k : ℝ) ^ 2) * (((k : ℝ)⁻¹ ^ 2) *
          ∫ x in unitCube m, triangInterpGap T x)) :=
        (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ x in unitCube m, triangInterpGap T x) := by
        congr 1; field_simp [hk_pos.ne']

/-- **Gruber's Local Delone Limit (`gruber_local`, Gruber 1993):**
For every `m ≥ 1`, the limit `del_m = lim_{N → ∞} N^{2/m} e_N^{del}([0, 1]^m)` exists and is
finite in `[0, ∞)`. -/
theorem tendsto_delErr {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N) atTop
        (𝓝 (ENNReal.ofReal L)) :=
  tendsto_rpow_mul_of_antitone_submul hm (delErr_antitone m)
    ⟨2 ^ m, Nat.one_le_two_pow, delErr_ne_top_pow_two m⟩
    fun _ _ _ hk => delErr_submul hk

end GruberLocal

/-! ### 4. Laguerre–Delone Problem and Interior-Site Limit -/

section LudwigLocalInterior

/-- The finite Laguerre–Delone paraboloid approximation error on `[0, 1]^m`:
$$e_N^{\mathrm{ldel}}([0,1]^m)
  = \inf \Bigl\{ \int_{[0,1]^m} |h(x) - \|x\|^2|\,dx :
    h = \max_j (\langle p_j, \cdot\rangle + b_j),\; \#\mathrm{Vert}_{[0,1]^m}(h) \le N \Bigr\}.$$ -/
@[expose]
noncomputable def ldelErr (m N : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : (laguerreVertices (cubeHalfspaces m) p b).card ≤ N),
    ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|)

/-- Interior-site restriction of `ldelErr`, requiring all Laguerre sites `a_j = p_j / 2` to lie
in the open unit cube `(0, 1)^m` (equivalently `p_j r ∈ (0, 2)` for all `j, r`). -/
@[expose]
noncomputable def ldelErrInterior (m N : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : ∀ j r, p j r ∈ Ioo (0 : ℝ) 2)
    (_ : (laguerreVertices (cubeHalfspaces m) p b).card ≤ N),
    ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|)

/-- The asymptotic Laguerre–Delone constant `ldel_m = lim_{N → ∞} N^{2/m} e_N^{ldel}([0, 1]^m)`. -/
@[expose]
noncomputable def ldelConst (m : ℕ) : ℝ :=
  (limUnder atTop fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N).toReal

lemma ldelErr_antitone (m : ℕ) : Antitone (ldelErr m) := by
  intro N₁ N₂ hN
  refine le_iInf fun n => le_iInf fun p => le_iInf fun b => le_iInf fun hcard => ?_
  exact iInf_le_of_le n (iInf_le_of_le p (iInf_le_of_le b (iInf_le_of_le (hcard.trans hN) le_rfl)))

lemma ldelErrInterior_antitone (m : ℕ) : Antitone (ldelErrInterior m) := by
  intro N₁ N₂ hN
  refine le_iInf fun n => le_iInf fun p => le_iInf fun b =>
    le_iInf fun hint => le_iInf fun hcard => ?_
  exact iInf_le_of_le n (iInf_le_of_le p (iInf_le_of_le b
    (iInf_le_of_le hint (iInf_le_of_le (hcard.trans hN) le_rfl))))

lemma ldelErr_le_ldelErrInterior (m N : ℕ) : ldelErr m N ≤ ldelErrInterior m N := by
  refine le_iInf fun n => le_iInf fun p => le_iInf fun b =>
    le_iInf fun _ => le_iInf fun hcard => ?_
  exact iInf_le_of_le n (iInf_le_of_le p (iInf_le_of_le b (iInf_le_of_le hcard le_rfl)))

lemma ldelErrInterior_ne_top_pow_two (m : ℕ) : ldelErrInterior m (2 ^ m) ≠ ⊤ := by
  classical
  let p : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ))
  let b : Fin 1 → ℝ := fun _ => 0
  have hint : ∀ j r, p j r ∈ Ioo (0 : ℝ) 2 := fun _ _ => by
    change (1 : ℝ) ∈ Ioo (0 : ℝ) 2; norm_num
  have hverts : laguerreVertices (cubeHalfspaces m) p b ⊆ cubeCorners m := by
    intro v hv
    rcases mem_laguerreVertices.mp hv with ⟨j, hvj⟩
    have hv_ext : v ∈ (hPolyhedron (cubeHalfspaces m) ∩ laguerreCell p b j).extremePoints ℝ :=
      mem_clippedLaguerreVertices.mp hvj
    have hcell : laguerreCell p b j = Set.univ := by
      ext x; simp [laguerreCell, p, b]
    rw [hcell, inter_univ, hPolyhedron_cubeHalfspaces, ← convexHull_cubeCorners] at hv_ext
    have hv_mem := extremePoints_convexHull_subset hv_ext
    exact Finset.mem_coe.mp hv_mem
  have hcard : (laguerreVertices (cubeHalfspaces m) p b).card ≤ 2 ^ m :=
    (Finset.card_le_card hverts).trans (card_cubeCorners_le m)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le_of_le 0 (iInf_le_of_le p (iInf_le_of_le b
      (iInf_le_of_le hint (iInf_le_of_le hcard le_rfl)))))

/-- Submultiplicativity of `ldelErrInterior` via mirrored power diagrams and the Reflection
Principle: `(k : ℝ≥0∞) ^ 2 * ldelErrInterior m (n * k ^ m) ≤ ldelErrInterior m n`. -/
theorem ldelErrInterior_submul {m n k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ≥0∞) ^ 2) * ldelErrInterior m (n * k ^ m) ≤ ldelErrInterior m n := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine le_iInf fun s => le_iInf fun p => le_iInf fun b =>
    le_iInf fun hint => le_iInf fun hcard => ?_
  -- Convert `(p, b)` to power sites `a_j = p_j / 2 ∈ (0, 1)^m` and weights `w_j = b_j + ‖a_j‖²`.
  let a : Fin (s + 1) → EuclideanSpace ℝ (Fin m) := fun j => (2 : ℝ)⁻¹ • p j
  let w : Fin (s + 1) → ℝ := fun j => b j + ‖a j‖ ^ 2
  have ha_open : ∀ j r, a j r ∈ Ioo (0 : ℝ) 1 := fun j r => by
    have h := hint j r
    change (2 : ℝ)⁻¹ * p j r ∈ Ioo (0 : ℝ) 1
    constructor <;> linarith [h.1, h.2]
  have ha_cube : ∀ j, a j ∈ unitCube m := fun j r => ⟨(ha_open j r).1.le, (ha_open j r).2.le⟩
  have hpb_eq : ∀ x, piecewiseAffineMax p b x - ‖x‖ ^ 2 = -minPowerDistance a w x := fun x => by
    rw [piecewiseAffineMax_eq_norm_sq_sub_minPowerDistance p b x]
    ring
  -- Mirror sites and weights across all `α : Fin m → Fin k`.
  let ι := (Fin m → Fin k) × Fin (s + 1)
  have hι_pos : 0 < Fintype.card ι := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_pos (Nat.pow_pos hk) (Nat.succ_pos s)
  obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hι_pos.ne'
  let eι : Fin (s' + 1) ≃ ι := (finCongr hs'.symm).trans (Fintype.equivFin ι).symm
  let a' : Fin (s' + 1) → EuclideanSpace ℝ (Fin m) := fun idx =>
    mirrorMap hk (eι idx).1 (a (eι idx).2)
  let w' : Fin (s' + 1) → ℝ := fun idx => ((k : ℝ)⁻¹ ^ 2) * w (eι idx).2
  let p' : Fin (s' + 1) → EuclideanSpace ℝ (Fin m) := fun idx => (2 : ℝ) • a' idx
  let b' : Fin (s' + 1) → ℝ := fun idx => w' idx - ‖a' idx‖ ^ 2
  have hint' : ∀ idx r, p' idx r ∈ Ioo (0 : ℝ) 2 := fun idx r => by
    have hmem : a' idx r ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [a']; rw [mirrorMap_apply]
      exact mirrorCoord1D_mem_Ioo hk ((eι idx).1 r).isLt (ha_open (eι idx).2 r)
    change (2 : ℝ) * a' idx r ∈ Ioo (0 : ℝ) 2
    constructor <;> linarith [hmem.1, hmem.2]
  -- Exact identity for `powerCell a' w'` clipped to `unitCube m` via the Reflection Principle.
  have hcell_eq : ∀ idx : Fin (s' + 1),
      unitCube m ∩ laguerreCell p' b' idx =
        mirrorMap hk (eι idx).1 '' (unitCube m ∩ laguerreCell p b (eι idx).2) := by
    intro idx
    set α := (eι idx).1
    set j := (eι idx).2
    have hlag' : laguerreCell p' b' idx = powerCell a' w' idx :=
      (powerCell_eq_laguerreCell a' w' idx).symm
    have hlag : laguerreCell p b j = powerCell a w j := by
      rw [powerCell_eq_laguerreCell a w j]
      congr 1
      · ext l; dsimp only [a]; rw [smul_smul]; norm_num
      · ext l; dsimp only [w]; ring
    rw [hlag', hlag]
    ext y
    simp only [mem_inter_iff, mem_powerCell, mem_image]
    constructor
    · rintro ⟨hyI, hyP⟩
      -- First prove `y ∈ mirrorCube α` using the strict Reflection Principle.
      have hyα : y ∈ mirrorCube α := by
        by_contra hy_not
        rw [← iUnion_mirrorCube hk] at hyI
        rcases mem_iUnion.mp hyI with ⟨β, hyβ⟩
        let idx_β : Fin (s' + 1) := eι.symm (β, j)
        have hlt := norm_sub_mirrorMap_sq_lt hk hyβ hy_not (ha_open j)
        have hcomp := hyP idx_β
        have hβ_eq : eι idx_β = (β, j) := eι.apply_symm_apply (β, j)
        dsimp only [powerDistance, a', w'] at hcomp
        rw [hβ_eq] at hcomp
        linarith
      refine ⟨(mirrorMap hk α).symm y, ⟨?_, fun l => ?_⟩, (mirrorMap hk α).apply_symm_apply y⟩
      · rw [← mirrorMap_image_unitCube hk α] at hyα
        rcases hyα with ⟨x, hx, hxy⟩
        rwa [← hxy, (mirrorMap hk α).symm_apply_apply]
      · let idx_l : Fin (s' + 1) := eι.symm (α, l)
        have hl_eq : eι idx_l = (α, l) := eι.apply_symm_apply (α, l)
        have hcomp := hyP idx_l
        dsimp only [powerDistance, a', w'] at hcomp
        rw [hl_eq] at hcomp
        have hscale : ∀ q : EuclideanSpace ℝ (Fin m),
            ‖y - mirrorMap hk α q‖ ^ 2 = ((k : ℝ)⁻¹ ^ 2) * ‖(mirrorMap hk α).symm y - q‖ ^ 2 :=
          fun q => by
            conv_lhs => rw [← (mirrorMap hk α).apply_symm_apply y]
            exact norm_mirrorMap_sub_sq hk α ((mirrorMap hk α).symm y) q
        rw [hscale (a j), hscale (a l)] at hcomp
        have hpos : 0 < (k : ℝ)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hk_pos)
        dsimp only [powerDistance]
        nlinarith
    · rintro ⟨x, ⟨hxI, hxP⟩, rfl⟩
      have hyα : mirrorMap hk α x ∈ mirrorCube α := by
        rw [← mirrorMap_image_unitCube hk α]; exact ⟨x, hxI, rfl⟩
      refine ⟨mirrorCube_subset_unitCube hk α hyα, fun idx₂ => ?_⟩
      set β := (eι idx₂).1
      set l := (eι idx₂).2
      dsimp only [powerDistance, a', w']
      have h1 : ‖mirrorMap hk α x - mirrorMap hk α (a j)‖ ^ 2 - (k : ℝ)⁻¹ ^ 2 * w j ≤
          ‖mirrorMap hk α x - mirrorMap hk α (a l)‖ ^ 2 - (k : ℝ)⁻¹ ^ 2 * w l := by
        rw [norm_mirrorMap_sub_sq hk α, norm_mirrorMap_sub_sq hk α]
        have hxl := hxP l
        dsimp only [powerDistance] at hxl
        nlinarith [sq_nonneg ((k : ℝ)⁻¹)]
      have h2 := norm_sub_mirrorMap_sq_le hk (β := β) hyα (ha_cube l)
      linarith
  -- Vertex count bound: `#laguerreVertices p' b' ≤ n * k^m`.
  have hverts' : (laguerreVertices (cubeHalfspaces m) p' b').card ≤ n * k ^ m := by
    have hsub : laguerreVertices (cubeHalfspaces m) p' b' ⊆
        Finset.univ.biUnion fun α : Fin m → Fin k =>
          (laguerreVertices (cubeHalfspaces m) p b).image (mirrorMap hk α) := by
      intro v hv
      rcases mem_laguerreVertices.mp hv with ⟨idx, hvidx⟩
      have hv_ext := mem_clippedLaguerreVertices.mp hvidx
      rw [hPolyhedron_cubeHalfspaces, hcell_eq idx] at hv_ext
      have hpre_ext : (mirrorMap hk (eι idx).1).symm v ∈
          (unitCube m ∩ laguerreCell p b (eι idx).2).extremePoints ℝ := by
        rcases hv_ext with ⟨⟨u, hu, huv⟩, hext⟩
        have hsymm : (mirrorMap hk (eι idx).1).symm v = u := by
          rw [← huv, (mirrorMap hk (eι idx).1).symm_apply_apply]
        rw [hsymm]
        refine ⟨hu, fun x₁ hx₁ x₂ hx₂ hopen => ?_⟩
        have hopen' : v ∈ openSegment ℝ (mirrorMap hk (eι idx).1 x₁)
            (mirrorMap hk (eι idx).1 x₂) := by
          rcases hopen with ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩
          refine ⟨t₁, t₂, ht₁, ht₂, ht12, ?_⟩
          have h := congrArg (mirrorMap hk (eι idx).1) hcomb
          rw [huv] at h
          have hline := (mirrorMap hk (eι idx).1).toAffineMap.apply_lineMap x₁ x₂ t₂
          rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hline
          have ht₁_eq : 1 - t₂ = t₁ := by linarith
          rw [ht₁_eq] at hline
          change mirrorMap hk (eι idx).1 (t₁ • x₁ + t₂ • x₂) =
            t₁ • mirrorMap hk (eι idx).1 x₁ + t₂ • mirrorMap hk (eι idx).1 x₂ at hline
          rw [← h, hline]
        exact (mirrorMap hk (eι idx).1).injective
          ((hext ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hopen').trans huv.symm)
      have hu_mem : (mirrorMap hk (eι idx).1).symm v ∈
          clippedLaguerreVertices (cubeHalfspaces m) p b (eι idx).2 := by
        rw [mem_clippedLaguerreVertices, hPolyhedron_cubeHalfspaces]; exact hpre_ext
      exact Finset.mem_biUnion.mpr ⟨(eι idx).1, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(mirrorMap hk (eι idx).1).symm v,
          mem_laguerreVertices.mpr ⟨(eι idx).2, hu_mem⟩,
          (mirrorMap hk (eι idx).1).apply_symm_apply v⟩⟩
    calc
      (laguerreVertices (cubeHalfspaces m) p' b').card
        ≤ (Finset.univ.biUnion fun α : Fin m → Fin k =>
            (laguerreVertices (cubeHalfspaces m) p b).image (mirrorMap hk α)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ α : Fin m → Fin k,
            ((laguerreVertices (cubeHalfspaces m) p b).image (mirrorMap hk α)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _α : Fin m → Fin k, (laguerreVertices (cubeHalfspaces m) p b).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = k ^ m * (laguerreVertices (cubeHalfspaces m) p b).card := by simp
      _ ≤ k ^ m * n := Nat.mul_le_mul_left _ hcard
      _ = n * k ^ m := Nat.mul_comm _ _
  -- Pointwise scaling of `|piecewiseAffineMax p' b' y - ‖y‖²|` on each `mirrorCube α`.
  have hpt_err : ∀ (α : Fin m → Fin k) (x : EuclideanSpace ℝ (Fin m)), x ∈ unitCube m →
      |piecewiseAffineMax p' b' (mirrorMap hk α x) - ‖mirrorMap hk α x‖ ^ 2| =
        ((k : ℝ)⁻¹ ^ 2) * |piecewiseAffineMax p b x - ‖x‖ ^ 2| := by
    intro α x hx
    have hpb' : piecewiseAffineMax p' b' (mirrorMap hk α x) - ‖mirrorMap hk α x‖ ^ 2 =
        -minPowerDistance a' w' (mirrorMap hk α x) := by
      have h := norm_sq_sub_minPowerDistance a' w' (mirrorMap hk α x)
      change ‖mirrorMap hk α x‖ ^ 2 - minPowerDistance a' w' (mirrorMap hk α x) =
        piecewiseAffineMax p' b' (mirrorMap hk α x) at h
      linarith
    rw [hpb', hpb_eq x, abs_neg, abs_neg]
    have hmin_eq : minPowerDistance a' w' (mirrorMap hk α x) =
        ((k : ℝ)⁻¹ ^ 2) * minPowerDistance a w x := by
      have hyα : mirrorMap hk α x ∈ mirrorCube α := by
        rw [← mirrorMap_image_unitCube hk α]; exact ⟨x, hx, rfl⟩
      apply le_antisymm
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun l : Fin (s + 1) => powerDistance a w l x)
        let idx : Fin (s' + 1) := eι.symm (α, j)
        have hidx : eι idx = (α, j) := eι.apply_symm_apply (α, j)
        calc
          minPowerDistance a' w' (mirrorMap hk α x)
            ≤ powerDistance a' w' idx (mirrorMap hk α x) := minPowerDistance_le a' w' idx _
          _ = ((k : ℝ)⁻¹ ^ 2) * powerDistance a w j x := by
              dsimp only [powerDistance, a', w']
              rw [hidx, norm_mirrorMap_sub_sq hk α]; ring
          _ = ((k : ℝ)⁻¹ ^ 2) * minPowerDistance a w x := by rw [← hj]; rfl
      · refine Finset.le_inf' _ _ fun idx _ => ?_
        set β := (eι idx).1
        set l := (eι idx).2
        have h1 : ((k : ℝ)⁻¹ ^ 2) * minPowerDistance a w x ≤
            ((k : ℝ)⁻¹ ^ 2) * powerDistance a w l x :=
          mul_le_mul_of_nonneg_left (minPowerDistance_le a w l x) (sq_nonneg _)
        have h2 : ((k : ℝ)⁻¹ ^ 2) * powerDistance a w l x =
            ‖mirrorMap hk α x - mirrorMap hk α (a l)‖ ^ 2 - ((k : ℝ)⁻¹ ^ 2) * w l := by
          dsimp only [powerDistance]; rw [norm_mirrorMap_sub_sq hk α]; ring
        have h3 := norm_sub_mirrorMap_sq_le hk (β := β) hyα (ha_cube l)
        dsimp only [powerDistance, a', w']
        linarith
    rw [hmin_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  -- Integrate over `unitCube m`.
  have hint_err : ∫ y in unitCube m, |piecewiseAffineMax p' b' y - ‖y‖ ^ 2| =
      ((k : ℝ)⁻¹ ^ 2) * ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| := by
    have hcont' : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
        |piecewiseAffineMax p' b' y - ‖y‖ ^ 2|) :=
      ((continuous_piecewiseAffineMax p' b').sub (continuous_norm.pow 2)).abs
    rw [setIntegral_unitCube_eq_sum_mirrorCube hk
      (hcont'.continuousOn.integrableOn_compact (isCompact_unitCube m))]
    have hα_int : ∀ α : Fin m → Fin k,
        ∫ y in mirrorCube α, |piecewiseAffineMax p' b' y - ‖y‖ ^ 2| =
          ((k : ℝ)⁻¹ ^ m) * (((k : ℝ)⁻¹ ^ 2) *
            ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) := fun α => by
      rw [setIntegral_mirrorCube hk α]
      congr 1
      rw [setIntegral_congr_fun (measurableSet_unitCube m) (hpt_err α), integral_const_mul]
    simp_rw [hα_int, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hmul : (k : ℝ) ^ m * (k : ℝ)⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hk_pos.ne', one_pow]
    calc
      (k : ℝ) ^ m * ((k : ℝ)⁻¹ ^ m * ((k : ℝ)⁻¹ ^ 2 *
          ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|))
        = ((k : ℝ) ^ m * (k : ℝ)⁻¹ ^ m) * ((k : ℝ)⁻¹ ^ 2 *
            ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) := by ring
      _ = (k : ℝ)⁻¹ ^ 2 * ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2| := by
          rw [hmul, one_mul]
  have hle : ldelErrInterior m (n * k ^ m) ≤
      ENNReal.ofReal (∫ y in unitCube m, |piecewiseAffineMax p' b' y - ‖y‖ ^ 2|) :=
    iInf_le_of_le s' (iInf_le_of_le p' (iInf_le_of_le b'
      (iInf_le_of_le hint' (iInf_le_of_le hverts' le_rfl))))
  calc
    ((k : ℝ≥0∞) ^ 2) * ldelErrInterior m (n * k ^ m)
      ≤ ((k : ℝ≥0∞) ^ 2) *
          ENNReal.ofReal (∫ y in unitCube m, |piecewiseAffineMax p' b' y - ‖y‖ ^ 2|) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal ((k : ℝ) ^ 2) *
          ENNReal.ofReal (((k : ℝ)⁻¹ ^ 2) *
            ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) := by
        rw [hint_err, ENNReal.ofReal_pow hk_pos.le, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (((k : ℝ) ^ 2) * (((k : ℝ)⁻¹ ^ 2) *
          ∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|)) :=
        (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ x in unitCube m, |piecewiseAffineMax p b x - ‖x‖ ^ 2|) := by
        congr 1; field_simp [hk_pos.ne']

/-- **Interior-Site Laguerre–Delone Limit:**
For every `m ≥ 1`, `N ↦ N^{2/m} ldelErrInterior m N` converges to a finite limit
`ENNReal.ofReal L`. -/
theorem tendsto_ldelErrInterior {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErrInterior m N) atTop
        (𝓝 (ENNReal.ofReal L)) :=
  tendsto_rpow_mul_of_antitone_submul hm (ldelErrInterior_antitone m)
    ⟨2 ^ m, Nat.one_le_two_pow, ldelErrInterior_ne_top_pow_two m⟩
    fun _ _ _ hk => ldelErrInterior_submul hk

end LudwigLocalInterior

end

end ConvexGeom
