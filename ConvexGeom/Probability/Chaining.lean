/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Volume.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chaining on a subset of the unit ball

Use finite nets with halving radii and one parent per point on each net. A tail bound
for increments at the scale of their distance controls every parent edge. The total
error along a chain is bounded by a convergent geometric sum.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace ConvexGeom

public section

private theorem measure_iUnion_le_ofReal_card_mul {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (μ : Measure Ω) (A : I → Set Ω) {p : ℝ}
    (hA : ∀ i, μ (A i) ≤ ENNReal.ofReal p) :
    μ (⋃ i, A i) ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * p) := by
  refine (measure_iUnion_le A).trans ?_
  rw [tsum_fintype, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact (Finset.sum_le_sum fun i _ => hA i).trans_eq (by simp [nsmul_eq_mul])

private theorem mul_two_exp_le {j : ℕ} {N c a s : ℝ} (hN : N ≤ Real.exp c)
    (h : c + ((j : ℝ) + 1) * Real.log 2 + s ≤ a) :
    N * (2 * Real.exp (-a)) ≤ (1 / 2 : ℝ) ^ j * Real.exp (-s) := by
  calc
    _ ≤ Real.exp c * (2 * Real.exp (-a)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = Real.exp (c + Real.log 2 - a) := by
      conv_lhs => arg 2; arg 1; rw [← Real.exp_log two_pos]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(j : ℝ) * Real.log 2 - s) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by
      rw [show -(j : ℝ) * Real.log 2 - s = -((j : ℝ) * Real.log 2) + -s by ring,
        Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]

/-- A uniform tail bound for a continuous process on a subset of the Euclidean or normed unit
ball, under one-point and increment tail bounds with a common sub-Gaussian scale. -/
theorem measure_exists_abs_sub_gt_of_subgaussian_increments {Ω X : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    (μ : Measure Ω) (ν : Measure X) [ν.IsAddHaarMeasure]
    {A : Set X} (hA : A ⊆ closedBall (0 : X) 1)
    {F : Ω → X → ℝ} (hcont : ∀ ω, Continuous (F ω)) {M b : ℝ} (hb : 0 ≤ b)
    (hpoint : ∀ x ∈ A, ∀ t : ℝ, 0 ≤ t →
      μ {ω | b * t < |F ω x - M|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 4)))
    (hincr : ∀ x ∈ A, ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t →
      μ {ω | b * t * dist x y < |F ω x - F ω y|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 4)))
    {s : ℝ} (hs : 0 ≤ s) :
    μ {ω | ∃ x ∈ A, (21 / 4) * b * Real.sqrt ((Module.finrank ℝ X : ℝ) + s) < |F ω x - M|} ≤
      (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-s)) := by
  classical
  let d := Module.finrank ℝ X
  let r (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ (n + 4)
  let D := Real.sqrt ((d : ℝ) + s)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := X))
  have hD : D ^ 2 = (d : ℝ) + s := Real.sq_sqrt (by positivity)
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hr (n : ℕ) : (r n : ℝ) = (2 : ℝ)⁻¹ ^ (n + 4) := by simp [r]
  have hrsucc (n : ℕ) : (r (n + 1) : ℝ) = (r n : ℝ) / 2 := by
    rw [hr, hr, show n + 1 + 4 = n + 4 + 1 by omega, pow_succ, div_eq_mul_inv]
  obtain ⟨N, hNsub, hNcov, hNcard⟩ :
      ∃ N : ℕ → Finset X, (∀ n, (N n : Set X) ⊆ A) ∧
        (∀ n, IsCover (r n) A (N n : Set X)) ∧
        ∀ n, ((N n).card : ℝ) ≤ (2 / (r n : ℝ) + 1) ^ d := by
    choose N hNsub hNcov hNcard using
      fun n => exists_finset_isCover_of_subset_closedBall ν hA (ε := r n) (by dsimp [r]; positivity)
    exact ⟨N, hNsub, hNcov, hNcard⟩
  have hnear (n : ℕ) (x : A) : ∃ z ∈ N n, dist x.val z ≤ (r n : ℝ) := by
    obtain ⟨z, hz, hdist⟩ := hNcov n x.property
    refine ⟨z, hz, ?_⟩
    change edist x.val z ≤ (r n : ℝ≥0∞) at hdist
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (r n).coe_nonneg]
      at hdist
  choose near hnear_mem hnear_dist using hnear
  let c (n : ℕ) := (d : ℝ) * (((n : ℝ) + 5) * Real.log 2 + 1 / 32)
  have hcard (n : ℕ) : ((N n).card : ℝ) ≤ Real.exp (c n) := by
    have hr_pos : 0 < (r n : ℝ) := by rw [hr]; positivity
    have hr_le : (r n : ℝ) ≤ 1 / 16 := by
      rw [hr, pow_add]
      have h := pow_le_one₀ (a := (2 : ℝ)⁻¹) (by positivity) (by norm_num) (n := n)
      norm_num at ⊢
      linarith
    have heq : 2 / (r n : ℝ) = (2 : ℝ) ^ (n + 5) := by
      rw [hr, inv_pow, div_inv_eq_mul, show n + 5 = n + 4 + 1 by omega, pow_succ]
      ring
    have hlog_net : Real.log (2 / (r n : ℝ) + 1) ≤
        ((n : ℝ) + 5) * Real.log 2 + 1 / 32 := by
      have hprod : 2 / (r n : ℝ) + 1 = (2 / (r n : ℝ)) * (1 + (r n : ℝ) / 2) := by
        field_simp [hr_pos.ne']
      rw [hprod, Real.log_mul (by positivity) (by positivity), heq, Real.log_pow, Nat.cast_add]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + (r n : ℝ) / 2 by positivity)
      push_cast
      linarith
    refine (hNcard n).trans ?_
    dsimp only [c]
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Real.log_le_iff_le_exp (by positivity : 0 < 2 / (r n : ℝ) + 1)).mp hlog_net) _
  let B₀ : Set Ω := ⋃ x : ↥(N 0), {ω | b * ((9 / 2) * D) < |F ω x.val - M|}
  let B (n : ℕ) : Set Ω := ⋃ x : ↥(N (n + 1)),
    {ω | b * (((11 + (n : ℝ)) / 2) * D) * (r n : ℝ) <
      |F ω x.val - F ω (near n ⟨x.val, hNsub (n + 1) x.property⟩)|}
  let q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let p := ENNReal.ofReal (Real.exp (-s))
  have hlog : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hreal (j : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ j * Real.exp (-s)) = q ^ j * p := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 2
    norm_num [q, ENNReal.ofReal_div_of_pos]
  have hB₀ : μ B₀ ≤ q * p := by
    have h₁ := measure_iUnion_le_ofReal_card_mul μ
      (fun x : ↥(N 0) => {ω | b * ((9 / 2) * D) < |F ω x.val - M|})
      fun x => hpoint _ (hNsub 0 x.property) _ (by positivity)
    have h₂ : (Fintype.card ↥(N 0) : ℝ) ≤ Real.exp (c 0) := by simpa using hcard 0
    rw [← pow_one q, ← hreal]
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [neg_div]
    refine mul_two_exp_le h₂ ?_
    norm_num only [c, Nat.cast_zero, zero_add, Nat.cast_one, mul_pow]
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 5 * (d : ℝ) + 2 by positivity)]
  have hB (n : ℕ) : μ (B n) ≤ q ^ (n + 3) * p := by
    let a := (11 + (n : ℝ)) / 2
    have h₁ := measure_iUnion_le_ofReal_card_mul μ
      (fun x : ↥(N (n + 1)) => {ω | b * (a * D) * (r n : ℝ) <
        |F ω x.val - F ω (near n ⟨x.val, hNsub (n + 1) x.property⟩)|})
      (p := 2 * Real.exp (-((a * D) ^ 2) / 4)) fun x => by
      let y : A := ⟨x.val, hNsub (n + 1) x.property⟩
      have hscale := mul_le_mul_of_nonneg_left (hnear_dist n y) (show 0 ≤ b * (a * D) by positivity)
      refine (measure_mono ?_).trans
        (hincr y.val y.property (near n y) (hNsub n (hnear_mem n y)) _ (by positivity))
      exact fun ω hω => lt_of_le_of_lt hscale hω
    have h₂ : (Fintype.card ↥(N (n + 1)) : ℝ) ≤ Real.exp (c (n + 1)) := by simpa using hcard (n + 1)
    rw [← hreal]
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [neg_div]
    refine mul_two_exp_le h₂ ?_
    push_cast
    rw [mul_pow, hD, ← div_mul_eq_mul_div]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcost : ((n : ℝ) + 6) * d + ((n : ℝ) + 3) + 1 ≤ (2 * (n : ℝ) + 10) * d := by
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hd)]
    have hcoef : (2 * (n : ℝ) + 10) * (7 / 10) + 1 / 32 ≤ a ^ 2 / 4 := by
      dsimp only [a]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc
      _ = ((((n : ℝ) + 6) * d + ((n : ℝ) + 3) + 1) * Real.log 2 + d / 32) + s := by
        simp only [c, Nat.cast_succ]
        ring
      _ ≤ ((2 * (n : ℝ) + 10) * (7 / 10) + 1 / 32) * d + s := by
        nlinarith only [mul_le_mul_of_nonneg_right hcost (Real.log_nonneg one_le_two),
          mul_le_mul_of_nonneg_left hlog (show 0 ≤ (2 * (n : ℝ) + 10) * d by positivity)]
      _ ≤ (a ^ 2 / 4) * d + s := by gcongr
      _ ≤ _ := by
        rw [mul_add]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ a ^ 2 / 4 by
          dsimp only [a]
          nlinarith [sq_nonneg (n : ℝ)]) hs
        linarith
  let Bad := B₀ ∪ ⋃ n, B n
  have hBad : μ Bad ≤ (3 / 4 : ℝ≥0∞) * p := by
    have hsum := (measure_iUnion_le B).trans (tsum_le_tsum hB)
    simp_rw [pow_add, mul_assoc, ENNReal.tsum_mul_right] at hsum
    rw [show (∑' n : ℕ, q ^ n) = 2 from ENNReal.tsum_geometric_two] at hsum
    calc
      μ Bad ≤ μ B₀ + μ (⋃ n, B n) := measure_union_le _ _
      _ ≤ q * p + 2 * (q ^ 3 * p) := add_le_add hB₀ hsum
      _ = _ := by
        rw [← mul_assoc, ← add_mul]
        congr 1
        have heq : (2 : ℝ≥0)⁻¹ + 2 * ((2 : ℝ≥0)⁻¹) ^ 3 = 3 / 4 := by norm_num
        simpa only [q, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two,
          ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
          congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) heq
  have hgood {ω : Ω} (hω : ω ∉ Bad) (n : ℕ) (x : ↥(N n)) :
      |F ω x.val - M| ≤ b * D * (21 / 4 - ((n : ℝ) + 12) * (r n : ℝ)) := by
    induction n with
    | zero =>
      have hx : ω ∉ {ω | b * ((9 / 2) * D) < |F ω x.val - M|} :=
        fun hx => hω (Or.inl (mem_iUnion.mpr ⟨x, hx⟩))
      have h₁ : |F ω x.val - M| ≤ b * ((9 / 2) * D) := not_lt.mp hx
      norm_num [hr] at ⊢
      nlinarith [mul_nonneg hb hD₀]
    | succ n ih =>
      let z : A := ⟨x.val, hNsub (n + 1) x.property⟩
      let y : ↥(N n) := ⟨near n z, hnear_mem n z⟩
      have hx : |F ω x.val - F ω y.val| ≤ b * (((11 + (n : ℝ)) / 2) * D) * (r n : ℝ) := by
        apply not_lt.mp
        intro ht
        exact hω (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨x, ht⟩⟩))
      refine (abs_sub_le (F ω x.val) (F ω y.val) M).trans
        ((add_le_add hx (ih y)).trans_eq ?_)
      rw [hrsucc, Nat.cast_succ]
      ring
  have hr₀ : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa only [hr, pow_add, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity)
        (show (2 : ℝ)⁻¹ < 1 by norm_num)).mul_const ((2 : ℝ)⁻¹ ^ 4)
  refine (measure_mono fun ω hω => ?_).trans hBad
  by_contra hωB
  obtain ⟨x, hx, hlt⟩ := hω
  let z : A := ⟨x, hx⟩
  have hz : Tendsto (fun n => near n z) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ x).trans_le (hnear_dist n z)) hr₀)
  have htend : Tendsto (fun n => |F ω (near n z) - M|) atTop (𝓝 |F ω x - M|) :=
    ((hcont ω).sub continuous_const).abs.continuousAt.tendsto.comp hz
  apply hlt.not_ge
  refine le_of_tendsto' htend fun n => (hgood hωB n ⟨near n z, hnear_mem n z⟩).trans ?_
  calc
    _ ≤ b * D * (21 / 4) := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by ring

end

end ConvexGeom
