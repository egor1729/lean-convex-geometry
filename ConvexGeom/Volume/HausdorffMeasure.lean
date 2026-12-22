/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Volume.BrunnMinkowski
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Hausdorff–Lebesgue Normalization on Euclidean Spaces

Mathlib defines `d`-dimensional Hausdorff measure `μH[d]` using `ediam s ^ d` without the
classical `ω_d / 2^d` normalization factor, and defines `μHE[d]`
(`MeasureTheory.Measure.euclideanHausdorffMeasure`) by scaling `μH[d]` by the nonconstructive
`addHaarScalarFactor` so that `μHE[finrank ℝ E] = volume` on any finite-dimensional real inner
product space `E`.

In this file we determine the exact normalization constant:
$$\mu\mathcal{H}^d(\overline{B}(0, 1)) = 2^d, \qquad
  \mathrm{addHaarScalarFactor}(\mathrm{vol}_{\mathbb{R}^d}, \mu\mathcal{H}^d)
    = \frac{\omega_d}{2^d}
    = \frac{\pi^{d/2}}{2^d\,\Gamma(d/2 + 1)}.$$

The upper bound `μH[d] (closedBall 0 1) ≤ 2 ^ d` holds in every finite-dimensional real normed
space and is proved via the Vitali covering theorem (`Vitali.exists_disjoint_covering_ae`).
The matching lower bound in inner product spaces follows directly from Bieberbach's isodiametric
inequality (`ConvexGeom.isodiametric_inequality`).

## Main statements

* `ConvexGeom.hausdorffMeasure_closedBall_le_two_pow`: in any finite-dimensional real normed
  space `E`, `μH[finrank ℝ E] (closedBall (0 : E) 1) ≤ 2 ^ finrank ℝ E`.
* `ConvexGeom.smul_volume_le_hausdorffMeasure`: in any finite-dimensional real inner product
  space `E`, `(2 ^ d / volume (closedBall 0 1)) • volume ≤ μH[d]`.
* `ConvexGeom.hausdorffMeasure_closedBall_eq_two_pow`: in any finite-dimensional real inner
  product space `E`, `μH[finrank ℝ E] (closedBall (0 : E) 1) = 2 ^ finrank ℝ E`.
* `ConvexGeom.volume_eq_smul_hausdorffMeasure`: explicit formula expressing `volume` as a scalar
  multiple of `μH[finrank ℝ E]`.
* `ConvexGeom.addHaarScalarFactor_volume_hausdorffMeasure_eq`: exact Gamma-function evaluation of
  the scaling factor between Lebesgue measure and `μH[k]` on `EuclideanSpace ℝ (Fin k)`.
* `ConvexGeom.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure`: explicit scaling relation
  between `μHE[k]` and `μH[k]` on any extended metric space.
* `ConvexGeom.euclideanHausdorffMeasure_one`, `ConvexGeom.euclideanHausdorffMeasure_two`:
  low-dimensional specializations (`μHE[1] = μH[1]`, `μHE[2] = (π / 4) • μH[2]`).

## References

* [H. Federer, *Geometric Measure Theory*][federer1969], §2.10.35
* [L. C. Evans & R. F. Gariepy, *Measure Theory and Fine Properties of Functions*][evansgariepy],
  §2.2
-/

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Topology

namespace ConvexGeom

public section

/-! ### 1. Vitali Upper Bound in Finite-Dimensional Normed Spaces -/

private lemma ediam_closedBall_le_two_mul {E : Type*} [PseudoMetricSpace E]
    (x : E) (r : ℝ) :
    ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r := by
  refine Metric.ediam_le fun y hy z hz => ?_
  calc
    edist y z ≤ edist y x + edist x z := edist_triangle y x z
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
      refine add_le_add ?_ ?_
      · rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)
      · rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

/-- In any finite-dimensional real normed space `E` of dimension `d = finrank ℝ E`, the
`d`-dimensional Hausdorff measure of the closed unit ball is at most `2 ^ d`. -/
theorem hausdorffMeasure_closedBall_le_two_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (μH[(Module.finrank ℝ E : ℝ)] : Measure E) (closedBall (0 : E) 1) ≤
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    set d := Module.finrank ℝ E
    set μ : Measure E := (μH[(d : ℝ)] : Measure E)
    have hμ_pos : 0 < μ (ball (0 : E) 1) :=
      isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩
    have hμ_lt_top : μ (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
    -- For each `n : ℕ`, extract a countable disjoint Vitali covering of `ball 0 1` by closed balls
    -- of radius `≤ 1 / (2 * (n + 1))` contained in `ball 0 1`.
    have hcov : ∀ n : ℕ, ∃ u : Set (E × ℝ),
        u ⊆ {p : E × ℝ | 0 < p.2 ∧ p.2 ≤ 1 / (2 * ((n : ℝ) + 1)) ∧
              closedBall p.1 p.2 ⊆ ball (0 : E) 1} ∧
        u.Countable ∧
        u.PairwiseDisjoint (fun p => closedBall p.1 p.2) ∧
        μ (ball (0 : E) 1 \ ⋃ p ∈ u, closedBall p.1 p.2) = 0 := by
      intro n
      set δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      set t : Set (E × ℝ) :=
        {p | 0 < p.2 ∧ p.2 ≤ δ ∧ closedBall p.1 p.2 ⊆ ball (0 : E) 1}
      refine Vitali.exists_disjoint_covering_ae μ (ball (0 : E) 1) t (fun _ => (3 : ℝ≥0) ^ d)
        (fun p => p.2) (fun p => p.1) (fun p => closedBall p.1 p.2)
        (fun _ _ => Subset.rfl) ?_ ?_ (fun _ _ => isClosed_closedBall) ?_
      · intro p hp
        rw [μ.addHaar_closedBall p.1 (by linarith [hp.1]), μ.addHaar_closedBall p.1 hp.1.le,
          mul_pow, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 ^ d), mul_assoc]
        have h3 : ENNReal.ofReal ((3 : ℝ) ^ d) = (((3 : ℝ≥0) ^ d : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.coe_pow]
          congr 1
          norm_num
        rw [h3]
      · intro p hp
        exact ⟨p.1, ball_subset_interior_closedBall (mem_ball_self hp.1)⟩
      · intro x hx ε hε
        have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
        set ρ : ℝ := min (min ε δ) ((1 - ‖x‖) / 2)
        have hρ_pos : 0 < ρ := lt_min (lt_min hε hδ) (by linarith)
        have hρ_ε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
        have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
        have hρ_sub : closedBall x ρ ⊆ ball (0 : E) 1 := by
          intro y hy
          rw [mem_ball, dist_zero_right]
          have hyx : ‖y - x‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy
          have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
            simpa [add_comm] using norm_add_le (y - x) x
          have hρ_half : ρ ≤ (1 - ‖x‖) / 2 := min_le_right _ _
          linarith
        exact ⟨(x, ρ), ⟨hρ_pos, hρ_δ, hρ_sub⟩, hρ_ε, rfl⟩
    choose u hu_sub hu_cnt hu_disj hu_null using hcov
    set N : Set E := ⋃ n : ℕ, (ball (0 : E) 1 \ ⋃ p ∈ u n, closedBall p.1 p.2)
    have hN : μ N = 0 := measure_iUnion_null hu_null
    set s' : Set E := ball (0 : E) 1 \ N
    have hs'_eq : μ s' = μ (ball (0 : E) 1) := measure_sdiff_null hN
    have : ∀ n, Countable (u n) := fun n => (hu_cnt n).to_subtype
    -- Apply `hausdorffMeasure_le_liminf_tsum` to `s'`.
    have hr_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      rw [ENNReal.ofReal_zero] at h1
      exact h1
    have hdiam : ∀ᶠ n in atTop, ∀ p : u n,
        ediam (closedBall p.val.1 p.val.2) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      refine Filter.Eventually.of_forall fun n p => ?_
      have hp := hu_sub n p.property
      calc
        ediam (closedBall p.val.1 p.val.2) ≤ 2 * ENNReal.ofReal p.val.2 :=
          ediam_closedBall_le_two_mul p.val.1 p.val.2
        _ = ENNReal.ofReal (2 * p.val.2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have h2 : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
            field_simp
          linarith [hp.2.1]
    have hcover : ∀ᶠ n in atTop, s' ⊆ ⋃ p : u n, closedBall p.val.1 p.val.2 := by
      refine Filter.Eventually.of_forall fun n x hx => ?_
      have hx_not : x ∉ ball (0 : E) 1 \ ⋃ p ∈ u n, closedBall p.1 p.2 := fun hmem =>
        hx.2 (mem_iUnion.mpr ⟨n, hmem⟩)
      have hx_in : x ∈ ⋃ p ∈ u n, closedBall p.1 p.2 := by
        by_contra h
        exact hx_not ⟨hx.1, h⟩
      rcases mem_iUnion₂.mp hx_in with ⟨p, hp, hxp⟩
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
    -- For every `n`, the sum of `r_i ^ d` is at most `1`, so `∑ ediam ^ d ≤ 2 ^ d`.
    have hsum_le : ∀ n : ℕ,
        (∑' p : u n, ediam (closedBall p.val.1 p.val.2) ^ (d : ℝ)) ≤ (2 : ℝ≥0∞) ^ d := by
      intro n
      have hr_sum_le_one : (∑' p : u n, ENNReal.ofReal p.val.2 ^ d) ≤ 1 := by
        have hmul : (∑' p : u n, ENNReal.ofReal p.val.2 ^ d) * μ (ball (0 : E) 1) ≤
            μ (ball (0 : E) 1) := by
          rw [← ENNReal.tsum_mul_right]
          have hterm : ∀ p : u n,
              ENNReal.ofReal p.val.2 ^ d * μ (ball (0 : E) 1) = μ (closedBall p.val.1 p.val.2) := by
            intro p
            rw [← ENNReal.ofReal_pow (hu_sub n p.property).1.le]
            exact (μ.addHaar_closedBall p.val.1 (hu_sub n p.property).1.le).symm
          simp_rw [hterm]
          have hdisj' : Pairwise (Function.onFun Disjoint fun p : u n =>
            closedBall p.val.1 p.val.2) :=
            fun p q hpq => hu_disj n p.property q.property (Subtype.coe_ne_coe.mpr hpq)
          rw [← measure_iUnion hdisj' (fun _ => isClosed_closedBall.measurableSet)]
          refine measure_mono (iUnion_subset fun p => (hu_sub n p.property).2.2)
        have h1 : (∑' p : u n, ENNReal.ofReal p.val.2 ^ d) * μ (ball (0 : E) 1) ≤
            1 * μ (ball (0 : E) 1) := by simpa using hmul
        exact (ENNReal.mul_le_mul_iff_left hμ_pos.ne' hμ_lt_top.ne).mp h1
      calc
        ∑' p : u n, ediam (closedBall p.val.1 p.val.2) ^ (d : ℝ)
            = ∑' p : u n, ediam (closedBall p.val.1 p.val.2) ^ d := by
              simp_rw [ENNReal.rpow_natCast]
        _ ≤ ∑' p : u n, (2 * ENNReal.ofReal p.val.2) ^ d :=
              tsum_le_tsum fun p =>
                pow_le_pow_left (ediam_closedBall_le_two_mul p.val.1 p.val.2) d
        _ = (2 : ℝ≥0∞) ^ d * ∑' p : u n, ENNReal.ofReal p.val.2 ^ d := by
              simp_rw [mul_pow, ENNReal.tsum_mul_left]
        _ ≤ (2 : ℝ≥0∞) ^ d * 1 := by gcongr
        _ = (2 : ℝ≥0∞) ^ d := mul_one _
    have hball : μ (ball (0 : E) 1) ≤ (2 : ℝ≥0∞) ^ d := by
      rw [← hs'_eq]
      calc
        μ s' ≤ liminf (fun n => ∑' p : u n, ediam (closedBall p.val.1 p.val.2) ^ (d : ℝ)) atTop :=
          hausdorffMeasure_le_liminf_tsum (d : ℝ) s' _ hr_tend
            (fun n (p : u n) => closedBall p.val.1 p.val.2) hdiam hcover
        _ ≤ liminf (fun _ : ℕ => (2 : ℝ≥0∞) ^ d) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hsum_le)
        _ = (2 : ℝ≥0∞) ^ d := liminf_const _
    rwa [μ.addHaar_closedBall_eq_addHaar_ball 0 1]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    have hd0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hball : closedBall (0 : E) 1 = {0} := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hd0, Nat.cast_zero, pow_zero, hball, hausdorffMeasure_zero_singleton]

/-! ### 2. Isodiametric Lower Bound and Exact Constant in Inner Product Spaces -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_closedBall_pos : 0 < (volume : Measure E) (closedBall (0 : E) 1) := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩)
      (measure_mono ball_subset_closedBall)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    have hcb : closedBall (0 : E) 1 = parallelepiped ℝ (stdOrthonormalBasis ℝ E) := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      simp only [mem_closedBall, dist_self, zero_le_one, true_iff]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp
    rw [hcb, OrthonormalBasis.volume_parallelepiped]
    exact zero_lt_one

/-- In any finite-dimensional real inner product space `E`, Bieberbach's isodiametric inequality
implies `(2 ^ d / volume (closedBall 0 1)) • volume ≤ μH[d]`. -/
theorem smul_volume_le_hausdorffMeasure :
    ((2 : ℝ≥0∞) ^ Module.finrank ℝ E / volume (closedBall (0 : E) 1)) •
      (volume : Measure E) ≤
    (μH[(Module.finrank ℝ E : ℝ)] : Measure E) := by
  set d := Module.finrank ℝ E
  set V : ℝ≥0∞ := volume (closedBall (0 : E) 1)
  have hV_pos : 0 < V := volume_closedBall_pos
  have hV_lt_top : V < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  refine le_hausdorffMeasure (d : ℝ) _ 1 zero_lt_one fun s hs => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  have hs_bdd : Bornology.IsBounded s :=
    isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
  have hcl_compact : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hiso : volume s ≤ volume (closedBall (0 : E) (diam s / 2)) := by
    calc
      volume s ≤ volume (closure s) := measure_mono subset_closure
      _ ≤ volume (closedBall (0 : E) (diam (closure s) / 2)) :=
        isodiametric_inequality hcl_compact
      _ = volume (closedBall (0 : E) (diam s / 2)) := by rw [diam_closure]
  have hvol_scale : volume (closedBall (0 : E) (diam s / 2)) = (ediam s / 2) ^ d * V := by
    by_cases hnt : Nontrivial E
    · have : Nontrivial E := hnt
      have hdiam_nn : 0 ≤ diam s / 2 := div_nonneg diam_nonneg (by norm_num)
      rw [Measure.addHaar_closedBall (volume : Measure E) 0 hdiam_nn,
        ENNReal.ofReal_pow hdiam_nn,
        ← Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure E) 0 1]
      congr 2
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        Metric.diam, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs)]
      norm_num
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton E := hnt
      have hd0 : d = 0 := Module.finrank_zero_of_subsingleton
      have hcb : closedBall (0 : E) (diam s / 2) = closedBall (0 : E) 1 := by
        ext x
        have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        simp [div_nonneg diam_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hd0, pow_zero, one_mul, hcb]
  calc
    ((2 : ℝ≥0∞) ^ d / V) * volume s
        ≤ ((2 : ℝ≥0∞) ^ d / V) * ((ediam s / 2) ^ d * V) := by
          gcongr
          exact hiso.trans_eq hvol_scale
    _ = ((2 : ℝ≥0∞) ^ d * (ediam s / 2) ^ d) * (V / V) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring
    _ = (2 * (ediam s / 2)) ^ d * 1 := by
          rw [← mul_pow, ENNReal.div_self hV_pos.ne' hV_lt_top.ne]
    _ = ediam s ^ d := by
          rw [mul_one, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- **Exact Hausdorff Measure of the Euclidean Unit Ball:**
in any finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E`,
`μH[d] (closedBall (0 : E) 1) = 2 ^ d`. -/
theorem hausdorffMeasure_closedBall_eq_two_pow :
    (μH[(Module.finrank ℝ E : ℝ)] : Measure E) (closedBall (0 : E) 1) =
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  refine le_antisymm hausdorffMeasure_closedBall_le_two_pow ?_
  have hle := smul_volume_le_hausdorffMeasure (E := E) (closedBall (0 : E) 1)
  rw [smul_apply, smul_eq_mul] at hle
  have hV_pos : 0 < (volume : Measure E) (closedBall (0 : E) 1) := volume_closedBall_pos
  have hV_lt_top : (volume : Measure E) (closedBall (0 : E) 1) < ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top
  rwa [ENNReal.div_mul_cancel hV_pos.ne' hV_lt_top.ne] at hle

/-- **Hausdorff–Lebesgue Bridge on Inner Product Spaces:**
Lebesgue volume on a finite-dimensional real inner product space `E` equals
`(volume (closedBall (0 : E) 1) / 2 ^ d) • μH[d]`. -/
theorem volume_eq_smul_hausdorffMeasure :
    (volume : Measure E) =
      (volume (closedBall (0 : E) 1) / (2 : ℝ≥0∞) ^ Module.finrank ℝ E) •
        (μH[(Module.finrank ℝ E : ℝ)] : Measure E) := by
  set d := Module.finrank ℝ E
  have hsmul : (volume : Measure E) =
      ((Measure.addHaarScalarFactor (volume : Measure E) (μH[(d : ℝ)] : Measure E) : ℝ≥0) :
        ℝ≥0∞) • (μH[(d : ℝ)] : Measure E) := by
    have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[(d : ℝ)] : Measure E)
    ext s _
    rw [congrArg (fun m : Measure E => m s) h, smul_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul]
  set c : ℝ≥0∞ :=
    ((Measure.addHaarScalarFactor (volume : Measure E) (μH[(d : ℝ)] : Measure E) : ℝ≥0) : ℝ≥0∞)
  have hcb : volume (closedBall (0 : E) 1) = c * (2 : ℝ≥0∞) ^ d := by
    have h := congrArg (fun m : Measure E => m (closedBall (0 : E) 1)) hsmul
    rw [smul_apply, smul_eq_mul, hausdorffMeasure_closedBall_eq_two_pow] at h
    exact h
  have hc : c = volume (closedBall (0 : E) 1) / (2 : ℝ≥0∞) ^ d := by
    rw [hcb, ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]
  conv_lhs => rw [hsmul, hc]

end InnerProductSpace

/-! ### 3. Explicit Constant for Mathlib's Euclidean Hausdorff Measure `μHE[k]` -/

/-- Exact value of the volume of the unit closed ball in `EuclideanSpace ℝ (Fin k)` for all
`k : ℕ` (including `k = 0`). -/
theorem volume_closedBall_euclideanSpace_eq (k : ℕ) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcb : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 =
        parallelepiped ℝ (EuclideanSpace.basisFun (Fin 0) ℝ) := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      simp only [mem_closedBall, dist_self, zero_le_one, true_iff]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp
    rw [hcb, OrthonormalBasis.volume_parallelepiped]
    simp [Real.Gamma_one]
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    simpa [Fintype.card_fin] using
      EuclideanSpace.volume_closedBall (Fin k) (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Exact formula for the `addHaarScalarFactor` defining Mathlib's `euclideanHausdorffMeasure`:
`addHaarScalarFactor volume μH[k] = ω_k / 2^k = π^(k/2) / (2^k * Γ(k/2 + 1))`. -/
theorem addHaarScalarFactor_volume_hausdorffMeasure_eq (k : ℕ) :
    ((Measure.addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin k)))
        (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k))) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)) /
        (2 : ℝ≥0∞) ^ k := by
  have huniq := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure (EuclideanSpace ℝ (Fin k)))
    (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k)))
  have heval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin k)) =>
    m (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) huniq
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hH : (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k)))
      (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) = (2 : ℝ≥0∞) ^ k := by
    simpa [hfin] using hausdorffMeasure_closedBall_eq_two_pow (E := EuclideanSpace ℝ (Fin k))
  rw [volume_closedBall_euclideanSpace_eq k, smul_apply, ENNReal.smul_def, smul_eq_mul, hH] at heval
  rw [heval, ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]

/-- **Explicit Normalization of `μHE[k]`:**
for every `k : ℕ` and every extended metric space `X`,
`μHE[k] = (π^(k/2) / (2^k * Γ(k/2 + 1))) • μH[k]`. -/
theorem euclideanHausdorffMeasure_eq_smul_hausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (μHE[k] : Measure X) =
      (ENNReal.ofReal (Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)) /
        (2 : ℝ≥0∞) ^ k) • (μH[(k : ℝ)] : Measure X) := by
  rw [Measure.euclideanHausdorffMeasure_def, ← addHaarScalarFactor_volume_hausdorffMeasure_eq k]
  ext s _
  rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- In dimension `1`, normalized Euclidean Hausdorff measure `μHE[1]` coincides with `μH[1]`. -/
@[simp]
theorem euclideanHausdorffMeasure_one
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[1] : Measure X) = (μH[(1 : ℝ)] : Measure X) := by
  rw [euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 1]
  have hval : Real.sqrt Real.pi ^ 1 / Real.Gamma ((1 : ℝ) / 2 + 1) = 2 := by
    rw [pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt]
  rw [Nat.cast_one, hval, pow_one]
  have h2 : ENNReal.ofReal 2 / (2 : ℝ≥0∞) = 1 := by
    have hof : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [hof, ENNReal.div_self (by norm_num) (by norm_num)]
  rw [h2, one_smul]

/-- In dimension `2`, normalized Euclidean Hausdorff measure satisfies
`μHE[2] = (π / 4) • μH[2]`. -/
theorem euclideanHausdorffMeasure_two
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[2] : Measure X) = (ENNReal.ofReal Real.pi / 4) • (μH[(2 : ℝ)] : Measure X) := by
  rw [euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2]
  have hval : Real.sqrt Real.pi ^ 2 / Real.Gamma ((2 : ℝ) / 2 + 1) = Real.pi := by
    rw [Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one]
  rw [Nat.cast_ofNat, hval]
  norm_num

end

end ConvexGeom
