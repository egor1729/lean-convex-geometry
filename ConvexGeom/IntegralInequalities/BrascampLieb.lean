/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnPosition
public import ConvexGeom.IntegralInequalities.GeometricBrascampLieb
public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Volume.MonotoneTransport

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Loomis–Whitney, Rank-1 Brascamp–Lieb, and Barthe's Reverse Brascamp–Lieb

This module establishes the Loomis–Whitney inequality, deduces the rank-1 geometric
**Brascamp–Lieb** inequality from `ConvexGeom.brascamp_lieb_geometric`, and proves Barthe's
measurable rank-1 geometric **Reverse Brascamp–Lieb** inequality via monotone Gaussian quantile
transport (`ConvexGeom.exists_gaussian_quantile_transport`).

## Main statements

* `ConvexGeom.loomis_whitney_lintegral`, `ConvexGeom.loomis_whitney_pi`,
  `ConvexGeom.loomis_whitney`: Loomis–Whitney inequality
  `vol_d(K)^(d - 1) ≤ ∏ i, vol_{d - 1}(P_{e_i⊥}(K))`.
* `ConvexGeom.brascamp_lieb_rankOne`: rank-1 geometric Brascamp–Lieb inequality for arbitrary
  measurable `ℝ≥0∞`-valued functions (corollary of `brascamp_lieb_geometric`).
* `ConvexGeom.reverse_brascamp_lieb_rankOne`: Barthe's rank-1 geometric reverse Brascamp–Lieb
  inequality for arbitrary measurable `ℝ≥0∞`-valued functions.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 6.
* [F. Barthe, *On a reverse form of the Brascamp–Lieb inequality*][barthe1998].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Multilinear Hölder and the Loomis–Whitney Inequality -/

section LoomisWhitney

/-- **Functional Loomis–Whitney Inequality (Ball, Lecture 6):**
on `Fin (n + 2) → ℝ` (dimension `d = n + 2 ≥ 2`), for any family of measurable functions
`f i : (Fin (n + 1) → ℝ) → ℝ≥0∞`:
$$\int_{\mathbb{R}^{n+2}} \prod_{i=0}^{n+1} f_i(\pi_i(x))^{\frac{1}{n+1}}\,dx
  \le \prod_{i=0}^{n+1} \left(\int_{\mathbb{R}^{n+1}} f_i(y)\,dy\right)^{\frac{1}{n+1}},$$
where `π_i = Fin.removeNth i` omits coordinate `i`. -/
theorem loomis_whitney_lintegral : ∀ {n : ℕ}
    (f : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin (n + 2) → ℝ, ∏ i : Fin (n + 2), f i (Fin.removeNth i x) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
      ∏ i : Fin (n + 2), (∫⁻ y : Fin (n + 1) → ℝ, f i y) ^ (1 / ((n + 1 : ℕ) : ℝ))
  | 0, f, hf => by
      let e0 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have hmp0 : MeasurePreserving e0 volume volume :=
        volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
      have hfn : ∀ x : Fin 2 → ℝ,
          ∏ i : Fin 2, f i (Fin.removeNth i x) ^ (1 / ((0 + 1 : ℕ) : ℝ)) =
            f 0 (e0.symm (x 1)) * f 1 (e0.symm (x 0)) := fun x => by
        rw [Fin.prod_univ_two]
        simp only [Nat.zero_add, Nat.cast_one, div_one, ENNReal.rpow_one]
        congr 2
        · ext k; fin_cases k; rfl
        · ext k; fin_cases k; rfl
      simp_rw [hfn]
      have hg0 : Measurable (fun t : ℝ => f 0 (e0.symm t)) := (hf 0).comp e0.symm.measurable
      have hg1 : Measurable (fun t : ℝ => f 1 (e0.symm t)) := (hf 1).comp e0.symm.measurable
      have hprod := lintegral_pi_prod_eq_prod (d := 2)
        (fun i t => if i = 0 then f 1 (e0.symm t) else f 0 (e0.symm t))
        (fun i => by fin_cases i <;> simpa using ‹_›)
      have hlhs : ∫⁻ x : Fin 2 → ℝ, f 0 (e0.symm (x 1)) * f 1 (e0.symm (x 0)) =
          ∫⁻ x : Fin 2 → ℝ, ∏ i : Fin 2,
            (if i = 0 then f 1 (e0.symm (x i)) else f 0 (e0.symm (x i))) := by
        congr 1; ext x; rw [Fin.prod_univ_two]; simp [mul_comm]
      rw [hlhs, hprod, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Nat.zero_add,
        Nat.cast_one, div_one, ENNReal.rpow_one]
      rw [mul_comm]
      have h0 := hmp0.symm.lintegral_comp_emb e0.symm.measurableEmbedding (f 0)
      have h1 := hmp0.symm.lintegral_comp_emb e0.symm.measurableEmbedding (f 1)
      rw [h0, h1]
  | n + 1, f, hf => by
      let d : ℕ := n + 1 + 1
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 3) => ℝ) (0 : Fin (n + 3))
      let eIns : ℝ × (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 2) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
      let g : Fin (n + 2) → ℝ → (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
        fun j t z => f j.succ (eIns (t, z))
      have hg_meas_prod : ∀ j : Fin (n + 2),
          Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => g j p.1 p.2) := fun j => by
        change Measurable (fun p => f j.succ (eIns p))
        exact (hf j.succ).comp eIns.measurable
      have hg_meas : ∀ j t, Measurable (g j t) := fun j t =>
        (hg_meas_prod j).comp (measurable_const.prodMk measurable_id)
      have hF : ∀ x : Fin (n + 3) → ℝ,
          ∏ i : Fin (n + 3), f i (Fin.removeNth i x) ^ (1 / ((n + 1 + 1 : ℕ) : ℝ)) =
            f 0 (Fin.tail x) ^ (1 / (d : ℝ)) *
              ∏ j : Fin (n + 2), g j (x 0) (Fin.removeNth j (Fin.tail x)) ^ (1 / (d : ℝ)) :=
                fun x => by
        rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1
        dsimp only [g]
        congr 1
        ext k
        refine Fin.cases ?_ (fun m => ?_) k
        · simp [eIns, Fin.removeNth, Fin.succAbove]
        · simp [eIns, Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]
      simp_rw [hF]
      let Fprod : ℝ × (Fin (n + 2) → ℝ) → ℝ≥0∞ := fun p =>
        f 0 p.2 ^ (1 / (d : ℝ)) *
          ∏ j : Fin (n + 2), g j p.1 (Fin.removeNth j p.2) ^ (1 / (d : ℝ))
      have hFprod_meas : Measurable Fprod := by
        refine (((hf 0).comp measurable_snd).pow_const _).mul ?_
        refine Finset.measurable_fun_prod Finset.univ fun j _ => ?_
        have hrem : Measurable (fun y : Fin (n + 2) → ℝ => Fin.removeNth j y) :=
          (continuous_pi fun k => continuous_apply _).measurable
        exact ((hg_meas_prod j).comp (measurable_fst.prodMk (hrem.comp measurable_snd))).pow_const _
      have hcomp :=
        hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding Fprod
      have hF_eq : (fun x : Fin (n + 3) → ℝ => Fprod (MeasurableEquiv.piFinSuccAbove _ 0 x)) =
          (fun x : Fin (n + 3) → ℝ => f 0 (Fin.tail x) ^ (1 / (d : ℝ)) *
            ∏ j : Fin (n + 2), g j (x 0) (Fin.removeNth j (Fin.tail x)) ^ (1 / (d : ℝ))) := by
        ext x
        simp [Fprod, MeasurableEquiv.piFinSuccAbove_apply]
      rw [hF_eq] at hcomp
      rw [hcomp, Measure.volume_eq_prod, lintegral_prod _ hFprod_meas.aemeasurable]
      have hinner : ∀ t : ℝ,
          ∫⁻ y : Fin (n + 2) → ℝ, Fprod (t, y) ≤
            (∫⁻ y : Fin (n + 2) → ℝ, f 0 y) ^ (1 / (d : ℝ)) *
              ∏ j : Fin (n + 2), (∫⁻ z : Fin (n + 1) → ℝ, g j t z) ^ (1 / (d : ℝ)) := fun t => by
        let G : (Fin (n + 2) → ℝ) → ℝ≥0∞ := fun y =>
          ∏ j : Fin (n + 2), g j t (Fin.removeNth j y) ^ (1 / ((n + 1 : ℕ) : ℝ))
        have hG_meas : Measurable G :=
          Finset.measurable_fun_prod Finset.univ fun j _ =>
            ((hg_meas j t).comp (continuous_pi fun k => continuous_apply _).measurable).pow_const _
        have hrewrite : ∀ y : Fin (n + 2) → ℝ,
            Fprod (t, y) = f 0 y ^ (1 / (d : ℝ)) * G y ^ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) :=
              fun y => by
          dsimp only [Fprod, G]
          congr 1
          rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp [hd_pos.ne', hd1_pos.ne']
        simp_rw [hrewrite]
        have hsum_exp : (1 : ℝ) / (d : ℝ) + ((n + 1 : ℕ) : ℝ) / (d : ℝ) = 1 := by
          rw [← add_div]
          have hnum : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = (d : ℝ) := by
            dsimp only [d]; push_cast; ring
          rw [hnum, div_self hd_pos.ne']
        have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
          (hf 0).aemeasurable hG_meas.aemeasurable (by positivity) (by positivity) hsum_exp
        have hih := loomis_whitney_lintegral (n := n) (fun j => g j t) (fun j => hg_meas j t)
        calc
          ∫⁻ y, f 0 y ^ (1 / (d : ℝ)) * G y ^ (((n + 1 : ℕ) : ℝ) / (d : ℝ))
            ≤ (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) * (∫⁻ y, G y) ^ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) := hhold
          _ ≤ (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
                (∏ j : Fin (n + 2), (∫⁻ z, g j t z) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^
                  (((n + 1 : ℕ) : ℝ) / (d : ℝ)) := by gcongr
          _ = (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
                ∏ j : Fin (n + 2), (∫⁻ z, g j t z) ^ (1 / (d : ℝ)) := by
              congr 1
              rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← ENNReal.rpow_mul]
              congr 1
              field_simp [hd_pos.ne', hd1_pos.ne']
      let h : Fin (n + 2) → ℝ → ℝ≥0∞ := fun j t => ∫⁻ z : Fin (n + 1) → ℝ, g j t z
      have hh_meas : ∀ j, Measurable (h j) := fun j =>
        (hg_meas_prod j).lintegral_prod_right'
      have houter : ∫⁻ t : ℝ, ∏ j : Fin (n + 2), h j t ^ (1 / (d : ℝ)) ≤
          ∏ j : Fin (n + 2), (∫⁻ t : ℝ, h j t) ^ (1 / (d : ℝ)) :=
        ENNReal.lintegral_prod_norm_pow_le Finset.univ
          (fun j _ => (hh_meas j).aemeasurable)
          (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [d]; push_cast
            have hne : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
            field_simp [hne]; ring)
          (fun _ _ => by positivity)
      have htonelli : ∀ j : Fin (n + 2), ∫⁻ t : ℝ, h j t = ∫⁻ y : Fin (n + 2) → ℝ, f j.succ y :=
        fun j => by
        dsimp only [h, g]
        rw [← lintegral_prod _ (hg_meas_prod j).aemeasurable, ← Measure.volume_eq_prod]
        have hmpj := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
        exact hmpj.lintegral_comp_emb eIns.measurableEmbedding (f j.succ)
      have hh_prod_meas : Measurable (fun t : ℝ => ∏ j : Fin (n + 2), h j t ^ (1 / (d : ℝ))) :=
        Finset.measurable_fun_prod Finset.univ fun j _ => (hh_meas j).pow_const _
      calc
        ∫⁻ t : ℝ, ∫⁻ y : Fin (n + 2) → ℝ, Fprod (t, y)
          ≤ ∫⁻ t : ℝ, (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
              ∏ j : Fin (n + 2), h j t ^ (1 / (d : ℝ)) :=
            lintegral_mono hinner
        _ = (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
              ∫⁻ t : ℝ, ∏ j : Fin (n + 2), h j t ^ (1 / (d : ℝ)) :=
            lintegral_const_mul _ hh_prod_meas
        _ ≤ (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
              ∏ j : Fin (n + 2), (∫⁻ t : ℝ, h j t) ^ (1 / (d : ℝ)) := by gcongr
        _ = (∫⁻ y, f 0 y) ^ (1 / (d : ℝ)) *
              ∏ j : Fin (n + 2), (∫⁻ y, f j.succ y) ^ (1 / (d : ℝ)) := by
            simp_rw [htonelli]
        _ = ∏ i : Fin (n + 3), (∫⁻ y, f i y) ^ (1 / (d : ℝ)) :=
            (Fin.prod_univ_succ (fun i : Fin (n + 3) => (∫⁻ y, f i y) ^ (1 / (d : ℝ)))).symm

/-- **Geometric Loomis–Whitney Inequality on `Fin d → ℝ` (`d ≥ 2`, Ball, Lecture 6):**
for any measurable set `K ⊆ Fin d → ℝ` and any family of measurable sets `P i ⊆ Fin (d - 1) → ℝ`
covering the coordinate projections `Fin.removeNth i '' K ⊆ P i`:
$$\mathrm{vol}(K)^{d - 1} \le \prod_{i} \mathrm{vol}(P_i).$$ -/
theorem loomis_whitney_pi {n : ℕ} {K : Set (Fin (n + 2) → ℝ)} (hKm : MeasurableSet K)
    {P : Fin (n + 2) → Set (Fin (n + 1) → ℝ)} (hPm : ∀ i, MeasurableSet (P i))
    (hKP : ∀ i, Fin.removeNth i '' K ⊆ P i) :
    volume K ^ (n + 1) ≤ ∏ i : Fin (n + 2), volume (P i) := by
  let f : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun i => (P i).indicator 1
  have hf : ∀ i, Measurable (f i) := fun i => measurable_const.indicator (hPm i)
  have hlw := loomis_whitney_lintegral f hf
  have hle : K.indicator (1 : (Fin (n + 2) → ℝ) → ℝ≥0∞) ≤
      fun x => ∏ i : Fin (n + 2), f i (Fin.removeNth i x) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, Pi.one_apply]
      have hprod : ∏ i : Fin (n + 2), f i (Fin.removeNth i x) ^ (1 / ((n + 1 : ℕ) : ℝ)) = 1 :=
        Finset.prod_eq_one fun i _ => by
          have hi : Fin.removeNth i x ∈ P i := hKP i ⟨x, hx, rfl⟩
          simp [f, indicator_of_mem hi]
      rw [hprod]
    · simp [indicator_of_notMem hx]
  have hvol_le : volume K ≤ ∏ i : Fin (n + 2), volume (P i) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
    calc
      volume K = ∫⁻ x, K.indicator 1 x := (lintegral_indicator_one hKm).symm
      _ ≤ ∫⁻ x, ∏ i, f i (Fin.removeNth i x) ^ (1 / ((n + 1 : ℕ) : ℝ)) := lintegral_mono hle
      _ ≤ ∏ i, (∫⁻ y, f i y) ^ (1 / ((n + 1 : ℕ) : ℝ)) := hlw
      _ = ∏ i, volume (P i) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [lintegral_indicator_one (hPm i)]
  have hpow := pow_le_pow_left hvol_le (n + 1)
  have hrhs : (∏ i : Fin (n + 2), volume (P i) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) =
      ∏ i : Fin (n + 2), volume (P i) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity),
      ENNReal.rpow_one]
  rwa [hrhs] at hpow

/-- **Geometric Loomis–Whitney Inequality for Compact Sets on `E` (Ball, Lecture 6):**
for any orthonormal basis `b : OrthonormalBasis (Fin (n + 2)) ℝ E` of an `(n + 2)`-dimensional
inner product space `E` and any compact `K ⊆ E`:
$$\mathrm{vol}(K)^{n + 1} \le \prod_{i=0}^{n+1} \mathrm{vol}(\pi_i(b.\mathrm{repr}(K))),$$
where `π_i` drops the `i`-th coordinate in the basis `b`. -/
theorem loomis_whitney {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E)
    {K : Set E} (hKc : IsCompact K) :
    volume K ^ (n + 1) ≤
      ∏ i : Fin (n + 2),
        volume ((fun x : E => Fin.removeNth i (WithLp.ofLp (b.repr x))) '' K) := by
  let ψ : E → (Fin (n + 2) → ℝ) := fun x => WithLp.ofLp (b.repr x)
  have hψ_cont : Continuous ψ :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 2) => ℝ)).comp b.repr.continuous
  have hmp_ofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 2)) → Fin (n + 2) → ℝ)
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 2))
  have hmp : MeasurePreserving ψ volume volume :=
    hmp_ofLp.comp b.repr.measurePreserving
  have hψK_comp : IsCompact (ψ '' K) := hKc.image hψ_cont
  have hvol_eq : volume (ψ '' K) = volume K := by
    have hpre : ψ ⁻¹' (ψ '' K) = K := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hby : b.repr y = b.repr x := WithLp.ofLp_injective 2 hxy
        exact (b.repr.injective hby) ▸ hy
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hmp.measure_preimage hψK_comp.isClosed.measurableSet.nullMeasurableSet, hpre]
  have hrem_cont : ∀ i : Fin (n + 2), Continuous (Fin.removeNth i : (Fin (n + 2) → ℝ) → _) :=
    fun i => continuous_pi fun k => continuous_apply _
  have hP_comp : ∀ i, IsCompact (Fin.removeNth i '' (ψ '' K)) := fun i =>
    hψK_comp.image (hrem_cont i)
  have hlw := loomis_whitney_pi hψK_comp.isClosed.measurableSet
    (fun i => (hP_comp i).isClosed.measurableSet) (fun _ => Subset.rfl)
  rw [hvol_eq] at hlw
  refine hlw.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  congr 1
  ext y
  simp [ψ]

end LoomisWhitney

/-! ### 2. Rank-1 Geometric Brascamp–Lieb Inequality (Barthe 1998; Ball, Lecture 6) -/

section BrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: injectivity of any transport map `x ↦ ∑ i, (c i * T i ⟪x, u i⟫) • u i` built from a
John decomposition and strictly increasing 1D maps `T i`. -/
private lemma transport_injective {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (h : IsJohnDecomposition u c) {T : ι → ℝ → ℝ} (hT : ∀ i, StrictMono (T i)) :
    Function.Injective (fun x : E => ∑ i, (c i * T i ⟪x, u i⟫) • u i) := by
  intro x y hxy
  dsimp only at hxy
  by_contra hne
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [h.norm_sq_eq_sum (x - y)] at hnorm_pos
  have hex : ∃ i₀ : ι, ⟪x - y, u i₀⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i, c i * ⟪x - y, u i⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, zero_pow two_ne_zero, mul_zero]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_nn : ∀ i : ι, 0 ≤ c i * (T i ⟪x, u i⟫ - T i ⟪y, u i⟫) * ⟪x - y, u i⟫ := fun i => by
    rw [inner_sub_left]
    rcases lt_trichotomy ⟪x, u i⟫ ⟪y, u i⟫ with hlt | heq | hgt
    · have hTlt : T i ⟪x, u i⟫ < T i ⟪y, u i⟫ := hT i hlt
      have hprod : 0 ≤ (T i ⟪x, u i⟫ - T i ⟪y, u i⟫) * (⟪x, u i⟫ - ⟪y, u i⟫) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hTlt.le) (sub_nonpos.mpr hlt.le)
      rw [mul_assoc]
      exact mul_nonneg (h.weight_pos i).le hprod
    · simp [heq]
    · have hTgt : T i ⟪y, u i⟫ < T i ⟪x, u i⟫ := hT i hgt
      have hprod : 0 ≤ (T i ⟪x, u i⟫ - T i ⟪y, u i⟫) * (⟪x, u i⟫ - ⟪y, u i⟫) :=
        mul_nonneg (sub_nonneg.mpr hTgt.le) (sub_nonneg.mpr hgt.le)
      rw [mul_assoc]
      exact mul_nonneg (h.weight_pos i).le hprod
  have hterm_pos : 0 < c i₀ * (T i₀ ⟪x, u i₀⟫ - T i₀ ⟪y, u i₀⟫) * ⟪x - y, u i₀⟫ := by
    rw [inner_sub_left] at hi₀ ⊢
    have hne' : ⟪x, u i₀⟫ ≠ ⟪y, u i₀⟫ := sub_ne_zero.mp hi₀
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hTlt : T i₀ ⟪x, u i₀⟫ < T i₀ ⟪y, u i₀⟫ := hT i₀ hlt
      rw [mul_assoc]
      exact mul_pos (h.weight_pos i₀)
        (mul_pos_of_neg_of_neg (sub_neg.mpr hTlt) (sub_neg.mpr hlt))
    · have hTgt : T i₀ ⟪y, u i₀⟫ < T i₀ ⟪x, u i₀⟫ := hT i₀ hgt
      rw [mul_assoc]
      exact mul_pos (h.weight_pos i₀)
        (mul_pos (sub_pos.mpr hTgt) (sub_pos.mpr hgt))
  have hsum_pos : 0 < ∑ i, c i * (T i ⟪x, u i⟫ - T i ⟪y, u i⟫) * ⟪x - y, u i⟫ :=
    Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hinner_zero :
      ⟪(∑ i, (c i * T i ⟪x, u i⟫) • u i) - (∑ i, (c i * T i ⟪y, u i⟫) • u i), x - y⟫ = 0 := by
    rw [hxy, sub_self, inner_zero_left]
  have hinner_eq :
      ⟪(∑ i, (c i * T i ⟪x, u i⟫) • u i) - (∑ i, (c i * T i ⟪y, u i⟫) • u i), x - y⟫ =
        ∑ i, c i * (T i ⟪x, u i⟫ - T i ⟪y, u i⟫) * ⟪x - y, u i⟫ := by
    rw [← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, inner_smul_left, RCLike.conj_to_real, real_inner_comm (u i) (x - y)]
    ring
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: Fréchet derivative of `x ↦ ∑ i, (c i * T i ⟪x, u i⟫) • u i` is
`∑ i, (c i * T' i ⟪x, u i⟫) • InnerProductSpace.rankOne ℝ (u i) (u i)`. -/
private lemma hasFDerivAt_transport {ι : Type*} [Fintype ι] (u : ι → E) (c : ι → ℝ)
    (T T' : ι → ℝ → ℝ) (x : E) (hT : ∀ i, HasDerivAt (T i) (T' i ⟪x, u i⟫) ⟪x, u i⟫) :
    HasFDerivAt (fun z : E => ∑ i, (c i * T i ⟪z, u i⟫) • u i)
      (∑ i, (c i * T' i ⟪x, u i⟫) • InnerProductSpace.rankOne ℝ (u i) (u i)) x := by
  have hterm : ∀ i : ι,
      HasFDerivAt (fun z : E => (c i * T i ⟪z, u i⟫) • u i)
        ((c i * T' i ⟪x, u i⟫) • InnerProductSpace.rankOne ℝ (u i) (u i)) x := fun i => by
    have hlin : HasFDerivAt (fun z : E => ⟪z, u i⟫) (innerSL ℝ (u i)) x := by
      have heq : (fun z : E => ⟪z, u i⟫) = (innerSL ℝ (u i) : E → ℝ) := by
        ext z; exact real_inner_comm (u i) z
      rw [heq]
      exact (innerSL ℝ (u i)).hasFDerivAt
    have hcomp : HasFDerivAt (fun z : E => T i ⟪z, u i⟫) (T' i ⟪x, u i⟫ • innerSL ℝ (u i)) x :=
      (hT i).comp_hasFDerivAt x hlin
    have hsmul : HasFDerivAt (fun z : E => c i * T i ⟪z, u i⟫)
        (c i • (T' i ⟪x, u i⟫ • innerSL ℝ (u i))) x := hcomp.const_mul (c i)
    have hvec := hsmul.smul_const (u i)
    convert hvec using 1
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      InnerProductSpace.rankOne_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  exact HasFDerivAt.fun_sum fun i _ => hterm i

/-- **Rank-1 Geometric Brascamp–Lieb Inequality (Ball, Lecture 6; Barthe 1998):**
for a John decomposition `IsJohnDecomposition u c` on `E` and measurable functions
`f : ι → ℝ → ℝ≥0∞`:
$$\int_E \prod_i f_i(\langle x, u_i\rangle)^{c_i}\,dx
  \le \prod_i \left(\int_{\mathbb{R}} f_i(t)\,dt\right)^{c_i}.$$
Derived directly as a rank-1 corollary of `ConvexGeom.brascamp_lieb_geometric`. -/
theorem brascamp_lieb_rankOne {ι : Type*} [Fintype ι]
    {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i ⟪x, u i⟫ ^ c i ≤ ∏ i, (∫⁻ t : ℝ, f i t) ^ c i := by
  let B : ∀ _ : ι, E →ₗ[ℝ] ℝ := fun i => (innerSL ℝ (u i)).toLinearMap
  have hB_adj : ∀ i (t : ℝ), LinearMap.adjoint (B i) t = t • u i := fun i t => by
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right, inner_smul_right]
    simp [B, real_inner_comm]
  have hdatum : IsGeometricBrascampLiebDatum B c := by
    refine ⟨h.weight_pos, fun i => ?_, ?_⟩
    · ext
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hB_adj, one_smul]
      simp [B, h.norm_eq_one i]
    · ext x
      have hx := h.sum_smul_inner x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.id_apply, hB_adj, smul_smul, B, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      simpa [real_inner_comm] using hx
  have hmain := brascamp_lieb_geometric hdatum hf
  convert hmain using 2
  ext x
  refine Finset.prod_congr rfl fun i _ => ?_
  change f i ⟪x, u i⟫ ^ c i = f i ⟪u i, x⟫ ^ c i
  rw [real_inner_comm]

end BrascampLieb

/-! ### 3. Barthe's Reverse Brascamp–Lieb Inequality (Barthe 1998) -/

section ReverseBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma prod_gaussianPDFReal_rpow_eq_stdGaussianDensity {ι : Type*} [Fintype ι]
    {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c) (x : E) :
    ∏ i, gaussianPDFReal 0 1 ⟪x, u i⟫ ^ c i = stdGaussianDensity x := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hγ_form : ∀ t : ℝ,
      gaussianPDFReal 0 1 t = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) :=
    fun t => by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le]
    ring_nf
  have hterm : ∀ i, gaussianPDFReal 0 1 ⟪x, u i⟫ ^ c i =
      (2 * Real.pi) ^ (-c i / 2) * Real.exp (-(c i * ⟪x, u i⟫ ^ 2) / 2) := fun i => by
    rw [hγ_form, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul h2pi_pos.le, ← Real.exp_mul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [← Real.rpow_sum_of_pos h2pi_pos]
  unfold stdGaussianDensity
  congr 1
  · congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, h.sum_weights]
  · congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, h.norm_sq_eq_sum x]

private lemma reverse_brascamp_lieb_rankOne_of_lt_top {ι : Type*} [Fintype ι]
    {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hf_ne_top : ∀ i t, f i t ≠ ⊤) (hf_int_lt_top : ∀ i, ∫⁻ t : ℝ, f i t < ⊤)
    {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z := by
  by_cases hzero : ∃ i, ∫⁻ t : ℝ, f i t = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hi₀, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)])]
    exact zero_le
  push Not at hzero
  let γ : ℝ → ℝ := gaussianPDFReal 0 1
  let M : ι → ℝ := fun i => (∫⁻ t : ℝ, f i t).toReal
  have hM_pos : ∀ i, 0 < M i := fun i =>
    ENNReal.toReal_pos (hzero i) (hf_int_lt_top i).ne
  have hM_ofReal : ∀ i, ENNReal.ofReal (M i) = ∫⁻ t : ℝ, f i t := fun i =>
    ENNReal.ofReal_toReal (hf_int_lt_top i).ne
  let g : ι → ℝ → ℝ := fun i t => (f i t).toReal / M i
  have hg_meas : ∀ i, Measurable (g i) := fun i =>
    (hf i).ennreal_toReal.div_const (M i)
  have hg_nn : ∀ i t, 0 ≤ g i t := fun i t =>
    div_nonneg ENNReal.toReal_nonneg (hM_pos i).le
  have hg_int : ∀ i, Integrable (g i) volume := fun i =>
    (integrable_toReal_of_lintegral_ne_top (hf i).aemeasurable
      (hf_int_lt_top i).ne).div_const (M i)
  have hg_one : ∀ i, ∫ t : ℝ, g i t = 1 := fun i => by
    dsimp only [g]
    rw [integral_div,
      integral_toReal (hf i).aemeasurable (ae_of_all _ fun t => (hf_ne_top i t).lt_top),
      div_self (hM_pos i).ne']
  have hg_mul_ofReal : ∀ i t, ENNReal.ofReal (M i * g i t) = f i t := fun i t => by
    dsimp only [g]
    rw [mul_div_cancel₀ _ (hM_pos i).ne', ENNReal.ofReal_toReal (hf_ne_top i t)]
  choose S E_good hS_mono hE_meas hE_null hE_pos hE_deriv using
    fun i => exists_gaussian_quantile_transport (hg_meas i) (hg_nn i) (hg_int i) (hg_one i)
  let S' : ι → ℝ → ℝ := fun i y => γ y / g i (S i y)
  let Ψ : E → E := fun x => ∑ i, (c i * S i ⟪x, u i⟫) • u i
  let DΨ : E → (E →L[ℝ] E) :=
    fun x => ∑ i, (c i * S' i ⟪x, u i⟫) • InnerProductSpace.rankOne ℝ (u i) (u i)
  let s : Set E := {x : E | ∀ i, ⟪x, u i⟫ ∈ E_good i}
  have hs_meas : MeasurableSet s := by
    have heq : s = ⋂ i : ι, (fun x : E => ⟪x, u i⟫) ⁻¹' E_good i := by
      ext x; simp [s]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (continuous_id.inner continuous_const).measurable (hE_meas i)
  have hs_compl_null : volume sᶜ = 0 := by
    have heq : sᶜ = ⋃ i : ι, {x : E | ⟪x, u i⟫ ∈ (E_good i)ᶜ} := by
      ext x; simp [s]
    rw [heq]
    refine measure_iUnion_null fun i => measure_preimage_inner_null ?_ (hE_null i)
    intro hu0
    have h1 := h.norm_eq_one i
    rw [hu0, norm_zero] at h1
    norm_num at h1
  have hΨ_inj : Function.Injective Ψ := transport_injective h hS_mono
  have hΨ_fderiv : ∀ x ∈ s, HasFDerivAt Ψ (DΨ x) x := fun x hx =>
    hasFDerivAt_transport u c S S' x fun i => hE_deriv i ⟪x, u i⟫ (hx i)
  have hpt : ∀ x ∈ s,
      (∏ i, ENNReal.ofReal (M i) ^ c i) * ENNReal.ofReal (stdGaussianDensity x) ≤
        ENNReal.ofReal |(DΨ x).det| * H (Ψ x) := fun x hx => by
    have hg_pos_x : ∀ i, 0 < g i (S i ⟪x, u i⟫) := fun i => hE_pos i ⟪x, u i⟫ (hx i)
    have hS'_pos_x : ∀ i, 0 < S' i ⟪x, u i⟫ := fun i =>
      div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (hg_pos_x i)
    have hMg_pos_x : ∀ i, 0 < M i * g i (S i ⟪x, u i⟫) := fun i =>
      mul_pos (hM_pos i) (hg_pos_x i)
    have hprod_γ : ∏ i, γ ⟪x, u i⟫ ^ c i = stdGaussianDensity x :=
      prod_gaussianPDFReal_rpow_eq_stdGaussianDensity h x
    have hdet_eq : (DΨ x).det =
        LinearMap.det (∑ i, (c i * S' i ⟪x, u i⟫) • rankOne (u i) (u i)) := by
      change LinearMap.det (DΨ x : E →ₗ[ℝ] E) = _
      congr 1; ext v; simp [DΨ, rankOne_apply, real_inner_comm]
    have hdet_ge : ∏ i, S' i ⟪x, u i⟫ ^ c i ≤ (DΨ x).det := by
      rw [hdet_eq]
      exact h.det_sum_rankOne_ge_prod hS'_pos_x
    have hdet_nn : 0 ≤ (DΨ x).det :=
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hS'_pos_x i).le _).trans hdet_ge
    have hsplit : (∏ i, M i ^ c i) * stdGaussianDensity x =
        (∏ i, S' i ⟪x, u i⟫ ^ c i) * ∏ i, (M i * g i (S i ⟪x, u i⟫)) ^ c i := by
      rw [← hprod_γ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.mul_rpow (hM_pos i).le (gaussianPDFReal_pos 0 1 _ one_ne_zero).le,
        ← Real.mul_rpow (hS'_pos_x i).le (hMg_pos_x i).le]
      congr 1
      dsimp only [S', γ]
      field_simp [(hg_pos_x i).ne']
    have hreal_le : (∏ i, M i ^ c i) * stdGaussianDensity x ≤
        |(DΨ x).det| * ∏ i, (M i * g i (S i ⟪x, u i⟫)) ^ c i := by
      rw [hsplit, abs_of_nonneg hdet_nn]
      exact mul_le_mul_of_nonneg_right hdet_ge
        (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hMg_pos_x i).le _)
    have hlhs_eq : (∏ i, ENNReal.ofReal (M i) ^ c i) * ENNReal.ofReal (stdGaussianDensity x) =
        ENNReal.ofReal ((∏ i, M i ^ c i) * stdGaussianDensity x) := by
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hM_pos i).le _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hM_pos i).le _)]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hM_pos i)
    have hmid_eq : ENNReal.ofReal (|(DΨ x).det| * ∏ i, (M i * g i (S i ⟪x, u i⟫)) ^ c i) =
        ENNReal.ofReal |(DΨ x).det| * ∏ i, f i (S i ⟪x, u i⟫) ^ c i := by
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hMg_pos_x i).le _)]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← ENNReal.ofReal_rpow_of_pos (hMg_pos_x i), hg_mul_ofReal]
    calc
      (∏ i, ENNReal.ofReal (M i) ^ c i) * ENNReal.ofReal (stdGaussianDensity x)
        = ENNReal.ofReal ((∏ i, M i ^ c i) * stdGaussianDensity x) := hlhs_eq
      _ ≤ ENNReal.ofReal (|(DΨ x).det| * ∏ i, (M i * g i (S i ⟪x, u i⟫)) ^ c i) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal |(DΨ x).det| * ∏ i, f i (S i ⟪x, u i⟫) ^ c i := hmid_eq
      _ ≤ ENNReal.ofReal |(DΨ x).det| * H (Ψ x) := by
          gcongr
          exact hdom (fun i => S i ⟪x, u i⟫)
  have hgauss_s : ∫⁻ x in s, ENNReal.ofReal (stdGaussianDensity x) = 1 := by
    have hs_ae : s =ᵐ[volume] (Set.univ : Set E) := ae_eq_univ.mpr hs_compl_null
    rw [Measure.restrict_congr_set hs_ae, Measure.restrict_univ]
    exact lintegral_stdGaussianDensity_eq_one
  calc
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i
      = ∏ i, ENNReal.ofReal (M i) ^ c i := by simp_rw [hM_ofReal]
    _ = (∏ i, ENNReal.ofReal (M i) ^ c i) *
          ∫⁻ x in s, ENNReal.ofReal (stdGaussianDensity x) := by
        rw [hgauss_s, mul_one]
    _ = ∫⁻ x in s, (∏ i, ENNReal.ofReal (M i) ^ c i) *
          ENNReal.ofReal (stdGaussianDensity x) :=
        (lintegral_const_mul _ measurable_stdGaussianDensity.ennreal_ofReal).symm
    _ ≤ ∫⁻ x in s, ENNReal.ofReal |(DΨ x).det| * H (Ψ x) := setLIntegral_mono' hs_meas hpt
    _ = ∫⁻ z in Ψ '' s, H z :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs_meas
          (fun x hx => (hΨ_fderiv x hx).hasFDerivWithinAt) hΨ_inj.injOn H).symm
    _ ≤ ∫⁻ z : E, H z := setLIntegral_le_lintegral _ _

/-- **Barthe's Reverse Brascamp–Lieb Inequality (Measurable Rank-1 Geometric Form, Barthe 1998):**
for a John decomposition `IsJohnDecomposition u c` on `E`, arbitrary measurable functions
`f : ι → ℝ → ℝ≥0∞`, and any `H : E → ℝ≥0∞` satisfying
$$\prod_i f_i(y_i)^{c_i} \le H\!\left(\sum_i (c_i y_i) u_i\right)
  \qquad (\forall y : \iota \to \mathbb{R}),$$
we have
$$\prod_i \left(\int_{\mathbb{R}} f_i(t)\,dt\right)^{c_i} \le \int_E H(z)\,dz.$$ -/
theorem reverse_brascamp_lieb_rankOne {ι : Type*} [Fintype ι]
    {u : ι → E} {c : ι → ℝ} (h : IsJohnDecomposition u c)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z := by
  by_cases hzero_f : ∃ i, ∫⁻ t : ℝ, f i t = 0
  · obtain ⟨i₀, hi₀⟩ := hzero_f
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hi₀, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)])]
    exact zero_le
  push Not at hzero_f
  let fn : ℕ → ι → ℝ → ℝ≥0∞ := fun n i =>
    (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun t => min (f i t) (n : ℝ≥0∞))
  have hfn_meas : ∀ n i, Measurable (fn n i) := fun n i =>
    ((hf i).min measurable_const).indicator measurableSet_Icc
  have hfn_le : ∀ n i t, fn n i t ≤ f i t := fun n i t => by
    dsimp only [fn]
    by_cases ht : t ∈ Icc (-(n : ℝ)) (n : ℝ)
    · rw [indicator_of_mem ht]; exact min_le_left _ _
    · rw [indicator_of_notMem ht]; exact zero_le
  have hfn_ne_top : ∀ n i t, fn n i t ≠ ⊤ := fun n i t => by
    have hle : fn n i t ≤ (n : ℝ≥0∞) := by
      dsimp only [fn]
      by_cases ht : t ∈ Icc (-(n : ℝ)) (n : ℝ)
      · rw [indicator_of_mem ht]; exact min_le_right _ _
      · rw [indicator_of_notMem ht]; exact zero_le
    exact (hle.trans_lt (ENNReal.natCast_lt_top n)).ne
  have hfn_int_lt_top : ∀ n i, ∫⁻ t : ℝ, fn n i t < ⊤ := fun n i => by
    have hle : ∀ t : ℝ, fn n i t ≤
        (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun _ => (n : ℝ≥0∞)) t := fun t => by
      dsimp only [fn]
      by_cases ht : t ∈ Icc (-(n : ℝ)) (n : ℝ)
      · rw [indicator_of_mem ht, indicator_of_mem ht]; exact min_le_right _ _
      · rw [indicator_of_notMem ht, indicator_of_notMem ht]
    calc
      ∫⁻ t : ℝ, fn n i t
          ≤ ∫⁻ t : ℝ, (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun _ => (n : ℝ≥0∞)) t :=
            lintegral_mono hle
      _ = (n : ℝ≥0∞) * volume (Icc (-(n : ℝ)) (n : ℝ)) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hfn_mono : ∀ i, Monotone (fun n => fn n i) := fun i n m hnm t => by
    dsimp only [fn]
    have hsub : Icc (-(n : ℝ)) (n : ℝ) ⊆ Icc (-(m : ℝ)) (m : ℝ) := by
      have hcast : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      exact Icc_subset_Icc (by linarith) hcast
    by_cases ht : t ∈ Icc (-(n : ℝ)) (n : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem (hsub ht)]
      exact min_le_min_left _ (Nat.cast_le.mpr hnm)
    · rw [indicator_of_notMem ht]; exact zero_le
  have hfn_iSup : ∀ i t, ⨆ n : ℕ, fn n i t = f i t := fun i t => by
    refine le_antisymm (iSup_le fun n => hfn_le n i t) ?_
    by_cases htop : f i t = ⊤
    · rw [htop]
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge |t|
      obtain ⟨N₂, hN₂⟩ := ENNReal.exists_nat_gt ha.ne
      set n := max N₁ N₂
      have ht_mem : t ∈ Icc (-(n : ℝ)) (n : ℝ) := by
        rw [mem_Icc, ← abs_le]
        exact hN₁.trans (Nat.cast_le.mpr (le_max_left N₁ N₂))
      have hval : fn n i t = (n : ℝ≥0∞) := by
        dsimp only [fn]
        rw [indicator_of_mem ht_mem, htop, min_eq_right le_top]
      calc
        a ≤ (N₂ : ℝ≥0∞) := hN₂.le
        _ ≤ (n : ℝ≥0∞) := Nat.cast_le.mpr (le_max_right N₁ N₂)
        _ = fn n i t := hval.symm
        _ ≤ ⨆ k : ℕ, fn k i t := le_iSup (fun k => fn k i t) n
    · obtain ⟨N₁, hN₁⟩ := exists_nat_ge |t|
      obtain ⟨N₂, hN₂⟩ := ENNReal.exists_nat_gt htop
      set n := max N₁ N₂
      have ht_mem : t ∈ Icc (-(n : ℝ)) (n : ℝ) := by
        rw [mem_Icc, ← abs_le]
        exact hN₁.trans (Nat.cast_le.mpr (le_max_left N₁ N₂))
      have hval : fn n i t = f i t := by
        dsimp only [fn]
        rw [indicator_of_mem ht_mem,
          min_eq_left (hN₂.le.trans (Nat.cast_le.mpr (le_max_right N₁ N₂)))]
      rw [← hval]
      exact le_iSup (fun k => fn k i t) n
  have hstep : ∀ n : ℕ, ∏ i, (∫⁻ t : ℝ, fn n i t) ^ c i ≤ ∫⁻ z : E, H z := fun n =>
    reverse_brascamp_lieb_rankOne_of_lt_top h (hfn_meas n) (hfn_ne_top n) (hfn_int_lt_top n)
      fun y => (by
        gcongr with i _
        · exact (h.weight_pos i).le
        · exact hfn_le n i (y i) : ∏ i, fn n i (y i) ^ c i ≤ ∏ i, f i (y i) ^ c i).trans (hdom y)
  have htend_each : ∀ i : ι,
      Tendsto (fun n => (∫⁻ t : ℝ, fn n i t) ^ c i) atTop (𝓝 ((∫⁻ t : ℝ, f i t) ^ c i)) :=
    fun i => by
    have hsup_int : ⨆ n : ℕ, ∫⁻ t : ℝ, fn n i t = ∫⁻ t : ℝ, f i t := by
      rw [← lintegral_iSup (fun n => hfn_meas n i) (hfn_mono i)]
      congr 1; ext t; exact hfn_iSup i t
    have hmono_int : Monotone (fun n => ∫⁻ t : ℝ, fn n i t) := fun n m hnm =>
      lintegral_mono (hfn_mono i hnm)
    have htend_int : Tendsto (fun n => ∫⁻ t : ℝ, fn n i t) atTop (𝓝 (∫⁻ t : ℝ, f i t)) := by
      rw [← hsup_int]
      exact tendsto_atTop_iSup hmono_int
    exact (ENNReal.continuous_rpow_const.tendsto _).comp htend_int
  have hne_zero_each : ∀ i : ι, (∫⁻ t : ℝ, f i t) ^ c i ≠ 0 := fun i =>
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hzero_f i)) (h.weight_pos i).le).ne'
  have htend_prod :
      Tendsto (fun n => ∏ i : ι, (∫⁻ t : ℝ, fn n i t) ^ c i) atTop
        (𝓝 (∏ i : ι, (∫⁻ t : ℝ, f i t) ^ c i)) := by
    classical
    have hgen : ∀ S : Finset ι,
        Tendsto (fun n => ∏ i ∈ S, (∫⁻ t : ℝ, fn n i t) ^ c i) atTop
          (𝓝 (∏ i ∈ S, (∫⁻ t : ℝ, f i t) ^ c i)) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hS'_ne : ∏ i ∈ S', (∫⁻ t : ℝ, f i t) ^ c i ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => hne_zero_each i
        exact ENNReal.Tendsto.mul (htend_each a) (Or.inl (hne_zero_each a)) ih (Or.inl hS'_ne)
    exact hgen Finset.univ
  exact le_of_tendsto htend_prod (Eventually.of_forall hstep)

end ReverseBrascampLieb

end

end ConvexGeom
