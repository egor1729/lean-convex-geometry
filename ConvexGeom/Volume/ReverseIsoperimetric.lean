/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.IntegralInequalities.BrascampLieb
public import ConvexGeom.Affine.JohnEllipsoid
public import ConvexGeom.Volume.Isoperimetric

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ball's Volume Ratio, Reverse Isoperimetric Inequality, and Barthe's Polar Volume Bound

This module applies the rank-1 geometric Brascamp–Lieb and reverse Brascamp–Lieb inequalities to
convex bodies in John's position, establishing Ball's volume-ratio and reverse isoperimetric
theorems (symmetric and general), Barthe's outer volume-ratio polar bound, and the John-position
Gaussian measure bound used in Dvoretzky's theorem.

## Main statements

* `ConvexGeom.volume_le_two_pow_of_john_position_symmetric`,
  `ConvexGeom.ball_volume_ratio_symmetric`, `ConvexGeom.volume_le_simplex_bound_of_john_position`,
  `ConvexGeom.ball_volume_ratio`: Ball's volume ratio theorems for symmetric and general bodies.
* `ConvexGeom.ball_reverse_isoperimetric_symmetric`, `ConvexGeom.ball_reverse_isoperimetric`:
  Ball's reverse isoperimetric inequalities (cube and regular-simplex bounds).
* `ConvexGeom.barthe_polar_volume_of_john_position_symmetric`,
  `ConvexGeom.barthe_outer_volume_ratio_symmetric`: Barthe's `2^d / d!` polar volume lower bound.
* `ConvexGeom.john_position_gaussian_measure_le`: `γ_d(r K) ≤ γ_1([-r, r])^d` in John's position.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lecture 6.
* [F. Barthe, *On a reverse form of the Brascamp–Lieb inequality*][barthe1998].
-/

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

private lemma ennreal_rpow_sum_of_pos {ι : Type*} (s : Finset ι) {a : ℝ≥0∞}
    (ha0 : 0 < a) (hatop : a ≠ ⊤) (f : ι → ℝ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ENNReal.rpow_add _ _ ha0.ne' hatop, ih]

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-b * x)) (Ioi 0) volume := by
  have hgam : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((q + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hgam' : IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-x)) (Ioi 0) volume :=
    hgam.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun x : ℝ => x ^ q * Real.exp (-x))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hgam'
  have hcomp : Integrable
      (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y : ℝ => y ^ q * Real.exp (-y)) (b * x)) volume :=
    h1.comp_mul_left' hb.ne'
  have hscale : IntegrableOn
      (fun x : ℝ => b ^ (-q) * (Ioi (0 : ℝ)).indicator (fun y : ℝ => y ^ q * Real.exp (-y)) (b * x))
      (Ioi 0) volume :=
    (hcomp.const_mul (b ^ (-q))).integrableOn
  refine hscale.congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  rw [indicator_of_mem (mem_Ioi.mpr (mul_pos hb hx)), Real.mul_rpow hb.le (le_of_lt hx),
    ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]


/-! ### 1. Applications: Ball's Volume Ratio, Reverse Isoperimetry, Barthe's Polar Bound, and
Gaussian Measure -/

section Applications

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Ball's Volume Ratio Bound in John's Position (Origin-Symmetric, Ball, Lecture 6):**
if `K : ConvexBody E` is origin-symmetric and in John's position in dimension `d = finrank ℝ E ≥ 1`,
then `volume K ≤ 2 ^ d` (matching the unit cube `[-1, 1]^d`). -/
theorem volume_le_two_pow_of_john_position_symmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) :
    volume (K : Set E) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  obtain ⟨m, u, c, hdecomp, _, hsup⟩ := john_decomposition_of_john_position K hJ
  let f : Fin m → ℝ → ℝ≥0∞ := fun _ => (Icc (-1 : ℝ) 1).indicator 1
  have hf : ∀ i, Measurable (f i) := fun _ => measurable_const.indicator measurableSet_Icc
  have hle : (K : Set E).indicator (1 : E → ℝ≥0∞) ≤ fun x => ∏ i, f i ⟪x, u i⟫ ^ c i := by
    intro x
    by_cases hx : x ∈ (K : Set E)
    · simp only [indicator_of_mem hx, Pi.one_apply]
      have hprod : ∏ i, f i ⟪x, u i⟫ ^ c i = 1 := Finset.prod_eq_one fun i _ => by
        have hupper : ⟪x, u i⟫ ≤ 1 := by
          rw [← hsup i]; exact inner_le_supportFn hx (u i)
        have hlower : -1 ≤ ⟪x, u i⟫ := by
          have hneg : -x ∈ (K : Set E) := hsym x hx
          have := inner_le_supportFn hneg (u i)
          rw [hsup i, inner_neg_left] at this
          linarith
        simp [f, indicator_of_mem (show ⟪x, u i⟫ ∈ Icc (-1 : ℝ) 1 from ⟨hlower, hupper⟩)]
      rw [hprod]
    · simp [indicator_of_notMem hx]
  have hint_f : ∀ i, ∫⁻ t : ℝ, f i t = 2 := fun _ => by
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    norm_num
  calc
    volume (K : Set E) = ∫⁻ x, (K : Set E).indicator 1 x :=
      (lintegral_indicator_one K.isCompact.isClosed.measurableSet).symm
    _ ≤ ∫⁻ x, ∏ i, f i ⟪x, u i⟫ ^ c i := lintegral_mono hle
    _ ≤ ∏ i, (∫⁻ t : ℝ, f i t) ^ c i := brascamp_lieb_rankOne hdecomp hf
    _ = ∏ i, (2 : ℝ≥0∞) ^ c i := by simp_rw [hint_f]
    _ = (2 : ℝ≥0∞) ^ (∑ i, c i) :=
        (ennreal_rpow_sum_of_pos Finset.univ (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num) c).symm
    _ = (2 : ℝ≥0∞) ^ d := by rw [hdecomp.sum_weights, ENNReal.rpow_natCast]

/-- **Ball's Volume Ratio Theorem (Origin-Symmetric, Ball, Lecture 6):**
every origin-symmetric convex body `K` with `0 ∈ interior K` has a linear image `T '' K`
containing the unit Euclidean ball `closedBall 0 1` with `volume (T '' K) ≤ 2 ^ d`. -/
theorem ball_volume_ratio_symmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      volume (T '' (K : Set E)) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by
  obtain ⟨T, hJ⟩ := exists_linearEquiv_isJohnPosition_of_isOriginSymmetric K hsym h0
  let TK : ConvexBody E := mapLinear (T.toContinuousLinearMap) K
  have hTK_coe : (TK : Set E) = T '' (K : Set E) := by simp [TK]
  have hTK_sym : IsOriginSymmetric (TK : Set E) := by
    rw [hTK_coe]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hsym x hx, map_neg T x⟩
  have hvol := volume_le_two_pow_of_john_position_symmetric TK hTK_sym (hTK_coe ▸ hJ)
  exact ⟨T, hJ.1, hTK_coe ▸ hvol⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper (Ball's `(d + 1)`-dimensional cone lifting): a balanced John decomposition `(u, c)` on
`E` lifts to a John decomposition `(v, c')` on `WithLp 2 (E × ℝ)` with
`v i = (-√(d/(d+1)) • u i, 1/√(d+1))` and `c' i = ((d+1)/d) * c i`. -/
private lemma isJohnDecomposition_lift_cone [Nontrivial E] {m : ℕ}
    {u : Fin m → E} {c : Fin m → ℝ}
    (hdecomp : IsJohnDecomposition u c) (hsum0 : ∑ i, c i • u i = 0) :
    IsJohnDecomposition
      (fun i : Fin m => WithLp.toLp 2
        ((-Real.sqrt ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1))) • u i,
          1 / Real.sqrt ((Module.finrank ℝ E : ℝ) + 1)))
      (fun i : Fin m => (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) * c i) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let F := WithLp 2 (E × ℝ)
  let v : Fin m → F := fun i =>
    WithLp.toLp 2 ((-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i, 1 / Real.sqrt ((d : ℝ) + 1))
  let c' : Fin m → ℝ := fun i => (((d : ℝ) + 1) / (d : ℝ)) * c i
  have hv_inner : ∀ (i : Fin m) (z : F),
      ⟪z, v i⟫ = -Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ⟪(WithLp.ofLp z).1, u i⟫ +
        (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1) := fun i z => by
    change ⟪(WithLp.ofLp z).1, (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i⟫ +
        ⟪(WithLp.ofLp z).2, 1 / Real.sqrt ((d : ℝ) + 1)⟫ = _
    rw [inner_smul_right, RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i‖ ^ 2 +
          ‖1 / Real.sqrt ((d : ℝ) + 1)‖ ^ 2 = 1
      rw [norm_smul, hdecomp.norm_eq_one i, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, neg_sq, div_pow, one_pow,
        Real.sq_sqrt (div_nonneg hd_pos.le hd1_pos.le), Real.sq_sqrt hd1_pos.le]
      field_simp [hd1_pos.ne']
    nlinarith [norm_nonneg (v i)]
  · intro i
    exact mul_pos (div_pos hd1_pos hd_pos) (hdecomp.weight_pos i)
  · ext z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, LinearMap.id_apply]
    apply WithLp.ofLp_injective 2
    have h1 : (WithLp.ofLp (∑ i, c' i • (⟪z, v i⟫ • v i))).1 = (WithLp.ofLp z).1 := by
      rw [WithLp.ofLp_sum, Prod.fst_sum]
      have hterm : ∀ i : Fin m,
          (WithLp.ofLp (c' i • (⟪z, v i⟫ • v i))).1 =
            (c i * ⟪(WithLp.ofLp z).1, u i⟫) • u i -
              ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ)) • (c i • u i) := fun i => by
        have hlhs_eq : (WithLp.ofLp (c' i • (⟪z, v i⟫ • v i))).1 =
            (c' i * ⟪z, v i⟫ * (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)))) • u i := by
          change c' i • (⟪z, v i⟫ • ((-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i)) = _
          rw [smul_smul, smul_smul]
        rw [hlhs_eq, hv_inner]
        have hcoeff : c' i * (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ⟪(WithLp.ofLp z).1, u i⟫ +
            (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) *
            (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) =
            c i * ⟪(WithLp.ofLp z).1, u i⟫ - (WithLp.ofLp z).2 / Real.sqrt (d : ℝ) * c i := by
          dsimp only [c']
          have hsq1 : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) =
              (d : ℝ) / ((d : ℝ) + 1) := Real.mul_self_sqrt (div_nonneg hd_pos.le hd1_pos.le)
          have hsq2 : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) + 1) =
              Real.sqrt (d : ℝ) / ((d : ℝ) + 1) := by
            rw [Real.sqrt_div hd_pos.le, div_div, Real.mul_self_sqrt hd1_pos.le]
          have hsqd : Real.sqrt (d : ℝ) / (d : ℝ) = 1 / Real.sqrt (d : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
            rw [Real.sq_sqrt hd_pos.le]
          calc
            ((d : ℝ) + 1) / (d : ℝ) * c i *
                (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ⟪(WithLp.ofLp z).1, u i⟫ +
                  (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) *
                -Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))
              = ((d : ℝ) + 1) / (d : ℝ) * c i *
                  (Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) *
                  ⟪(WithLp.ofLp z).1, u i⟫ -
                ((d : ℝ) + 1) / (d : ℝ) * c i * (WithLp.ofLp z).2 *
                  (Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) / Real.sqrt ((d : ℝ) + 1)) := by ring
            _ = ((d : ℝ) + 1) / (d : ℝ) * c i * ((d : ℝ) / ((d : ℝ) + 1)) *
                  ⟪(WithLp.ofLp z).1, u i⟫ -
                ((d : ℝ) + 1) / (d : ℝ) * c i * (WithLp.ofLp z).2 *
                  (Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) := by rw [hsq1, hsq2]
            _ = c i * ⟪(WithLp.ofLp z).1, u i⟫ -
                (WithLp.ofLp z).2 * (Real.sqrt (d : ℝ) / (d : ℝ)) * c i := by
                field_simp [hd_pos.ne', hd1_pos.ne']
            _ = c i * ⟪(WithLp.ofLp z).1, u i⟫ -
                (WithLp.ofLp z).2 / Real.sqrt (d : ℝ) * c i := by rw [hsqd]; ring
        rw [hcoeff, sub_smul, smul_smul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum0, smul_zero, sub_zero]
      simpa [smul_smul] using hdecomp.sum_smul_inner (WithLp.ofLp z).1
    have h2 : (WithLp.ofLp (∑ i, c' i • (⟪z, v i⟫ • v i))).2 = (WithLp.ofLp z).2 := by
      rw [WithLp.ofLp_sum, Prod.snd_sum]
      have hterm : ∀ i : Fin m,
          (WithLp.ofLp (c' i • (⟪z, v i⟫ • v i))).2 =
            -(1 / Real.sqrt (d : ℝ)) * ⟪(WithLp.ofLp z).1, c i • u i⟫ +
              ((WithLp.ofLp z).2 / (d : ℝ)) * c i := fun i => by
        have hlhs_eq : (WithLp.ofLp (c' i • (⟪z, v i⟫ • v i))).2 =
            c' i * (⟪z, v i⟫ * (1 / Real.sqrt ((d : ℝ) + 1))) := rfl
        rw [hlhs_eq, hv_inner, inner_smul_right]
        have hsq1 : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1)) =
            Real.sqrt (d : ℝ) / ((d : ℝ) + 1) := by
          rw [Real.sqrt_div hd_pos.le, mul_one_div, div_div, Real.mul_self_sqrt hd1_pos.le]
        have hsq2 : (1 / Real.sqrt ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1)) =
            1 / ((d : ℝ) + 1) := by
          rw [mul_comm, one_div_mul_one_div, Real.mul_self_sqrt hd1_pos.le]
        have hsqd : Real.sqrt (d : ℝ) / (d : ℝ) = 1 / Real.sqrt (d : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
          rw [Real.sq_sqrt hd_pos.le]
        dsimp only [c']
        calc
          ((d : ℝ) + 1) / (d : ℝ) * c i *
              ((-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ⟪(WithLp.ofLp z).1, u i⟫ +
                (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1)))
            = -(((d : ℝ) + 1) / (d : ℝ) *
                (Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1)))) *
                (c i * ⟪(WithLp.ofLp z).1, u i⟫) +
              ((d : ℝ) + 1) / (d : ℝ) * c i * (WithLp.ofLp z).2 *
                ((1 / Real.sqrt ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1))) := by
              rw [div_eq_mul_one_div (WithLp.ofLp z).2]; ring
          _ = -(((d : ℝ) + 1) / (d : ℝ) * (Real.sqrt (d : ℝ) / ((d : ℝ) + 1))) *
                (c i * ⟪(WithLp.ofLp z).1, u i⟫) +
              ((d : ℝ) + 1) / (d : ℝ) * c i * (WithLp.ofLp z).2 * (1 / ((d : ℝ) + 1)) := by
              rw [hsq1, hsq2]
          _ = -(Real.sqrt (d : ℝ) / (d : ℝ)) * (c i * ⟪(WithLp.ofLp z).1, u i⟫) +
              (WithLp.ofLp z).2 / (d : ℝ) * c i := by
              field_simp [hd_pos.ne', hd1_pos.ne']
          _ = -(1 / Real.sqrt (d : ℝ)) * (c i * ⟪(WithLp.ofLp z).1, u i⟫) +
              (WithLp.ofLp z).2 / (d : ℝ) * c i := by rw [hsqd]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hsum0,
        inner_zero_right, mul_zero, zero_add, hdecomp.sum_weights]
      dsimp only [d] at hd_pos ⊢
      rw [div_mul_cancel₀ _ hd_pos.ne']
    exact Prod.ext h1 h2

/-- Helper: exact evaluation of the exponential integral over the cone
`{(x, r) : E × ℝ | 0 < r ∧ x ∈ (r / √d) • K}` on `WithLp 2 (E × ℝ)`. -/
private lemma lintegral_exp_cone [Nontrivial E] (K : ConvexBody E) :
    ∫⁻ z : WithLp 2 (E × ℝ),
      ({p : E × ℝ | 0 < p.2 ∧
          p.1 ∈ (p.2 / Real.sqrt (Module.finrank ℝ E : ℝ)) • (K : Set E)}).indicator
        (fun p : E × ℝ =>
          ENNReal.ofReal (Real.exp (-p.2 * Real.sqrt ((Module.finrank ℝ E : ℝ) + 1))))
        (WithLp.ofLp z) =
      volume (K : Set E) *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((Module.finrank ℝ E : ℝ) + 1) ^ (-((Module.finrank ℝ E : ℝ) + 1) / 2) *
        (Nat.factorial (Module.finrank ℝ E) : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let cone : Set (E × ℝ) := {p : E × ℝ | 0 < p.2 ∧ p.1 ∈ (p.2 / Real.sqrt (d : ℝ)) • (K : Set E)}
  let g : E × ℝ → ℝ≥0∞ :=
    cone.indicator fun p => ENNReal.ofReal (Real.exp (-p.2 * Real.sqrt ((d : ℝ) + 1)))
  have hg_meas : Measurable g := by
    have hcone_meas : MeasurableSet cone := by
      have heq : cone =
          {p : E × ℝ | 0 < p.2} ∩
            (fun p : E × ℝ => (Real.sqrt (d : ℝ) / p.2) • p.1) ⁻¹' (K : Set E) := by
        ext ⟨x, r⟩
        simp only [cone, mem_ofPred_eq, mem_inter_iff, mem_preimage, Set.mem_smul_set]
        constructor
        · rintro ⟨hr, k, hk, rfl⟩
          refine ⟨hr, ?_⟩
          rw [smul_smul]
          have h1 : Real.sqrt (d : ℝ) / r * (r / Real.sqrt (d : ℝ)) = 1 := by
            field_simp [hr.ne', (Real.sqrt_pos.mpr hd_pos).ne']
          rwa [h1, one_smul]
        · rintro ⟨hr, hk⟩
          refine ⟨hr, (Real.sqrt (d : ℝ) / r) • x, hk, ?_⟩
          rw [smul_smul]
          have h1 : r / Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / r) = 1 := by
            field_simp [hr.ne', (Real.sqrt_pos.mpr hd_pos).ne']
          rw [h1, one_smul]
      rw [heq]
      refine (isOpen_lt continuous_const continuous_snd).measurableSet.inter ?_
      have hmap : Measurable (fun p : E × ℝ => (Real.sqrt (d : ℝ) / p.2) • p.1) :=
        (measurable_const.div measurable_snd).smul measurable_fst
      exact K.isCompact.isClosed.measurableSet.preimage hmap
    have hfun_meas : Measurable (fun p : E × ℝ =>
        ENNReal.ofReal (Real.exp (-p.2 * Real.sqrt ((d : ℝ) + 1)))) := by
      fun_prop
    exact hfun_meas.indicator hcone_meas
  have hmp_ofLp := WithLp.volume_preserving_ofLp (U := E) (V := ℝ)
  change ∫⁻ z : WithLp 2 (E × ℝ), g (WithLp.ofLp z) = _
  rw [hmp_ofLp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (E × ℝ)).symm.measurableEmbedding g,
    Measure.volume_eq_prod, lintegral_prod_symm _ hg_meas.aemeasurable]
  have hslice : ∀ r : ℝ, ∫⁻ x : E, g (x, r) =
      (Ioi (0 : ℝ)).indicator (fun r =>
        volume (K : Set E) * ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2) *
          (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r)))) r := fun r => by
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
      have hg_r : ∀ x : E, g (x, r) =
          ((r / Real.sqrt (d : ℝ)) • (K : Set E)).indicator
            (fun _ => ENNReal.ofReal (Real.exp (-r * Real.sqrt ((d : ℝ) + 1)))) x := fun x => by
        dsimp only [g]
        by_cases hx : x ∈ (r / Real.sqrt (d : ℝ)) • (K : Set E)
        · rw [indicator_of_mem (show (x, r) ∈ cone from ⟨hr, hx⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (show (x, r) ∉ cone from fun h => hx h.2), indicator_of_notMem hx]
      simp_rw [hg_r]
      have hsmul_meas : MeasurableSet ((r / Real.sqrt (d : ℝ)) • (K : Set E)) :=
        (K.isCompact.smul _).isClosed.measurableSet
      rw [lintegral_indicator_const hsmul_meas,
        Measure.addHaar_smul volume (r / Real.sqrt (d : ℝ)) (K : Set E),
        abs_of_pos (pow_pos (div_pos hr (Real.sqrt_pos.mpr hd_pos)) d),
        mul_comm (ENNReal.ofReal (Real.exp _)), ← mul_assoc,
        mul_comm _ (volume (K : Set E)), mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_natCast, div_pow]
      have hsqrt_inv : ((Real.sqrt (d : ℝ)) ^ d)⁻¹ = (d : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
          ← Real.rpow_neg hd_pos.le]
        congr 1; ring
      rw [div_eq_mul_inv, hsqrt_inv]
      ring_nf
    · rw [indicator_of_notMem hr]
      have hg_r : ∀ x : E, g (x, r) = 0 := fun x =>
        indicator_of_notMem (show (x, r) ∉ cone from fun h => hr h.1) _
      simp [hg_r]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioi]
  have hpull : ∫⁻ r in Ioi (0 : ℝ),
      volume (K : Set E) * ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2) *
        (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r))) =
      volume (K : Set E) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2) *
          (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r))) :=
    lintegral_const_mul _ (by fun_prop)
  rw [hpull]
  congr 1
  have hpull2 : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2) *
        (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r))) =
      ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2)) *
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r)) := by
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd_pos.le _)]
    exact lintegral_const_mul _ (by fun_prop)
  rw [hpull2]
  have hgam_int : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d : ℝ) * Real.exp (-Real.sqrt ((d : ℝ) + 1) * r)) =
      ENNReal.ofReal (((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / 2) * (Nat.factorial d : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_mul_exp_neg_mul (by linarith) (Real.sqrt_pos.mpr hd1_pos))]
    · have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (d : ℝ))
        (b := Real.sqrt ((d : ℝ) + 1)) zero_lt_one (by linarith) (Real.sqrt_pos.mpr hd1_pos)
      simp only [Real.rpow_one, div_one, mul_one, Real.Gamma_nat_eq_factorial] at hg
      rw [hg]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1_pos.le]
      congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  rw [hgam_int, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd_pos.le _)]
  congr 1; ring

/-- **Ball's Volume Ratio Bound in John's Position (General / Simplex Bound, Ball, Lecture 6):**
for ANY convex body `K : ConvexBody E` in John's position in dimension `d = finrank ℝ E ≥ 1`:
$$\mathrm{vol}(K) \le \frac{d^{d/2} (d + 1)^{(d + 1)/2}}{d!},$$
with equality attained by the regular `d`-simplex circumscribing the unit ball. -/
theorem volume_le_simplex_bound_of_john_position [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E)) :
    volume (K : Set E) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        (Nat.factorial (Module.finrank ℝ E) : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  obtain ⟨m, u, c, hdecomp, hsum0, hsup⟩ := john_decomposition_of_john_position K hJ
  let F := WithLp 2 (E × ℝ)
  let v : Fin m → F := fun i =>
    WithLp.toLp 2 ((-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i, 1 / Real.sqrt ((d : ℝ) + 1))
  let c' : Fin m → ℝ := fun i => (((d : ℝ) + 1) / (d : ℝ)) * c i
  have hv_inner : ∀ (i : Fin m) (z : F),
      ⟪z, v i⟫ = -Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ⟪(WithLp.ofLp z).1, u i⟫ +
        (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1) := fun i z => by
    change ⟪(WithLp.ofLp z).1, (-Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) • u i⟫ +
        ⟪(WithLp.ofLp z).2, 1 / Real.sqrt ((d : ℝ) + 1)⟫ = _
    rw [inner_smul_right, RCLike.inner_apply, conj_trivial]
    ring
  have hv_decomp : IsJohnDecomposition v c' := isJohnDecomposition_lift_cone hdecomp hsum0
  let f : Fin m → ℝ → ℝ≥0∞ :=
    fun _ t => (Ici (0 : ℝ)).indicator (fun s => ENNReal.ofReal (Real.exp (-s))) t
  have hf : ∀ i, Measurable (f i) := fun _ =>
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.indicator measurableSet_Ici
  have hf_int : ∀ i, ∫⁻ t : ℝ, f i t = 1 := fun _ => by
    dsimp only [f]
    rw [lintegral_indicator measurableSet_Ici,
      setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    have hexp := integral_exp_neg_rpow zero_lt_one
    simp only [Real.rpow_one, div_one] at hexp
    have hgam : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    rw [hexp, hgam, ENNReal.ofReal_one]
  have hbl := brascamp_lieb_rankOne hv_decomp hf
  simp_rw [hf_int, ENNReal.one_rpow, Finset.prod_const_one] at hbl
  have hpt_le : ∀ z : F,
      ({p : E × ℝ | 0 < p.2 ∧ p.1 ∈ (p.2 / Real.sqrt (d : ℝ)) • (K : Set E)}).indicator
        (fun p : E × ℝ => ENNReal.ofReal (Real.exp (-p.2 * Real.sqrt ((d : ℝ) + 1))))
        (WithLp.ofLp z) ≤ ∏ i, f i ⟪z, v i⟫ ^ c' i := fun z => by
    by_cases hcond : 0 < (WithLp.ofLp z).2 ∧
        (WithLp.ofLp z).1 ∈ ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ)) • (K : Set E)
    · rw [indicator_of_mem hcond]
      rcases hcond with ⟨hr_pos, k, hk, hkx⟩
      have hge0 : ∀ i, 0 ≤ ⟪z, v i⟫ := fun i => by
        rw [hv_inner, ← hkx, inner_smul_left, RCLike.conj_to_real]
        have hk_le : ⟪k, u i⟫ ≤ 1 := by rw [← hsup i]; exact inner_le_supportFn hk (u i)
        have hsqrt : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ)) =
            (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1) := by
          rw [Real.sqrt_div hd_pos.le]
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hd1_pos).ne']
        have h1 : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) *
            ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ) * ⟪k, u i⟫) ≤
            (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1) := by
          calc
            Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) *
                ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ) * ⟪k, u i⟫)
              = (Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) *
                  ((WithLp.ofLp z).2 / Real.sqrt (d : ℝ))) * ⟪k, u i⟫ := by ring
            _ = ((WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) * ⟪k, u i⟫ := by rw [hsqrt]
            _ ≤ ((WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) * 1 :=
                mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = (WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1) := mul_one _
        linarith
      have hsum_inner : ∑ i, c' i * ⟪z, v i⟫ = (WithLp.ofLp z).2 * Real.sqrt ((d : ℝ) + 1) := by
        have hterm : ∀ i, c' i * ⟪z, v i⟫ =
            -(((d : ℝ) + 1) / (d : ℝ) * Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) *
              ⟪(WithLp.ofLp z).1, c i • u i⟫ +
            (((d : ℝ) + 1) / (d : ℝ) * ((WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1))) * c i :=
              fun i => by
          rw [hv_inner, inner_smul_right]; dsimp only [c']; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hsum0,
          inner_zero_right, mul_zero, zero_add, hdecomp.sum_weights]
        have hsq : ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 1) = Real.sqrt ((d : ℝ) + 1) := by
          field_simp [(Real.sqrt_pos.mpr hd1_pos).ne']
          rw [Real.sq_sqrt hd1_pos.le]
        calc
          ((d : ℝ) + 1) / (d : ℝ) * ((WithLp.ofLp z).2 / Real.sqrt ((d : ℝ) + 1)) * (d : ℝ)
            = (WithLp.ofLp z).2 * (((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 1)) := by
              field_simp [hd_pos.ne']
          _ = (WithLp.ofLp z).2 * Real.sqrt ((d : ℝ) + 1) := by rw [hsq]
      have hprod_eq : ∏ i, f i ⟪z, v i⟫ ^ c' i =
          ENNReal.ofReal (Real.exp (-(WithLp.ofLp z).2 * Real.sqrt ((d : ℝ) + 1))) := by
        have hterm : ∀ i, f i ⟪z, v i⟫ ^ c' i = ENNReal.ofReal (Real.exp (-(c' i * ⟪z, v i⟫))) :=
          fun i => by
          dsimp only [f]
          rw [indicator_of_mem (hge0 i), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul]
          congr 2; ring
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.sum_neg_distrib, hsum_inner]
        congr 2; ring
      rw [hprod_eq]
    · rw [indicator_of_notMem hcond]
      exact zero_le
  have hle1 : volume (K : Set E) * ENNReal.ofReal ((d : ℝ) ^ (-(d : ℝ) / 2) *
      ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / 2) * (Nat.factorial d : ℝ)) ≤ 1 := by
    rw [← lintegral_exp_cone K]
    exact (lintegral_mono hpt_le).trans hbl
  set C : ℝ :=
    (d : ℝ) ^ (-(d : ℝ) / 2) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / 2) * (Nat.factorial d : ℝ)
  have hC_pos : 0 < C := by positivity
  have hinv : C⁻¹ = (d : ℝ) ^ ((d : ℝ) / 2) *
    ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) / (Nat.factorial d : ℝ) := by
    dsimp only [C]
    rw [mul_inv, mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd1_pos.le]
    have h1 : -(-(d : ℝ) / 2) = (d : ℝ) / 2 := by ring
    have h2 : -(-((d : ℝ) + 1) / 2) = ((d : ℝ) + 1) / 2 := by ring
    rw [h1, h2, ← div_eq_mul_inv]
  rw [← hinv, ENNReal.ofReal_inv_of_pos hC_pos]
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  calc
    volume (K : Set E) = volume (K : Set E) * ENNReal.ofReal C * (ENNReal.ofReal C)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hC_ne0 ENNReal.ofReal_ne_top, mul_one]
    _ ≤ 1 * (ENNReal.ofReal C)⁻¹ := by gcongr
    _ = (ENNReal.ofReal C)⁻¹ := one_mul _

/-- **Ball's Volume Ratio Theorem (General / Simplex Bound, Ball, Lecture 6):**
every convex body `K` with nonempty interior has an affine image `e '' K` containing
`closedBall 0 1` whose volume is at most that of the regular `d`-simplex circumscribing
`closedBall 0 1`. -/
theorem ball_volume_ratio [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      closedBall (0 : E) 1 ⊆ e '' (K : Set E) ∧
      volume (e '' (K : Set E)) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          (Nat.factorial (Module.finrank ℝ E) : ℝ)) := by
  obtain ⟨e, hJ⟩ := exists_affineEquiv_isJohnPosition K hint
  let eK : ConvexBody E :=
    ⟨e '' (K : Set E), K.convex.affine_image e.toAffineMap,
      K.isCompact.image e.continuous_of_finiteDimensional, K.nonempty.image e⟩
  have hvol := volume_le_simplex_bound_of_john_position eK hJ
  exact ⟨e, hJ.1, hvol⟩

/-- **Outer Minkowski Content Upper Bound from Inscribed Unit Ball:**
if `closedBall 0 1 ⊆ K` for a convex body `K`, then `K + t • B₁ ⊆ (1 + t) • K` for all `t > 0`,
and consequently `minkowskiSurfaceArea K ≤ d * volume K`. -/
theorem minkowskiSurfaceArea_le_finrank_mul_volume_of_closedBall_subset
    (K : ConvexBody E) (hB : closedBall (0 : E) 1 ⊆ (K : Set E)) :
    minkowskiSurfaceArea (K : Set E) ≤ (Module.finrank ℝ E : ℝ≥0∞) * volume (K : Set E) := by
  set d := Module.finrank ℝ E
  set V := volume (K : Set E)
  have hV_ne_top : V ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hsub : ∀ {t : ℝ},
    0 < t → (K : Set E) + t • closedBall (0 : E) 1 ⊆ (1 + t) • (K : Set E) := by
    intro t ht
    calc
      (K : Set E) + t • closedBall (0 : E) 1 ⊆ (K : Set E) + t • (K : Set E) :=
        Set.add_subset_add_left (Set.smul_set_mono hB)
      _ = (1 + t) • (K : Set E) := by
        rw [K.convex.add_smul zero_le_one ht.le, one_smul]
  have hdiff_le : ∀ {t : ℝ}, 0 < t →
      (volume ((K : Set E) + t • closedBall (0 : E) 1) - V) / ENNReal.ofReal t ≤
        ENNReal.ofReal (((1 + t) ^ d - 1) / t) * V := by
    intro t ht
    have hvol_le : volume ((K : Set E) + t • closedBall (0 : E) 1) ≤
        ENNReal.ofReal ((1 + t) ^ d) * V := by
      calc
        volume ((K : Set E) + t • closedBall (0 : E) 1)
          ≤ volume ((1 + t) • (K : Set E)) := measure_mono (hsub ht)
        _ = ENNReal.ofReal (|(1 + t) ^ d|) * V := by
            rw [Measure.addHaar_smul volume (1 + t) (K : Set E)]
        _ = ENNReal.ofReal ((1 + t) ^ d) * V := by
            rw [abs_of_pos (pow_pos (by linarith) d)]
    have hsub_le : volume ((K : Set E) + t • closedBall (0 : E) 1) - V ≤
        ENNReal.ofReal ((1 + t) ^ d - 1) * V := by
      have h1 : (1 : ℝ) ≤ (1 + t) ^ d := one_le_pow₀ (by linarith)
      have heq : ENNReal.ofReal ((1 + t) ^ d) * V =
          ENNReal.ofReal ((1 + t) ^ d - 1) * V + V := by
        rw [← add_one_mul, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (sub_nonneg.mpr h1) zero_le_one,
          sub_add_cancel]
      exact tsub_le_iff_right.mpr (hvol_le.trans_eq heq)
    have hdiv : ENNReal.ofReal ((1 + t) ^ d - 1) / ENNReal.ofReal t =
        ENNReal.ofReal (((1 + t) ^ d - 1) / t) :=
      (ENNReal.ofReal_div_of_pos ht).symm
    calc
      (volume ((K : Set E) + t • closedBall (0 : E) 1) - V) / ENNReal.ofReal t
        ≤ (ENNReal.ofReal ((1 + t) ^ d - 1) * V) / ENNReal.ofReal t := by gcongr
      _ = (ENNReal.ofReal ((1 + t) ^ d - 1) / ENNReal.ofReal t) * V := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
      _ = ENNReal.ofReal (((1 + t) ^ d - 1) / t) * V := by rw [hdiv]
  have hderiv_pow : HasDerivAt (fun t : ℝ => (1 + t) ^ d) (d : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow d
  have hslope : Tendsto (fun t : ℝ => ((1 + t) ^ d - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 (d : ℝ)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_pow).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => ne_of_gt hx))
    simpa [smul_eq_mul, inv_mul_eq_div] using h
  have htend : Tendsto (fun t : ℝ => ENNReal.ofReal (((1 + t) ^ d - 1) / t) * V)
      (𝓝[>] (0 : ℝ)) (𝓝 ((d : ℝ≥0∞) * V)) := by
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (((1 + t) ^ d - 1) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (d : ℝ≥0∞)) := by
      simpa [Function.comp_def, ENNReal.ofReal_natCast] using
        (ENNReal.continuous_ofReal.tendsto (d : ℝ)).comp hslope
    exact (ENNReal.Tendsto.mul_const h1 (Or.inr hV_ne_top))
  calc
    minkowskiSurfaceArea (K : Set E)
      = liminf (fun t : ℝ =>
        (volume ((K : Set E) + t • closedBall (0 : E) 1) - V) / ENNReal.ofReal t)
          (𝓝[>] (0 : ℝ)) := rfl
    _ ≤ liminf (fun t : ℝ => ENNReal.ofReal (((1 + t) ^ d - 1) / t) * V) (𝓝[>] (0 : ℝ)) :=
        liminf_le_liminf (eventually_nhdsWithin_of_forall fun _ ht => hdiff_le ht)
    _ = (d : ℝ≥0∞) * V := htend.liminf_eq

/-- **Ball's Reverse Isoperimetric Inequality (Origin-Symmetric, Ball 1991, Lecture 6):**
every origin-symmetric convex body `K` with `0 ∈ interior K` in dimension `d ≥ 1` has a linear
image `T '' K` whose isoperimetric ratio is at most that of the `d`-cube `[-1, 1]^d`:
$$S(T K) \le 2 d\,\mathrm{vol}(T K)^{(d - 1) / d}.$$ -/
theorem ball_reverse_isoperimetric_symmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      minkowskiSurfaceArea (T '' (K : Set E)) ≤
        (2 * (Module.finrank ℝ E : ℝ≥0∞)) *
          volume (T '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  obtain ⟨T, hB, hvol_le⟩ := ball_volume_ratio_symmetric K hsym h0
  let TK : ConvexBody E := mapLinear (T.toContinuousLinearMap) K
  have hTK_coe : (TK : Set E) = T '' (K : Set E) := by simp [TK]
  have hsurf := minkowskiSurfaceArea_le_finrank_mul_volume_of_closedBall_subset TK (hTK_coe ▸ hB)
  rw [hTK_coe] at hsurf
  set V := volume (T '' (K : Set E))
  have hV_rpow : V ^ (1 / (d : ℝ)) ≤ 2 := by
    calc
      V ^ (1 / (d : ℝ)) ≤ ((2 : ℝ≥0∞) ^ d) ^ (1 / (d : ℝ)) :=
        ENNReal.rpow_le_rpow hvol_le (by positivity)
      _ = 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hd_rpos.ne',
          ENNReal.rpow_one]
  have hV_split : V = V ^ (1 / (d : ℝ)) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have hsum : (1 : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 := by
      rw [← add_div, Nat.cast_sub hd_pos, Nat.cast_one]
      field_simp [hd_rpos.ne']; ring
    rw [hsum, ENNReal.rpow_one]
  refine ⟨T, ?_⟩
  calc
    minkowskiSurfaceArea (T '' (K : Set E)) ≤ (d : ℝ≥0∞) * V := hsurf
    _ = (d : ℝ≥0∞) * (V ^ (1 / (d : ℝ)) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by rw [← hV_split]
    _ ≤ (d : ℝ≥0∞) * (2 * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by gcongr
    _ = (2 * (d : ℝ≥0∞)) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by ring

/-- **Ball's Reverse Isoperimetric Inequality (General / Simplex Form, Ball 1991, Lecture 6):**
every convex body `K` with nonempty interior in dimension `d ≥ 1` has an affine image `e '' K`
whose isoperimetric ratio is at most that of the regular `d`-simplex:
$$S(e K) \le d \, V_\Delta^{1/d} \, \mathrm{vol}(e K)^{(d - 1) / d},$$
where $V_\Delta = d^{d/2} (d + 1)^{(d + 1)/2} / d!$. -/
theorem ball_reverse_isoperimetric [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      minkowskiSurfaceArea (e '' (K : Set E)) ≤
        (Module.finrank ℝ E : ℝ≥0∞) *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
            (Nat.factorial (Module.finrank ℝ E) : ℝ)) ^ (1 / (Module.finrank ℝ E : ℝ)) *
          volume (e '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  obtain ⟨e, hB, hvol_le⟩ := ball_volume_ratio K hint
  let eK : ConvexBody E :=
    ⟨e '' (K : Set E), K.convex.affine_image e.toAffineMap,
      K.isCompact.image e.continuous_of_finiteDimensional, K.nonempty.image e⟩
  have hsurf := minkowskiSurfaceArea_le_finrank_mul_volume_of_closedBall_subset eK hB
  set V := volume (e '' (K : Set E))
  have hV_split : V = V ^ (1 / (d : ℝ)) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have hsum : (1 : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 := by
      rw [← add_div, Nat.cast_sub hd_pos, Nat.cast_one]
      field_simp [hd_rpos.ne']; ring
    rw [hsum, ENNReal.rpow_one]
  refine ⟨e, ?_⟩
  calc
    minkowskiSurfaceArea (e '' (K : Set E)) ≤ (d : ℝ≥0∞) * V := hsurf
    _ = (d : ℝ≥0∞) * (V ^ (1 / (d : ℝ)) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by rw [← hV_split]
    _ = ((d : ℝ≥0∞) * V ^ (1 / (d : ℝ))) * V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by ring
    _ ≤ ((d : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) / 2) *
          ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) / (Nat.factorial d : ℝ)) ^ (1 / (d : ℝ))) *
          V ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
        gcongr

/-- **Barthe's Polar Volume Lower Bound in John's Position (Origin-Symmetric, Barthe 1998):**
for any origin-symmetric `K : ConvexBody E` in John's position in dimension `d ≥ 1`:
$$\frac{2^d}{d!} \le \mathrm{vol}(K^\circ),$$
with equality attained by the cube `K = [-1, 1]^d` (whose polar is the cross-polytope `B₁^d`). -/
theorem barthe_polar_volume_of_john_position_symmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) :
    ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E / (Nat.factorial (Module.finrank ℝ E) : ℝ)) ≤
      volume (polarBody (K : Set E)) := by
  set d := Module.finrank ℝ E
  obtain ⟨m, u, c, hdecomp, _, hsup⟩ := john_decomposition_of_john_position K hJ
  let f : Fin m → ℝ → ℝ := fun _ t => Real.exp (-|t|)
  have hf_pos : ∀ i, ∀ t ∈ (Set.univ : Set ℝ), 0 < f i t := fun _ _ _ => Real.exp_pos _
  have hf_int_pos : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    have h1 := integral_exp_neg_rpow zero_lt_one
    simp only [Real.rpow_one, div_one] at h1
    rw [h1]
    simpa using Real.Gamma_nat_eq_factorial 1
  have hf_int_on : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) Set.univ volume := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) volume :=
      integrableOn_exp_neg_Ioi 0
    have hpos_abs : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) volume :=
      hpos.congr_fun (fun t ht => by simp [abs_of_pos ht]) measurableSet_Ioi
    have hneg_abs : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iio 0) volume := by
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (s := Ioi 0)
        (f := fun t : ℝ => Real.exp (-|t|))
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext t; simp
      rw [hpre] at hcomp
      have h1 := hcomp.mpr hpos_abs
      simpa [Function.comp_def, abs_neg] using h1
    have hunion : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iio 0 ∪ Ioi 0) volume :=
      hneg_abs.union hpos_abs
    have hae : (Set.univ : Set ℝ) =ᵐ[volume] (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) := by
      symm
      have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} := by
        ext t; simp
      rw [ae_eq_univ, hcompl, measure_singleton]
    exact hunion.congr_set_ae hae
  have hf_int_val : ∫ t in (Set.univ : Set ℝ), Real.exp (-|t|) = 2 := by
    have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} := by
        ext t; simp
      rw [ae_eq_univ, hcompl, measure_singleton]
    rw [← setIntegral_congr_set hae, setIntegral_union
      (Set.disjoint_left.mpr fun t h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
      (hf_int_on.mono_set (subset_univ _)) (hf_int_on.mono_set (subset_univ _))]
    have hpos_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-|t|) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (f := fun t => Real.exp (-|t|)) (g := fun t => Real.exp (-t))
        (fun t ht => by simp [abs_of_pos ht]), hf_int_pos]
    have hneg_eq : ∫ t in Iio (0 : ℝ), Real.exp (-|t|) = 1 := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic]
      have hcomp := integral_comp_neg_Ioi (f := fun t : ℝ => Real.exp (-|t|)) 0
      simp only [neg_zero, abs_neg] at hcomp
      rw [← hcomp, hpos_eq]
    rw [hneg_eq, hpos_eq]; norm_num
  have hsup_bound : ∀ y : Fin m → ℝ,
      supportFn K (∑ i, (c i * y i) • u i) ≤ ∑ i, c i * |y i| := fun y => by
    rw [supportFn_le_iff]
    intro x hx
    rw [inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_smul_right]
    have hupper : ⟪x, u i⟫ ≤ 1 := by rw [← hsup i]; exact inner_le_supportFn hx (u i)
    have hlower : -1 ≤ ⟪x, u i⟫ := by
      have := inner_le_supportFn (hsym x hx) (u i)
      rw [hsup i, inner_neg_left] at this; linarith
    have habs : |⟪x, u i⟫| ≤ 1 := abs_le.mpr ⟨hlower, hupper⟩
    calc
      c i * y i * ⟪x, u i⟫ ≤ |c i * y i * ⟪x, u i⟫| := le_abs_self _
      _ = c i * |y i| * |⟪x, u i⟫| := by
        rw [abs_mul, abs_mul, abs_of_pos (hdecomp.weight_pos i)]
      _ ≤ c i * |y i| * 1 :=
        mul_le_mul_of_nonneg_left habs (mul_nonneg (hdecomp.weight_pos i).le (abs_nonneg _))
      _ = c i * |y i| := mul_one _
  let H : E → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-supportFn K z))
  have hdom : ∀ y : Fin m → ℝ,
      ∏ i, ENNReal.ofReal (f i (y i)) ^ c i ≤ H (∑ i, (c i * y i) • u i) := fun y => by
    have hlhs : ∏ i, ENNReal.ofReal (f i (y i)) ^ c i =
        ENNReal.ofReal (Real.exp (-∑ i, c i * |y i|)) := by
      have hterm : ∀ i, ENNReal.ofReal (f i (y i)) ^ c i =
          ENNReal.ofReal (Real.exp (-(c i * |y i|))) := fun i => by
        dsimp only [f]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hlhs]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hsup_bound y)))
  have hf_lint_val : ∀ i, ∫⁻ t : ℝ, ENNReal.ofReal (f i t) = ENNReal.ofReal 2 := fun i => by
    have hnn : ∀ t : ℝ, 0 ≤ f i t := fun t => (hf_pos i t trivial).le
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_univ.mp hf_int_on) (ae_of_all _ hnn),
      ← setIntegral_univ, hf_int_val]
  have hrev := reverse_brascamp_lieb_rankOne hdecomp
    (f := fun i t => ENNReal.ofReal (f i t))
    (fun _ => (Real.continuous_exp.comp continuous_abs.neg).measurable.ennreal_ofReal) hdom
  simp_rw [hf_lint_val] at hrev
  have hlhs_2d : ∏ i : Fin m, ENNReal.ofReal 2 ^ c i = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    have hterm : ∀ i, ENNReal.ofReal 2 ^ c i = ENNReal.ofReal ((2 : ℝ) ^ c i) := fun i =>
      ENNReal.ofReal_rpow_of_pos zero_lt_two
    simp_rw [hterm]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ← Real.rpow_sum_of_pos zero_lt_two, hdecomp.sum_weights, Real.rpow_natCast]
  rw [hlhs_2d] at hrev
  have hsup_nn : ∀ z : E, 0 ≤ supportFn K z := fun z => by
    have h0K : (0 : E) ∈ (K : Set E) := hJ.1 (Metric.mem_closedBall_self zero_le_one)
    simpa using inner_le_supportFn h0K z
  have hexp_eq : ∀ z : E,
      H z = ∫⁻ t in Ioi (0 : ℝ),
        ({p : E × ℝ | supportFn K p.1 < p.2}).indicator
          (fun p => ENNReal.ofReal (Real.exp (-p.2))) (z, t) := fun z => by
    have hset : ∫⁻ t in Ioi (0 : ℝ),
        ({p : E × ℝ | supportFn K p.1 < p.2}).indicator
          (fun p => ENNReal.ofReal (Real.exp (-p.2))) (z, t) =
        ∫⁻ t in Ioi (supportFn K z), ENNReal.ofReal (Real.exp (-t)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases h1 : supportFn K z < t
      · have h0t : 0 < t := lt_of_le_of_lt (hsup_nn z) h1
        simp [indicator_of_mem (show (z, t) ∈ {p : E × ℝ | supportFn K p.1 < p.2} from h1),
          indicator_of_mem (mem_Ioi.mpr h0t), indicator_of_mem (mem_Ioi.mpr h1)]
      · by_cases h0t : 0 < t
        · simp [indicator_of_notMem (show (z, t) ∉ {p : E × ℝ | supportFn K p.1 < p.2} from h1),
            indicator_of_mem (mem_Ioi.mpr h0t),
              indicator_of_notMem (show t ∉ Ioi (supportFn K z) from h1)]
        · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from h0t),
            indicator_of_notMem (show t ∉ Ioi (supportFn K z) from h1)]
    rw [hset]
    have h1 : ∫⁻ t in Ioi (supportFn K z), ENNReal.ofReal (Real.exp (-t)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s + supportFn K z))) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have heq := lintegral_add_right_eq_self (μ := volume)
        (fun t : ℝ => (Ioi (supportFn K z)).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) t)
        (supportFn K z)
      rw [← heq]
      congr 1; ext s
      by_cases hs : 0 < s
      · have hs' : supportFn K z < s + supportFn K z := by linarith
        simp [indicator_of_mem (mem_Ioi.mpr hs), indicator_of_mem (mem_Ioi.mpr hs')]
      · have hs' : ¬ supportFn K z < s + supportFn K z := by linarith
        simp [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
          indicator_of_notMem (show s + supportFn K z ∉ Ioi (supportFn K z) from hs')]
    rw [h1]
    have hfac : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-(s + supportFn K z))) =
        ENNReal.ofReal (Real.exp (-supportFn K z)) * ENNReal.ofReal (Real.exp (-s)) := fun s => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hfac]
    have hexp_meas : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) := by fun_prop
    rw [lintegral_const_mul _ hexp_meas,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
      hf_int_pos, ENNReal.ofReal_one, mul_one]
  have hH_le : ∫⁻ z : E,
    H z ≤ ENNReal.ofReal (Nat.factorial d : ℝ) * volume (polarBody (K : Set E)) := by
    let F : E → ℝ → ℝ≥0∞ := fun z t =>
      ({p : E × ℝ | supportFn K p.1 < p.2}).indicator
        (fun p => ENNReal.ofReal (Real.exp (-p.2))) (z, t)
    have hmeas_ind : Measurable (Function.uncurry F) := by
      have hopen : IsOpen {p : E × ℝ | supportFn K p.1 < p.2} :=
        isOpen_lt ((continuous_supportFn K).comp continuous_fst) continuous_snd
      have hfun : Measurable (fun p : E × ℝ => ENNReal.ofReal (Real.exp (-p.2))) := by fun_prop
      exact hfun.indicator hopen.measurableSet
    simp_rw [hexp_eq]
    change ∫⁻ z : E, ∫⁻ t in Ioi (0 : ℝ), F z t ≤ _
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    have hslice : ∀ t : ℝ, 0 < t →
        ∫⁻ z : E, F z t ≤
          ENNReal.ofReal (t ^ (d : ℝ) * Real.exp (-t)) * volume (polarBody (K : Set E)) :=
            fun t ht => by
      have hsub : {z : E | supportFn K z < t} ⊆ t • polarBody (K : Set E) := fun z hz => by
        refine ⟨t⁻¹ • z, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
        intro x hx
        rw [inner_smul_right, inv_mul_le_iff₀ ht, mul_one]
        exact (inner_le_supportFn hx z).trans hz.le
      have hopen : IsOpen {z : E | supportFn K z < t} :=
        isOpen_lt (continuous_supportFn K) continuous_const
      have heq_ind : ∀ z : E,
          F z t =
          ({z : E | supportFn K z < t}).indicator
            (fun _ => ENNReal.ofReal (Real.exp (-t))) z := fun z => by
        dsimp only [F]
        by_cases hz : supportFn K z < t <;> simp [hz]
      simp_rw [heq_ind]
      rw [lintegral_indicator_const hopen.measurableSet]
      calc
        ENNReal.ofReal (Real.exp (-t)) * volume {z : E | supportFn K z < t}
          ≤ ENNReal.ofReal (Real.exp (-t)) * volume (t • polarBody (K : Set E)) := by
            gcongr
        _ = ENNReal.ofReal (Real.exp (-t)) *
              (ENNReal.ofReal (t ^ d) * volume (polarBody (K : Set E))) := by
            rw [Measure.addHaar_smul volume t (polarBody (K : Set E)), abs_of_pos (pow_pos ht d)]
        _ = ENNReal.ofReal (t ^ (d : ℝ) * Real.exp (-t)) * volume (polarBody (K : Set E)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-t)),
              Real.rpow_natCast]
    calc
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, F z t
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (d : ℝ) * Real.exp (-t)) * volume (polarBody (K : Set E)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => hslice t ht)
      _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d : ℝ) * Real.exp (-t))) *
            volume (polarBody (K : Set E)) :=
          lintegral_mul_const _ (by fun_prop)
      _ = ENNReal.ofReal (Nat.factorial d : ℝ) * volume (polarBody (K : Set E)) := by
          congr 1
          have hint_gam : IntegrableOn (fun t : ℝ =>
            t ^ (d : ℝ) * Real.exp (-t)) (Ioi 0) volume := by
            have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul (q := (d : ℝ)) (b := 1)
              (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
            simpa using h1
          rw [← ofReal_integral_eq_lintegral_ofReal hint_gam]
          · have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (d : ℝ)) (b := 1)
              zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
            simp only [Real.rpow_one, one_mul, neg_mul, div_one, Real.one_rpow,
              mul_one, Real.Gamma_nat_eq_factorial] at hg
            rw [hg]
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hcomb : ENNReal.ofReal ((2 : ℝ) ^ d) ≤
      ENNReal.ofReal (Nat.factorial d : ℝ) * volume (polarBody (K : Set E)) :=
    hrev.trans hH_le
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [ENNReal.ofReal_div_of_pos hfac_pos, ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.ofReal_pos.mpr hfac_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
  rwa [mul_comm]

/-- **Barthe's Outer Volume Ratio Theorem (Origin-Symmetric, Barthe 1998):**
every origin-symmetric convex body `K` with `0 ∈ interior K` in dimension `d ≥ 1` has a linear
image `T '' K` contained in the unit Euclidean ball `closedBall 0 1` with
$$\frac{2^d}{d!} \le \mathrm{vol}(T K)$$
(matching the cross-polytope `B₁^d`). -/
theorem barthe_outer_volume_ratio_symmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      T '' (K : Set E) ⊆ closedBall (0 : E) 1 ∧
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E / (Nat.factorial (Module.finrank ℝ E) : ℝ)) ≤
        volume (T '' (K : Set E)) := by
  let Kpol : ConvexBody E := bodyPolar K h0
  have hKpol_coe : (Kpol : Set E) = polarBody (K : Set E) := coe_bodyPolar (K : Set E) h0
  have hKpol_sym : IsOriginSymmetric (Kpol : Set E) := by
    rw [hKpol_coe]
    intro z hz x hx
    have := hz (-x) (hsym x hx)
    rwa [inner_neg_left, ← inner_neg_right] at this
  have h0_Kpol : (0 : E) ∈ interior (Kpol : Set E) := by
    rw [hKpol_coe]
    exact zero_mem_interior_polarBody_of_isBounded K.isCompact.isBounded
  obtain ⟨S, hJ⟩ := exists_linearEquiv_isJohnPosition_of_isOriginSymmetric Kpol hKpol_sym h0_Kpol
  let SKpol : ConvexBody E := mapLinear S.toContinuousLinearMap Kpol
  have hSKpol_coe : (SKpol : Set E) = S '' (Kpol : Set E) := by simp [SKpol]
  have hSKpol_sym : IsOriginSymmetric (SKpol : Set E) := by
    rw [hSKpol_coe]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, hKpol_sym z hz, map_neg S z⟩
  have hvol := barthe_polar_volume_of_john_position_symmetric SKpol hSKpol_sym (hSKpol_coe ▸ hJ)
  let Sadj : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (LinearMap.adjoint S.toLinearMap)
    (LinearMap.adjoint S.symm.toLinearMap)
    (by
      ext x
      apply ext_inner_right ℝ
      intro y
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
      simp)
    (by
      ext x
      apply ext_inner_right ℝ
      intro y
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
      simp)
  let T : E ≃ₗ[ℝ] E := Sadj.symm
  have hpol_eq : polarBody (SKpol : Set E) = T '' (K : Set E) := by
    have hK_bipolar : polarBody (Kpol : Set E) = (K : Set E) := by
      rw [hKpol_coe]
      exact polarBody_polarBody K.convex K.isCompact.isClosed (interior_subset h0)
    ext w
    simp only [hSKpol_coe, mem_image]
    constructor
    · intro hw
      have hSw : Sadj w ∈ polarBody (Kpol : Set E) := by
        intro z hz
        have hinner : ⟪z, Sadj w⟫ = ⟪S z, w⟫ := by
          change ⟪z, LinearMap.adjoint S.toLinearMap w⟫ = ⟪S.toLinearMap z, w⟫
          exact LinearMap.adjoint_inner_right S.toLinearMap z w
        rw [hinner]
        exact hw (S z) ⟨z, hz, rfl⟩
      rw [hK_bipolar] at hSw
      exact ⟨Sadj w, hSw, Sadj.symm_apply_apply w⟩
    · rintro ⟨x, hx, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      have hinner : ⟪S z, T x⟫ = ⟪z, x⟫ := by
        have h1 : ⟪S.toLinearMap z, T x⟫ = ⟪z, LinearMap.adjoint S.toLinearMap (T x)⟫ :=
          (LinearMap.adjoint_inner_right S.toLinearMap z (T x)).symm
        have h2 : LinearMap.adjoint S.toLinearMap (T x) = x := Sadj.apply_symm_apply x
        simpa [h2] using h1
      rw [hinner]
      rw [← hK_bipolar] at hx
      exact hx z hz
  have hsub_ball : T '' (K : Set E) ⊆ closedBall (0 : E) 1 := by
    rw [← hpol_eq]
    exact (polarBody_subset_closedBall_of_closedBall_subset zero_lt_one (hSKpol_coe ▸ hJ.1)).trans
      (by simp)
  exact ⟨T, hsub_ball, hpol_eq ▸ hvol⟩

/-- **John-Position Gaussian Measure Upper Bound (Ball, Lecture 6 & 9):**
if `K : ConvexBody E` is origin-symmetric and in John's position in dimension `d ≥ 1`, then for
every `r > 0`:
$$\int_{r K} (2\pi)^{-d/2} e^{-\|x\|^2 / 2}\,dx
  \le \left(\int_{-r}^r (2\pi)^{-1/2} e^{-t^2 / 2}\,dt\right)^d.$$
This directly bridges Brascamp–Lieb to the lower bound on Gaussian width / norm expectation
needed for Dvoretzky's theorem. -/
theorem john_position_gaussian_measure_le [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in r • (K : Set E), ENNReal.ofReal (stdGaussianDensity x) ≤
      ENNReal.ofReal (∫ t in Icc (-r) r, gaussianPDFReal 0 1 t) ^ Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  obtain ⟨m, u, c, hdecomp, _, hsup⟩ := john_decomposition_of_john_position K hJ
  let γ : ℝ → ℝ := gaussianPDFReal 0 1
  let f : Fin m → ℝ → ℝ≥0∞ := fun _ =>
    (Icc (-r) r).indicator (fun t => ENNReal.ofReal (γ t))
  have hf : ∀ i, Measurable (f i) := fun _ =>
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator measurableSet_Icc
  have hle : (r • (K : Set E)).indicator (fun x => ENNReal.ofReal (stdGaussianDensity x)) ≤
      fun x => ∏ i, f i ⟪x, u i⟫ ^ c i := by
    intro x
    by_cases hx : x ∈ r • (K : Set E)
    · rw [indicator_of_mem hx]
      rcases hx with ⟨k, hk, rfl⟩
      have hmem : ∀ i, ⟪r • k, u i⟫ ∈ Icc (-r) r := fun i => by
        rw [inner_smul_left, RCLike.conj_to_real]
        have hupper : ⟪k, u i⟫ ≤ 1 := by rw [← hsup i]; exact inner_le_supportFn hk (u i)
        have hlower : -1 ≤ ⟪k, u i⟫ := by
          have := inner_le_supportFn (hsym k hk) (u i)
          rw [hsup i, inner_neg_left] at this; linarith
        exact ⟨by nlinarith, by nlinarith⟩
      have hprod_eq : ∏ i, f i ⟪r • k,
        u i⟫ ^ c i = ENNReal.ofReal (stdGaussianDensity (r • k)) := by
        have hterm : ∀ i, f i ⟪r • k, u i⟫ ^ c i = ENNReal.ofReal (γ ⟪r • k, u i⟫ ^ c i) :=
          fun i => by
          dsimp only [f]
          rw [indicator_of_mem (hmem i),
            ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
          Real.rpow_nonneg (gaussianPDFReal_nonneg 0 1 _) _)]
        congr 1
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hγ_form : ∀ t : ℝ, γ t = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) :=
          fun t => by
          rw [show γ t = gaussianPDFReal 0 1 t from rfl, gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one, sub_zero]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le]
          ring_nf
        have hterm2 : ∀ i, γ ⟪r • k, u i⟫ ^ c i =
            (2 * Real.pi) ^ (-c i / 2) * Real.exp (-(c i * ⟪r • k, u i⟫ ^ 2) / 2) := fun i => by
          rw [hγ_form, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            ← Real.rpow_mul h2pi_pos.le, ← Real.exp_mul]
          congr 1
          · congr 1; ring
          · congr 1; ring
        have hprod_real : ∏ i, γ ⟪r • k, u i⟫ ^ c i = stdGaussianDensity (r • k) := by
          simp_rw [hterm2, Finset.prod_mul_distrib, ← Real.exp_sum]
          rw [← Real.rpow_sum_of_pos h2pi_pos]
          unfold stdGaussianDensity
          congr 1
          · congr 1
            rw [← Finset.sum_div, Finset.sum_neg_distrib, hdecomp.sum_weights]
          · congr 1
            rw [← Finset.sum_div, Finset.sum_neg_distrib, hdecomp.norm_sq_eq_sum (r • k)]
        exact hprod_real
      dsimp only
      rw [hprod_eq]
    · simp [indicator_of_notMem hx]
  have hrK_meas : MeasurableSet (r • (K : Set E)) := (K.isCompact.smul r).isClosed.measurableSet
  have hint_f : ∀ i, ∫⁻ t : ℝ, f i t = ENNReal.ofReal (∫ t in Icc (-r) r, γ t) := fun _ => by
    dsimp only [f]
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (ae_of_all _ (gaussianPDFReal_nonneg 0 1))]
  have hI_nn : 0 ≤ ∫ t in Icc (-r) r, γ t :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg 0 1 _
  calc
    ∫⁻ x in r • (K : Set E), ENNReal.ofReal (stdGaussianDensity x)
      = ∫⁻ x, (r • (K : Set E)).indicator (fun x => ENNReal.ofReal (stdGaussianDensity x)) x :=
        (lintegral_indicator hrK_meas _).symm
    _ ≤ ∫⁻ x, ∏ i, f i ⟪x, u i⟫ ^ c i := lintegral_mono hle
    _ ≤ ∏ i, (∫⁻ t : ℝ, f i t) ^ c i := brascamp_lieb_rankOne hdecomp hf
    _ = ∏ i, ENNReal.ofReal (∫ t in Icc (-r) r, γ t) ^ c i := by simp_rw [hint_f]
    _ = ENNReal.ofReal (∫ t in Icc (-r) r, γ t) ^ (∑ i, c i) := by
        by_cases h0 : ∫ t in Icc (-r) r, γ t = 0
        · rw [h0, ENNReal.ofReal_zero, hdecomp.sum_weights, ENNReal.rpow_natCast,
            zero_pow Module.finrank_pos.ne']
          have hne : Nonempty (Fin m) := by
            by_contra hempty
            rw [not_nonempty_iff] at hempty
            have hsum0 := hdecomp.sum_weights
            simp at hsum0
            exact (Nat.cast_pos (α := ℝ).mpr Module.finrank_pos).ne' hsum0.symm
          obtain ⟨i₀⟩ := hne
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (ENNReal.zero_rpow_of_pos (hdecomp.weight_pos i₀))
        · have hpos : 0 < ∫ t in Icc (-r) r, γ t := lt_of_le_of_ne hI_nn (Ne.symm h0)
          exact (ennreal_rpow_sum_of_pos Finset.univ (ENNReal.ofReal_pos.mpr hpos)
            ENNReal.ofReal_ne_top c).symm
    _ = ENNReal.ofReal (∫ t in Icc (-r) r, γ t) ^ d := by
        rw [hdecomp.sum_weights, ENNReal.rpow_natCast]

end Applications

end

end ConvexGeom
