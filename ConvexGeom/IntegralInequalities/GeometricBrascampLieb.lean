/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.HeatFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Higher-Rank Geometric Brascamp–Lieb Inequality via Heat-Flow Monotonicity

This module establishes the higher-rank geometric Brascamp–Lieb inequality (Ball 1989;
Carlen–Lieb–Loss 2004; Bennett–Carbery–Christ–Tao 2008): given finite-dimensional real inner
product spaces `E` and `F i` (`i : ι`), linear maps `B i : E →ₗ[ℝ] F i`, and weights `c i > 0`
satisfying the geometric Brascamp–Lieb identities
$$B_i B_i^* = \mathrm{id}_{F_i} \quad (\forall i), \qquad \sum_i c_i B_i^* B_i = \mathrm{id}_E,$$
every family of measurable functions `f i : F i → ℝ≥0∞` obeys
$$\int_E \prod_i f_i(B_i x)^{c_i}\,dx \le \prod_i \left(\int_{F_i} f_i(y)\,dy\right)^{c_i}.$$

## Proof architecture

Following Carlen–Lieb–Loss (2004) and Bennett–Carbery–Christ–Tao (2008), we first treat continuous
compactly supported nonnegative functions `g i : F i → ℝ` by evolving each `g i` under the
Euclidean heat semigroup `u_i(t, y) = heatFlow (g i) t y` (`ConvexGeom.Probability.HeatFlow`).
The functional
$$Q(t) = \int_E \prod_i u_i(t, B_i x)^{c_i}\,dx$$
is differentiable on `(0, ∞)` with
$$Q'(t) = \frac{1}{2} \int_E U(t, x)\left(\sum_i c_i \|v_i(t, B_i x)\|^2
  - \left\|\sum_i c_i B_i^* v_i(t, B_i x)\right\|^2\right)dx \ge 0,$$
where `v_i = ∇ log u_i` and the divergence term integrates to zero by
`integral_directional_deriv_eq_zero` along each orthonormal basis direction. Fatou's lemma as
`t → 0⁺` and dominated convergence after rescaling `x = √t x'` as `t → ∞` yield the inequality
for `C_c^+`, which extends to arbitrary measurable `f i : F i → ℝ≥0∞` by `L¹` compact-support
approximation and Fatou's lemma.

## Main definitions

* `ConvexGeom.IsGeometricBrascampLiebDatum`: higher-rank geometric Brascamp–Lieb datum
  `(B, c)` with `c i > 0`, `B i ∘ B i* = id`, and `∑ c i • (B i* ∘ B i) = id`.

## Main statements

* `ConvexGeom.brascamp_lieb_geometric`: higher-rank geometric Brascamp–Lieb inequality for
  arbitrary measurable `ℝ≥0∞`-valued functions.

## References

* [E. A. Carlen, E. H. Lieb, and M. Loss, *A sharp analog of Young's inequality on `S^N` and
  related entropy inequalities*][carlenliebloss2004].
* [J. Bennett, A. Carbery, M. Christ, and T. Tao, *The Brascamp–Lieb inequalities: finiteness,
  structure and extremals*][bcct2008].
-/

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise Topology

namespace ConvexGeom

public section

/-! ### 1. Geometric Brascamp–Lieb Datum -/

/-- A higher-rank **geometric Brascamp–Lieb datum** on a finite-dimensional real inner product
space `E` consists of linear maps `B i : E →ₗ[ℝ] F i` and strictly positive weights `c i > 0`
satisfying:
1. `B i ∘ (B i)* = id_{F i}` for every `i`, and
2. `∑ i, c i • ((B i)* ∘ B i) = id_E`. -/
structure IsGeometricBrascampLiebDatum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) : Prop where
  weight_pos : ∀ i, 0 < c i
  comp_adjoint_eq_id : ∀ i, B i ∘ₗ LinearMap.adjoint (B i) = LinearMap.id
  sum_adjoint_comp : ∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ B i) = LinearMap.id

section GeometricDatum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]

lemma IsGeometricBrascampLiebDatum.norm_sq_eq_sum {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) (x : E) :
    ‖x‖ ^ 2 = ∑ i, c i * ‖B i x‖ ^ 2 := by
  have h1 : ⟪(∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ B i)) x, x⟫ = ⟪x, x⟫ := by
    rw [h.sum_adjoint_comp, LinearMap.id_apply]
  rw [real_inner_self_eq_norm_sq, LinearMap.sum_apply, sum_inner] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_left, RCLike.conj_to_real,
    LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

lemma IsGeometricBrascampLiebDatum.norm_adjoint {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) (i : ι) (y : F i) :
    ‖LinearMap.adjoint (B i) y‖ = ‖y‖ := by
  have hsq : ‖LinearMap.adjoint (B i) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, h.comp_adjoint_eq_id i,
      LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma IsGeometricBrascampLiebDatum.norm_apply_le {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) (i : ι) (x : E) :
    ‖B i x‖ ≤ ‖x‖ := by
  by_cases h0 : ‖B i x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖B i x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖B i x‖ * ‖B i x‖ ≤ ‖x‖ * ‖B i x‖ := by
      calc
        ‖B i x‖ * ‖B i x‖ = ⟪B i x, B i x⟫ := by rw [real_inner_self_eq_norm_sq, sq]
        _ = ⟪x, LinearMap.adjoint (B i) (B i x)⟫ :=
              (LinearMap.adjoint_inner_right (B i) x (B i x)).symm
        _ ≤ ‖x‖ * ‖LinearMap.adjoint (B i) (B i x)‖ := real_inner_le_norm _ _
        _ = ‖x‖ * ‖B i x‖ := by rw [h.norm_adjoint i]
    exact le_of_mul_le_mul_right hsq hpos

lemma IsGeometricBrascampLiebDatum.surjective {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) (i : ι) :
    Function.Surjective (B i) := fun y =>
  ⟨LinearMap.adjoint (B i) y,
    by rw [← LinearMap.comp_apply, h.comp_adjoint_eq_id i, LinearMap.id_apply]⟩

lemma IsGeometricBrascampLiebDatum.sum_mul_finrank {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) :
    ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ) := by
  have htr := congrArg (LinearMap.trace ℝ E) h.sum_adjoint_comp
  rw [LinearMap.trace_id, map_sum] at htr
  rw [← htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, LinearMap.trace_comp_comm', h.comp_adjoint_eq_id i, LinearMap.trace_id]

/-- Core Cauchy–Schwarz contraction for a geometric Brascamp–Lieb datum:
`‖∑ i, c i • (B i)* (v i)‖^2 ≤ ∑ i, c i * ‖v i‖^2`. -/
lemma IsGeometricBrascampLiebDatum.norm_sum_adjoint_sq_le {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (h : IsGeometricBrascampLiebDatum B c) (v : ∀ i, F i) :
    ‖∑ i, c i • LinearMap.adjoint (B i) (v i)‖ ^ 2 ≤ ∑ i, c i * ‖v i‖ ^ 2 := by
  set w : E := ∑ i, c i • LinearMap.adjoint (B i) (v i)
  have h1 : ‖w‖ ^ 2 ≤ ∑ i, (Real.sqrt (c i) * ‖B i w‖) * (Real.sqrt (c i) * ‖v i‖) := by
    calc
      ‖w‖ ^ 2 = ⟪w, ∑ i, c i • LinearMap.adjoint (B i) (v i)⟫ :=
          (real_inner_self_eq_norm_sq w).symm
      _ = ∑ i, c i * ⟪B i w, v i⟫ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right, LinearMap.adjoint_inner_right]
      _ ≤ ∑ i, c i * (‖B i w‖ * ‖v i‖) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (h.weight_pos i).le
      _ = ∑ i, (Real.sqrt (c i) * ‖B i w‖) * (Real.sqrt (c i) * ‖v i‖) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcsq : c i = Real.sqrt (c i) * Real.sqrt (c i) :=
            (Real.mul_self_sqrt (h.weight_pos i).le).symm
          conv_lhs => rw [hcsq]
          ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i => Real.sqrt (c i) * ‖B i w‖) (fun i => Real.sqrt (c i) * ‖v i‖)
  have hA : ∑ i : ι, (Real.sqrt (c i) * ‖B i w‖) ^ 2 = ‖w‖ ^ 2 := by
    rw [h.norm_sq_eq_sum w]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  have hB : ∑ i : ι, (Real.sqrt (c i) * ‖v i‖) ^ 2 = ∑ i, c i * ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  rw [hA, hB] at hcs
  have hsq_le : (‖w‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * ∑ i, c i * ‖v i‖ ^ 2 :=
    (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans hcs
  by_cases hw : ‖w‖ ^ 2 = 0
  · rw [hw]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_pos i).le (sq_nonneg _)
  · rw [sq] at hsq_le
    exact le_of_mul_le_mul_left hsq_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw))

/-- Pullback of a Lebesgue-null set along a co-isometry `B i` (`B i ∘ B i* = id`) is null. -/
lemma IsGeometricBrascampLiebDatum.measure_preimage_null
    [MeasurableSpace E] [BorelSpace E]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    (i : ι) {N : Set (F i)} (hN : volume N = 0) :
    volume (B i ⁻¹' N) = 0 := by
  let eIso : E ≃ₗᵢ[ℝ] WithLp 2 (F i × LinearMap.ker (B i)) :=
    { toFun := fun x => WithLp.toLp 2 (B i x,
        ⟨x - LinearMap.adjoint (B i) (B i x), by
          rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, h.comp_adjoint_eq_id i,
            LinearMap.id_apply, sub_self]⟩)
      invFun := fun p => LinearMap.adjoint (B i) (WithLp.ofLp p).1 + ((WithLp.ofLp p).2 : E)
      left_inv := fun x => by
        change LinearMap.adjoint (B i) (B i x) + (x - LinearMap.adjoint (B i) (B i x)) = x; abel
      right_inv := fun p => by
        apply WithLp.ofLp_injective 2
        rcases p with ⟨⟨y, ⟨k, hk⟩⟩⟩
        have hBy : B i (LinearMap.adjoint (B i) y + k) = y := by
          rw [map_add, ← LinearMap.comp_apply, h.comp_adjoint_eq_id i, LinearMap.id_apply,
            LinearMap.mem_ker.mp hk, add_zero]
        ext
        · exact hBy
        · change LinearMap.adjoint (B i) y + k -
            LinearMap.adjoint (B i) (B i (LinearMap.adjoint (B i) y + k)) = k
          rw [hBy]; abel
      map_add' := fun x₁ x₂ => by
        apply WithLp.ofLp_injective 2; ext
        · exact map_add (B i) x₁ x₂
        · change (x₁ + x₂) - LinearMap.adjoint (B i) (B i (x₁ + x₂)) =
            (x₁ - LinearMap.adjoint (B i) (B i x₁)) + (x₂ - LinearMap.adjoint (B i) (B i x₂))
          rw [map_add, map_add]; abel
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective 2; ext
        · exact map_smul (B i) r x
        · change r • x - LinearMap.adjoint (B i) (B i (r • x)) =
            r • (x - LinearMap.adjoint (B i) (B i x))
          rw [map_smul, map_smul, smul_sub]
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (B i x, (⟨x - LinearMap.adjoint (B i) (B i x), by
              rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, h.comp_adjoint_eq_id i,
                LinearMap.id_apply, sub_self]⟩ : LinearMap.ker (B i)))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖B i x‖ ^ 2 + ‖x - LinearMap.adjoint (B i) (B i x)‖ ^ 2 = ‖x‖ ^ 2
          have horth : ⟪LinearMap.adjoint (B i) (B i x),
              x - LinearMap.adjoint (B i) (B i x)⟫ = 0 := by
            rw [LinearMap.adjoint_inner_left, map_sub, ← LinearMap.comp_apply,
              h.comp_adjoint_eq_id i, LinearMap.id_apply, sub_self, inner_zero_right]
          conv_rhs => rw [show x = LinearMap.adjoint (B i) (B i x) +
            (x - LinearMap.adjoint (B i) (B i x)) by abel,
            norm_add_sq_real, horth, h.norm_adjoint i]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let φ : E ≃ₗ[ℝ] F i × LinearMap.ker (B i) :=
    eIso.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (F i × LinearMap.ker (B i)))
  have hmp : MeasurePreserving φ volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (F i) (LinearMap.ker (B i))).comp
      eIso.measurePreserving
  have hpre : B i ⁻¹' N = φ ⁻¹' (N ×ˢ (Set.univ : Set (LinearMap.ker (B i)))) := by
    ext x; simp [φ, eIso]
  rw [hpre]
  have hnull : volume (N ×ˢ (Set.univ : Set (LinearMap.ker (B i)))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hN, zero_mul]
  rw [hmp.measure_preimage (NullMeasurableSet.of_null hnull), hnull]

end GeometricDatum

/-! ### 2. Heat-Flow Monotonicity and Higher-Rank Geometric Brascamp–Lieb -/

section GeometricBrascampLiebProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Heat-evolved Brascamp–Lieb integrand `U_t(x) = ∏ i, (P_t g_i)(B_i x)^{c_i}`. -/
private noncomputable def heatFlowProd
    (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) (g : ∀ i, F i → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∏ i, (heatFlow (g i) t (B i x)) ^ c i

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform Gaussian decay bound on `heatFlowProd B c g t x` for `t ∈ [t₀, t₁]`. -/
private lemma heatFlowProd_le_gaussian
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ x : E,
      heatFlowProd B c g t x ≤ C * Real.exp (-(‖x‖ ^ 2) / (4 * t₁)) := by
  let Ci : ι → ℝ := fun i =>
    (∫ z : F i, g i z) * (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ (F i) : ℝ) / 2) *
      Real.exp (R ^ 2 / (2 * t₀))
  have hCi_pos : ∀ i, 0 < Ci i := fun i => by dsimp only [Ci]; have := hg_pos_int i; positivity
  refine ⟨∏ i, Ci i ^ c i, Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hCi_pos i) _,
    fun t ht x => ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have hprod_exp : ∏ i, (Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i =
      Real.exp (-(‖x‖ ^ 2) / (4 * t₁)) := by
    have hterm : ∀ i, (Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i =
        Real.exp (-(c i * ‖B i x‖ ^ 2) / (4 * t₁)) := fun i => by rw [← Real.exp_mul]; congr 1; ring
    simp_rw [hterm, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
      ← h.norm_sq_eq_sum x]
  dsimp only [heatFlowProd]
  calc
    ∏ i, (heatFlow (g i) t (B i x)) ^ c i
        ≤ ∏ i, (Ci i * Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i :=
          Finset.prod_le_prod₀
            (fun i _ => Real.rpow_nonneg (heatFlow_nonneg (hg_nn i) ht_pos _) _)
            fun i _ => Real.rpow_le_rpow (heatFlow_nonneg (hg_nn i) ht_pos _)
              (heatFlow_le_gaussian (hg_cont i) (hg_supp i) (hg_nn i) (hR i) ht₀ ht.1 ht.2 _)
              (h.weight_pos i).le
    _ = (∏ i, Ci i ^ c i) * ∏ i, (Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (hCi_pos i).le (Real.exp_pos _).le
    _ = (∏ i, Ci i ^ c i) * Real.exp (-(‖x‖ ^ 2) / (4 * t₁)) := by rw [hprod_exp]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_heatFlowProd
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlowProd B c g t) :=
  continuous_finsetProd Finset.univ fun i _ =>
    ((continuous_heatFlow (hg_cont i) (hg_supp i) (hg_nn i) ht).comp
      (B i).continuous_of_finiteDimensional).rpow_const
        (fun _ => Or.inl (heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht _).ne')

private lemma integrable_heatFlowProd
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    Integrable (heatFlowProd B c g t) volume := by
  obtain ⟨C, _, hle⟩ := heatFlowProd_le_gaussian h hg_cont hg_supp hg_nn hg_pos_int hR ht
  refine ((integrable_exp_neg_mul_norm_sq (a := 1 / (4 * t)) (by positivity)).const_mul C).mono'
    (continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int ht).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hpos : 0 < heatFlowProd B c g t x := Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht _) _
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  simpa [show -(‖x‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖x‖ ^ 2 by ring] using
    hle t ⟨le_rfl, le_rfl⟩ x

/-- Time derivative `Q'(t) = ∫ U'(t, x) dx` of the heat-flow functional. -/
private lemma hasDerivAt_integral_heatFlowProd
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR_pos : 0 < R) (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht_pos : 0 < t) :
    let U' : E → ℝ := fun x =>
      heatFlowProd B c g t x *
        ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x))
    Integrable U' volume ∧
      HasDerivAt (fun s : ℝ => ∫ x : E, heatFlowProd B c g s x) (∫ x : E, U' x) t := by
  let U := heatFlowProd B c g
  let U' : ℝ → E → ℝ := fun s x =>
    U s x * ∑ i, c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))
  have hu_pos : ∀ i {s : ℝ}, 0 < s → ∀ y : F i, 0 < heatFlow (g i) s y :=
    fun i {_} hs y => heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) hs y
  have hU_pos : ∀ {s : ℝ}, 0 < s → ∀ x : E, 0 < U s x := fun hs x =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hu_pos i hs _) _
  have hU_hasDeriv : ∀ {s : ℝ}, 0 < s → ∀ x : E, HasDerivAt (U · x) (U' s x) s :=
    fun {s} hs x => by
    have hfactor : ∀ i : ι,
        HasDerivAt (fun τ : ℝ => (heatFlow (g i) τ (B i x)) ^ c i)
          ((c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))) *
            (heatFlow (g i) s (B i x)) ^ c i) s := fun i => by
      have hd := hasDerivAt_heatFlow_time (hg_cont i) (hg_supp i) (hg_nn i) hs (B i x)
      have hrp := (Real.hasDerivAt_rpow_const (p := c i)
        (Or.inl (hu_pos i hs (B i x)).ne')).comp s hd
      simp only [Function.comp_def] at hrp
      convert hrp using 1
      have hu_ne : heatFlow (g i) s (B i x) ≠ 0 := (hu_pos i hs (B i x)).ne'
      rw [Real.rpow_sub (hu_pos i hs (B i x)), Real.rpow_one]
      field_simp [hu_ne]
    classical
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i τ => (heatFlow (g i) τ (B i x)) ^ c i) (fun i _ => hfactor i)
    have hderiv_eq : (∑ i : ι,
        (∏ j ∈ Finset.univ.erase i, heatFlow (g j) s (B j x) ^ c j) •
          ((c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))) *
            heatFlow (g i) s (B i x) ^ c i)) = U' s x := by
      simp only [U', U, heatFlowProd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(Finset.mul_prod_erase Finset.univ (fun j => heatFlow (g j) s (B j x) ^ c j)
        (Finset.mem_univ i)).symm]; ring
    rwa [hderiv_eq] at hprod
  let t₀ := t / 2
  let t₁ := 2 * t
  have ht₀ : 0 < t₀ := half_pos ht_pos
  have ht_mem : t ∈ Ioo t₀ t₁ := ⟨half_lt_self ht_pos, by dsimp only [t₁]; linarith⟩
  obtain ⟨C_U, _, hCU⟩ := heatFlowProd_le_gaussian h hg_cont hg_supp hg_nn hg_pos_int hR ht₀
  set K_lap : ℝ := ∑ i : ι, c i *
    (2 / t₀ ^ 2 + 2 * R ^ 2 / t₀ ^ 2 + (Module.finrank ℝ (F i) : ℝ) / t₀)
  let bound : E → ℝ := fun x =>
    (C_U * K_lap) * ((1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * t₁)) * ‖x‖ ^ 2))
  have hbound_int : Integrable bound volume :=
    (integrable_one_add_norm_sq_mul_exp (a := 1 / (4 * t₁)) (by positivity)).const_mul _
  have hU'_bound : ∀ s ∈ Ioo t₀ t₁, ∀ x : E, ‖U' s x‖ ≤ bound x := fun s hs x => by
    have hs_pos : 0 < s := ht₀.trans hs.1
    have hsum_le : |∑ i, c i * ((1 / 2) * heatFlowLap (g i) s (B i x) /
        heatFlow (g i) s (B i x))| ≤ K_lap * (1 + ‖x‖ ^ 2) := by
      calc
        |∑ i, c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))|
            ≤ ∑ i, |c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, c i * ((2 / t₀ ^ 2 + 2 * R ^ 2 / t₀ ^ 2 +
              (Module.finrank ℝ (F i) : ℝ) / t₀) * (1 + ‖x‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hu_p := hu_pos i hs_pos (B i x)
            rw [abs_mul, abs_of_pos (h.weight_pos i), abs_div, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hu_p]
            refine mul_le_mul_of_nonneg_left ?_ (h.weight_pos i).le
            have hdiv : |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) ≤
                (‖B i x‖ + R) ^ 2 / s ^ 2 + (Module.finrank ℝ (F i) : ℝ) / s :=
              (div_le_iff₀ hu_p).mpr
                (abs_heatFlowLap_le (hg_cont i) (hg_supp i) (hg_nn i) (hR i) hs_pos (B i x))
            have hsq : (‖B i x‖ + R) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R ^ 2 := by
              have hB := h.norm_apply_le i x
              nlinarith [sq_nonneg (‖B i x‖ - R), norm_nonneg (B i x), norm_nonneg x]
            have h1 : (‖B i x‖ + R) ^ 2 / s ^ 2 ≤ (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / t₀ ^ 2 :=
              (div_le_div_of_nonneg_right hsq (sq_nonneg s)).trans
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht₀)
                  (pow_le_pow_left₀ ht₀.le hs.1.le 2))
            have h2 : (Module.finrank ℝ (F i) : ℝ) / s ≤ (Module.finrank ℝ (F i) : ℝ) / t₀ :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht₀ hs.1.le
            have h3 : (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / t₀ ^ 2 + (Module.finrank ℝ (F i) : ℝ) / t₀ ≤
                (2 / t₀ ^ 2 + 2 * R ^ 2 / t₀ ^ 2 + (Module.finrank ℝ (F i) : ℝ) / t₀) *
                  (1 + ‖x‖ ^ 2) := by
              have : 0 ≤ 2 / t₀ ^ 2 := by positivity
              have : 0 ≤ 2 * R ^ 2 / t₀ ^ 2 := by positivity
              have : 0 ≤ (Module.finrank ℝ (F i) : ℝ) / t₀ := by positivity
              nlinarith [sq_nonneg ‖x‖, show (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / t₀ ^ 2 =
                (2 / t₀ ^ 2) * ‖x‖ ^ 2 + 2 * R ^ 2 / t₀ ^ 2 by ring]
            have hdiv_nn : 0 ≤ |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) := by
              positivity
            linarith [show 1 / 2 * |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) =
              (1 / 2) * (|heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x)) by ring]
        _ = K_lap * (1 + ‖x‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only [U', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hU_pos hs_pos x)]
    have hU_le := hCU s ⟨hs.1.le, hs.2.le⟩ x
    rw [show -(‖x‖ ^ 2) / (4 * t₁) = -(1 / (4 * t₁)) * ‖x‖ ^ 2 by ring] at hU_le
    calc
      U s x * |∑ i, c i * ((1 / 2) * heatFlowLap (g i) s (B i x) / heatFlow (g i) s (B i x))|
          ≤ (C_U * Real.exp (-(1 / (4 * t₁)) * ‖x‖ ^ 2)) * (K_lap * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul hU_le hsum_le (abs_nonneg _) (by positivity)
      _ = C_U * K_lap * ((1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * t₁)) * ‖x‖ ^ 2)) := by ring
  have hU'_cont : Continuous (U' t) :=
    (continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int ht_pos).mul
      (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul ((continuous_const.mul
          ((continuous_heatFlowLap (hg_cont i) (hg_supp i) (hg_nn i) (hR i) ht_pos).comp
            (B i).continuous_of_finiteDimensional)).div
          ((continuous_heatFlow (hg_cont i) (hg_supp i) (hg_nn i) ht_pos).comp
            (B i).continuous_of_finiteDimensional)
          (fun _ => (hu_pos i ht_pos _).ne')))
  have hs_mem : Ioo t₀ t₁ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht_mem
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (by filter_upwards [hs_mem] with s hs; exact (continuous_heatFlowProd hg_cont hg_supp hg_nn
      hg_pos_int (ht₀.trans hs.1)).aestronglyMeasurable)
    (integrable_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int hR ht_pos)
    hU'_cont.aestronglyMeasurable
    (ae_of_all _ fun x s hs => hU'_bound s hs x) hbound_int
    (ae_of_all _ fun x s hs => hU_hasDeriv (ht₀.trans hs.1) x)

private noncomputable def heatFlowDrift
    (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) (g : ∀ i, F i → ℝ) (t : ℝ) (x : E) : E :=
  ∑ i, c i • LinearMap.adjoint (B i)
    ((heatFlow (g i) t (B i x))⁻¹ • heatFlowGrad (g i) t (B i x))

private noncomputable def heatFlowDivTerm
    (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) (g : ∀ i, F i → ℝ) (t : ℝ) (e x : E) : ℝ :=
  heatFlowProd B c g t x * ⟪heatFlowDrift B c g t x, e⟫ ^ 2 +
    heatFlowProd B c g t x * ∑ i, c i *
      (heatFlowDirDeriv2 (g i) t (B i x) (B i e) / heatFlow (g i) t (B i x) -
        ⟪LinearMap.adjoint (B i)
          ((heatFlow (g i) t (B i x))⁻¹ • heatFlowGrad (g i) t (B i x)), e⟫ ^ 2)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_heatFlowProd_mul_drift
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {t : ℝ} (ht_pos : 0 < t) (e x : E) :
    HasDerivAt
      (fun s : ℝ => heatFlowProd B c g t (x + s • e) * ⟪heatFlowDrift B c g t (x + s • e), e⟫)
      (heatFlowDivTerm B c g t e x) 0 := by
  let U := heatFlowProd B c g t
  let v : ∀ i, F i → F i := fun i y => (heatFlow (g i) t y)⁻¹ • heatFlowGrad (g i) t y
  let W := heatFlowDrift B c g t
  have hu_pos : ∀ i (y : F i), 0 < heatFlow (g i) t y :=
    fun i y => heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht_pos y
  have hU_dir : HasDerivAt (fun s : ℝ => U (x + s • e)) (U x * ⟪W x, e⟫) 0 := by
    have hfactor : ∀ i : ι,
        HasDerivAt (fun s : ℝ => (heatFlow (g i) t (B i (x + s • e))) ^ c i)
          ((c i * ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫) *
            (heatFlow (g i) t (B i x)) ^ c i) 0 := fun i => by
      have hlin : ∀ s : ℝ, B i (x + s • e) = B i x + s • B i e := fun s => by rw [map_add, map_smul]
      have hu_d : HasDerivAt (fun s : ℝ => heatFlow (g i) t (B i (x + s • e)))
          ⟪heatFlowGrad (g i) t (B i x), B i e⟫ 0 := by
        simpa [hlin] using hasDerivAt_heatFlow_dir (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
          (B i x) (B i e)
      have hrp := (Real.hasDerivAt_rpow_const (p := c i)
        (Or.inl (by simpa using (hu_pos i (B i x)).ne'))).comp (0 : ℝ) hu_d
      simp only [Function.comp_def, zero_smul, add_zero] at hrp
      convert hrp using 1
      have hu_ne : heatFlow (g i) t (B i x) ≠ 0 := (hu_pos i (B i x)).ne'
      rw [Real.rpow_sub (hu_pos i (B i x)), Real.rpow_one,
        LinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]
      field_simp [hu_ne]
    classical
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i s => (heatFlow (g i) t (B i (x + s • e))) ^ c i) (fun i _ => hfactor i)
    have hderiv_eq : (∑ i : ι,
        (∏ j ∈ Finset.univ.erase i, heatFlow (g j) t (B j (x + (0 : ℝ) • e)) ^ c j) •
          (c i * ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ *
            heatFlow (g i) t (B i x) ^ c i)) = U x * ⟪W x, e⟫ := by
      simp only [zero_smul, add_zero, smul_eq_mul, W, heatFlowDrift, sum_inner, inner_smul_left,
        RCLike.conj_to_real, Finset.mul_sum, v]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [U, heatFlowProd]
      rw [(Finset.mul_prod_erase Finset.univ (fun j => heatFlow (g j) t (B j x) ^ c j)
        (Finset.mem_univ i)).symm]
      ring
    rwa [hderiv_eq] at hprod
  have hW_d : HasDerivAt (fun s : ℝ => ⟪W (x + s • e), e⟫)
      (∑ i, c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i e) / heatFlow (g i) t (B i x) -
        ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)) 0 := by
    have hrew : (fun s : ℝ => ⟪W (x + s • e), e⟫) =
        fun s : ℝ => ∑ i, c i *
          (⟪heatFlowGrad (g i) t (B i (x + s • e)), B i e⟫ /
            heatFlow (g i) t (B i (x + s • e))) := by
      ext s
      simp only [W, heatFlowDrift, sum_inner, inner_smul_left, RCLike.conj_to_real,
        LinearMap.adjoint_inner_left, div_eq_inv_mul]
    rw [hrew]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : ∀ s : ℝ, B i (x + s • e) = B i x + s • B i e := fun s => by rw [map_add, map_smul]
    have hnum : HasDerivAt (fun s : ℝ => ⟪heatFlowGrad (g i) t (B i (x + s • e)), B i e⟫)
        (heatFlowDirDeriv2 (g i) t (B i x) (B i e)) 0 := by
      simpa [hlin] using hasDerivAt_heatFlowGrad_inner_dir (hg_cont i) (hg_supp i) (hg_nn i)
        ht_pos (B i x) (B i e)
    have hden : HasDerivAt (fun s : ℝ => heatFlow (g i) t (B i (x + s • e)))
        ⟪heatFlowGrad (g i) t (B i x), B i e⟫ 0 := by
      simpa [hlin] using hasDerivAt_heatFlow_dir (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
        (B i x) (B i e)
    have hq := (hnum.div hden (by simpa using (hu_pos i (B i x)).ne')).const_mul (c i)
    convert hq using 1
    simp only [zero_smul, add_zero, v, LinearMap.adjoint_inner_left, inner_smul_left,
      RCLike.conj_to_real]
    have hu_ne : heatFlow (g i) t (B i x) ≠ 0 := (hu_pos i (B i x)).ne'
    field_simp [hu_ne]
  convert hU_dir.mul hW_d using 1
  simp only [zero_smul, add_zero, heatFlowDivTerm, U, W, v]; ring

private lemma integral_heatFlowDivTerm_eq_zero
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR_pos : 0 < R) (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht_pos : 0 < t) {e : E} (he : ‖e‖ = 1) :
    Integrable (heatFlowDivTerm B c g t e) volume ∧
      ∫ x : E, heatFlowDivTerm B c g t e x = 0 := by
  let U := heatFlowProd B c g t
  let v : ∀ i, F i → F i := fun i y => (heatFlow (g i) t y)⁻¹ • heatFlowGrad (g i) t y
  let W := heatFlowDrift B c g t
  have hu_pos : ∀ i (y : F i), 0 < heatFlow (g i) t y :=
    fun i y => heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht_pos y
  have hU_pos : ∀ x : E, 0 < U x := fun x =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hu_pos i _) _
  have hu_cont : ∀ i, Continuous (heatFlow (g i) t) :=
    fun i => continuous_heatFlow (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
  have hU_cont : Continuous U := continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int ht_pos
  have hv_cont : ∀ i, Continuous (v i) := fun i =>
    ((hu_cont i).inv₀ (fun y => (hu_pos i y).ne')).smul
      (continuous_heatFlowGrad (hg_cont i) (hg_supp i) (hg_nn i) (hR i) ht_pos)
  have hW_cont : Continuous W :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.smul ((LinearMap.adjoint (B i)).continuous_of_finiteDimensional.comp
        ((hv_cont i).comp (B i).continuous_of_finiteDimensional))
  have hv_norm_le : ∀ i (y : F i), ‖v i y‖ ≤ (‖y‖ + R) / t := fun i y => by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_pos i y))]
    have h1 := norm_heatFlowGrad_le (hg_cont i) (hg_supp i) (hg_nn i) (hR i) ht_pos y
    calc
      (heatFlow (g i) t y)⁻¹ * ‖heatFlowGrad (g i) t y‖
          ≤ (heatFlow (g i) t y)⁻¹ * (((‖y‖ + R) / t) * heatFlow (g i) t y) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hu_pos i y).le)
      _ = (‖y‖ + R) / t := by
            rw [← mul_assoc, mul_comm (heatFlow (g i) t y)⁻¹, mul_assoc,
              inv_mul_cancel₀ (hu_pos i y).ne', mul_one]
  have hW_norm_le : ∀ x : E, ‖W x‖ ≤ (∑ i, c i) * ((‖x‖ + R) / t) := fun x => by
    dsimp only [W, heatFlowDrift]
    calc
      ‖∑ i, c i • LinearMap.adjoint (B i) (v i (B i x))‖
          ≤ ∑ i, ‖c i • LinearMap.adjoint (B i) (v i (B i x))‖ := norm_sum_le _ _
      _ = ∑ i, c i * ‖v i (B i x)‖ := Finset.sum_congr rfl fun i _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.weight_pos i), h.norm_adjoint i]
      _ ≤ ∑ i, c i * ((‖x‖ + R) / t) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((hv_norm_le i (B i x)).trans
              (div_le_div_of_nonneg_right (by linarith [h.norm_apply_le i x]) ht_pos.le))
            (h.weight_pos i).le
      _ = (∑ i, c i) * ((‖x‖ + R) / t) := (Finset.sum_mul _ _ _).symm
  obtain ⟨C_t, hCt_pos, hCt⟩ :=
    heatFlowProd_le_gaussian h hg_cont hg_supp hg_nn hg_pos_int hR ht_pos
  have hdiv_cont : Continuous (heatFlowDivTerm B c g t e) :=
    (hU_cont.mul ((hW_cont.inner continuous_const).pow 2)).add
      (hU_cont.mul (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul ((((continuous_heatFlowDirDeriv2 (hg_cont i) (hg_supp i)
          (hg_nn i) (hR i) ht_pos (B i e)).comp (B i).continuous_of_finiteDimensional).div
            ((hu_cont i).comp (B i).continuous_of_finiteDimensional)
            (fun _ => (hu_pos i _).ne')).sub
          ((((LinearMap.adjoint (B i)).continuous_of_finiteDimensional.comp
            ((hv_cont i).comp (B i).continuous_of_finiteDimensional)).inner
              continuous_const).pow 2))))
  have hdiv_int : Integrable (heatFlowDivTerm B c g t e) volume := by
    set csum := ∑ i : ι, c i
    have hcsum_nn : 0 ≤ csum := Finset.sum_nonneg fun i _ => (h.weight_pos i).le
    set K_d : ℝ := (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2 +
      csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * C_t
    refine ((integrable_one_add_norm_sq_mul_exp (a := 1 / (4 * t)) (by positivity)).const_mul
      K_d).mono' hdiv_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hU_le := hCt t ⟨le_rfl, le_rfl⟩ x
    rw [show -(‖x‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖x‖ ^ 2 by ring] at hU_le
    have hsqx : (‖x‖ + R) ^ 2 ≤ (2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - R), sq_nonneg ‖x‖, sq_nonneg R]
    have hW_sq : ⟪W x, e⟫ ^ 2 ≤ (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by
      have h1 : |⟪W x, e⟫| ≤ csum * ((‖x‖ + R) / t) :=
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [he, mul_one])).trans (hW_norm_le x)
      have h2 : ⟪W x, e⟫ ^ 2 ≤ csum ^ 2 * ((‖x‖ + R) ^ 2 / t ^ 2) := by
        simpa [sq_abs, mul_pow, div_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc
        ⟪W x, e⟫ ^ 2 ≤ csum ^ 2 * ((‖x‖ + R) ^ 2 / t ^ 2) := h2
        _ ≤ csum ^ 2 * (((2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2)) / t ^ 2) := by gcongr
        _ = (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by ring
    have hsum_le : |∑ i, c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i e) /
        heatFlow (g i) t (B i x) - ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)| ≤
        (csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2) := by
      calc
        |∑ i, c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i e) /
            heatFlow (g i) t (B i x) - ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)|
            ≤ ∑ i, |c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i e) /
                heatFlow (g i) t (B i x) - ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, c i * (((4 + 4 * R ^ 2) / t ^ 2 + 1 / t) * (1 + ‖x‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_pos (h.weight_pos i)]
            refine mul_le_mul_of_nonneg_left ?_ (h.weight_pos i).le
            have hBe1 : ‖B i e‖ ≤ 1 := by simpa [he] using h.norm_apply_le i e
            have hBe_sq : ‖B i e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (B i e)]
            have h1 : |heatFlowDirDeriv2 (g i) t (B i x) (B i e) /
                heatFlow (g i) t (B i x)| ≤ (‖x‖ + R) ^ 2 / t ^ 2 + 1 / t := by
              rw [abs_div, abs_of_pos (hu_pos i (B i x))]
              have hd2 := (div_le_iff₀ (hu_pos i (B i x))).mpr
                (abs_heatFlowDirDeriv2_le (hg_cont i) (hg_supp i) (hg_nn i) (hR i) ht_pos
                  (B i x) (B i e))
              have hmul_le : (‖B i x‖ + R) * ‖B i e‖ ≤ ‖x‖ + R := by
                nlinarith [h.norm_apply_le i x, norm_nonneg (B i x), norm_nonneg (B i e)]
              have hsq_le : ((‖B i x‖ + R) * ‖B i e‖) ^ 2 ≤ (‖x‖ + R) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hmul_le 2
              exact hd2.trans (by gcongr)
            have h2 : |⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2| ≤
                (‖x‖ + R) ^ 2 / t ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _)]
              have h2a : |⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫| ≤ (‖x‖ + R) / t :=
                ((abs_real_inner_le_norm _ _).trans_eq
                  (by rw [he, mul_one, h.norm_adjoint i])).trans
                  ((hv_norm_le i (B i x)).trans
                    (div_le_div_of_nonneg_right (by linarith [h.norm_apply_le i x]) ht_pos.le))
              simpa [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) h2a 2
            have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
            have hmul2 : 2 * ((‖x‖ + R) ^ 2 / t ^ 2) ≤
                ((4 + 4 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by
              calc
                2 * ((‖x‖ + R) ^ 2 / t ^ 2)
                    ≤ 2 * (((2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2)) / t ^ 2) := by gcongr
                _ = ((4 + 4 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by ring
            have : 0 ≤ 1 / t := by positivity
            nlinarith [sq_nonneg ‖x‖]
        _ = (csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2) := by
            rw [← Finset.sum_mul]; ring
    dsimp only [heatFlowDivTerm]
    rw [Real.norm_eq_abs]
    calc
      |U x * ⟪W x, e⟫ ^ 2 + U x * ∑ i, c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i e) /
          heatFlow (g i) t (B i x) - ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)|
          ≤ U x * ⟪W x, e⟫ ^ 2 + U x * |∑ i, c i *
              (heatFlowDirDeriv2 (g i) t (B i x) (B i e) / heatFlow (g i) t (B i x) -
                ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_of_nonneg (mul_nonneg (hU_pos x).le (sq_nonneg _))]
            · rw [abs_mul, abs_of_pos (hU_pos x)]
      _ ≤ (C_t * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2)) *
            ((csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2 +
              csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2)) := by
            rw [← mul_add]
            exact mul_le_mul hU_le (by linarith) (add_nonneg (sq_nonneg _) (abs_nonneg _))
              (by positivity)
      _ = K_d * ((1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2)) := by
            dsimp only [K_d]; ring
  have htend_inf : ∀ y : orthoHyperplane e,
      Tendsto (fun s : ℝ => U (s • e + (y : E)) * ⟪W (s • e + (y : E)), e⟫) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ => U (s • e + (y : E)) * ⟪W (s • e + (y : E)), e⟫) atBot (𝓝 0) :=
    fun y => by
    have hbound_s : ∀ s : ℝ,
        |U (s • e + (y : E)) * ⟪W (s • e + (y : E)), e⟫| ≤
          (C_t * ((∑ i, c i) / t)) * ((|s| + (‖(y : E)‖ + R)) *
            Real.exp (-(1 / (4 * t)) * s ^ 2)) := fun s => by
      have hy_orth : ⟪e, (y : E)⟫ = 0 := by
        rw [real_inner_comm]; exact mem_orthoHyperplane_iff.mp y.property
      have hnorm_sq : ‖s • e + (y : E)‖ ^ 2 = s ^ 2 + ‖(y : E)‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
          inner_smul_left, RCLike.conj_to_real, hy_orth]; ring
      have hnorm_le : ‖s • e + (y : E)‖ ≤ |s| + ‖(y : E)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, he, mul_one])
      have hU_s : U (s • e + (y : E)) ≤ C_t * Real.exp (-(1 / (4 * t)) * s ^ 2) := by
        refine (hCt t ⟨le_rfl, le_rfl⟩ (s • e + (y : E))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCt_pos.le)
        rw [hnorm_sq]
        have hdiv : -(s ^ 2 + ‖(y : E)‖ ^ 2) / (4 * t) ≤ -(s ^ 2) / (4 * t) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖(y : E)‖]) (by positivity)
        linarith [show -(1 / (4 * t)) * s ^ 2 = -(s ^ 2) / (4 * t) by ring]
      have hW_s : |⟪W (s • e + (y : E)), e⟫| ≤ ((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R)) := by
        have hcsum_nn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (h.weight_pos i).le
        calc
          |⟪W (s • e + (y : E)), e⟫|
              ≤ (∑ i, c i) * ((‖s • e + (y : E)‖ + R) / t) :=
                ((abs_real_inner_le_norm _ _).trans_eq (by rw [he, mul_one])).trans (hW_norm_le _)
          _ ≤ (∑ i, c i) * ((|s| + (‖(y : E)‖ + R)) / t) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith) ht_pos.le) hcsum_nn
          _ = ((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R)) := by ring
      rw [abs_mul, abs_of_pos (hU_pos _)]
      calc
        U (s • e + (y : E)) * |⟪W (s • e + (y : E)), e⟫|
            ≤ (C_t * Real.exp (-(1 / (4 * t)) * s ^ 2)) *
                (((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R))) :=
              mul_le_mul hU_s hW_s (abs_nonneg _) (by positivity)
        _ = (C_t * ((∑ i, c i) / t)) * ((|s| + (‖(y : E)‖ + R)) *
              Real.exp (-(1 / (4 * t)) * s ^ 2)) := by ring
    have htop := tendsto_abs_add_mul_exp_neg_sq (a := 1 / (4 * t)) (C := ‖(y : E)‖ + R)
      (by positivity) (by positivity) (tendsto_atTop_mono (fun s => le_abs_self s) tendsto_id)
    have hbot := tendsto_abs_add_mul_exp_neg_sq (a := 1 / (4 * t)) (C := ‖(y : E)‖ + R)
      (by positivity) (by positivity)
      (tendsto_atTop_mono (fun s => neg_le_abs s) tendsto_neg_atBot_atTop)
    exact ⟨squeeze_zero_norm hbound_s (by simpa using htop.const_mul _),
      squeeze_zero_norm hbound_s (by simpa using hbot.const_mul _)⟩
  exact ⟨hdiv_int, integral_directional_deriv_eq_zero he
    (φ := fun x => U x * ⟪W x, e⟫) hdiv_cont hdiv_int
    (hasDerivAt_heatFlowProd_mul_drift hg_cont hg_supp hg_nn hg_pos_int ht_pos e)
    (fun y => (htend_inf y).1) (fun y => (htend_inf y).2)⟩

/-- Integration by parts: for `t > 0`, the time derivative `∫ U'(t, x) dx` is nonnegative. -/
private lemma integral_heatFlowProd_timeDeriv_nonneg
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR_pos : 0 < R) (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R)
    {t : ℝ} (ht_pos : 0 < t)
    (hU'_int : Integrable (fun x : E => heatFlowProd B c g t x *
      ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x))) volume) :
    0 ≤ ∫ x : E, heatFlowProd B c g t x *
      ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x)) := by
  let U := heatFlowProd B c g t
  let U' : E → ℝ := fun x =>
    U x * ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x))
  have hu_pos : ∀ i (y : F i), 0 < heatFlow (g i) t y :=
    fun i y => heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht_pos y
  have hU_pos : ∀ x : E, 0 < U x := fun x =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hu_pos i _) _
  let v : ∀ i, F i → F i := fun i y => (heatFlow (g i) t y)⁻¹ • heatFlowGrad (g i) t y
  let W := heatFlowDrift B c g t
  let eb := stdOrthonormalBasis ℝ E
  have hsum_divTerm : ∀ x : E,
      ∑ a, heatFlowDivTerm B c g t (eb a) x =
        2 * U' x - U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2) := fun x => by
    have hW_sq : ∑ a, ⟪W x, eb a⟫ ^ 2 = ‖W x‖ ^ 2 := by
      simpa [real_inner_comm] using eb.sum_sq_inner_right (W x)
    have hv_sq : ∀ i, ∑ a, ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2 =
        ‖v i (B i x)‖ ^ 2 := fun i => by
      rw [show ∑ a, ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2 =
        ‖LinearMap.adjoint (B i) (v i (B i x))‖ ^ 2 by
          simpa [real_inner_comm] using
            eb.sum_sq_inner_right (LinearMap.adjoint (B i) (v i (B i x))), h.norm_adjoint i]
    have hS2_sum : ∀ i, ∑ a, heatFlowDirDeriv2 (g i) t (B i x) (B i (eb a)) =
        heatFlowLap (g i) t (B i x) := fun i => by
      dsimp only [heatFlowDirDeriv2, heatFlowLap]
      rw [← integral_finsetSum]
      · congr 1; ext z
        rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 2
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]; congr 1
        · congr 1
          have h1 : ∑ a, ⟪B i x - z, B i (eb a)⟫ ^ 2 =
              ∑ a, ⟪LinearMap.adjoint (B i) (B i x - z), eb a⟫ ^ 2 :=
            Finset.sum_congr rfl fun a _ => by rw [LinearMap.adjoint_inner_left]
          rw [h1, show ∑ a, ⟪LinearMap.adjoint (B i) (B i x - z), eb a⟫ ^ 2 =
            ‖LinearMap.adjoint (B i) (B i x - z)‖ ^ 2 by
              simpa [real_inner_comm] using
                eb.sum_sq_inner_right (LinearMap.adjoint (B i) (B i x - z)), h.norm_adjoint i]
        · congr 1
          have htr : ∑ a, ‖B i (eb a)‖ ^ 2 =
              LinearMap.trace ℝ E (LinearMap.adjoint (B i) ∘ₗ B i) := by
            rw [LinearMap.trace_eq_matrix_trace ℝ eb.toBasis, Matrix.trace]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
              OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
              OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right,
              real_inner_self_eq_norm_sq]
          rw [htr, LinearMap.trace_comp_comm', h.comp_adjoint_eq_id i, LinearMap.trace_id]
      · intro a _
        exact ((hg_cont i).mul ((by fun_prop : Continuous fun z : F i =>
          ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t).mul
            ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))))
          |>.integrable_of_hasCompactSupport (hg_supp i).mul_right
    dsimp only [heatFlowDivTerm, U']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW_sq, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ i, ∑ a, c i * (heatFlowDirDeriv2 (g i) t (B i x) (B i (eb a)) /
          heatFlow (g i) t (B i x) - ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2) =
        (∑ i, c i * (heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x))) -
          (∑ i, c i * ‖v i (B i x)‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hS2_sum i, hv_sq i]; ring
    rw [hinner, show 2 * (U x * ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) /
      heatFlow (g i) t (B i x))) = U x * ∑ i, c i * (heatFlowLap (g i) t (B i x) /
        heatFlow (g i) t (B i x)) by
      rw [mul_comm 2, mul_assoc, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  have hdiv_zero : ∀ a,
      Integrable (heatFlowDivTerm B c g t (eb a)) volume ∧
        ∫ x : E, heatFlowDivTerm B c g t (eb a) x = 0 := fun a =>
    integral_heatFlowDivTerm_eq_zero h hg_cont hg_supp hg_nn hg_pos_int hR_pos hR ht_pos
      (eb.orthonormal.1 a)
  have hsum_int : Integrable (fun x : E => ∑ a, heatFlowDivTerm B c g t (eb a) x) volume :=
    integrable_finsetSum _ fun a _ => (hdiv_zero a).1
  have hdiv_sum_zero : ∫ x : E, ∑ a, heatFlowDivTerm B c g t (eb a) x = 0 := by
    rw [integral_finsetSum _ fun a _ => (hdiv_zero a).1]
    exact Finset.sum_eq_zero fun a _ => (hdiv_zero a).2
  have h2 : 2 * ∫ x : E, U' x =
      ∫ x : E, U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2) := by
    rw [show (fun x : E => U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2)) =
        fun x : E => 2 * U' x - ∑ a, heatFlowDivTerm B c g t (eb a) x from
        funext fun x => by linarith [hsum_divTerm x],
      integral_sub (hU'_int.const_mul 2) hsum_int, integral_const_mul, hdiv_sum_zero, sub_zero]
  have hnn : 0 ≤ ∫ x : E, U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2) :=
    integral_nonneg fun x => mul_nonneg (hU_pos x).le
      (sub_nonneg.mpr (h.norm_sum_adjoint_sq_le (fun i => v i (B i x))))
  linarith

/-- Limit of the heat-flow functional `Q(t) = ∫ U_t(x) dx` as `t → +∞`. -/
private lemma tendsto_integral_heatFlowProd_atTop
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y)
    {R : ℝ} (hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R) :
    Tendsto (fun t : ℝ => ∫ x : E, heatFlowProd B c g t x) atTop
      (𝓝 (∏ i, (∫ y : F i, g i y) ^ c i)) := by
  let utilde : ∀ i, ℝ → F i → ℝ := fun i t y' =>
    ∫ z : F i, g i z * Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2)
  have hu_scale : ∀ {t : ℝ}, 0 < t → ∀ i (y' : F i),
      heatFlow (g i) t (Real.sqrt t • y') =
        (2 * Real.pi * t) ^ (-(Module.finrank ℝ (F i) : ℝ) / 2) * utilde i t y' :=
    fun {t} ht i y' => by
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hs_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    dsimp only [heatFlow, heatKernel, utilde]
    rw [← integral_const_mul]
    congr 1; ext z
    have hnorm : ‖Real.sqrt t • y' - z‖ ^ 2 / (2 * t) = ‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2 / 2 := by
      have h1 : Real.sqrt t • y' - z = Real.sqrt t • (y' - (Real.sqrt t)⁻¹ • z) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq]
      field_simp [ht.ne']
    rw [show -(‖Real.sqrt t • y' - z‖ ^ 2) / (2 * t) = -(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2 by
      rw [neg_div, neg_div, hnorm]]
    ring
  have hQ_rescale : ∀ t : ℝ, 0 < t →
      ∫ x : E, heatFlowProd B c g t x = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x' : E, ∏ i, (utilde i t (B i x')) ^ c i := fun t ht => by
    set s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
    have hch := Measure.integral_comp_smul_of_nonneg volume (heatFlowProd B c g t) s
      (hR := hs_pos.le)
    rw [show ∫ x : E, heatFlowProd B c g t x =
      s ^ Module.finrank ℝ E * ∫ x' : E, heatFlowProd B c g t (s • x') by
      rw [hch, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos _).ne', one_mul]]
    have hU_scale : ∀ x' : E,
        heatFlowProd B c g t (s • x') = ((2 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          ∏ i, (utilde i t (B i x')) ^ c i := fun x' => by
      dsimp only [heatFlowProd]
      have hterm : ∀ i, (heatFlow (g i) t (B i (s • x'))) ^ c i =
          ((2 * Real.pi * t) ^ (-c i * (Module.finrank ℝ (F i) : ℝ) / 2)) *
            (utilde i t (B i x')) ^ c i := fun i => by
        rw [map_smul, hu_scale ht i (B i x'),
          Real.mul_rpow (by positivity)
            (integral_nonneg fun z => mul_nonneg (hg_nn i z) (Real.exp_pos _).le),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t)]
        congr 2; ring
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      rw [← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * t)]
      congr 1
      have hsum : ∑ i : ι, -c i * (Module.finrank ℝ (F i) : ℝ) / 2 =
          -(∑ i : ι, c i * (Module.finrank ℝ (F i) : ℝ)) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
        exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => by ring)
      rw [hsum, h.sum_mul_finrank]
    simp_rw [hU_scale, integral_const_mul, ← mul_assoc]
    congr 1
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le,
      ← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
      ← Real.rpow_natCast s (Module.finrank ℝ E),
      show (2 : ℕ) * (-(Module.finrank ℝ E : ℝ) / 2) = -(Module.finrank ℝ E : ℝ) by
        push_cast; ring,
      mul_comm (s ^ (Module.finrank ℝ E : ℝ)), mul_assoc,
      ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hutilde_le : ∀ i {t : ℝ}, 1 ≤ t → ∀ y' : F i,
      utilde i t y' ≤ ((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) *
        Real.exp (-(‖y'‖ ^ 2) / 4) := fun i {t} ht1 y' => by
    have ht : 0 < t := by linarith
    have hsinv : (Real.sqrt t)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt ht1)
    have hpt : ∀ z : F i, g i z * Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2) ≤
        g i z * (Real.exp (R ^ 2 / 2) * Real.exp (-(‖y'‖ ^ 2) / 4)) := fun z => by
      by_cases hgz : g i z = 0
      · simp [hgz]
      · have hzR : ‖(Real.sqrt t)⁻¹ • z‖ ≤ R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))]
          nlinarith [hR i z hgz, norm_nonneg z]
        have htri : ‖y'‖ ^ 2 ≤ 2 * ‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2 + 2 * R ^ 2 := by
          have h1 : ‖y'‖ ≤ ‖y' - (Real.sqrt t)⁻¹ • z‖ + ‖(Real.sqrt t)⁻¹ • z‖ := by
            simpa using norm_add_le (y' - (Real.sqrt t)⁻¹ • z) ((Real.sqrt t)⁻¹ • z)
          nlinarith [sq_nonneg (‖y' - (Real.sqrt t)⁻¹ • z‖ - R), norm_nonneg y',
            norm_nonneg (y' - (Real.sqrt t)⁻¹ • z)]
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hg_nn i z)
    have hint1 : Integrable (fun z : F i =>
        g i z * Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2)) volume :=
      ((hg_cont i).mul (by fun_prop)).integrable_of_hasCompactSupport (hg_supp i).mul_right
    calc
      utilde i t y' ≤ ∫ z : F i, g i z * (Real.exp (R ^ 2 / 2) * Real.exp (-(‖y'‖ ^ 2) / 4)) :=
        integral_mono hint1
          (((hg_cont i).integrable_of_hasCompactSupport (hg_supp i)).mul_const _) hpt
      _ = ((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) * Real.exp (-(‖y'‖ ^ 2) / 4) := by
        rw [integral_mul_const]; ring
  have hutilde_tend : ∀ i (y' : F i),
      Tendsto (fun t : ℝ => utilde i t y') atTop
        (𝓝 ((∫ z : F i, g i z) * Real.exp (-(‖y'‖ ^ 2) / 2))) := fun i y' => by
    have hlim : Tendsto (fun t : ℝ => utilde i t y') atTop
        (𝓝 (∫ z : F i, g i z * Real.exp (-(‖y'‖ ^ 2) / 2))) :=
      tendsto_integral_filter_of_dominated_convergence (g i)
        (Eventually.of_forall fun t => ((hg_cont i).mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn i z), abs_of_pos (Real.exp_pos _)]
          have hle1 : Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
          simpa using mul_le_mul_of_nonneg_left hle1 (hg_nn i z))
        ((hg_cont i).integrable_of_hasCompactSupport (hg_supp i))
        (ae_of_all _ fun z => by
          have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun t ht => by
                have h1 := Real.sqrt_le_sqrt ht
                rw [Real.sqrt_sq (le_max_right b 0)] at h1
                exact (le_max_left b 0).trans h1⟩)
          have hsub : Tendsto (fun t : ℝ => y' - (Real.sqrt t)⁻¹ • z) atTop (𝓝 y') := by
            simpa using tendsto_const_nhds.sub (hinv.smul_const z)
          exact ((by fun_prop : Continuous fun w : F i => Real.exp (-(‖w‖ ^ 2) / 2)).tendsto y'
            |>.comp hsub).const_mul (g i z))
    rwa [integral_mul_const] at hlim
  set C_lim : ℝ := ∏ i, ((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) ^ c i
  have hlim_int : Tendsto (fun t : ℝ => ∫ x' : E, ∏ i, (utilde i t (B i x')) ^ c i) atTop
      (𝓝 (∫ x' : E, ∏ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x' : E => C_lim * Real.exp (-(1 / 4) * ‖x'‖ ^ 2))
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht_pos : 0 < t := by linarith
        refine (continuous_finsetProd Finset.univ fun i _ => ?_).aestronglyMeasurable
        have huc : Continuous (utilde i t) := by
          have heq : utilde i t = fun y' =>
              (2 * Real.pi * t) ^ ((Module.finrank ℝ (F i) : ℝ) / 2) *
                heatFlow (g i) t (Real.sqrt t • y') := by
            ext y'
            rw [hu_scale ht_pos i y', ← mul_assoc,
              ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi * t),
              show (Module.finrank ℝ (F i) : ℝ) / 2 + -(Module.finrank ℝ (F i) : ℝ) / 2 = 0 by
                ring, Real.rpow_zero, one_mul]
          rw [heq]
          exact continuous_const.mul
            ((continuous_heatFlow (hg_cont i) (hg_supp i) (hg_nn i) ht_pos).comp
              (continuous_const.smul continuous_id))
        exact (huc.comp (B i).continuous_of_finiteDimensional).rpow_const
          (fun _ => Or.inr (h.weight_pos i).le))
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        refine ae_of_all _ fun x' => ?_
        have hnn : ∀ i, 0 ≤ utilde i t (B i x') := fun i =>
          integral_nonneg fun z => mul_nonneg (hg_nn i z) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (hnn i) _)]
        have hprod_exp : ∏ i, (Real.exp (-(‖B i x'‖ ^ 2) / 4)) ^ c i =
            Real.exp (-(1 / 4) * ‖x'‖ ^ 2) := by
          have hterm : ∀ i, (Real.exp (-(‖B i x'‖ ^ 2) / 4)) ^ c i =
              Real.exp (-(c i * ‖B i x'‖ ^ 2) / 4) := fun i => by rw [← Real.exp_mul]; congr 1; ring
          simp_rw [hterm, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
            ← h.norm_sq_eq_sum x']
          congr 1; ring
        calc
          ∏ i, utilde i t (B i x') ^ c i
              ≤ ∏ i, (((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) *
                  Real.exp (-(‖B i x'‖ ^ 2) / 4)) ^ c i :=
                Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hnn i) _) fun i _ =>
                  Real.rpow_le_rpow (hnn i) (hutilde_le i ht (B i x')) (h.weight_pos i).le
          _ = C_lim * ∏ i, (Real.exp (-(‖B i x'‖ ^ 2) / 4)) ^ c i := by
                dsimp only [C_lim]; rw [← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun i _ =>
                  Real.mul_rpow (mul_nonneg (hg_pos_int i).le (Real.exp_pos _).le)
                    (Real.exp_pos _).le
          _ = C_lim * Real.exp (-(1 / 4) * ‖x'‖ ^ 2) := by rw [hprod_exp])
      ((integrable_exp_neg_mul_norm_sq (a := 1 / 4) (by norm_num)).const_mul C_lim)
      (ae_of_all _ fun x' =>
        tendsto_finsetProd Finset.univ fun i _ =>
          (Real.continuousAt_rpow_const _ _ (Or.inr (h.weight_pos i).le)).tendsto.comp
            (hutilde_tend i (B i x')))
  have hval_lim : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ x' : E, ∏ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i =
      ∏ i, (∫ y : F i, g i y) ^ c i := by
    have hrew : ∀ x' : E,
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∏ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i =
        (∏ i, (∫ y : F i, g i y) ^ c i) * stdGaussianDensity x' := fun x' => by
      have h1 : ∀ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i =
          (∫ z : F i, g i z) ^ c i * Real.exp (-(c i * ‖B i x'‖ ^ 2) / 2) := fun i => by
        rw [Real.mul_rpow (hg_pos_int i).le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      simp_rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
        Finset.sum_neg_distrib, ← h.norm_sq_eq_sum x']
      rw [stdGaussianDensity]; ring
    rw [← integral_const_mul]; simp_rw [hrew, integral_const_mul]
    rw [integral_stdGaussianDensity_eq_one, mul_one]
  have hprod_tend := hlim_int.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  rw [hval_lim] at hprod_tend
  exact hprod_tend.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using
    (hQ_rescale t ht).symm)

private theorem brascamp_lieb_geometric_of_continuous_hasCompactSupport
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {g : ∀ i, F i → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i y, 0 ≤ g i y)
    (hg_pos_int : ∀ i, 0 < ∫ y : F i, g i y) :
    ∫⁻ x : E, ∏ i, ENNReal.ofReal (g i (B i x)) ^ c i ≤
      ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i := by
  have hexR : ∀ i, ∃ R : ℝ, 0 ≤ R ∧ ∀ y : F i, g i y ≠ 0 → ‖y‖ ≤ R := fun i => by
    obtain ⟨r, hr⟩ := (hg_supp i).isBounded.subset_closedBall (0 : F i)
    refine ⟨max r 0, le_max_right r 0, fun y hy => ?_⟩
    have hmem : y ∈ closedBall (0 : F i) r := hr (subset_tsupport (g i) hy)
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left r 0)
  choose Ri hRi_nn hRi using hexR
  set R : ℝ := 1 + ∑ i : ι, Ri i
  have hR_pos : 0 < R := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hRi_nn i]
  have hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R := fun i y hy => by
    linarith [hRi i y hy, Finset.single_le_sum (fun j _ => hRi_nn j) (Finset.mem_univ i)]
  let Q : ℝ → ℝ := fun t => ∫ x : E, heatFlowProd B c g t x
  have hQ_deriv : ∀ t ∈ Ioi (0 : ℝ), ∃ dQ : ℝ, 0 ≤ dQ ∧ HasDerivAt Q dQ t := fun t ht => by
    obtain ⟨hU'_int, hd⟩ := hasDerivAt_integral_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int
      hR_pos hR ht
    exact ⟨_, integral_heatFlowProd_timeDeriv_nonneg h hg_cont hg_supp hg_nn hg_pos_int hR_pos hR
      ht hU'_int, hd⟩
  have hQ_mono : MonotoneOn Q (Ioi (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hQ_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (fun t ht => (hQ_deriv t (by simpa [interior_Ioi] using ht)).choose_spec.2.differentiableAt
        |>.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨dQ, hdQ_nn, hdQ⟩ := hQ_deriv t (by simpa [interior_Ioi] using ht)
        rwa [hdQ.deriv])
  have hQ_le : ∀ {t : ℝ}, 0 < t → Q t ≤ ∏ i, (∫ y : F i, g i y) ^ c i := fun {t} ht =>
    ge_of_tendsto (tendsto_integral_heatFlowProd_atTop h hg_cont hg_supp hg_nn hg_pos_int hR)
      (by filter_upwards [eventually_ge_atTop t] with s hs using hQ_mono ht (ht.trans_le hs) hs)
  have hQ_enn : ∀ n : ℕ,
      ∫⁻ x : E, ENNReal.ofReal (heatFlowProd B c g (1 / ((n : ℝ) + 1)) x) ≤
        ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i := fun n => by
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int hR ht)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (heatFlow_nonneg (hg_nn i) ht _) _),
      show ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i =
        ENNReal.ofReal (∏ i, (∫ y : F i, g i y) ^ c i) by
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hg_pos_int i).le _)]
        exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hg_pos_int i)]
    exact ENNReal.ofReal_le_ofReal (hQ_le ht)
  have hlim_pt : ∀ x : E,
      Tendsto (fun n : ℕ => ENNReal.ofReal (heatFlowProd B c g (1 / ((n : ℝ) + 1)) x)) atTop
        (𝓝 (∏ i, ENNReal.ofReal (g i (B i x)) ^ c i)) := fun x => by
    have ht_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hU_tend : Tendsto (fun n : ℕ => heatFlowProd B c g (1 / ((n : ℝ) + 1)) x) atTop
        (𝓝 (∏ i, (g i (B i x)) ^ c i)) :=
      tendsto_finsetProd Finset.univ fun i _ =>
        (Real.continuousAt_rpow_const _ _ (Or.inr (h.weight_pos i).le)).tendsto.comp
          ((tendsto_heatFlow_zero (hg_cont i) (hg_supp i) (B i x)).comp ht_tend)
    rw [show ∏ i, ENNReal.ofReal (g i (B i x)) ^ c i =
      ENNReal.ofReal (∏ i, (g i (B i x)) ^ c i) by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hg_nn i _) _)]
      exact Finset.prod_congr rfl fun i _ =>
        ENNReal.ofReal_rpow_of_nonneg (hg_nn i _) (h.weight_pos i).le]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hU_tend
  calc
    ∫⁻ x : E, ∏ i, ENNReal.ofReal (g i (B i x)) ^ c i
        = ∫⁻ x : E, liminf
            (fun n : ℕ => ENNReal.ofReal (heatFlowProd B c g (1 / ((n : ℝ) + 1)) x)) atTop := by
          congr 1; ext x; exact (hlim_pt x).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x : E,
          ENNReal.ofReal (heatFlowProd B c g (1 / ((n : ℝ) + 1)) x)) atTop :=
          lintegral_liminf_le fun n =>
            (continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int
              (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).measurable.ennreal_ofReal
    _ ≤ ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i :=
          liminf_le_of_frequently_le' (Eventually.of_forall hQ_enn).frequently

/-- **Higher-Rank Geometric Brascamp–Lieb Inequality (Ball 1989; Carlen–Lieb–Loss 2004;
Bennett–Carbery–Christ–Tao 2008):**
for any geometric Brascamp–Lieb datum `(B, c)` (`c i > 0`, `B i ∘ (B i)* = id_{F i}`,
`∑ i, c i • ((B i)* ∘ B i) = id_E`) and any measurable functions `f : ∀ i, F i → ℝ≥0∞`:
$$\int_E \prod_i f_i(B_i x)^{c_i}\,dx
  \le \prod_i \left(\int_{F_i} f_i(y)\,dy\right)^{c_i}.$$ -/
theorem brascamp_lieb_geometric
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  by_cases hzero : ∃ i, ∫⁻ y : F i, f i y = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hE_null := h.measure_preimage_null i₀ (ae_iff.mp ((lintegral_eq_zero_iff (hf i₀)).mp hi₀))
    have hprod_ae : (fun x : E => ∏ i, f i (B i x) ^ c i) =ᵐ[volume] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hE_null
      simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
      intro hfx0
      exact hx (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by simp [hfx0, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)]))
    rw [lintegral_congr_ae hprod_ae, lintegral_zero]; exact zero_le
  push Not at hzero
  by_cases htop : ∃ i, ∫⁻ y : F i, f i y = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hrhs_top : ∏ i, (∫⁻ y : F i, f i y) ^ c i = ⊤ := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀,
        ENNReal.top_rpow_of_pos (h.weight_pos i₀), ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hzero i)) (h.weight_pos i).le).ne'
    rw [hrhs_top]; exact le_top
  push Not at htop
  let I : ι → ℝ≥0∞ := fun i => ∫⁻ y : F i, f i y
  let g : ∀ i, F i → ℝ := fun i y => ((I i)⁻¹ * f i y).toReal
  have hg_nn : ∀ i y, 0 ≤ g i y := fun _ _ => ENNReal.toReal_nonneg
  have hg_meas : ∀ i, Measurable (g i) := fun i => ((hf i).const_mul (I i)⁻¹).ennreal_toReal
  have hg_int : ∀ i, Integrable (g i) volume := fun i => by
    refine integrable_toReal_of_lintegral_ne_top (((hf i).const_mul (I i)⁻¹).aemeasurable) ?_
    rw [lintegral_const_mul _ (hf i)]
    exact (ENNReal.inv_mul_cancel (hzero i) (htop i)).trans_lt ENNReal.one_lt_top |>.ne
  have hg_ofReal : ∀ i, (fun y => ENNReal.ofReal (g i y)) =ᵐ[volume] fun y => (I i)⁻¹ * f i y :=
    fun i => by
    have hlt : ∫⁻ y : F i, (I i)⁻¹ * f i y < ⊤ := by
      rw [lintegral_const_mul _ (hf i), ENNReal.inv_mul_cancel (hzero i) (htop i)]
      exact ENNReal.one_lt_top
    filter_upwards [ae_lt_top ((hf i).const_mul (I i)⁻¹) hlt.ne] with y hy
    exact ENNReal.ofReal_toReal hy.ne
  have hg_one : ∀ i, ∫ y : F i, g i y = 1 := fun i => by
    have h1 : ENNReal.ofReal (∫ y : F i, g i y) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ (hg_nn i)),
        lintegral_congr_ae (hg_ofReal i), lintegral_const_mul _ (hf i),
        ENNReal.inv_mul_cancel (hzero i) (htop i)]
    rwa [← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hg_nn i)) zero_le_one] at h1
  have hex_approx : ∀ i (n : ℕ), ∃ k : F i → ℝ,
      HasCompactSupport k ∧ Continuous k ∧ Integrable k volume ∧
        ∫ y : F i, ‖g i y - k y‖ ≤ (1 / 2 : ℝ) ^ n := fun i n => by
    obtain ⟨k, hsupp, hdist, hcont, hint⟩ :=
      (hg_int i).exists_hasCompactSupport_integral_sub_le
        (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity)
    exact ⟨k, hsupp, hcont, hint, hdist⟩
  choose k hk_supp hk_cont hk_int hk_dist using hex_approx
  let phi : ∀ i, ℕ → F i → ℝ := fun i n y => max (k i n y) 0
  have hphi_cont : ∀ i n, Continuous (phi i n) := fun i n => (hk_cont i n).max continuous_const
  have hphi_supp : ∀ i n, HasCompactSupport (phi i n) := fun i n =>
    (hk_supp i n).mono (fun y hy hk0 => hy (by simp [phi, hk0]))
  have hphi_nn : ∀ i n y, 0 ≤ phi i n y := fun _ _ _ => le_max_right _ _
  have hphi_int : ∀ i n, Integrable (phi i n) volume := fun i n =>
    (hphi_cont i n).integrable_of_hasCompactSupport (hphi_supp i n)
  have hL1_le : ∀ i n, ∫ y : F i, |phi i n y - g i y| ≤ (1 / 2 : ℝ) ^ n := fun i n =>
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((hg_int i).sub (hk_int i n)).norm (ae_of_all _ fun y => by
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        rcases le_total (k i n y) 0 with hk0 | hk0
        · rw [show phi i n y = 0 from max_eq_right hk0, zero_sub, abs_neg,
            abs_of_nonneg (hg_nn i y)]
          exact (by linarith : g i y ≤ g i y - k i n y).trans (le_abs_self _)
        · rw [show phi i n y = k i n y from max_eq_left hk0, abs_sub_comm])).trans (hk_dist i n)
  have hM_tendsto : ∀ i, Tendsto (fun n => ∫ y : F i, phi i n y) atTop (𝓝 1) := fun i => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).eventually
        (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, show (∫ y : F i, phi i n y) - 1 = ∫ y : F i, (phi i n y - g i y) by
      rw [integral_sub (hphi_int i n) (hg_int i), hg_one i]]
    exact (abs_integral_le_integral_abs.trans (hL1_le i n)).trans_lt (hN n hn)
  have hae_conv : ∀ i, ∀ᵐ y : F i, Tendsto (fun n => phi i n y) atTop (𝓝 (g i y)) := fun i => by
    have hmeas_diff : ∀ n, Measurable (fun y : F i => ENNReal.ofReal |phi i n y - g i y|) :=
      fun n => ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hphi_cont i n).measurable.sub (hg_meas i)))
    have htsum_lt : ∫⁻ y : F i, ∑' n : ℕ, ENNReal.ofReal |phi i n y - g i y| < ⊤ := by
      rw [lintegral_tsum fun n => (hmeas_diff n).aemeasurable]
      calc
        ∑' n : ℕ, ∫⁻ y : F i, ENNReal.ofReal |phi i n y - g i y|
            ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum fun n => by
              have habs_int : Integrable (fun y : F i => |phi i n y - g i y|) volume :=
                ((hphi_int i n).sub (hg_int i)).abs
              rw [← ofReal_integral_eq_lintegral_ofReal habs_int
                (ae_of_all _ fun _ => abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (hL1_le i n)
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_diff) htsum_lt.ne] with y hy
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (h0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists_forall_of_atTop
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hN n hn)⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ x : E, ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i ≤
        ∏ i, ENNReal.ofReal (∫ y : F i, phi i n y) ^ c i := fun n => by
    by_cases hpos_all : ∀ i, 0 < ∫ y : F i, phi i n y
    · exact brascamp_lieb_geometric_of_continuous_hasCompactSupport h (fun i => hphi_cont i n)
        (fun i => hphi_supp i n) (fun i => hphi_nn i n) hpos_all
    · push Not at hpos_all
      obtain ⟨i₀, hi₀⟩ := hpos_all
      have hae0 : phi i₀ n =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (hphi_nn i₀ n) (hphi_int i₀ n)).mp
          (le_antisymm hi₀ (integral_nonneg (hphi_nn i₀ n)))
      have hE_null := h.measure_preimage_null i₀ (ae_iff.mp hae0)
      have hprod_ae :
          (fun x : E => ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i) =ᵐ[volume] fun _ => 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx => ?_) hE_null
        simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
        intro hfx0
        exact hx (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [hfx0, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)]))
      rw [lintegral_congr_ae hprod_ae, lintegral_zero]; exact zero_le
  have hae_E : ∀ᵐ x : E, ∀ i : ι,
      Tendsto (fun n => ENNReal.ofReal (phi i n (B i x)) ^ c i) atTop
        (𝓝 (((I i)⁻¹ * f i (B i x)) ^ c i)) ∧
      ((I i)⁻¹ * f i (B i x)) ^ c i ≠ ⊤ := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_)
      (measure_union_null (h.measure_preimage_null i (ae_iff.mp (hae_conv i)))
        (h.measure_preimage_null i (ae_iff.mp (hg_ofReal i))))
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hnot
    apply hx; rw [← hnot.2]
    exact ⟨(ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp hnot.1),
      ENNReal.rpow_ne_top_of_nonneg (h.weight_pos i).le ENNReal.ofReal_ne_top⟩
  have hnorm_le_one : ∫⁻ x : E, ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i ≤ 1 := by
    have hliminf_ae : (fun x : E => ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i) =ᵐ[volume]
        fun x => liminf (fun n => ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i) atTop := by
      filter_upwards [hae_E] with x hx
      exact (ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
        (fun i _ => (hx i).1) (fun i _ => (hx i).2)).liminf_eq.symm
    have hM_prod : Tendsto (fun n => ∏ i, ENNReal.ofReal (∫ y : F i, phi i n y) ^ c i)
        atTop (𝓝 1) := by
      rw [show (1 : ℝ≥0∞) = ∏ _i : ι, (1 : ℝ≥0∞) ^ c _i by simp]
      exact ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
        (fun i _ => (ENNReal.continuous_rpow_const.tendsto _).comp
          (by simpa [Function.comp_def, ENNReal.ofReal_one] using
            (ENNReal.continuous_ofReal.tendsto 1).comp (hM_tendsto i)))
        (fun i _ => by simp)
    calc
      ∫⁻ x : E, ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i
          = ∫⁻ x : E, liminf (fun n => ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i) atTop :=
            lintegral_congr_ae hliminf_ae
      _ ≤ liminf (fun n => ∫⁻ x : E, ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i) atTop :=
            lintegral_liminf_le fun n => Finset.measurable_fun_prod Finset.univ fun i _ =>
              ((hphi_cont i n).measurable.comp
                (B i).continuous_of_finiteDimensional.measurable).ennreal_ofReal.pow_const _
      _ ≤ liminf (fun n => ∏ i, ENNReal.ofReal (∫ y : F i, phi i n y) ^ c i) atTop :=
            liminf_le_liminf (Eventually.of_forall hstep)
      _ = 1 := hM_prod.liminf_eq
  have hunscale : ∀ x : E,
      ∏ i, f i (B i x) ^ c i = (∏ i, I i ^ c i) * ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i := fun x => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (h.weight_pos i).le, ← mul_assoc,
      ENNReal.mul_inv_cancel (hzero i) (htop i), one_mul]
  have hmeas_norm : Measurable (fun x : E => ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i) :=
    Finset.measurable_fun_prod Finset.univ fun i _ =>
      (((hf i).comp (B i).continuous_of_finiteDimensional.measurable).const_mul _).pow_const _
  simp_rw [hunscale]
  rw [lintegral_const_mul _ hmeas_norm]
  exact (mul_le_mul_right hnorm_le_one _).trans_eq (mul_one _)

end GeometricBrascampLiebProof

end

end ConvexGeom
