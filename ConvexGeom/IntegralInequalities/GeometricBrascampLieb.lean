/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.GaussianMeasure
public import ConvexGeom.Volume.DirectionalSteiner
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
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
Euclidean heat semigroup `u_i(t, y) = (P_t g_i)(y) = ∫ g_i(z) G_t(y - z) dz` for `t > 0`.
The functional
$$Q(t) = \int_E \prod_i u_i(t, B_i x)^{c_i}\,dx$$
is differentiable on `(0, ∞)` with
$$Q'(t) = \frac{1}{2} \int_E U(t, x)\left(\sum_i c_i \|v_i(t, B_i x)\|^2
  - \left\|\sum_i c_i B_i^* v_i(t, B_i x)\right\|^2\right)dx \ge 0,$$
where `v_i = ∇ log u_i` and the divergence term integrates to zero by Fubini + 1D fundamental
theorem of calculus along each orthonormal basis direction. Fatou's lemma as `t → 0⁺` and
dominated convergence after rescaling `x = √t x'` as `t → ∞` yield the inequality for `C_c^+`,
which extends to arbitrary measurable `f i : F i → ℝ≥0∞` by `L¹` compact-support approximation
and Fatou's lemma.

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
          have hsq : Real.sqrt (c i) * Real.sqrt (c i) = c i :=
            Real.mul_self_sqrt (h.weight_pos i).le
          calc
            c i * (‖B i w‖ * ‖v i‖) = (Real.sqrt (c i) * Real.sqrt (c i)) * (‖B i w‖ * ‖v i‖) := by
              rw [hsq]
            _ = (Real.sqrt (c i) * ‖B i w‖) * (Real.sqrt (c i) * ‖v i‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i => Real.sqrt (c i) * ‖B i w‖) (fun i => Real.sqrt (c i) * ‖v i‖)
  have hA : ∑ i : ι, (Real.sqrt (c i) * ‖B i w‖) ^ 2 = ‖w‖ ^ 2 := by
    rw [h.norm_sq_eq_sum w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  have hB : ∑ i : ι, (Real.sqrt (c i) * ‖v i‖) ^ 2 = ∑ i, c i * ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  rw [hA, hB] at hcs
  have hsq_le : (‖w‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * ∑ i, c i * ‖v i‖ ^ 2 := by
    calc
      (‖w‖ ^ 2) ^ 2 ≤ (∑ i, (Real.sqrt (c i) * ‖B i w‖) * (Real.sqrt (c i) * ‖v i‖)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ ≤ ‖w‖ ^ 2 * ∑ i, c i * ‖v i‖ ^ 2 := hcs
  by_cases hw : ‖w‖ ^ 2 = 0
  · rw [hw]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_pos i).le (sq_nonneg _)
  · have hpos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw)
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_left hsq_le hpos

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
      left_inv := fun x => by change LinearMap.adjoint (B i) (B i x) +
          (x - LinearMap.adjoint (B i) (B i x)) = x; abel
      right_inv := fun p => by
        apply WithLp.ofLp_injective 2
        rcases p with ⟨⟨y, ⟨k, hk⟩⟩⟩
        have hk0 : B i k = 0 := LinearMap.mem_ker.mp hk
        have hBy : B i (LinearMap.adjoint (B i) y + k) = y := by
          rw [map_add, ← LinearMap.comp_apply, h.comp_adjoint_eq_id i, LinearMap.id_apply,
            hk0, add_zero]
        ext
        · exact hBy
        · change LinearMap.adjoint (B i) y + k -
            LinearMap.adjoint (B i) (B i (LinearMap.adjoint (B i) y + k)) = k
          rw [hBy]; abel
      map_add' := fun x₁ x₂ => by
        apply WithLp.ofLp_injective 2
        ext
        · exact map_add (B i) x₁ x₂
        · change (x₁ + x₂) - LinearMap.adjoint (B i) (B i (x₁ + x₂)) =
            (x₁ - LinearMap.adjoint (B i) (B i x₁)) + (x₂ - LinearMap.adjoint (B i) (B i x₂))
          rw [map_add, map_add]; abel
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective 2
        ext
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
          have hdecomp : x = LinearMap.adjoint (B i) (B i x) +
              (x - LinearMap.adjoint (B i) (B i x)) := by abel
          conv_rhs => rw [hdecomp, norm_add_sq_real, horth, h.norm_adjoint i]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let φ : E ≃ₗ[ℝ] F i × LinearMap.ker (B i) :=
    eIso.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (F i × LinearMap.ker (B i)))
  have hmp : MeasurePreserving φ volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (F i) (LinearMap.ker (B i))).comp
      eIso.measurePreserving
  have hpre : B i ⁻¹' N = φ ⁻¹' (N ×ˢ (Set.univ : Set (LinearMap.ker (B i)))) := by
    ext x
    simp [φ, eIso]
  rw [hpre]
  have hnull : volume (N ×ˢ (Set.univ : Set (LinearMap.ker (B i)))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hN, zero_mul]
  rw [hmp.measure_preimage (NullMeasurableSet.of_null hnull), hnull]

end GeometricDatum

/-! ### 2. Gaussian Decay, Heat Kernel, and Heat Flow -/

section HeatFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Euclidean heat kernel on `V` at time `t > 0`:
`G_t(y) = (2 * π * t) ^ (-dim V / 2) * exp (-‖y‖^2 / (2 * t))`. -/
private noncomputable def heatKernel (t : ℝ) (y : V) : ℝ :=
  (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / (2 * t))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (y : V) : 0 < heatKernel t y := by
  unfold heatKernel
  positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (y : V) : 0 ≤ heatKernel t y :=
  (heatKernel_pos ht y).le

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_heatKernel {t : ℝ} (y_dummy : Unit := ()) :
    Continuous (heatKernel t : V → ℝ) := by
  let _ := y_dummy
  unfold heatKernel
  fun_prop

/-- Integrability of `stdGaussianDensity` on `V`. -/
private lemma integrable_stdGaussianDensity :
    Integrable (stdGaussianDensity : V → ℝ) volume := by
  refine ⟨continuous_stdGaussianDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => stdGaussianDensity_nonneg x),
    lintegral_stdGaussianDensity_eq_one]
  exact ENNReal.one_lt_top

/-- Bochner integral of `stdGaussianDensity` on `V` equals `1`. -/
private lemma integral_stdGaussianDensity_eq_one :
    ∫ z : V, stdGaussianDensity z = 1 := by
  have h1 : ENNReal.ofReal (∫ z : V, stdGaussianDensity z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_stdGaussianDensity
      (ae_of_all _ fun z => stdGaussianDensity_nonneg z)]
    exact lintegral_stdGaussianDensity_eq_one
  rwa [← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => stdGaussianDensity_nonneg z)
      zero_le_one] at h1

/-- Integrability of `exp (-a * ‖x‖^2)` on `V` for any `a > 0`. -/
private lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  set s : ℝ := Real.sqrt (2 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 / 2 = a := by
    rw [Real.sq_sqrt (by positivity)]; ring
  let c₀ : ℝ := (2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2)
  have hcomp : Integrable (fun x : V => stdGaussianDensity (s • x)) volume :=
    integrable_stdGaussianDensity.comp_smul hs_pos.ne'
  have heq : (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) =
      fun x : V => c₀ * stdGaussianDensity (s • x) := by
    ext x
    unfold stdGaussianDensity c₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, ← mul_assoc,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hexp : (Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
    congr 1
    have h1 : -(s ^ 2 * ‖x‖ ^ 2) / 2 = -(s ^ 2 / 2) * ‖x‖ ^ 2 := by ring
    rw [h1, hs_sq]
  rw [heq]
  exact hcomp.const_mul c₀

/-- Integrability of `(1 + ‖x‖^2) * exp (-a * ‖x‖^2)` on `V` for any `a > 0`. -/
private lemma integrable_one_add_norm_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => (1 + ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hbase : Integrable (fun x : V => (1 + 2 / a) * Real.exp (-(a / 2) * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (half_pos ha)).const_mul (1 + 2 / a)
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp_ge : 1 + (a / 2) * ‖x‖ ^ 2 ≤ Real.exp ((a / 2) * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * ‖x‖ ^ 2)]
  have hpoly : 1 + ‖x‖ ^ 2 ≤ (1 + 2 / a) * (1 + (a / 2) * ‖x‖ ^ 2) := by
    have hmul : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
    have hnn : 0 ≤ (a / 2) * ‖x‖ ^ 2 := by positivity
    have h2nn : 0 ≤ 2 / a := by positivity
    nlinarith
  have hle1 : 1 + ‖x‖ ^ 2 ≤ (1 + 2 / a) * Real.exp ((a / 2) * ‖x‖ ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  calc
    (1 + ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2)
        ≤ ((1 + 2 / a) * Real.exp ((a / 2) * ‖x‖ ^ 2)) * Real.exp (-a * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = (1 + 2 / a) * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

/-- The heat kernel integrates to `1` for every `t > 0`. -/
private lemma integral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ y : V, heatKernel t y = 1 := by
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hrew : ∀ y : V, heatKernel t y =
      s ^ (-(Module.finrank ℝ V : ℝ)) * stdGaussianDensity (s⁻¹ • y) := fun y => by
    unfold heatKernel stdGaussianDensity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow, inv_pow, hs_sq,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le]
    have htpow : t ^ (-(Module.finrank ℝ V : ℝ) / 2) = s ^ (-(Module.finrank ℝ V : ℝ)) := by
      rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      congr 1; push_cast; ring
    rw [htpow]
    have hexp : -(t⁻¹ * ‖y‖ ^ 2) / 2 = -(‖y‖ ^ 2) / (2 * t) := by
      field_simp [ht.ne']
    rw [hexp]; ring
  simp_rw [hrew, integral_const_mul]
  have hcomp : ∫ y : V, stdGaussianDensity (s⁻¹ • y) =
      s ^ Module.finrank ℝ V * ∫ z : V, stdGaussianDensity z := by
    rw [Measure.integral_comp_inv_smul volume (stdGaussianDensity : V → ℝ) s, smul_eq_mul,
      abs_of_pos (pow_pos hs_pos _)]
  rw [hcomp, integral_stdGaussianDensity_eq_one, mul_one, ← Real.rpow_natCast s,
    ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Time derivative of the heat kernel `s ↦ heatKernel s w` at `t > 0`. -/
private lemma hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (w : V) :
    HasDerivAt (fun s : ℝ => heatKernel s w)
      ((‖w‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)) * heatKernel t w) t := by
  unfold heatKernel
  set a : ℝ := -(Module.finrank ℝ V : ℝ) / 2
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ a)
      (a * (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (Real.hasDerivAt_rpow_const (Or.inl (by positivity : (2 * Real.pi * t) ≠ 0))).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(‖w‖ ^ 2) / (2 * s)))
      (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2))) t := by
    have harg : HasDerivAt (fun s : ℝ => -(‖w‖ ^ 2) / (2 * s)) (‖w‖ ^ 2 / (2 * t ^ 2)) t := by
      have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
      have hrew : (fun s : ℝ => -(‖w‖ ^ 2) / (2 * s)) =
          fun s : ℝ => (-(‖w‖ ^ 2) / 2) * s⁻¹ := by
        ext s; ring
      rw [hrew]
      convert hinv.const_mul (-(‖w‖ ^ 2) / 2) using 1
      ring
    simpa [mul_comm] using harg.exp
  convert h1.mul h2 using 1
  have hpow : (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi) =
      (2 * Real.pi * t) ^ a / t := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2 * Real.pi * t), Real.rpow_one]
    field_simp [Real.pi_ne_zero, ht.ne']
  symm
  calc
    a * (2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)))
      = a * ((2 * Real.pi * t) ^ (a - 1) * (2 * Real.pi)) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)) := by
          ring
    _ = a * ((2 * Real.pi * t) ^ a / t) * Real.exp (-(‖w‖ ^ 2) / (2 * t)) +
        (2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (‖w‖ ^ 2 / (2 * t ^ 2)) := by
          rw [hpow]
    _ = (‖w‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)) *
          ((2 * Real.pi * t) ^ a * Real.exp (-(‖w‖ ^ 2) / (2 * t))) := by
          dsimp only [a]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- First directional derivative of `s ↦ heatKernel t (w + s • e)` at `s = 0`. -/
private lemma hasDerivAt_heatKernel_dir {t : ℝ} (ht : 0 < t) (w e : V) :
    HasDerivAt (fun s : ℝ => heatKernel t (w + s • e))
      ((-(⟪w, e⟫ / t)) * heatKernel t w) 0 := by
  unfold heatKernel
  have hnorm : HasDerivAt (fun s : ℝ => ‖w + s • e‖ ^ 2) (2 * ⟪w, e⟫) 0 := by
    have hrew : (fun s : ℝ => ‖w + s • e‖ ^ 2) =
        fun s : ℝ => ‖w‖ ^ 2 + (2 * ⟪w, e⟫) * s + ‖e‖ ^ 2 * s ^ 2 := by
      ext s
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hrew]
    have h1 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + (2 * ⟪w, e⟫) * s) (2 * ⟪w, e⟫) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪w, e⟫)).const_add (‖w‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => ‖e‖ ^ 2 * s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖e‖ ^ 2))
    simpa using h1.fun_add h2
  have harg : HasDerivAt (fun s : ℝ => -(‖w + s • e‖ ^ 2) / (2 * t)) (-(⟪w, e⟫ / t)) 0 := by
    convert (hnorm.neg).div_const (2 * t) using 1
    field_simp [ht.ne']
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(‖w + s • e‖ ^ 2) / (2 * t)))
      (Real.exp (-(‖w‖ ^ 2) / (2 * t)) * (-(⟪w, e⟫ / t))) 0 := by
    simpa using harg.exp
  convert hexp.const_mul ((2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)) using 1
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Second directional derivative of `heatKernel t` along `e` at `s = 0`. -/
private lemma hasDerivAt_heatKernel_dir_second {t : ℝ} (ht : 0 < t) (w e : V) :
    HasDerivAt (fun s : ℝ => (-(⟪w + s • e, e⟫ / t)) * heatKernel t (w + s • e))
      ((⟪w, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t w) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => -(⟪w + s • e, e⟫ / t)) (-(‖e‖ ^ 2 / t)) 0 := by
    have hrew : (fun s : ℝ => -(⟪w + s • e, e⟫ / t)) =
        fun s : ℝ => -(⟪w, e⟫ / t) + (-(‖e‖ ^ 2 / t)) * s := by
      ext s
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    rw [hrew]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(‖e‖ ^ 2 / t))).const_add (-(⟪w, e⟫ / t))
  have hkern := hasDerivAt_heatKernel_dir ht w e
  convert hlin.mul hkern using 1
  simp only [zero_smul, add_zero]
  ring

/-- Heat flow `(P_t g)(y) = ∫ g(z) G_t(y - z) dz`. -/
private noncomputable def heatFlow (g : V → ℝ) (t : ℝ) (y : V) : ℝ :=
  ∫ z : V, g z * heatKernel t (y - z)

/-- Spatial gradient vector of `heatFlow g t` at `y`. -/
private noncomputable def heatFlowGrad (g : V → ℝ) (t : ℝ) (y : V) : V :=
  ∫ z : V, (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))

/-- Spatial Laplacian of `heatFlow g t` at `y`. -/
private noncomputable def heatFlowLap (g : V → ℝ) (t : ℝ) (y : V) : ℝ :=
  ∫ z : V, g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) * heatKernel t (y - z))

/-- Strictly positive heat flow for continuous compactly supported `g ≥ 0` with `∫ g > 0`. -/
private lemma heatFlow_pos {g : V → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_int_pos : 0 < ∫ z, g z) {t : ℝ} (ht : 0 < t) (y : V) :
    0 < heatFlow g t y := by
  have hg_nz : ∃ z₀ : V, g z₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h0 : ∫ z : V, g z = 0 := by simp [hnot]
    linarith
  obtain ⟨z₀, hz₀⟩ := hg_nz
  have hcont : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
    hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
  have hsupp : HasCompactSupport (fun z : V => g z * heatKernel t (y - z)) :=
    hg_supp.mul_right
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport hsupp)
    (fun z => mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
    (mul_ne_zero hz₀ (heatKernel_pos ht _).ne')

private lemma heatFlow_nonneg {g : V → ℝ} (hg_nn : ∀ z, 0 ≤ g z) {t : ℝ} (ht : 0 < t) (y : V) :
    0 ≤ heatFlow g t y :=
  integral_nonneg fun z => mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)

/-- Pointwise upper bound on `heatFlow g t y` for `g` supported in `closedBall 0 R` and
`t ∈ [t₀, t₁]`. -/
private lemma heatFlow_le_gaussian {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R)
    {t₀ t₁ t : ℝ} (ht₀ : 0 < t₀) (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₁) (y : V) :
    heatFlow g t y ≤
      ((∫ z, g z) * (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (R ^ 2 / (2 * t₀))) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁)) := by
  have ht : 0 < t := ht₀.trans_le ht_lo
  have ht₁ : 0 < t₁ := ht.trans_le ht_hi
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  set C₀ : ℝ := (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * t₀)) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁))
  have hpt : ∀ z : V, g z * heatKernel t (y - z) ≤ g z * C₀ := fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hzR : ‖z‖ ≤ R := hR z hgz
      have hsq_tri : ‖y‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * R ^ 2 := by
        have h1 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
        have h2 : ‖y‖ ≤ ‖y - z‖ + R := by linarith
        nlinarith [sq_nonneg (‖y - z‖ - R), norm_nonneg y, norm_nonneg (y - z)]
      have hexp_le : -(‖y - z‖ ^ 2) / (2 * t) ≤ R ^ 2 / (2 * t₀) + -(‖y‖ ^ 2) / (4 * t₁) := by
        have h1 : -(‖y - z‖ ^ 2) / (2 * t) ≤ (R ^ 2 - ‖y‖ ^ 2 / 2) / (2 * t) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
        have h2 : R ^ 2 / (2 * t) ≤ R ^ 2 / (2 * t₀) :=
          div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
        have h3 : ‖y‖ ^ 2 / (4 * t₁) ≤ ‖y‖ ^ 2 / (4 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hsplit : (R ^ 2 - ‖y‖ ^ 2 / 2) / (2 * t) = R ^ 2 / (2 * t) - ‖y‖ ^ 2 / (4 * t) := by
          ring
        have hneg : -(‖y‖ ^ 2) / (4 * t₁) = -(‖y‖ ^ 2 / (4 * t₁)) := neg_div _ _
        linarith
      have hpref_le : (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) ≤
          (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
        have : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _
        linarith
      have hkern : heatKernel t (y - z) ≤ C₀ := by
        unfold heatKernel
        dsimp only [C₀]
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul hpref_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left hkern (hg_nn z)
  have hcont : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
    hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
  have hint1 : Integrable (fun z : V => g z * heatKernel t (y - z)) volume :=
    hcont.integrable_of_hasCompactSupport hg_supp.mul_right
  calc
    heatFlow g t y ≤ ∫ z : V, g z * C₀ := integral_mono hint1 (hg_int.mul_const C₀) hpt
    _ = (∫ z, g z) * C₀ := integral_mul_const C₀ g
    _ = ((∫ z, g z) * (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
          Real.exp (R ^ 2 / (2 * t₀))) * Real.exp (-(‖y‖ ^ 2) / (4 * t₁)) := by
          dsimp only [C₀]; ring

/-- Norm bound on `heatFlowGrad`: `‖∇ u(t, y)‖ ≤ ((‖y‖ + R) / t) * u(t, y)`. -/
private lemma norm_heatFlowGrad_le {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (y : V) :
    ‖heatFlowGrad g t y‖ ≤ ((‖y‖ + R) / t) * heatFlow g t y := by
  have hint_u : Integrable (fun z : V => g z * heatKernel t (y - z)) volume := by
    have hcont : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
      hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport hg_supp.mul_right
  have hpt : ∀ z : V, ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖ ≤
      ((‖y‖ + R) / t) * (g z * heatKernel t (y - z)) := fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hzR : ‖z‖ ≤ R := hR z hgz
      have hdist : ‖y - z‖ ≤ ‖y‖ + R := by linarith [norm_sub_le y z]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)),
        abs_neg, abs_of_pos (one_div_pos.mpr ht)]
      have heq : g z * heatKernel t (y - z) * (1 / t * ‖y - z‖) =
          (‖y - z‖ / t) * (g z * heatKernel t (y - z)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist ht.le)
        (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
  have hcont_g : Continuous (fun z : V =>
      (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))) := by
    have h1 : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
      hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
    exact h1.smul (continuous_const.smul (continuous_const.sub continuous_id))
  have hsupp_g : HasCompactSupport (fun z : V =>
      (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))) :=
    (hg_supp.mul_right).smul_right
  have hint_g : Integrable (fun z : V =>
      ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖) volume :=
    (hcont_g.integrable_of_hasCompactSupport hsupp_g).norm
  calc
    ‖heatFlowGrad g t y‖
        ≤ ∫ z : V, ‖(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, ((‖y‖ + R) / t) * (g z * heatKernel t (y - z)) :=
          integral_mono hint_g (hint_u.const_mul _) hpt
    _ = ((‖y‖ + R) / t) * heatFlow g t y := integral_const_mul _ _

/-- Absolute value bound on `heatFlowLap`:
`|Δ u(t, y)| ≤ ((‖y‖ + R)^2 / t^2 + dim V / t) * u(t, y)`. -/
private lemma abs_heatFlowLap_le {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (y : V) :
    |heatFlowLap g t y| ≤
      ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * heatFlow g t y := by
  have hint_u : Integrable (fun z : V => g z * heatKernel t (y - z)) volume := by
    have hcont : Continuous (fun z : V => g z * heatKernel t (y - z)) :=
      hg_cont.mul ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport hg_supp.mul_right
  have hpt : ∀ z : V,
      ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) * heatKernel t (y - z))‖ ≤
        ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * (g z * heatKernel t (y - z)) :=
    fun z => by
    by_cases hgz : g z = 0
    · simp [hgz]
    · have hzR : ‖z‖ ≤ R := hR z hgz
      have hdist : ‖y - z‖ ≤ ‖y‖ + R := by linarith [norm_sub_le y z]
      have habs : |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| ≤
          (‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
        calc
          |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t|
              ≤ |‖y - z‖ ^ 2 / t ^ 2| + |(Module.finrank ℝ V : ℝ) / t| := abs_sub _ _
          _ = ‖y - z‖ ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ (‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
                gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
        abs_of_nonneg (heatKernel_nonneg ht _)]
      have heq : g z * (|‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| *
          heatKernel t (y - z)) =
          |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| * (g z * heatKernel t (y - z)) := by
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right habs (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _))
  have hcont_l : Continuous (fun z : V =>
      g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) * heatKernel t (y - z))) := by
    have h1 : Continuous (fun z : V => heatKernel t (y - z)) :=
      (continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id)
    exact hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).mul h1)
  have hint_l : Integrable (fun z : V =>
      ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) *
        heatKernel t (y - z))‖) volume :=
    (hcont_l.integrable_of_hasCompactSupport hg_supp.mul_right).norm
  calc
    |heatFlowLap g t y| = ‖heatFlowLap g t y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : V, ‖g z * ((‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t) *
          heatKernel t (y - z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) *
          (g z * heatKernel t (y - z)) := integral_mono hint_l (hint_u.const_mul _) hpt
    _ = ((‖y‖ + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * heatFlow g t y :=
          integral_const_mul _ _

/-- **Heat Equation for `heatFlow g`:** for continuous compactly supported `g ≥ 0` and `t > 0`,
`∂_t (heatFlow g t y) = (1 / 2) * heatFlowLap g t y`. -/
private lemma hasDerivAt_heatFlow_time {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y : V) :
    HasDerivAt (fun s : ℝ => heatFlow g s y) ((1 / 2) * heatFlowLap g t y) t := by
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : V)
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  set R' := max R 0
  have hR' : ∀ z, g z ≠ 0 → ‖z‖ ≤ R' := fun z hz => by
    have hmem : z ∈ closedBall (0 : V) R := hR (subset_tsupport g hz)
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  set t₀ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  set C_k : ℝ := (2 * Real.pi * t₀) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := ((‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀)) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hbound_int : Integrable bound volume := hg_int.const_mul C_b
  let F : ℝ → V → ℝ := fun s z => g z * heatKernel s (y - z)
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)) * heatKernel s (y - z))
  have hs_mem : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds (half_lt_self ht)
  have hmeas_F : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((continuous_heatKernel (t := s)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint_F : Integrable (F t) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' t) volume := by
    have hcont : Continuous (F' t) :=
      hg_cont.mul ((by fun_prop : Continuous fun z : V =>
        ‖y - z‖ ^ 2 / (2 * t ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * t)).mul
          ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id)))
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ Ioi t₀, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs_pos : 0 < s := ht₀.trans hs
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hzR : ‖z‖ ≤ R' := hR' z hgz
        have hdist : ‖y - z‖ ≤ ‖y‖ + R' := by linarith [norm_sub_le y z]
        have hkern_le : heatKernel s (y - z) ≤ C_k := by
          unfold heatKernel
          have h1 : (2 * Real.pi * s) ^ (-(Module.finrank ℝ V : ℝ) / 2) ≤ C_k := by
            apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hs.le])
            have : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _
            linarith
          have h2 : Real.exp (-(‖y - z‖ ^ 2) / (2 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          simpa using mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        have hcoeff : |‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)| ≤
            (‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀) := by
          calc
            |‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)|
                ≤ |‖y - z‖ ^ 2 / (2 * s ^ 2)| + |(Module.finrank ℝ V : ℝ) / (2 * s)| := abs_sub _ _
            _ = ‖y - z‖ ^ 2 / (2 * s ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * s) := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ (‖y‖ + R') ^ 2 / (2 * t₀ ^ 2) + (Module.finrank ℝ V : ℝ) / (2 * t₀) := by
                  have hlt : t₀ ≤ s := hs.le
                  gcongr
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg hs_pos _)]
        have hprod : |‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)| *
            heatKernel s (y - z) ≤ C_b :=
          mul_le_mul hcoeff hkern_le (heatKernel_nonneg hs_pos _) (by positivity)
        calc
          g z * (|‖y - z‖ ^ 2 / (2 * s ^ 2) - (Module.finrank ℝ V : ℝ) / (2 * s)| *
              heatKernel s (y - z))
              ≤ g z * C_b := mul_le_mul_of_nonneg_left hprod (hg_nn z)
          _ = C_b * g z := mul_comm _ _
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ Ioi t₀, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s hs =>
      (hasDerivAt_heatKernel_time (ht₀.trans hs) (y - z)).const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  have hrew : ∫ z : V, F' t z = (1 / 2) * heatFlowLap g t y := by
    unfold heatFlowLap
    rw [← integral_const_mul]
    congr 1; ext z; dsimp only [F']; ring
  rwa [hrew] at hres

/-- First directional derivative of `heatFlow g t` along `e : V` at `s = 0`. -/
private lemma hasDerivAt_heatFlow_dir {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y e : V) :
    HasDerivAt (fun s : ℝ => heatFlow g t (y + s • e)) ⟪heatFlowGrad g t y, e⟫ 0 := by
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : V)
  set R' := max R 0
  have hR' : ∀ z, g z ≠ 0 → ‖z‖ ≤ R' := fun z hz => by
    have hmem : z ∈ closedBall (0 : V) R := hR (subset_tsupport g hz)
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  set C_k : ℝ := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := ((‖y‖ + ‖e‖ + R') * ‖e‖ / t) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hbound_int : Integrable bound volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_b
  let F : ℝ → V → ℝ := fun s z => g z * heatKernel t (y + s • e - z)
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
  have hs_mem : ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 zero_lt_one
  have hmeas_F : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint_F : Integrable (F 0) volume :=
    (hg_cont.mul ((continuous_heatKernel (t := t)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous (F' 0) :=
      hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + (0 : ℝ) • e - z, e⟫ / t)).mul
        ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id)))
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs1 : |s| ≤ 1 := (by simpa [mem_ball, Real.dist_eq] using hs : |s| < 1).le
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hzR : ‖z‖ ≤ R' := hR' z hgz
        have hdist : ‖y + s • e - z‖ ≤ ‖y‖ + ‖e‖ + R' := by
          have h1 : ‖y + s • e - z‖ ≤ ‖y‖ + ‖s • e‖ + ‖z‖ := by
            linarith [norm_sub_le (y + s • e) z, norm_add_le y (s • e)]
          rw [norm_smul, Real.norm_eq_abs] at h1
          have hse : |s| * ‖e‖ ≤ ‖e‖ := by nlinarith [norm_nonneg e]
          linarith
        have hkern_le : heatKernel t (y + s • e - z) ≤ C_k := by
          unfold heatKernel
          have h2 : Real.exp (-(‖y + s • e - z‖ ^ 2) / (2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
        have hinner_le : |⟪y + s • e - z, e⟫| ≤ (‖y‖ + ‖e‖ + R') * ‖e‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos ht,
          abs_of_nonneg (hg_nn z), abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod : |⟪y + s • e - z, e⟫| / t * heatKernel t (y + s • e - z) ≤ C_b :=
          mul_le_mul (div_le_div_of_nonneg_right hinner_le ht.le) hkern_le
            (heatKernel_nonneg ht _) (by positivity)
        calc
          g z * (|⟪y + s • e - z, e⟫| / t * heatKernel t (y + s • e - z))
              ≤ g z * C_b := mul_le_mul_of_nonneg_left hprod (hg_nn z)
          _ = C_b * g z := mul_comm _ _
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s _ => by
      have hshift : (fun u : ℝ => heatKernel t (y + u • e - z)) =
          fun u : ℝ => heatKernel t ((y + s • e - z) + (u - s) • e) := by
        ext u; congr 1; rw [sub_smul]; abel
      have hsub_d : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id' s).sub_const s
      have hk0 : HasDerivAt (fun v : ℝ => heatKernel t ((y + s • e - z) + v • e))
          ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
          ((fun u : ℝ => u - s) s) := by
        simpa [sub_self] using hasDerivAt_heatKernel_dir ht (y + s • e - z) e
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s hk0 hsub_d
      simp only [Function.comp_def, mul_one] at h0
      rw [← hshift] at h0
      exact h0.const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  have hint_g : Integrable (fun z : V =>
      (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))) volume := by
    have hcont : Continuous (fun z : V =>
        (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z))) :=
      (hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).smul
          (continuous_const.smul (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport (hg_supp.mul_right).smul_right
  have hrew : ∫ z : V, F' 0 z = ⟪heatFlowGrad g t y, e⟫ := by
    unfold heatFlowGrad
    have hclm := (innerSL ℝ e).integral_comp_comm hint_g
    have hcomm : ⟪∫ z : V, (g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z)), e⟫ =
        ∫ z : V, ⟪(g z * heatKernel t (y - z)) • ((-(1 / t)) • (y - z)), e⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using hclm.symm
    rw [hcomm]
    congr 1; ext z
    dsimp only [F']
    simp only [zero_smul, add_zero, inner_smul_left, RCLike.conj_to_real]
    ring
  rwa [hrew] at hres

/-- Second directional derivative of `heatFlow g t` along `e : V` at `s = 0`. -/
private lemma hasDerivAt_heatFlowGrad_inner_dir {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht : 0 < t) (y e : V) :
    HasDerivAt (fun s : ℝ => ⟪heatFlowGrad g t (y + s • e), e⟫)
      (∫ z : V, g z * ((⟪y - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y - z))) 0 := by
  have hrew_fn : ∀ s : ℝ, ⟪heatFlowGrad g t (y + s • e), e⟫ =
      ∫ z : V, g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z)) := fun s => by
    have hint_g : Integrable (fun z : V =>
        (g z * heatKernel t (y + s • e - z)) • ((-(1 / t)) • (y + s • e - z))) volume := by
      have hcont : Continuous (fun z : V =>
          (g z * heatKernel t (y + s • e - z)) • ((-(1 / t)) • (y + s • e - z))) :=
        (hg_cont.mul ((continuous_heatKernel (t := t)).comp
          (continuous_const.sub continuous_id))).smul
            (continuous_const.smul (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport (hg_supp.mul_right).smul_right
    unfold heatFlowGrad
    have hclm := (innerSL ℝ e).integral_comp_comm hint_g
    have hcomm : ⟪∫ z : V,
        (g z * heatKernel t (y + s • e - z)) • ((-(1 / t)) • (y + s • e - z)), e⟫ =
        ∫ z : V, ⟪(g z * heatKernel t (y + s • e - z)) •
          ((-(1 / t)) • (y + s • e - z)), e⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using hclm.symm
    rw [hcomm]
    congr 1; ext z
    simp only [inner_smul_left, RCLike.conj_to_real]; ring
  simp_rw [hrew_fn]
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : V)
  set R' := max R 0
  have hR' : ∀ z, g z ≠ 0 → ‖z‖ ≤ R' := fun z hz => by
    have hmem : z ∈ closedBall (0 : V) R := hR (subset_tsupport g hz)
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  set C_k : ℝ := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_b : ℝ := (((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t) * C_k
  let bound : V → ℝ := fun z => C_b * g z
  have hbound_int : Integrable bound volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_b
  let F : ℝ → V → ℝ := fun s z =>
    g z * ((-(⟪y + s • e - z, e⟫ / t)) * heatKernel t (y + s • e - z))
  let F' : ℝ → V → ℝ := fun s z =>
    g z * ((⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y + s • e - z))
  have hs_mem : ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 zero_lt_one
  have hmeas_F : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + s • e - z, e⟫ / t)).mul
        ((continuous_heatKernel (t := t)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hint_F : Integrable (F 0) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V => -(⟪y + (0 : ℝ) • e - z, e⟫ / t)).mul
      ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hmeas_F' : AEStronglyMeasurable (F' 0) volume :=
    (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
      ⟪y + (0 : ℝ) • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t).mul
        ((continuous_heatKernel (t := t)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z :=
    ae_of_all _ fun z s hs => by
      have hs1 : |s| ≤ 1 := (by simpa [mem_ball, Real.dist_eq] using hs : |s| < 1).le
      by_cases hgz : g z = 0
      · simp [F', bound, hgz]
      · have hzR : ‖z‖ ≤ R' := hR' z hgz
        have hdist : ‖y + s • e - z‖ ≤ ‖y‖ + ‖e‖ + R' := by
          have h1 : ‖y + s • e - z‖ ≤ ‖y‖ + ‖s • e‖ + ‖z‖ := by
            linarith [norm_sub_le (y + s • e) z, norm_add_le y (s • e)]
          rw [norm_smul, Real.norm_eq_abs] at h1
          have hse : |s| * ‖e‖ ≤ ‖e‖ := by nlinarith [norm_nonneg e]
          linarith
        have hkern_le : heatKernel t (y + s • e - z) ≤ C_k := by
          unfold heatKernel
          have h2 : Real.exp (-(‖y + s • e - z‖ ^ 2) / (2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
        have hinner_sq : ⟪y + s • e - z, e⟫ ^ 2 ≤ ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 := by
          have h1 : |⟪y + s • e - z, e⟫| ≤ (‖y‖ + ‖e‖ + R') * ‖e‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg e))
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have habs : |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| ≤
            ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
          calc
            |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t|
                ≤ |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2| + |‖e‖ ^ 2 / t| := abs_sub _ _
            _ = ⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ ((‖y‖ + ‖e‖ + R') * ‖e‖) ^ 2 / t ^ 2 + ‖e‖ ^ 2 / t := by gcongr
        dsimp only [F', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod : |⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| *
            heatKernel t (y + s • e - z) ≤ C_b :=
          mul_le_mul habs hkern_le (heatKernel_nonneg ht _) (by positivity)
        calc
          g z * (|⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t| * heatKernel t (y + s • e - z))
              ≤ g z * C_b := mul_le_mul_of_nonneg_left hprod (hg_nn z)
          _ = C_b * g z := mul_comm _ _
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ ball (0 : ℝ) 1, HasDerivAt (F · z) (F' s z) s :=
    ae_of_all _ fun z s _ => by
      have hshift : (fun u : ℝ =>
          (-(⟪y + u • e - z, e⟫ / t)) * heatKernel t (y + u • e - z)) =
          fun u : ℝ => (-(⟪(y + s • e - z) + (u - s) • e, e⟫ / t)) *
            heatKernel t ((y + s • e - z) + (u - s) • e) := by
        ext u
        have hv : y + u • e - z = (y + s • e - z) + (u - s) • e := by rw [sub_smul]; abel
        rw [hv]
      have hsub_d : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id' s).sub_const s
      have hk0 : HasDerivAt (fun v : ℝ =>
          (-(⟪(y + s • e - z) + v • e, e⟫ / t)) * heatKernel t ((y + s • e - z) + v • e))
          ((⟪y + s • e - z, e⟫ ^ 2 / t ^ 2 - ‖e‖ ^ 2 / t) * heatKernel t (y + s • e - z))
          ((fun u : ℝ => u - s) s) := by
        simpa [sub_self] using hasDerivAt_heatKernel_dir_second ht (y + s • e - z) e
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s hk0 hsub_d
      simp only [Function.comp_def, mul_one] at h0
      rw [← hshift] at h0
      exact h0.const_mul (g z)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_F hint_F hmeas_F'
    hbound hbound_int hdiff).2
  simpa only [F, F', zero_smul, add_zero] using hres

/-- Continuity of `heatFlow g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
private lemma continuous_heatFlow {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlow g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  have hdom_int : Integrable (fun z : V => C_k * g z) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_k
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      (hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn z),
        abs_of_nonneg (heatKernel_nonneg ht _)]
      have hkern : heatKernel t (y - z) ≤ C_k := by
        unfold heatKernel
        have h2 : Real.exp (-(‖y - z‖ ^ 2) / (2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
      exact (mul_le_mul_of_nonneg_left hkern (hg_nn z)).trans_eq (mul_comm _ _))
    hdom_int
    (ae_of_all _ fun z =>
      continuousAt_const.mul (((continuous_heatKernel (t := t)).comp
        (continuous_id.sub continuous_const)).continuousAt))

/-- Continuity of `heatFlowGrad g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
private lemma continuous_heatFlowGrad {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlowGrad g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_g := ((‖y₀‖ + 1 + R) / t) * C_k
  have hdom_int : Integrable (fun z : V => C_g * g z) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_g
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      ((hg_cont.mul ((continuous_heatKernel (t := t)).comp
        (continuous_const.sub continuous_id))).smul
          (continuous_const.smul (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (by
      filter_upwards [ball_mem_nhds y₀ zero_lt_one] with y hy
      refine ae_of_all _ fun z => ?_
      by_cases hgz : g z = 0
      · simp [hgz]
      · have hzR : ‖z‖ ≤ R := hR z hgz
        have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have hdist : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (y - y₀) y₀
          rw [sub_add_cancel] at h1
          linarith
        have hdist : ‖y - z‖ ≤ ‖y₀‖ + 1 + R := by linarith [norm_sub_le y z]
        have hkern : heatKernel t (y - z) ≤ C_k := by
          unfold heatKernel
          have h2 : Real.exp (-(‖y - z‖ ^ 2) / (2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hg_nn z) (heatKernel_nonneg ht _)),
          abs_neg, abs_of_pos (one_div_pos.mpr ht)]
        have hprod : (1 / t * ‖y - z‖) * heatKernel t (y - z) ≤ C_g := by
          have h1 : 1 / t * ‖y - z‖ ≤ (‖y₀‖ + 1 + R) / t := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hdist ht.le
          exact mul_le_mul h1 hkern (heatKernel_nonneg ht _)
            ((by positivity : (0 : ℝ) ≤ 1 / t * ‖y - z‖).trans h1)
        calc
          g z * heatKernel t (y - z) * (1 / t * ‖y - z‖)
              = g z * ((1 / t * ‖y - z‖) * heatKernel t (y - z)) := by ring
          _ ≤ g z * C_g := mul_le_mul_of_nonneg_left hprod (hg_nn z)
          _ = C_g * g z := mul_comm _ _)
    hdom_int
    (ae_of_all _ fun z =>
      (continuousAt_const.mul (((continuous_heatKernel (t := t)).comp
        (continuous_id.sub continuous_const)).continuousAt)).smul
          (continuousAt_const.smul (continuousAt_id.sub continuousAt_const)))

/-- Continuity of `heatFlowLap g t` for continuous compactly supported `g ≥ 0` and `t > 0`. -/
private lemma continuous_heatFlowLap {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_nn : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    Continuous (heatFlowLap g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  set C_l := ((‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t) * C_k
  have hdom_int : Integrable (fun z : V => C_l * g z) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).const_mul C_l
  exact continuousAt_of_dominated
    (Eventually.of_forall fun y =>
      (hg_cont.mul ((by fun_prop : Continuous fun z : V =>
        ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).mul
          ((continuous_heatKernel (t := t)).comp
            (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (by
      filter_upwards [ball_mem_nhds y₀ zero_lt_one] with y hy
      refine ae_of_all _ fun z => ?_
      by_cases hgz : g z = 0
      · simp [hgz]
      · have hzR : ‖z‖ ≤ R := hR z hgz
        have hy1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have hdist : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (y - y₀) y₀
          rw [sub_add_cancel] at h1
          linarith
        have hdist : ‖y - z‖ ≤ ‖y₀‖ + 1 + R := by linarith [norm_sub_le y z]
        have hkern : heatKernel t (y - z) ≤ C_k := by
          unfold heatKernel
          have h2 : Real.exp (-(‖y - z‖ ^ 2) / (2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
        have habs : |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| ≤
            (‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
          calc
            |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t|
                ≤ |‖y - z‖ ^ 2 / t ^ 2| + |(Module.finrank ℝ V : ℝ) / t| := abs_sub _ _
            _ = ‖y - z‖ ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ (‖y₀‖ + 1 + R) ^ 2 / t ^ 2 + (Module.finrank ℝ V : ℝ) / t := by gcongr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn z),
          abs_of_nonneg (heatKernel_nonneg ht _)]
        have hprod : |‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t| *
            heatKernel t (y - z) ≤ C_l :=
          mul_le_mul habs hkern (heatKernel_nonneg ht _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hprod (hg_nn z)).trans_eq (mul_comm _ _))
    hdom_int
    (ae_of_all _ fun z =>
      continuousAt_const.mul ((by fun_prop : Continuous fun y : V =>
        ‖y - z‖ ^ 2 / t ^ 2 - (Module.finrank ℝ V : ℝ) / t).continuousAt.mul
          (((continuous_heatKernel (t := t)).comp
            (continuous_id.sub continuous_const)).continuousAt)))

/-- Pointwise convergence `heatFlow g t y → g y` as `t → 0⁺` for continuous compactly supported
`g : V → ℝ`. -/
private lemma tendsto_heatFlow_zero {g : V → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (y : V) :
    Tendsto (fun t : ℝ => heatFlow g t y) (𝓝[>] (0 : ℝ)) (𝓝 (g y)) := by
  have hrew : ∀ t : ℝ, 0 < t →
      heatFlow g t y = ∫ w : V, g (y - Real.sqrt t • w) * stdGaussianDensity w := fun t ht => by
    set s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
    have hch1 : heatFlow g t y = ∫ u : V, g (y - u) * heatKernel t u := by
      unfold heatFlow
      have hsub := integral_sub_left_eq_self (fun z => g z * heatKernel t (y - z)) volume y
      simpa [sub_sub_cancel] using hsub.symm
    rw [hch1]
    have hch2 := Measure.integral_comp_smul_of_nonneg volume
      (fun u : V => g (y - u) * heatKernel t u) s (hR := hs_pos.le)
    have hscale : ∀ w : V, heatKernel t (s • w) =
        s ^ (-(Module.finrank ℝ V : ℝ)) * stdGaussianDensity w := fun w => by
      unfold heatKernel stdGaussianDensity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le]
      have htpow : t ^ (-(Module.finrank ℝ V : ℝ) / 2) = s ^ (-(Module.finrank ℝ V : ℝ)) := by
        rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
        congr 1; push_cast; ring
      rw [htpow]
      have hexp : -(t * ‖w‖ ^ 2) / (2 * t) = -(‖w‖ ^ 2) / 2 := by field_simp [ht.ne']
      rw [hexp]; ring
    have h1 : ∫ u : V, g (y - u) * heatKernel t u =
        s ^ Module.finrank ℝ V * ∫ w : V, g (y - s • w) * heatKernel t (s • w) := by
      rw [hch2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos _).ne', one_mul]
    rw [h1]
    have h2 : ∫ w : V, g (y - s • w) * heatKernel t (s • w) =
        s ^ (-(Module.finrank ℝ V : ℝ)) *
          ∫ w : V, g (y - s • w) * stdGaussianDensity w := by
      rw [← integral_const_mul]
      congr 1; ext w; rw [hscale w]; ring
    rw [h2, ← mul_assoc, ← Real.rpow_natCast s, ← Real.rpow_add hs_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  obtain ⟨B_g, hBg⟩ := hg_cont.norm.bounded_above_of_compact_support hg_supp.norm
  have hlim : Tendsto (fun t : ℝ => ∫ w : V, g (y - Real.sqrt t • w) * stdGaussianDensity w)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w : V, g y * stdGaussianDensity w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => B_g * stdGaussianDensity w)
      ?_ ?_ (integrable_stdGaussianDensity.const_mul B_g) ?_
    · exact Eventually.of_forall fun t =>
        ((hg_cont.comp (continuous_const.sub (continuous_const.smul continuous_id))).mul
          continuous_stdGaussianDensity).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianDensity_nonneg w)]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hBg (y - Real.sqrt t • w))
        (stdGaussianDensity_nonneg w)
    · refine ae_of_all _ fun w => ?_
      have harg : Tendsto (fun t : ℝ => y - Real.sqrt t • w) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
        have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.sub (hsqrt.smul_const w)
      exact ((hg_cont.tendsto y).comp harg).mul_const (stdGaussianDensity w)
  have heq_gy : ∫ w : V, g y * stdGaussianDensity w = g y := by
    rw [integral_const_mul, integral_stdGaussianDensity_eq_one, mul_one]
  rw [heq_gy] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hrew t ht).symm)

end HeatFlow

/-! ### 3. Divergence Integration by Parts along a Unit Direction -/

section DivergenceZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **1D Divergence Theorem along a Unit Vector:**
if `φ, φ' : E → ℝ` satisfy `∂_e φ = φ'`, `φ'` is continuous and integrable on `E`, and
`φ(s • e + y) → 0` as `s → ±∞` for every `y ∈ (ℝ ∙ e)ᗮ`, then `∫ x, φ' x = 0`. -/
private lemma integral_directional_deriv_eq_zero {e : E} (he : ‖e‖ = 1)
    {φ φ' : E → ℝ} (hφ'_cont : Continuous φ') (hφ'_int : Integrable φ' volume)
    (hderiv : ∀ x : E, HasDerivAt (fun s : ℝ => φ (x + s • e)) (φ' x) 0)
    (htend_top : ∀ y : orthoHyperplane e, Tendsto (fun s : ℝ => φ (s • e + (y : E))) atTop (𝓝 0))
    (htend_bot : ∀ y : orthoHyperplane e, Tendsto (fun s : ℝ => φ (s • e + (y : E))) atBot (𝓝 0)) :
    ∫ x : E, φ' x = 0 := by
  let ψ := orthoSplitProd he
  let ψe : E ≃ᵐ ℝ × orthoHyperplane e := ψ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving ψe volume volume := measurePreserving_orthoSplitProd he
  have hsymm_eq : ∀ (s : ℝ) (y : orthoHyperplane e), ψe.symm (s, y) = s • e + (y : E) :=
    fun s y => orthoSplitProd_symm_apply he (s, y)
  have hcomp_int : Integrable (fun p : ℝ × orthoHyperplane e => φ' (ψe.symm p)) volume := by
    have heq : (fun p : ℝ × orthoHyperplane e => φ' (ψe.symm p)) = φ' ∘ ψe.symm := rfl
    rw [heq]
    exact ((hmp.symm ψe).integrable_comp_emb ψe.symm.measurableEmbedding).mpr hφ'_int
  have hFub : ∫ x : E, φ' x =
      ∫ y : orthoHyperplane e, ∫ s : ℝ, φ' (s • e + (y : E)) := by
    have h1 : ∫ x : E, φ' x = ∫ p : ℝ × orthoHyperplane e, φ' (ψe.symm p) :=
      ((hmp.symm ψe).integral_comp' φ').symm
    rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hcomp_int]
    simp_rw [hsymm_eq]
  rw [hFub]
  have hae_int : ∀ᵐ y : orthoHyperplane e ∂volume,
      Integrable (fun s : ℝ => φ' (s • e + (y : E))) volume := by
    have hprod_left := (Measure.volume_eq_prod (α := ℝ) (β := orthoHyperplane e) ▸
      hcomp_int).prod_left_ae
    simpa [hsymm_eq] using hprod_left
  have hae_zero : ∀ᵐ y : orthoHyperplane e ∂volume,
      ∫ s : ℝ, φ' (s • e + (y : E)) = 0 := by
    filter_upwards [hae_int] with y hy_int
    have hftc : ∀ M : ℝ, ∫ s in (-M)..M, φ' (s • e + (y : E)) =
        φ (M • e + (y : E)) - φ ((-M) • e + (y : E)) := fun M => by
      have hcont_line : Continuous (fun s : ℝ => φ' (s • e + (y : E))) :=
        hφ'_cont.comp ((continuous_id.smul continuous_const).add continuous_const)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => φ (s • e + (y : E))) (fun s _ => ?_)
        (hcont_line.intervalIntegrable (-M) M)
      have hshift : (fun u : ℝ => φ (u • e + (y : E))) =
          fun u : ℝ => φ ((s • e + (y : E)) + (u - s) • e) := by
        ext u; congr 1; rw [sub_smul]; abel
      have hsub_d : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id' s).sub_const s
      have hd0 : HasDerivAt (fun v : ℝ => φ ((s • e + (y : E)) + v • e))
          (φ' (s • e + (y : E))) ((fun u : ℝ => u - s) s) := by
        simpa [sub_self] using hderiv (s • e + (y : E))
      have h0 := HasDerivAt.comp (h := fun u : ℝ => u - s) s hd0 hsub_d
      simp only [Function.comp_def, mul_one] at h0
      rwa [← hshift] at h0
    have htend1 : Tendsto (fun M : ℝ => ∫ s in (-M)..M, φ' (s • e + (y : E))) atTop
        (𝓝 (∫ s : ℝ, φ' (s • e + (y : E)))) :=
      intervalIntegral_tendsto_integral hy_int tendsto_neg_atTop_atBot tendsto_id
    have htend2 : Tendsto (fun M : ℝ => φ (M • e + (y : E)) - φ ((-M) • e + (y : E))) atTop
        (𝓝 0) := by
      simpa using (htend_top y).sub ((htend_bot y).comp tendsto_neg_atTop_atBot)
    have htend2' : Tendsto (fun M : ℝ => ∫ s in (-M)..M, φ' (s • e + (y : E))) atTop (𝓝 0) := by
      simpa [hftc] using htend2
    exact tendsto_nhds_unique htend1 htend2'
  rw [integral_congr_ae hae_zero, integral_zero]

end DivergenceZero

/-! ### 4. Heat-Flow Monotonicity and Higher-Rank Geometric Brascamp–Lieb -/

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
  have hCi_pos : ∀ i, 0 < Ci i := fun i => by
    dsimp only [Ci]; have := hg_pos_int i; positivity
  refine ⟨∏ i, Ci i ^ c i, Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hCi_pos i) _,
    fun t ht x => ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have hprod_exp : ∏ i, (Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i =
      Real.exp (-(‖x‖ ^ 2) / (4 * t₁)) := by
    have hterm : ∀ i, (Real.exp (-(‖B i x‖ ^ 2) / (4 * t₁))) ^ c i =
        Real.exp (-(c i * ‖B i x‖ ^ 2) / (4 * t₁)) := fun i => by
      rw [← Real.exp_mul]; congr 1; ring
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
          refine Finset.prod_congr rfl fun i _ =>
            Real.mul_rpow (hCi_pos i).le (Real.exp_pos _).le
    _ = (∏ i, Ci i ^ c i) * Real.exp (-(‖x‖ ^ 2) / (4 * t₁)) := by rw [hprod_exp]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `heatFlowProd B c g t` in the spatial variable for `t > 0`. -/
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
  have hpos : 0 < heatFlowProd B c g t x :=
    Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos (heatFlow_pos (hg_cont i) (hg_supp i) (hg_nn i) (hg_pos_int i) ht _) _
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  have h1 := hle t ⟨le_rfl, le_rfl⟩ x
  have hexp : -(‖x‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖x‖ ^ 2 := by ring
  rwa [hexp] at h1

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
      have hprod_split : ∏ j : ι, heatFlow (g j) s (B j x) ^ c j =
          (heatFlow (g i) s (B i x) ^ c i) *
            ∏ j ∈ Finset.univ.erase i, heatFlow (g j) s (B j x) ^ c j :=
        (Finset.mul_prod_erase Finset.univ (fun j => heatFlow (g j) s (B j x) ^ c j)
          (Finset.mem_univ i)).symm
      rw [hprod_split]; ring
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
            have hlap := abs_heatFlowLap_le (hg_cont i) (hg_supp i) (hg_nn i) (hR i) hs_pos
              (B i x)
            have hdiv : |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) ≤
                (‖B i x‖ + R) ^ 2 / s ^ 2 + (Module.finrank ℝ (F i) : ℝ) / s :=
              (div_le_iff₀ hu_p).mpr hlap
            have hsq : (‖B i x‖ + R) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R ^ 2 := by
              have hB : ‖B i x‖ ≤ ‖x‖ := h.norm_apply_le i x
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
              have hnn1 : 0 ≤ 2 / t₀ ^ 2 := by positivity
              have hnn2 : 0 ≤ 2 * R ^ 2 / t₀ ^ 2 := by positivity
              have hnn3 : 0 ≤ (Module.finrank ℝ (F i) : ℝ) / t₀ := by positivity
              have hnn4 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
              nlinarith [show (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / t₀ ^ 2 =
                (2 / t₀ ^ 2) * ‖x‖ ^ 2 + 2 * R ^ 2 / t₀ ^ 2 by ring]
            have hhalf : 1 / 2 * |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) =
                (1 / 2) * (|heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x)) := by ring
            have hdiv_nn : 0 ≤ |heatFlowLap (g i) s (B i x)| / heatFlow (g i) s (B i x) := by
              positivity
            linarith
        _ = K_lap * (1 + ‖x‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [U', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hU_pos hs_pos x)]
    have hU_le := hCU s ⟨hs.1.le, hs.2.le⟩ x
    have hexp : -(‖x‖ ^ 2) / (4 * t₁) = -(1 / (4 * t₁)) * ‖x‖ ^ 2 := by ring
    rw [hexp] at hU_le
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
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (by
      filter_upwards [hs_mem] with s hs
      exact (continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int
        (ht₀.trans hs.1)).aestronglyMeasurable)
    (integrable_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int hR ht_pos)
    hU'_cont.aestronglyMeasurable
    (ae_of_all _ fun x s hs => hU'_bound s hs x) hbound_int
    (ae_of_all _ fun x s hs => hU_hasDeriv (ht₀.trans hs.1) x)
  exact hres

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
  have hu_cont : ∀ i, Continuous (heatFlow (g i) t) :=
    fun i => continuous_heatFlow (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
  have hU_cont : Continuous U := continuous_heatFlowProd hg_cont hg_supp hg_nn hg_pos_int ht_pos
  let v : ∀ i, F i → F i := fun i y => (heatFlow (g i) t y)⁻¹ • heatFlowGrad (g i) t y
  let W : E → E := fun x => ∑ i, c i • LinearMap.adjoint (B i) (v i (B i x))
  let eb := stdOrthonormalBasis ℝ E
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
    dsimp only [W]
    calc
      ‖∑ i, c i • LinearMap.adjoint (B i) (v i (B i x))‖
          ≤ ∑ i, ‖c i • LinearMap.adjoint (B i) (v i (B i x))‖ := norm_sum_le _ _
      _ = ∑ i, c i * ‖v i (B i x)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.weight_pos i), h.norm_adjoint i]
      _ ≤ ∑ i, c i * ((‖x‖ + R) / t) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              ((hv_norm_le i (B i x)).trans
                (div_le_div_of_nonneg_right (by linarith [h.norm_apply_le i x]) ht_pos.le))
              (h.weight_pos i).le
      _ = (∑ i, c i) * ((‖x‖ + R) / t) := (Finset.sum_mul _ _ _).symm
  -- Directional derivative of U along any e : E
  have hU_dir : ∀ (e : E) (x : E),
      HasDerivAt (fun s : ℝ => U (x + s • e)) (U x * ⟪W x, e⟫) 0 := fun e x => by
    have hfactor : ∀ i : ι,
        HasDerivAt (fun s : ℝ => (heatFlow (g i) t (B i (x + s • e))) ^ c i)
          ((c i * ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫) *
            (heatFlow (g i) t (B i x)) ^ c i) 0 := fun i => by
      have hlin : ∀ s : ℝ, B i (x + s • e) = B i x + s • B i e := fun s => by
        rw [map_add, map_smul]
      have hu_d : HasDerivAt (fun s : ℝ => heatFlow (g i) t (B i (x + s • e)))
          ⟪heatFlowGrad (g i) t (B i x), B i e⟫ 0 := by
        simpa [hlin] using hasDerivAt_heatFlow_dir (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
          (B i x) (B i e)
      have hrp0 : HasDerivAt (fun r : ℝ => r ^ c i)
          (c i * (heatFlow (g i) t (B i (x + (0 : ℝ) • e))) ^ (c i - 1))
          (heatFlow (g i) t (B i (x + (0 : ℝ) • e))) :=
        Real.hasDerivAt_rpow_const (Or.inl (by simpa using (hu_pos i (B i x)).ne'))
      have hrp := hrp0.comp (0 : ℝ) hu_d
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
      simp only [zero_smul, add_zero, smul_eq_mul, W, sum_inner, inner_smul_left,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsplit : U x = (heatFlow (g i) t (B i x) ^ c i) *
          ∏ j ∈ Finset.univ.erase i, heatFlow (g j) t (B j x) ^ c j :=
        (Finset.mul_prod_erase Finset.univ (fun j => heatFlow (g j) t (B j x) ^ c j)
          (Finset.mem_univ i)).symm
      rw [hsplit]; ring
    rwa [hderiv_eq] at hprod
  let S2 : ∀ i, E → E → ℝ := fun i e x =>
    ∫ z : F i, g i z *
      ((⟪B i x - z, B i e⟫ ^ 2 / t ^ 2 - ‖B i e‖ ^ 2 / t) * heatKernel t (B i x - z))
  let divTerm : E → E → ℝ := fun e x =>
    U x * ⟪W x, e⟫ ^ 2 +
      U x * ∑ i, c i * (S2 i e x / heatFlow (g i) t (B i x) -
        ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)
  have hUW_dir : ∀ (e : E) (x : E),
      HasDerivAt (fun s : ℝ => U (x + s • e) * ⟪W (x + s • e), e⟫) (divTerm e x) 0 :=
    fun e x => by
    have hW_d : HasDerivAt (fun s : ℝ => ⟪W (x + s • e), e⟫)
        (∑ i, c i * (S2 i e x / heatFlow (g i) t (B i x) -
          ⟪LinearMap.adjoint (B i) (v i (B i x)), e⟫ ^ 2)) 0 := by
      have hrew : (fun s : ℝ => ⟪W (x + s • e), e⟫) =
          fun s : ℝ => ∑ i, c i *
            (⟪heatFlowGrad (g i) t (B i (x + s • e)), B i e⟫ /
              heatFlow (g i) t (B i (x + s • e))) := by
        ext s
        simp only [W, sum_inner, inner_smul_left, RCLike.conj_to_real,
          LinearMap.adjoint_inner_left, v, div_eq_inv_mul]
      rw [hrew]
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : ∀ s : ℝ, B i (x + s • e) = B i x + s • B i e := fun s => by
        rw [map_add, map_smul]
      have hnum : HasDerivAt (fun s : ℝ => ⟪heatFlowGrad (g i) t (B i (x + s • e)), B i e⟫)
          (S2 i e x) 0 := by
        simpa [hlin] using hasDerivAt_heatFlowGrad_inner_dir (hg_cont i) (hg_supp i) (hg_nn i)
          ht_pos (B i x) (B i e)
      have hden : HasDerivAt (fun s : ℝ => heatFlow (g i) t (B i (x + s • e)))
          ⟪heatFlowGrad (g i) t (B i x), B i e⟫ 0 := by
        simpa [hlin] using hasDerivAt_heatFlow_dir (hg_cont i) (hg_supp i) (hg_nn i) ht_pos
          (B i x) (B i e)
      have hne0 : heatFlow (g i) t (B i (x + (0 : ℝ) • e)) ≠ 0 := by
        simpa using (hu_pos i (B i x)).ne'
      have hq := (hnum.div hden hne0).const_mul (c i)
      convert hq using 1
      simp only [zero_smul, add_zero, v, LinearMap.adjoint_inner_left, inner_smul_left,
        RCLike.conj_to_real]
      have hu_ne : heatFlow (g i) t (B i x) ≠ 0 := (hu_pos i (B i x)).ne'
      field_simp [hu_ne]
    have hmul := (hU_dir e x).mul hW_d
    convert hmul using 1
    simp only [zero_smul, add_zero, divTerm]
    ring
  have hsum_divTerm : ∀ x : E,
      ∑ a, divTerm (eb a) x =
        2 * U' x - U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2) := fun x => by
    have hW_sq : ∑ a, ⟪W x, eb a⟫ ^ 2 = ‖W x‖ ^ 2 := by
      simpa [real_inner_comm] using eb.sum_sq_inner_right (W x)
    have hv_sq : ∀ i, ∑ a, ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2 =
        ‖v i (B i x)‖ ^ 2 := fun i => by
      have h1 : ∑ a, ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2 =
          ‖LinearMap.adjoint (B i) (v i (B i x))‖ ^ 2 := by
        simpa [real_inner_comm] using
          eb.sum_sq_inner_right (LinearMap.adjoint (B i) (v i (B i x)))
      rw [h1, h.norm_adjoint i]
    have hS2_sum : ∀ i, ∑ a, S2 i (eb a) x = heatFlowLap (g i) t (B i x) := fun i => by
      dsimp only [S2, heatFlowLap]
      rw [← integral_finsetSum]
      · congr 1; ext z
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 2
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
        congr 1
        · congr 1
          have h1 : ∑ a, ⟪B i x - z, B i (eb a)⟫ ^ 2 =
              ∑ a, ⟪LinearMap.adjoint (B i) (B i x - z), eb a⟫ ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [LinearMap.adjoint_inner_left]
          rw [h1, show ∑ a, ⟪LinearMap.adjoint (B i) (B i x - z), eb a⟫ ^ 2 =
            ‖LinearMap.adjoint (B i) (B i x - z)‖ ^ 2 by
              simpa [real_inner_comm] using
                eb.sum_sq_inner_right (LinearMap.adjoint (B i) (B i x - z)),
            h.norm_adjoint i]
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
        have hcont : Continuous (fun z : F i =>
            g i z * ((⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t) *
              heatKernel t (B i x - z))) :=
          (hg_cont i).mul ((by fun_prop : Continuous fun z : F i =>
            ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t).mul
              ((continuous_heatKernel (t := t)).comp (continuous_const.sub continuous_id)))
        exact hcont.integrable_of_hasCompactSupport (hg_supp i).mul_right
    dsimp only [divTerm, U']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW_sq, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ i, ∑ a, c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
          ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2) =
        ∑ i, c i * (heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x) -
          ‖v i (B i x)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hS2_sum i, hv_sq i]
    rw [hinner]
    have hsplit : ∑ i, c i * (heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x) -
          ‖v i (B i x)‖ ^ 2) =
        (∑ i, c i * (heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x))) -
          (∑ i, c i * ‖v i (B i x)‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have h2U' : 2 * (U x * ∑ i, c i * ((1 / 2) * heatFlowLap (g i) t (B i x) /
          heatFlow (g i) t (B i x))) =
        U x * ∑ i, c i * (heatFlowLap (g i) t (B i x) / heatFlow (g i) t (B i x)) := by
      rw [mul_comm 2, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2U']; ring
  obtain ⟨C_t, hCt_pos, hCt⟩ :=
    heatFlowProd_le_gaussian h hg_cont hg_supp hg_nn hg_pos_int hR ht_pos
  have hdiv_zero : ∀ a,
      Integrable (divTerm (eb a)) volume ∧ ∫ x : E, divTerm (eb a) x = 0 := fun a => by
    have hea_norm : ‖eb a‖ = 1 := eb.orthonormal.1 a
    have hS2_cont : ∀ i, Continuous (S2 i (eb a)) := fun i => by
      refine continuous_iff_continuousAt.mpr fun x₀ => ?_
      set C_k := (2 * Real.pi * t) ^ (-(Module.finrank ℝ (F i) : ℝ) / 2)
      set C_s := ((‖B i x₀‖ + 1 + R) ^ 2 / t ^ 2 + 1 / t) * C_k
      have hdom_int : Integrable (fun z : F i => C_s * g i z) volume :=
        ((hg_cont i).integrable_of_hasCompactSupport (hg_supp i)).const_mul C_s
      exact continuousAt_of_dominated
        (Eventually.of_forall fun x =>
          ((hg_cont i).mul ((by fun_prop : Continuous fun z : F i =>
            ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t).mul
              ((continuous_heatKernel (t := t)).comp
                (continuous_const.sub continuous_id)))).aestronglyMeasurable)
        (by
          filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
          refine ae_of_all _ fun z => ?_
          by_cases hgz : g i z = 0
          · simp [hgz]
          · have hzR : ‖z‖ ≤ R := hR i z hgz
            have hBx1 : ‖B i x‖ ≤ ‖B i x₀‖ + 1 := by
              have h1 : ‖B i (x - x₀)‖ ≤ ‖x - x₀‖ := h.norm_apply_le i _
              have h2 : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
              rw [map_sub] at h1
              have h3 := norm_add_le (B i x - B i x₀) (B i x₀)
              rw [sub_add_cancel] at h3
              linarith
            have hBe1 : ‖B i (eb a)‖ ≤ 1 := by simpa [hea_norm] using h.norm_apply_le i (eb a)
            have hdist : ‖B i x - z‖ ≤ ‖B i x₀‖ + 1 + R := by linarith [norm_sub_le (B i x) z]
            have hinner_sq : ⟪B i x - z, B i (eb a)⟫ ^ 2 ≤ (‖B i x₀‖ + 1 + R) ^ 2 := by
              have h1 : |⟪B i x - z, B i (eb a)⟫| ≤ ‖B i x₀‖ + 1 + R :=
                (abs_real_inner_le_norm _ _).trans
                  (by nlinarith [norm_nonneg (B i x - z), norm_nonneg (B i (eb a))])
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            have habs : |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t| ≤
                (‖B i x₀‖ + 1 + R) ^ 2 / t ^ 2 + 1 / t := by
              calc
                |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t|
                    ≤ |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2| + |‖B i (eb a)‖ ^ 2 / t| :=
                      abs_sub _ _
                _ = ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 + ‖B i (eb a)‖ ^ 2 / t := by
                      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                _ ≤ (‖B i x₀‖ + 1 + R) ^ 2 / t ^ 2 + 1 / t := by
                      have hBe_sq : ‖B i (eb a)‖ ^ 2 ≤ 1 := by
                        nlinarith [norm_nonneg (B i (eb a))]
                      gcongr
            have hkern : heatKernel t (B i x - z) ≤ C_k := by
              unfold heatKernel
              have h2 : Real.exp (-(‖B i x - z‖ ^ 2) / (2 * t)) ≤ 1 :=
                Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
              simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_k)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn i z),
              abs_of_nonneg (heatKernel_nonneg ht_pos _)]
            have hprod := mul_le_mul habs hkern (heatKernel_nonneg ht_pos _) (by positivity)
            exact (mul_le_mul_of_nonneg_left hprod (hg_nn i z)).trans_eq (mul_comm _ _))
        hdom_int
        (ae_of_all _ fun z =>
          continuousAt_const.mul ((by
            have hBcont : Continuous (B i) := (B i).continuous_of_finiteDimensional
            fun_prop : Continuous fun x : E =>
              ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t).continuousAt.mul
              (((continuous_heatKernel (t := t)).comp
                ((B i).continuous_of_finiteDimensional.sub continuous_const)).continuousAt)))
    have hdiv_cont : Continuous (divTerm (eb a)) := by
      dsimp only [divTerm]
      refine (hU_cont.mul ((hW_cont.inner continuous_const).pow 2)).add
        (hU_cont.mul (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (((hS2_cont i).div
            ((hu_cont i).comp (B i).continuous_of_finiteDimensional)
            (fun _ => (hu_pos i _).ne')).sub
            ((((LinearMap.adjoint (B i)).continuous_of_finiteDimensional.comp
              ((hv_cont i).comp (B i).continuous_of_finiteDimensional)).inner
                continuous_const).pow 2))))
    have hdiv_int : Integrable (divTerm (eb a)) volume := by
      have hS2_le : ∀ i (x : E), |S2 i (eb a) x| ≤
          ((‖x‖ + R) ^ 2 / t ^ 2 + 1 / t) * heatFlow (g i) t (B i x) := fun i x => by
        have hint_u : Integrable (fun z : F i => g i z * heatKernel t (B i x - z)) volume :=
          ((hg_cont i).mul ((continuous_heatKernel (t := t)).comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
              (hg_supp i).mul_right
        have hBe1 : ‖B i (eb a)‖ ≤ 1 := by simpa [hea_norm] using h.norm_apply_le i (eb a)
        have hpt : ∀ z : F i,
            ‖g i z * ((⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t) *
              heatKernel t (B i x - z))‖ ≤
              ((‖x‖ + R) ^ 2 / t ^ 2 + 1 / t) * (g i z * heatKernel t (B i x - z)) := fun z => by
          by_cases hgz : g i z = 0
          · simp [hgz]
          · have hzR : ‖z‖ ≤ R := hR i z hgz
            have hdist : ‖B i x - z‖ ≤ ‖x‖ + R := by
              linarith [norm_sub_le (B i x) z, h.norm_apply_le i x]
            have hinner_sq : ⟪B i x - z, B i (eb a)⟫ ^ 2 ≤ (‖x‖ + R) ^ 2 := by
              have h1 : |⟪B i x - z, B i (eb a)⟫| ≤ ‖x‖ + R :=
                (abs_real_inner_le_norm _ _).trans
                  (by nlinarith [norm_nonneg (B i x - z), norm_nonneg (B i (eb a))])
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            have habs : |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t| ≤
                (‖x‖ + R) ^ 2 / t ^ 2 + 1 / t := by
              calc
                |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t|
                    ≤ |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2| + |‖B i (eb a)‖ ^ 2 / t| :=
                      abs_sub _ _
                _ = ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 + ‖B i (eb a)‖ ^ 2 / t := by
                      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                _ ≤ (‖x‖ + R) ^ 2 / t ^ 2 + 1 / t := by
                      have hBe_sq : ‖B i (eb a)‖ ^ 2 ≤ 1 := by
                        nlinarith [norm_nonneg (B i (eb a))]
                      gcongr
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn i z),
              abs_of_nonneg (heatKernel_nonneg ht_pos _)]
            have heq : g i z * (|⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 -
                ‖B i (eb a)‖ ^ 2 / t| * heatKernel t (B i x - z)) =
                |⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t| *
                  (g i z * heatKernel t (B i x - z)) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right habs
              (mul_nonneg (hg_nn i z) (heatKernel_nonneg ht_pos _))
        have hint_s : Integrable (fun z : F i =>
            ‖g i z * ((⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t) *
              heatKernel t (B i x - z))‖) volume :=
          (((hg_cont i).mul ((by fun_prop : Continuous fun z : F i =>
            ⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 - ‖B i (eb a)‖ ^ 2 / t).mul
              ((continuous_heatKernel (t := t)).comp
                (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
            (hg_supp i).mul_right).norm
        calc
          |S2 i (eb a) x| = ‖S2 i (eb a) x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z : F i, ‖g i z * ((⟪B i x - z, B i (eb a)⟫ ^ 2 / t ^ 2 -
                ‖B i (eb a)‖ ^ 2 / t) * heatKernel t (B i x - z))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ z : F i, ((‖x‖ + R) ^ 2 / t ^ 2 + 1 / t) *
                (g i z * heatKernel t (B i x - z)) :=
                integral_mono hint_s (hint_u.const_mul _) hpt
          _ = ((‖x‖ + R) ^ 2 / t ^ 2 + 1 / t) * heatFlow (g i) t (B i x) :=
                integral_const_mul _ _
      set csum := ∑ i : ι, c i
      have hcsum_nn : 0 ≤ csum := Finset.sum_nonneg fun i _ => (h.weight_pos i).le
      set K_d : ℝ := (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2 +
        csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * C_t
      refine ((integrable_one_add_norm_sq_mul_exp (a := 1 / (4 * t)) (by positivity)).const_mul
        K_d).mono' hdiv_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have hU_le := hCt t ⟨le_rfl, le_rfl⟩ x
      have hexp : -(‖x‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖x‖ ^ 2 := by ring
      rw [hexp] at hU_le
      have hsqx : (‖x‖ + R) ^ 2 ≤ (2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - R), sq_nonneg ‖x‖, sq_nonneg R]
      have hW_sq : ⟪W x, eb a⟫ ^ 2 ≤
          (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by
        have h1 : |⟪W x, eb a⟫| ≤ csum * ((‖x‖ + R) / t) := by
          calc
            |⟪W x, eb a⟫| ≤ ‖W x‖ * ‖eb a‖ := abs_real_inner_le_norm _ _
            _ = ‖W x‖ := by rw [hea_norm, mul_one]
            _ ≤ csum * ((‖x‖ + R) / t) := hW_norm_le x
        have h2 : ⟪W x, eb a⟫ ^ 2 ≤ csum ^ 2 * ((‖x‖ + R) ^ 2 / t ^ 2) := by
          simpa [sq_abs, mul_pow, div_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc
          ⟪W x, eb a⟫ ^ 2 ≤ csum ^ 2 * ((‖x‖ + R) ^ 2 / t ^ 2) := h2
          _ ≤ csum ^ 2 * (((2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2)) / t ^ 2) := by gcongr
          _ = (csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by ring
      have hsum_le : |∑ i, c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
          ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2)| ≤
          (csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2) := by
        calc
          |∑ i, c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
              ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2)|
              ≤ ∑ i, |c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
                  ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, c i * (((4 + 4 * R ^ 2) / t ^ 2 + 1 / t) * (1 + ‖x‖ ^ 2)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_pos (h.weight_pos i)]
              refine mul_le_mul_of_nonneg_left ?_ (h.weight_pos i).le
              have h1 : |S2 i (eb a) x / heatFlow (g i) t (B i x)| ≤
                  (‖x‖ + R) ^ 2 / t ^ 2 + 1 / t := by
                rw [abs_div, abs_of_pos (hu_pos i (B i x))]
                exact (div_le_iff₀ (hu_pos i (B i x))).mpr (hS2_le i x)
              have h2 : |⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2| ≤
                  (‖x‖ + R) ^ 2 / t ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _)]
                have h2a : |⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫| ≤ (‖x‖ + R) / t := by
                  calc
                    |⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫|
                        ≤ ‖LinearMap.adjoint (B i) (v i (B i x))‖ * ‖eb a‖ :=
                          abs_real_inner_le_norm _ _
                    _ = ‖v i (B i x)‖ := by rw [hea_norm, mul_one, h.norm_adjoint i]
                    _ ≤ (‖B i x‖ + R) / t := hv_norm_le i (B i x)
                    _ ≤ (‖x‖ + R) / t :=
                          div_le_div_of_nonneg_right (by linarith [h.norm_apply_le i x]) ht_pos.le
                simpa [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) h2a 2
              have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
              have h4 : (‖x‖ + R) ^ 2 / t ^ 2 + 1 / t + (‖x‖ + R) ^ 2 / t ^ 2 ≤
                  ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t) * (1 + ‖x‖ ^ 2) := by
                have hnn_t : 0 ≤ 1 / t := by positivity
                have hnn_x : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
                have hmul2 : 2 * ((‖x‖ + R) ^ 2 / t ^ 2) ≤
                    ((4 + 4 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by
                  calc
                    2 * ((‖x‖ + R) ^ 2 / t ^ 2)
                        ≤ 2 * (((2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2)) / t ^ 2) := by gcongr
                    _ = ((4 + 4 * R ^ 2) / t ^ 2) * (1 + ‖x‖ ^ 2) := by ring
                nlinarith
              exact h3.trans h4
          _ = (csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2) := by
              rw [← Finset.sum_mul]; ring
      dsimp only [divTerm]
      rw [Real.norm_eq_abs]
      calc
        |U x * ⟪W x, eb a⟫ ^ 2 + U x * ∑ i, c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
            ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2)|
            ≤ U x * ⟪W x, eb a⟫ ^ 2 +
                U x * |∑ i, c i * (S2 i (eb a) x / heatFlow (g i) t (B i x) -
                  ⟪LinearMap.adjoint (B i) (v i (B i x)), eb a⟫ ^ 2)| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_of_nonneg (mul_nonneg (hU_pos x).le (sq_nonneg _))]
              · rw [abs_mul, abs_of_pos (hU_pos x)]
        _ ≤ (C_t * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2)) *
              ((csum ^ 2 * (2 + 2 * R ^ 2) / t ^ 2 +
                csum * ((4 + 4 * R ^ 2) / t ^ 2 + 1 / t)) * (1 + ‖x‖ ^ 2)) := by
              rw [← mul_add]
              refine mul_le_mul hU_le ?_ (add_nonneg (sq_nonneg _) (abs_nonneg _)) (by positivity)
              linarith
        _ = K_d * ((1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2)) := by
              dsimp only [K_d]; ring
    have htend_inf : ∀ y : orthoHyperplane (eb a),
        Tendsto (fun s : ℝ => U (s • eb a + (y : E)) * ⟪W (s • eb a + (y : E)), eb a⟫)
          atTop (𝓝 0) ∧
        Tendsto (fun s : ℝ => U (s • eb a + (y : E)) * ⟪W (s • eb a + (y : E)), eb a⟫)
          atBot (𝓝 0) := fun y => by
      have hbound_s : ∀ s : ℝ,
          |U (s • eb a + (y : E)) * ⟪W (s • eb a + (y : E)), eb a⟫| ≤
            (C_t * ((∑ i, c i) / t)) * ((|s| + (‖(y : E)‖ + R)) *
              Real.exp (-(1 / (4 * t)) * s ^ 2)) := fun s => by
        have hy_orth : ⟪eb a, (y : E)⟫ = 0 := by
          rw [real_inner_comm]; exact mem_orthoHyperplane_iff.mp y.2
        have hnorm_sq : ‖s • eb a + (y : E)‖ ^ 2 = s ^ 2 + ‖(y : E)‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hea_norm, mul_one, sq_abs,
            inner_smul_left, RCLike.conj_to_real, hy_orth]
          ring
        have hnorm_le : ‖s • eb a + (y : E)‖ ≤ |s| + ‖(y : E)‖ := by
          calc
            ‖s • eb a + (y : E)‖ ≤ ‖s • eb a‖ + ‖(y : E)‖ := norm_add_le _ _
            _ = |s| + ‖(y : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hea_norm, mul_one]
        have hU_s : U (s • eb a + (y : E)) ≤ C_t * Real.exp (-(1 / (4 * t)) * s ^ 2) := by
          have h1 := hCt t ⟨le_rfl, le_rfl⟩ (s • eb a + (y : E))
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCt_pos.le)
          rw [hnorm_sq]
          have : 0 ≤ ‖(y : E)‖ ^ 2 := sq_nonneg _
          have hdiv : -(s ^ 2 + ‖(y : E)‖ ^ 2) / (4 * t) ≤ -(s ^ 2) / (4 * t) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [show -(1 / (4 * t)) * s ^ 2 = -(s ^ 2) / (4 * t) by ring]
        have hW_s : |⟪W (s • eb a + (y : E)), eb a⟫| ≤
            ((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R)) := by
          have hcsum_nn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (h.weight_pos i).le
          calc
            |⟪W (s • eb a + (y : E)), eb a⟫|
                ≤ ‖W (s • eb a + (y : E))‖ * ‖eb a‖ := abs_real_inner_le_norm _ _
            _ = ‖W (s • eb a + (y : E))‖ := by rw [hea_norm, mul_one]
            _ ≤ (∑ i, c i) * ((‖s • eb a + (y : E)‖ + R) / t) := hW_norm_le _
            _ ≤ (∑ i, c i) * ((|s| + (‖(y : E)‖ + R)) / t) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (by linarith) ht_pos.le) hcsum_nn
            _ = ((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R)) := by ring
        rw [abs_mul, abs_of_pos (hU_pos _)]
        calc
          U (s • eb a + (y : E)) * |⟪W (s • eb a + (y : E)), eb a⟫|
              ≤ (C_t * Real.exp (-(1 / (4 * t)) * s ^ 2)) *
                  (((∑ i, c i) / t) * (|s| + (‖(y : E)‖ + R))) :=
                mul_le_mul hU_s hW_s (abs_nonneg _) (by positivity)
          _ = (C_t * ((∑ i, c i) / t)) * ((|s| + (‖(y : E)‖ + R)) *
                Real.exp (-(1 / (4 * t)) * s ^ 2)) := by ring
      have hdom_zero : ∀ {l : Filter ℝ}, Tendsto (fun s : ℝ => |s|) l atTop →
          Tendsto (fun s : ℝ => (|s| + (‖(y : E)‖ + R)) *
            Real.exp (-(1 / (4 * t)) * s ^ 2)) l (𝓝 0) := fun hlt => by
        have hexp_bound : ∀ s : ℝ, |s| ≥ 1 →
            (|s| + (‖(y : E)‖ + R)) * Real.exp (-(1 / (4 * t)) * s ^ 2) ≤
              ((1 + ‖(y : E)‖ + R) * (4 * t)) / |s| := fun s hs1 => by
          have hs_pos : 0 < |s| := by linarith
          have hs2_pos : 0 < s ^ 2 := by rw [← sq_abs]; positivity
          have he : (1 / (4 * t)) * s ^ 2 ≤ Real.exp ((1 / (4 * t)) * s ^ 2) := by
            linarith [Real.add_one_le_exp ((1 / (4 * t)) * s ^ 2)]
          have hinv : Real.exp (-(1 / (4 * t)) * s ^ 2) ≤ 4 * t / s ^ 2 := by
            rw [show -(1 / (4 * t)) * s ^ 2 = -((1 / (4 * t)) * s ^ 2) by ring, Real.exp_neg,
              le_div_iff₀ hs2_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
            calc
              s ^ 2 = 4 * t * ((1 / (4 * t)) * s ^ 2) := by field_simp [ht_pos.ne']
              _ ≤ 4 * t * Real.exp ((1 / (4 * t)) * s ^ 2) :=
                mul_le_mul_of_nonneg_left he (by positivity)
              _ = Real.exp ((1 / (4 * t)) * s ^ 2) * (4 * t) := mul_comm _ _
          calc
            (|s| + (‖(y : E)‖ + R)) * Real.exp (-(1 / (4 * t)) * s ^ 2)
                ≤ (|s| + (‖(y : E)‖ + R)) * (4 * t / s ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
            _ ≤ ((1 + ‖(y : E)‖ + R) * |s|) * (4 * t / |s| ^ 2) := by
                  rw [sq_abs]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  nlinarith [norm_nonneg (y : E)]
            _ = ((1 + ‖(y : E)‖ + R) * (4 * t)) / |s| := by field_simp [hs_pos.ne']
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds.div_atTop hlt) :
          Tendsto (fun s : ℝ => ((1 + ‖(y : E)‖ + R) * (4 * t)) / |s|) _ (𝓝 0))
        filter_upwards [hlt.eventually (eventually_ge_atTop (1 : ℝ))] with s hs1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hexp_bound s hs1
      have htop : Tendsto (fun s : ℝ => |s|) atTop atTop :=
        tendsto_atTop_mono (fun s => le_abs_self s) tendsto_id
      have hbot : Tendsto (fun s : ℝ => |s|) atBot atTop :=
        tendsto_atTop_mono (fun s => neg_le_abs s) tendsto_neg_atBot_atTop
      refine ⟨squeeze_zero_norm (fun s => hbound_s s)
          (by simpa using (hdom_zero htop).const_mul _),
        squeeze_zero_norm (fun s => hbound_s s) (by simpa using (hdom_zero hbot).const_mul _)⟩
    exact ⟨hdiv_int, integral_directional_deriv_eq_zero hea_norm
      (φ := fun x => U x * ⟪W x, eb a⟫) hdiv_cont hdiv_int
      (hUW_dir (eb a)) (fun y => (htend_inf y).1) (fun y => (htend_inf y).2)⟩
  have hsum_int : Integrable (fun x : E => ∑ a, divTerm (eb a) x) volume :=
    integrable_finsetSum _ fun a _ => (hdiv_zero a).1
  have hdiv_sum_zero : ∫ x : E, ∑ a, divTerm (eb a) x = 0 := by
    rw [integral_finsetSum _ fun a _ => (hdiv_zero a).1]
    exact Finset.sum_eq_zero fun a _ => (hdiv_zero a).2
  have h2 : 2 * ∫ x : E, U' x =
      ∫ x : E, U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2) := by
    have heq : (fun x : E => U x * ((∑ i, c i * ‖v i (B i x)‖ ^ 2) - ‖W x‖ ^ 2)) =
        fun x : E => 2 * U' x - ∑ a, divTerm (eb a) x := by
      ext x; linarith [hsum_divTerm x]
    rw [heq, integral_sub (hU'_int.const_mul 2) hsum_int, integral_const_mul, hdiv_sum_zero,
      sub_zero]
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
  have hQ_rescale : ∀ t : ℝ, 0 < t →
      ∫ x : E, heatFlowProd B c g t x = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x' : E, ∏ i, (utilde i t (B i x')) ^ c i := fun t ht => by
    set s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
    have hch := Measure.integral_comp_smul_of_nonneg volume (heatFlowProd B c g t) s
      (hR := hs_pos.le)
    have hQ1 : ∫ x : E, heatFlowProd B c g t x =
        s ^ Module.finrank ℝ E * ∫ x' : E, heatFlowProd B c g t (s • x') := by
      rw [hch, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos _).ne', one_mul]
    rw [hQ1]
    have hu_scale : ∀ i (y' : F i),
        heatFlow (g i) t (s • y') = (2 * Real.pi * t) ^ (-(Module.finrank ℝ (F i) : ℝ) / 2) *
          utilde i t y' := fun i y' => by
      dsimp only [heatFlow, heatKernel, utilde]
      rw [← integral_const_mul]
      congr 1; ext z
      have hnorm : ‖s • y' - z‖ ^ 2 / (2 * t) = ‖y' - s⁻¹ • z‖ ^ 2 / 2 := by
        have h1 : s • y' - z = s • (y' - s⁻¹ • z) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq]
        field_simp [ht.ne']
      have hneg : -(‖s • y' - z‖ ^ 2) / (2 * t) = -(‖y' - s⁻¹ • z‖ ^ 2) / 2 := by
        rw [neg_div, neg_div, hnorm]
      rw [hneg]; ring
    have hU_scale : ∀ x' : E,
        heatFlowProd B c g t (s • x') = ((2 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          ∏ i, (utilde i t (B i x')) ^ c i := fun x' => by
      dsimp only [heatFlowProd]
      have hterm : ∀ i, (heatFlow (g i) t (B i (s • x'))) ^ c i =
          ((2 * Real.pi * t) ^ (-c i * (Module.finrank ℝ (F i) : ℝ) / 2)) *
            (utilde i t (B i x')) ^ c i := fun i => by
        rw [map_smul, hu_scale i (B i x'),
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
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, h.sum_mul_finrank]
    simp_rw [hU_scale, integral_const_mul, ← mul_assoc]
    congr 1
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ht.le,
      ← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
      ← Real.rpow_natCast s (Module.finrank ℝ E)]
    have heq : (2 : ℕ) * (-(Module.finrank ℝ E : ℝ) / 2) = -(Module.finrank ℝ E : ℝ) := by
      push_cast; ring
    rw [heq, mul_comm (s ^ (Module.finrank ℝ E : ℝ)), mul_assoc,
      ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hutilde_le : ∀ i {t : ℝ}, 1 ≤ t → ∀ y' : F i,
      utilde i t y' ≤ ((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) *
        Real.exp (-(‖y'‖ ^ 2) / 4) := fun i {t} ht1 y' => by
    have ht : 0 < t := by linarith
    have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
    have hsinv : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have hg_int : Integrable (g i) volume :=
      (hg_cont i).integrable_of_hasCompactSupport (hg_supp i)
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
        integral_mono hint1 (hg_int.mul_const _) hpt
      _ = ((∫ z : F i, g i z) * Real.exp (R ^ 2 / 2)) * Real.exp (-(‖y'‖ ^ 2) / 4) := by
        rw [integral_mul_const]; ring
  have hutilde_tend : ∀ i (y' : F i),
      Tendsto (fun t : ℝ => utilde i t y') atTop
        (𝓝 ((∫ z : F i, g i z) * Real.exp (-(‖y'‖ ^ 2) / 2))) := fun i y' => by
    have hg_int : Integrable (g i) volume :=
      (hg_cont i).integrable_of_hasCompactSupport (hg_supp i)
    have hlim : Tendsto (fun t : ℝ => utilde i t y') atTop
        (𝓝 (∫ z : F i, g i z * Real.exp (-(‖y'‖ ^ 2) / 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence (g i)
        (Eventually.of_forall fun t => ((hg_cont i).mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn i z),
            abs_of_pos (Real.exp_pos _)]
          have hle1 : Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
          simpa using mul_le_mul_of_nonneg_left hle1 (hg_nn i z))
        hg_int
        (ae_of_all _ fun z => by
          have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun t ht => by
                have h1 : Real.sqrt (max b 0 ^ 2) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
                rw [Real.sqrt_sq (le_max_right b 0)] at h1
                exact (le_max_left b 0).trans h1⟩)
          have hsub : Tendsto (fun t : ℝ => y' - (Real.sqrt t)⁻¹ • z) atTop (𝓝 y') := by
            simpa using tendsto_const_nhds.sub (hinv.smul_const z)
          have hexp : Tendsto (fun t : ℝ => Real.exp (-(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2))
              atTop (𝓝 (Real.exp (-(‖y'‖ ^ 2) / 2))) :=
            (by fun_prop : Continuous fun w : F i => Real.exp (-(‖w‖ ^ 2) / 2)).tendsto y'
              |>.comp hsub
          exact hexp.const_mul (g i z))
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
            have h1 : heatFlow (g i) t (Real.sqrt t • y') =
                (2 * Real.pi * t) ^ (-(Module.finrank ℝ (F i) : ℝ) / 2) * utilde i t y' := by
              dsimp only [heatFlow, heatKernel, utilde]
              rw [← integral_const_mul]
              congr 1; ext z
              have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
              have hs_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
              have hnorm : ‖Real.sqrt t • y' - z‖ ^ 2 / (2 * t) =
                  ‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2 / 2 := by
                have h1' : Real.sqrt t • y' - z = Real.sqrt t • (y' - (Real.sqrt t)⁻¹ • z) := by
                  rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
                rw [h1', norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq]
                field_simp [ht_pos.ne']
              have hneg : -(‖Real.sqrt t • y' - z‖ ^ 2) / (2 * t) =
                  -(‖y' - (Real.sqrt t)⁻¹ • z‖ ^ 2) / 2 := by
                rw [neg_div, neg_div, hnorm]
              rw [hneg]; ring
            rw [h1, ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi * t)]
            have hz : (Module.finrank ℝ (F i) : ℝ) / 2 + -(Module.finrank ℝ (F i) : ℝ) / 2 = 0 :=
              by ring
            rw [hz, Real.rpow_zero, one_mul]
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
              Real.exp (-(c i * ‖B i x'‖ ^ 2) / 4) := fun i => by
            rw [← Real.exp_mul]; congr 1; ring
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
                dsimp only [C_lim]
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ =>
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
      have hprod_split :
          ∏ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i =
            (∏ i, (∫ z : F i, g i z) ^ c i) * Real.exp (-(‖x'‖ ^ 2) / 2) := by
        have h1 : ∀ i, ((∫ z : F i, g i z) * Real.exp (-(‖B i x'‖ ^ 2) / 2)) ^ c i =
            (∫ z : F i, g i z) ^ c i * Real.exp (-(c i * ‖B i x'‖ ^ 2) / 2) := fun i => by
          rw [Real.mul_rpow (hg_pos_int i).le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring
        simp_rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
          Finset.sum_neg_distrib, ← h.norm_sq_eq_sum x']
      rw [hprod_split, stdGaussianDensity]; ring
    rw [← integral_const_mul]
    simp_rw [hrew, integral_const_mul]
    rw [integral_stdGaussianDensity_eq_one, mul_one]
  have hprod_tend := hlim_int.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  rw [hval_lim] at hprod_tend
  exact hprod_tend.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using
    (hQ_rescale t ht).symm)

/-- Higher-rank geometric Brascamp–Lieb inequality for continuous compactly supported nonnegative
functions `g i : F i → ℝ` with `∫ g i > 0`. -/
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
    have : 0 ≤ ∑ i : ι, Ri i := Finset.sum_nonneg fun i _ => hRi_nn i
    linarith
  have hR : ∀ i (y : F i), g i y ≠ 0 → ‖y‖ ≤ R := fun i y hy => by
    have h1 : Ri i ≤ ∑ j : ι, Ri j :=
      Finset.single_le_sum (fun j _ => hRi_nn j) (Finset.mem_univ i)
    linarith [hRi i y hy]
  let Q : ℝ → ℝ := fun t => ∫ x : E, heatFlowProd B c g t x
  have hQ_deriv : ∀ t ∈ Ioi (0 : ℝ), ∃ dQ : ℝ, 0 ≤ dQ ∧ HasDerivAt Q dQ t := fun t ht => by
    obtain ⟨hU'_int, hd⟩ := hasDerivAt_integral_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int
      hR_pos hR ht
    exact ⟨_, integral_heatFlowProd_timeDeriv_nonneg h hg_cont hg_supp hg_nn hg_pos_int hR_pos hR
      ht hU'_int, hd⟩
  have hQ_mono : MonotoneOn Q (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hQ_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt
    · intro t ht
      have hd := (hQ_deriv t (by simpa [interior_Ioi] using ht)).choose_spec.2
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨dQ, hdQ_nn, hdQ⟩ := hQ_deriv t (by simpa [interior_Ioi] using ht)
      rwa [hdQ.deriv]
  have hQ_tend_top : Tendsto Q atTop (𝓝 (∏ i, (∫ y : F i, g i y) ^ c i)) :=
    tendsto_integral_heatFlowProd_atTop h hg_cont hg_supp hg_nn hg_pos_int hR
  have hQ_le : ∀ {t : ℝ}, 0 < t → Q t ≤ ∏ i, (∫ y : F i, g i y) ^ c i := fun {t} ht =>
    ge_of_tendsto hQ_tend_top (by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hQ_mono ht (ht.trans_le hs) hs)
  have hQ_enn : ∀ n : ℕ,
      ∫⁻ x : E, ENNReal.ofReal (heatFlowProd B c g (1 / ((n : ℝ) + 1)) x) ≤
        ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i := fun n => by
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnn : ∀ x : E, 0 ≤ heatFlowProd B c g (1 / ((n : ℝ) + 1)) x := fun x =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (heatFlow_nonneg (hg_nn i) ht _) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_heatFlowProd h hg_cont hg_supp hg_nn hg_pos_int hR ht) (ae_of_all _ hnn)]
    have hrhs : ∏ i, ENNReal.ofReal (∫ y : F i, g i y) ^ c i =
        ENNReal.ofReal (∏ i, (∫ y : F i, g i y) ^ c i) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hg_pos_int i).le _)]
      refine Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hg_pos_int i)
    rw [hrhs]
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
    have hrhs_eq : ENNReal.ofReal (∏ i, (g i (B i x)) ^ c i) =
        ∏ i, ENNReal.ofReal (g i (B i x)) ^ c i := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hg_nn i _) _)]
      refine Finset.prod_congr rfl fun i _ =>
        (ENNReal.ofReal_rpow_of_nonneg (hg_nn i _) (h.weight_pos i).le).symm
    rw [← hrhs_eq]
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
    have hae : f i₀ =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hf i₀)).mp hi₀
    have hE_null : volume (B i₀ ⁻¹' {y : F i₀ | f i₀ y ≠ 0}) = 0 :=
      h.measure_preimage_null i₀ (ae_iff.mp hae)
    have hprod_ae : (fun x : E => ∏ i, f i (B i x) ^ c i) =ᵐ[volume] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hE_null
      simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
      intro hfx0
      apply hx
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [hfx0, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)])
    rw [lintegral_congr_ae hprod_ae, lintegral_zero]
    exact zero_le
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
  -- Normalize to probability densities g i : F i → ℝ with ∫ g i = 1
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
  -- Approximate each g i in L¹ and a.e. by continuous compactly supported nonnegative functions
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
    (hk_supp i n).mono (fun y hy => by
      intro hk0; apply hy; simp [phi, hk0])
  have hphi_nn : ∀ i n y, 0 ≤ phi i n y := fun _ _ _ => le_max_right _ _
  have hphi_int : ∀ i n, Integrable (phi i n) volume := fun i n =>
    (hphi_cont i n).integrable_of_hasCompactSupport (hphi_supp i n)
  have hdiff_le : ∀ i n y, |phi i n y - g i y| ≤ ‖g i y - k i n y‖ := fun i n y => by
    rw [Real.norm_eq_abs, abs_le]
    rcases le_total (k i n y) 0 with hk0 | hk0
    · rw [show phi i n y = 0 from max_eq_right hk0]
      have h1 : |g i y - k i n y| = g i y - k i n y := abs_of_nonneg (by linarith [hg_nn i y])
      rw [h1]; constructor <;> linarith [hg_nn i y]
    · rw [show phi i n y = k i n y from max_eq_left hk0, abs_sub_comm]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  have hL1_le : ∀ i n, ∫ y : F i, |phi i n y - g i y| ≤ (1 / 2 : ℝ) ^ n := fun i n =>
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((hg_int i).sub (hk_int i n)).norm (ae_of_all _ (hdiff_le i n))).trans (hk_dist i n)
  have hM_tendsto : ∀ i, Tendsto (fun n => ∫ y : F i, phi i n y) atTop (𝓝 1) := fun i => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hsub : (∫ y : F i, phi i n y) - 1 = ∫ y : F i, (phi i n y - g i y) := by
      rw [integral_sub (hphi_int i n) (hg_int i), hg_one i]
    calc
      |(∫ y : F i, phi i n y) - 1| = |∫ y : F i, (phi i n y - g i y)| := by rw [hsub]
      _ ≤ ∫ y : F i, |phi i n y - g i y| := abs_integral_le_integral_abs
      _ ≤ (1 / 2 : ℝ) ^ n := hL1_le i n
      _ < ε := hN n hn
  have hae_conv : ∀ i, ∀ᵐ y : F i, Tendsto (fun n => phi i n y) atTop (𝓝 (g i y)) := fun i => by
    have hmeas_diff : ∀ n, Measurable (fun y : F i => ENNReal.ofReal |phi i n y - g i y|) :=
      fun n => ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hphi_cont i n).measurable.sub (hg_meas i)))
    have htsum_lt : ∫⁻ y : F i, ∑' n : ℕ, ENNReal.ofReal |phi i n y - g i y| < ⊤ := by
      rw [lintegral_tsum fun n => (hmeas_diff n).aemeasurable]
      have hterm_le : ∀ n : ℕ, ∫⁻ y : F i, ENNReal.ofReal |phi i n y - g i y| ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
        have habs_int : Integrable (fun y : F i => |phi i n y - g i y|) volume :=
          ((hphi_int i n).sub (hg_int i)).abs
        rw [← ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hL1_le i n)
      calc
        ∑' n : ℕ, ∫⁻ y : F i, ENNReal.ofReal |phi i n y - g i y|
            ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_diff) htsum_lt.ne] with y hy
    have h0 : Tendsto (fun n => ENNReal.ofReal |phi i n y - g i y|) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (h0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hN n hn)
  have hstep : ∀ n : ℕ,
      ∫⁻ x : E, ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i ≤
        ∏ i, ENNReal.ofReal (∫ y : F i, phi i n y) ^ c i := fun n => by
    by_cases hpos_all : ∀ i, 0 < ∫ y : F i, phi i n y
    · exact brascamp_lieb_geometric_of_continuous_hasCompactSupport h (fun i => hphi_cont i n)
        (fun i => hphi_supp i n) (fun i => hphi_nn i n) hpos_all
    · push Not at hpos_all
      obtain ⟨i₀, hi₀⟩ := hpos_all
      have h0 : ∫ y : F i₀, phi i₀ n y = 0 :=
        le_antisymm hi₀ (integral_nonneg (hphi_nn i₀ n))
      have hae0 : phi i₀ n =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (hphi_nn i₀ n) (hphi_int i₀ n)).mp h0
      have hE_null : volume (B i₀ ⁻¹' {y : F i₀ | phi i₀ n y ≠ 0}) = 0 :=
        h.measure_preimage_null i₀ (ae_iff.mp hae0)
      have hprod_ae :
          (fun x : E => ∏ i, ENNReal.ofReal (phi i n (B i x)) ^ c i) =ᵐ[volume] fun _ => 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx => ?_) hE_null
        simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
        intro hfx0
        apply hx
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by rw [hfx0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (h.weight_pos i₀)])
      rw [lintegral_congr_ae hprod_ae, lintegral_zero]
      exact zero_le
  have hae_E : ∀ᵐ x : E, ∀ i : ι,
      Tendsto (fun n => ENNReal.ofReal (phi i n (B i x)) ^ c i) atTop
        (𝓝 (((I i)⁻¹ * f i (B i x)) ^ c i)) ∧
      ((I i)⁻¹ * f i (B i x)) ^ c i ≠ ⊤ := by
    rw [ae_all_iff]
    intro i
    have hE1 := h.measure_preimage_null i (ae_iff.mp (hae_conv i))
    have hE2 := h.measure_preimage_null i (ae_iff.mp (hg_ofReal i))
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hE1 hE2)
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hnot
    apply hx
    rw [← hnot.2]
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
      have h1 : (1 : ℝ≥0∞) = ∏ _i : ι, (1 : ℝ≥0∞) ^ c _i := by simp
      rw [h1]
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
      ∏ i, f i (B i x) ^ c i =
        (∏ i, I i ^ c i) * ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i := fun x => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (h.weight_pos i).le, ← mul_assoc,
      ENNReal.mul_inv_cancel (hzero i) (htop i), one_mul]
  simp_rw [hunscale]
  have hmeas_un : Measurable (fun x : E => ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i) :=
    Finset.measurable_fun_prod Finset.univ fun i _ =>
      (((hf i).comp (B i).continuous_of_finiteDimensional.measurable).const_mul _).pow_const _
  rw [lintegral_const_mul _ hmeas_un]
  calc
    (∏ i, I i ^ c i) * ∫⁻ x : E, ∏ i, ((I i)⁻¹ * f i (B i x)) ^ c i
        ≤ (∏ i, I i ^ c i) * 1 := by gcongr
    _ = ∏ i, I i ^ c i := mul_one _

end GeometricBrascampLiebProof

end

end ConvexGeom
