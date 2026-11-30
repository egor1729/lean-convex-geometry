/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Orthogonal linear combinations of Gaussian vectors

Two orthogonal coefficient vectors give independent linear combinations of i.i.d. standard
Gaussian vectors. The marginal scales are the Euclidean lengths of the coefficient vectors.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ConvexGeom

public section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Linear combination of the entries of a finite family with fixed real coefficients. -/
noncomputable def linearCombinationCLM [NormedSpace ℝ E] (a : ι → ℝ) : (ι → E) →L[ℝ] E :=
  ∑ i, a i • ContinuousLinearMap.proj i

@[simp]
theorem linearCombinationCLM_apply [NormedSpace ℝ E] (a : ι → ℝ) (g : ι → E) :
    linearCombinationCLM a g = ∑ i, a i • g i := by simp [linearCombinationCLM]

/-- The linear map with columns `g` in the standard Euclidean basis. -/
@[expose]
def gaussianLinearMap [NormedSpace ℝ E] (g : ι → E) : EuclideanSpace ℝ ι →ₗ[ℝ] E where
  toFun z := ∑ i, WithLp.ofLp z i • g i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [smul_smul, Finset.smul_sum]

@[simp]
theorem gaussianLinearMap_apply [NormedSpace ℝ E] (g : ι → E) (z : EuclideanSpace ℝ ι) :
    gaussianLinearMap g z = ∑ i, WithLp.ofLp z i • g i := rfl

variable [InnerProductSpace ℝ E]

private theorem norm_sq_sum_smul_dual [CompleteSpace E] {a b : ι → ℝ} {r s : ℝ}
    (ha : ∑ i, a i ^ 2 = r ^ 2) (hb : ∑ i, b i ^ 2 = s ^ 2)
    (hab : ∑ i, a i * b i = 0) (P Q : StrongDual ℝ E) :
    ∑ i, ‖a i • P + b i • Q‖ ^ 2 = ‖r • P‖ ^ 2 + ‖s • Q‖ ^ 2 := by
  let U := (toDual ℝ E).symm
  have hterm (i : ι) :
      ‖a i • P + b i • Q‖ ^ 2 = a i ^ 2 * ‖U P‖ ^ 2 +
        a i * b i * (2 * ⟪U P, U Q⟫) + b i ^ 2 * ‖U Q‖ ^ 2 := by
    rw [← U.norm_map (a i • P + b i • Q), map_add, map_smul, map_smul, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ha, hb, hab]
  simp only [U.norm_map, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, zero_mul, add_zero]

/-- The joint law of two orthogonal linear combinations of independent standard Gaussian
vectors is the product of the Gaussians with the corresponding marginal scales. -/
theorem measurePreserving_pair_linearComb_stdGaussian [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {a b : ι → ℝ} {r s : ℝ}
    (ha : ∑ i, a i ^ 2 = r ^ 2) (hb : ∑ i, b i ^ 2 = s ^ 2)
    (hab : ∑ i, a i * b i = 0) :
    MeasurePreserving (fun g : ι → E => (∑ i, a i • g i, ∑ i, b i • g i))
      (Measure.pi (fun _ : ι => stdGaussian E))
      (((stdGaussian E).map (fun z : E => r • z)).prod
        ((stdGaussian E).map (fun z : E => s • z))) := by
  classical
  let F : (ι → E) →L[ℝ] E × E := (linearCombinationCLM a).prod (linearCombinationCLM b)
  let R : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  let S : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have hfun : ⇑F = fun g => (∑ i, a i • g i, ∑ i, b i • g i) := by
    ext g <;> simp [F]
  rw [← hfun]
  refine ⟨F.continuous.measurable, ?_⟩
  change (Measure.pi (fun _ : ι => stdGaussian E)).map F =
    ((stdGaussian E).map R).prod ((stdGaussian E).map S)
  apply Measure.ext_of_charFunDual
  ext L
  let P := L.comp (ContinuousLinearMap.inl ℝ E E)
  let Q := L.comp (ContinuousLinearMap.inr ℝ E E)
  have hcomp (i : ι) :
      (L.comp F).comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) i) =
        a i • P + b i • Q := by
    ext1 z
    simp only [ContinuousLinearMap.comp_apply, F, ContinuousLinearMap.prod_apply,
      linearCombinationCLM_apply, ContinuousLinearMap.single_apply]
    simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [show (a i • z, b i • z) = a i • (z, 0) + b i • (0, z) by simp,
      map_add, map_smul, map_smul]
    simp [P, Q, smul_eq_mul]
  have hR : P.comp R = r • P := by ext z; simp [R, smul_eq_mul]
  have hS : Q.comp S = s • Q := by ext z; simp [S, smul_eq_mul]
  rw [charFunDual_map, charFunDual_pi, charFunDual_prod]
  change _ = charFunDual ((stdGaussian E).map R) P * charFunDual ((stdGaussian E).map S) Q
  simp_rw [charFunDual_map, hR, hS, hcomp, charFunDual_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hnorm := norm_sq_sum_smul_dual ha hb hab P Q
  exact_mod_cast (show ∑ i, -‖a i • P + b i • Q‖ ^ 2 / 2 =
      -‖r • P‖ ^ 2 / 2 + -‖s • Q‖ ^ 2 / 2 by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hnorm]
    ring)

/-- A linear combination of independent standard Gaussian vectors with a unit coefficient
vector has standard Gaussian law. -/
theorem measurePreserving_linearComb_stdGaussian [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {z : ι → ℝ} (hz : ∑ i, z i ^ 2 = 1) :
    MeasurePreserving (fun g : ι → E => ∑ i, z i • g i)
      (Measure.pi (fun _ : ι => stdGaussian E)) (stdGaussian E) := by
  let γ := stdGaussian E
  let ν := γ.map (fun _ : E => (0 : E))
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ := γ) aemeasurable_const).2 inferInstance
  have h := measurePreserving_pair_linearComb_stdGaussian (E := E) (a := z) (b := 0)
    (r := 1) (s := 0) (by simpa) (by simp) (by simp)
  have hfst : MeasurePreserving (Prod.fst : E × E → E) (γ.prod ν) γ := measurePreserving_fst
  have h' : MeasurePreserving (fun g : ι → E => (∑ i, z i • g i, 0))
      (Measure.pi (fun _ : ι => γ)) (γ.prod ν) := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, one_smul, Measure.map_id', γ, ν]
      using h
  exact hfst.comp h'

theorem measurePreserving_gaussianLinearMap_apply [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {z : EuclideanSpace ℝ ι} (hz : ‖z‖ = 1) :
    MeasurePreserving (fun g : ι → E => gaussianLinearMap g z)
      (Measure.pi (fun _ : ι => stdGaussian E)) (stdGaussian E) :=
  measurePreserving_linearComb_stdGaussian (by rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow])

end

end ConvexGeom
