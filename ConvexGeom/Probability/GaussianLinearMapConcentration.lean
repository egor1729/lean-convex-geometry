/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.Chaining
public import ConvexGeom.Probability.GaussianConcentration

/-!
# Concentration under Gaussian linear maps

For equally long vectors `x` and `y`, the midpoint and half-difference of their Gaussian
images are independent. Conditional on the midpoint, the increment of a Lipschitz function
is an odd Lipschitz function of the half-difference. Chaining these increment bounds gives a
uniform deviation bound on the unit sphere.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace ConvexGeom

public section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem gaussian_mean_eq_zero_of_odd {h : E → ℝ} (hodd : ∀ x, h (-x) = -h x) :
    ∫ x, h x ∂stdGaussian E = 0 := by
  let U := LinearIsometryEquiv.neg ℝ (E := E)
  have hI := (measurePreserving_linearIsometryEquiv_stdGaussian U).integral_comp
    U.toHomeomorph.measurableEmbedding h
  change (∫ x, h (-x) ∂stdGaussian E) = _ at hI
  simp_rw [hodd, integral_neg] at hI
  linarith

/-- Increments of a Lipschitz function of Gaussian linear images have sub-Gaussian tails
at the scale of the distance between the two inputs, provided the inputs have equal length. -/
theorem gaussianLinearMap_increment_tail {L : ℝ≥0} (hL : 0 < L)
    {f : E → ℝ} (hf : LipschitzWith L f) {x y : EuclideanSpace ℝ ι} (hxy : ‖x‖ = ‖y‖)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : ι => stdGaussian E)
        {g | (L : ℝ) * t * dist x y < |f (gaussianLinearMap g x) - f (gaussianLinearMap g y)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 2)) := by
  by_cases heq : x = y
  · subst y
    simp
  let a : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • (x + y)
  let b : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • (x - y)
  let γ := stdGaussian E
  have hab : ∑ i, a.ofLp i * b.ofLp i = 0 := by
    have ho : ⟪a, b⟫ = 0 := by
      dsimp only [a, b]
      rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_comm y x, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hxy]
      ring
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using ho
  have ha : a + b = x := by dsimp only [a, b]; module
  have hb : a - b = y := by dsimp only [a, b]; module
  have hbnorm : ‖b‖ = dist x y / 2 := by
    rw [dist_eq_norm]
    simp [b, norm_smul]
    ring
  let B : ℝ≥0 := 2 * ‖b‖₊ * L
  have hB : 0 < B := by
    have hdist : 0 < dist x y := dist_pos.mpr heq
    have hnb : (0 : ℝ) < ‖b‖ := by rw [hbnorm]; positivity
    exact mul_pos (mul_pos two_pos hnb) hL
  have hscale : (L : ℝ) * t * dist x y = (B : ℝ) * t := by
    simp only [B, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, hbnorm]
    ring
  let C : Set (E × E) := {p | (B : ℝ) * t < |f (p.1 + p.2) - f (p.1 - p.2)|}
  have hC : MeasurableSet C := by
    exact (isOpen_lt continuous_const
      ((hf.continuous.comp (continuous_fst.add continuous_snd)).sub
        (hf.continuous.comp (continuous_fst.sub continuous_snd))).abs).measurableSet
  let A : (ι → E) → E × E := fun g => (gaussianLinearMap g a, gaussianLinearMap g b)
  have hmp : MeasurePreserving A (Measure.pi (fun _ : ι => γ))
      ((γ.map (fun z : E => ‖a‖ • z)).prod (γ.map (fun z : E => ‖b‖ • z))) :=
    measurePreserving_pair_linearComb_stdGaussian
      (EuclideanSpace.real_norm_sq_eq a).symm (EuclideanSpace.real_norm_sq_eq b).symm hab
  have hpre : {g : ι → E | (L : ℝ) * t * dist x y <
        |f (gaussianLinearMap g x) - f (gaussianLinearMap g y)|} = A ⁻¹' C := by
    ext g
    change (L : ℝ) * t * dist x y < |f (gaussianLinearMap g x) - f (gaussianLinearMap g y)| ↔
      (B : ℝ) * t <
      |f (gaussianLinearMap g a + gaussianLinearMap g b) -
        f (gaussianLinearMap g a - gaussianLinearMap g b)|
    rw [← map_add, ← map_sub, ha, hb, hscale]
  let D : E × E → E × E := Prod.map (fun z : E => ‖a‖ • z) (fun z : E => ‖b‖ • z)
  have hD : Measurable D := by fun_prop
  have hmap : (γ.map (fun z : E => ‖a‖ • z)).prod (γ.map (fun z : E => ‖b‖ • z)) =
      (γ.prod γ).map D := Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  rw [hpre, hmp.measure_preimage hC.nullMeasurableSet, hmap, Measure.map_apply hD hC,
    Measure.prod_apply (hD hC)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 2))) ?_).trans_eq
    (by simp [γ])
  intro v
  let h : E → ℝ := fun z => f (‖a‖ • v + ‖b‖ • z) - f (‖a‖ • v - ‖b‖ • z)
  have hLip₁ : LipschitzWith ‖b‖₊ (fun z : E => ‖a‖ • v + ‖b‖ • z) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), dist_eq_norm, coe_nnNorm]
  have hLip₂ : LipschitzWith ‖b‖₊ (fun z : E => ‖a‖ • v - ‖b‖ • z) := by
    simpa only [LinearIsometryEquiv.coe_neg, smul_neg, sub_eq_add_neg, Function.comp_def, mul_one]
      using hLip₁.comp (LinearIsometryEquiv.neg ℝ (E := E)).isometry.lipschitzWith
  have hh : LipschitzWith B h := by
    rw [show B = L * ‖b‖₊ + L * ‖b‖₊ by dsimp [B]; ring]
    exact (hf.comp hLip₁).sub (hf.comp hLip₂)
  have hzero := gaussian_mean_eq_zero_of_odd (h := h) fun z => by simp [h, sub_eq_add_neg]
  have htail := gaussian_lipschitz_concentration_mean hB hh (mul_nonneg B.coe_nonneg ht)
  have hbpos : 0 < (B : ℝ) := hB
  have hexp : -(((B : ℝ) * t) ^ 2) / (2 * (B : ℝ) ^ 2) = -(t ^ 2) / 2 := by
    field_simp [hbpos.ne']
  rw [hzero, hexp] at htail
  exact (measure_mono fun z hz => show _ ≤ |h z - 0| by
    simpa [h] using (show (B : ℝ) * t < |h z| from hz).le).trans htail

/-- Uniform Gaussian deviation of a Lipschitz function on the image of a Euclidean sphere. -/
theorem gaussianLinearMap_uniform_tail {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ}
    (hf : LipschitzWith L f) {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi (fun _ : Fin k => stdGaussian E))
        {g | ∃ z : EuclideanSpace ℝ (Fin k), ‖z‖ = 1 ∧
          (15 / 4) * (L : ℝ) * Real.sqrt ((k : ℝ) + s) <
            |f (gaussianLinearMap g z) - ∫ x, f x ∂stdGaussian E|} ≤
      (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-s)) := by
  let X := EuclideanSpace ℝ (Fin k)
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (M := X)
    (by simpa [X] using hk)
  let μ := Measure.pi (fun _ : Fin k => stdGaussian E)
  let S := sphere (0 : X) 1
  let M := ∫ x, f x ∂stdGaussian E
  have hpoint (z : X) (hz : z ∈ S) (t : ℝ) (ht : 0 ≤ t) :
      μ {g | (L : ℝ) * t < |f (gaussianLinearMap g z) - M|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 2)) := by
    have hmp := measurePreserving_gaussianLinearMap_apply (E := E)
      (mem_sphere_zero_iff_norm.mp hz)
    let B : Set E := {x | (L : ℝ) * t < |f x - M|}
    have hm : MeasurableSet B :=
      (isOpen_lt continuous_const (hf.continuous.sub continuous_const).abs).measurableSet
    change μ ((fun g => gaussianLinearMap g z) ⁻¹' B) ≤ _
    rw [hmp.measure_preimage hm.nullMeasurableSet]
    have h := gaussian_lipschitz_concentration_mean hL hf (mul_nonneg L.coe_nonneg ht)
    have hL₀ : (0 : ℝ) < L := hL
    have heq : -(((L : ℝ) * t) ^ 2) / (2 * (L : ℝ) ^ 2) = -(t ^ 2) / 2 := by
      field_simp [hL₀.ne']
    rw [heq] at h
    exact (measure_mono fun x hx => (show _ < |f x - M| from hx).le).trans h
  let b := (5 / 7 : ℝ) * (L : ℝ)
  have hdecay (t : ℝ) : ENNReal.ofReal (2 * Real.exp (-(((5 / 7 : ℝ) * t) ^ 2) / 2)) ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / 4)) := by
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    nlinarith [sq_nonneg t]
  have h := measure_exists_abs_sub_gt_of_subgaussian_increments μ (volume : Measure X)
    (A := S) sphere_subset_closedBall
    (F := fun g z => f (gaussianLinearMap g z))
    (fun g => hf.continuous.comp (gaussianLinearMap g).continuous_of_finiteDimensional)
    (b := b) (by positivity)
    (fun z hz t ht => by
      have h := hpoint z hz ((5 / 7) * t) (by positivity)
      simpa only [b, mul_left_comm (L : ℝ), mul_assoc] using h.trans (hdecay t))
    (fun x hx y hy t ht => by
      have h := gaussianLinearMap_increment_tail hL hf (t := (5 / 7) * t)
        ((mem_sphere_zero_iff_norm.mp hx).trans (mem_sphere_zero_iff_norm.mp hy).symm)
        (by positivity)
      simpa only [b, mul_left_comm (L : ℝ), mul_assoc] using h.trans (hdecay t)) hs
  have hb : (21 / 4 : ℝ) * b = (15 / 4) * (L : ℝ) := by dsimp only [b]; ring
  simpa [μ, S, M, X, mem_sphere_zero_iff_norm, finrank_euclideanSpace_fin, hb] using h

end

end ConvexGeom
