/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Beta

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Measure Theory and Integration Utilities

Foundational, Mathlib-adjacent helpers for Haar measures, product measures on `Fin k → α`,
orthonormal-basis coordinate transfers `(Fin d → ℝ) ≃ᵐ E`, Beta integrals, and 1D real integrals.
This module depends only on Mathlib (never on other `ConvexGeom` modules) so every layer of the
library can import it without cycle risk.

## Main definitions

* `ConvexGeom.orthonormalBasisPiMeasEquiv`: volume-preserving measurable equivalence
  `(Fin d → ℝ) ≃ᵐ E` induced by an orthonormal basis `b : OrthonormalBasis (Fin d) ℝ E`.

## Main statements

* `ConvexGeom.addHaar_eq_smul_addHaar`, `ConvexGeom.addHaar_eq_smul_volume`:
  explicit positive finite scalar factor between any two additive Haar measures.
* `ConvexGeom.measurePreserving_orthonormalBasisPiMeasEquiv`,
  `ConvexGeom.orthonormalBasisPiMeasEquiv_add`, `ConvexGeom.orthonormalBasisPiMeasEquiv_smul`,
  `ConvexGeom.orthonormalBasisPiMeasEquiv_norm_sq`: coordinate transfer `(Fin d → ℝ) ≃ᵐ E`.
* `ConvexGeom.lintegral_pi_prod_fin`, `ConvexGeom.measure_pi_smul_fin`:
  product-measure lintegral factorization and scalar multiplication on `Fin k → α`.
* `ConvexGeom.lintegral_Ioo_rpow_mul_one_sub_rpow`: Beta integral on `(0, 1)` in `ℝ≥0∞`.
* `ConvexGeom.integrable_continuous_mul_of_eq_zero_outside_Icc`,
  `ConvexGeom.integrable_pow_mul_of_eq_zero_outside_Icc`,
  `ConvexGeom.integral_Iio_zero_add_Ioi_zero`: 1D compact-support moment integrability and
  half-line splitting.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 1. Additive Haar Measure Scalar Comparison -/

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any two additive Haar measures `μ, ν` on a finite-dimensional real normed space satisfy
`μ = c • ν` for a strictly positive finite scalar `c : ℝ≥0∞`. -/
lemma addHaar_eq_smul_addHaar (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν := by
  let c : ℝ≥0∞ := (Measure.addHaarScalarFactor μ ν : ℝ≥0∞)
  have hμ : μ = c • ν := by
    have h := Measure.isAddLeftInvariant_eq_smul μ ν
    ext s _
    rw [congrArg (fun m : Measure E => m s) h, smul_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul]
  have hc0 : c ≠ 0 := by
    intro h0
    have hpos : 0 < μ (ball (0 : E) 1) :=
      isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩
    rw [hμ, h0, zero_smul] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨c, hc0, ENNReal.coe_ne_top, hμ⟩

/-- Every additive Haar measure on a finite-dimensional real inner product space is a positive
finite scalar multiple of canonical Lebesgue `volume`. -/
lemma addHaar_eq_smul_volume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (volume : Measure F) :=
  addHaar_eq_smul_addHaar μ volume

end AddHaar

/-! ### 2. Orthonormal-Basis Coordinate Transfer `(Fin d → ℝ) ≃ᵐ E` -/

section OrthonormalTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume-preserving measurable equivalence `(Fin d → ℝ) ≃ᵐ E` induced by an orthonormal basis
`b : OrthonormalBasis (Fin d) ℝ E`. -/
noncomputable def orthonormalBasisPiMeasEquiv {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) : (Fin d → ℝ) ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toMeasurableEquiv

lemma orthonormalBasisPiMeasEquiv_apply {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) :
    orthonormalBasisPiMeasEquiv b x = b.repr.symm (WithLp.toLp 2 x) := by rfl

lemma orthonormalBasisPiMeasEquiv_add {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (x y : Fin d → ℝ) :
    orthonormalBasisPiMeasEquiv b (x + y) =
      orthonormalBasisPiMeasEquiv b x + orthonormalBasisPiMeasEquiv b y := by
  simp only [orthonormalBasisPiMeasEquiv_apply, WithLp.toLp_add, map_add]

lemma orthonormalBasisPiMeasEquiv_smul {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (c : ℝ) (x : Fin d → ℝ) :
    orthonormalBasisPiMeasEquiv b (c • x) = c • orthonormalBasisPiMeasEquiv b x := by
  simp only [orthonormalBasisPiMeasEquiv_apply, WithLp.toLp_smul, map_smul]

lemma orthonormalBasisPiMeasEquiv_norm_sq {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) :
    ‖orthonormalBasisPiMeasEquiv b x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [orthonormalBasisPiMeasEquiv_apply, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma measurePreserving_orthonormalBasisPiMeasEquiv [FiniteDimensional ℝ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (orthonormalBasisPiMeasEquiv b)
      (volume : Measure (Fin d → ℝ)) (volume : Measure E) :=
  (PiLp.volume_preserving_toLp (Fin d)).trans b.repr.symm.measurePreserving

end OrthonormalTransfer

/-! ### 3. Product-Measure Helpers on `Fin k → α` -/

section ProductMeasure

/-- Product of measurable `ℝ≥0∞`-valued functions integrates to the product of integrals under
`Measure.pi` on `Fin k → α`. -/
theorem lintegral_pi_prod_fin {α : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
      {f : Fin k → α → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      ∫⁻ s : Fin k → α, ∏ i : Fin k, f i (s i) ∂Measure.pi μ =
        ∏ i : Fin k, ∫⁻ x : α, f i x ∂μ i
  | 0, μ, _, f, _ => by
      simp [lintegral_const]
  | k + 1, μ, _, f, hf => by
      have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k + 1) => α) μ 0
      let g : α × (Fin k → α) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)
      have heq : ∫⁻ s : Fin (k + 1) → α, ∏ i : Fin (k + 1), f i (s i) ∂Measure.pi μ =
          ∫⁻ s : Fin (k + 1) → α,
            g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0) s) ∂Measure.pi μ :=
        lintegral_congr fun s => by
          simp [g, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      rw [heq, hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding]
      dsimp only [g]
      have hmeas_tail : Measurable (fun y : Fin k → α => ∏ j : Fin k, f j.succ (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
      have hmeas_p : Measurable (fun p : α × (Fin k → α) =>
          f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul (hmeas_tail.comp measurable_snd)
      rw [lintegral_prod _ hmeas_p.aemeasurable]
      simp_rw [lintegral_const_mul _ hmeas_tail]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
      congr 1
      have hsucc : (fun j : Fin k => μ ((0 : Fin (k + 1)).succAbove j)) =
          (fun j : Fin k => μ j.succ) := funext fun j => by rw [Fin.succAbove_zero]
      rw [hsucc]
      exact lintegral_pi_prod_fin (fun j => μ j.succ) (fun j => hf j.succ)

/-- Scaling each factor of a finite product measure `Measure.pi` on `Fin k → α` by `c < ∞` scales
the product measure by `c ^ k`. -/
lemma measure_pi_smul_fin {α : Type*} [MeasurableSpace α] (k : ℕ) (c : ℝ≥0∞)
    (μ : Measure α) [IsFiniteMeasure μ] (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin k => c • μ) = c ^ k • Measure.pi (fun _ : Fin k => μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  have hprod : ∏ i : Fin k, (c • μ) (s i) = ∏ i : Fin k, (c * μ (s i)) :=
    Finset.prod_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ProductMeasure

/-! ### 4. Beta Integral on `(0, 1)` -/

section BetaIntegral

/-- Beta integral on `(0, 1)` in `ℝ≥0∞` via Mathlib's `ProbabilityTheory.lintegral_betaPDF_eq_one`.
-/
lemma lintegral_Ioo_rpow_mul_one_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have hb_pos : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  have hfactor :
      ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
        ENNReal.ofReal (1 / ProbabilityTheory.beta α β * t ^ (α - 1) * (1 - t) ^ (β - 1)) =
          ENNReal.ofReal (1 / ProbabilityTheory.beta α β) *
            ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) := fun t _ => by
    rw [mul_assoc, ENNReal.ofReal_mul (one_div_nonneg.mpr hb_pos.le)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfactor,
    lintegral_const_mul _ (by fun_prop)] at h1
  have hmul := congrArg (ENNReal.ofReal (ProbabilityTheory.beta α β) * ·) h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul hb_pos.le, mul_one_div_cancel hb_pos.ne',
    ENNReal.ofReal_one, one_mul, mul_one] at hmul
  exact hmul

end BetaIntegral

/-! ### 5. One-Dimensional Real Integration Helpers -/

section OneDimIntegral

/-- Multiplying an integrable function `f : ℝ → ℝ` supported inside `Icc a b` by any continuous
function `φ : ℝ → ℝ` preserves integrability. -/
lemma integrable_continuous_mul_of_eq_zero_outside_Icc {a b : ℝ} {f φ : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0)
    (hφ : Continuous φ) :
    Integrable (fun t : ℝ => φ t * f t) volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  refine (hf_int.norm.const_mul (max C 0)).mono'
    (hφ.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc a b
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left C 0)) (norm_nonneg _)
  · simp [hf_zero t ht]

/-- Polynomial moments `t ↦ t ^ k * f t` of an integrable function supported inside `Icc a b` are
integrable. -/
lemma integrable_pow_mul_of_eq_zero_outside_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_zero : ∀ t, t ∉ Icc a b → f t = 0) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * f t) volume :=
  integrable_continuous_mul_of_eq_zero_outside_Icc hf_int hf_zero (continuous_pow k)

/-- Splitting an integral over `ℝ` into the negative and positive open half-lines `Iio 0` and
`Ioi 0`. -/
lemma integral_Iio_zero_add_Ioi_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ : ℝ → F} (hϕ : Integrable ϕ volume) :
    ∫ t, ϕ t = (∫ t in Iio (0 : ℝ), ϕ t) + ∫ t in Ioi (0 : ℝ), ϕ t := by
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext t; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
    rw [hunion, ae_eq_set]
    refine ⟨measure_mono_null (by simp) measure_empty, ?_⟩
    have hdiff : (univ : Set ℝ) \ ({0} : Set ℝ)ᶜ = {0} := by ext t; simp
    rw [hdiff, Real.volume_singleton]
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_gt ht2 ht1
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioi hϕ.integrableOn hϕ.integrableOn]

end OneDimIntegral

end

end ConvexGeom
