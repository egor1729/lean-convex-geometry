/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Util

/-! Checks for `ConvexGeom.Util`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Adjoint determinant and orthogonal splitting helpers (`Util.LinearAlgebra`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f :=
  det_adjoint_eq_det f

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x‖ ^ 2 = (orthoSplitProd hu x).1 ^ 2 + ‖(orthoSplitProd hu x).2‖ ^ 2 ∧
      MeasurePreserving (orthoSplitProd hu) (volume : Measure E)
        (volume : Measure (ℝ × orthoHyperplane u)) :=
  ⟨orthoSplitProd_norm_sq hu x, measurePreserving_orthoSplitProd hu⟩

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ℝ} {c : ℝ} {k : ℕ} (hk : k ≠ 0) (h0 : P 0 = 0)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ u : E, P (r • u) = r ^ k * P u)
    (hunit : ∀ {u : E}, ‖u‖ = 1 → P u = c) (v : E) :
    P v = ‖v‖ ^ k * c :=
  eq_of_unit_of_homog hk h0 hsmul hunit v

/-- Additive Haar scalar factor, orthonormal transfer, product measure, Beta, and 1D integral
helpers (`Util.Measure`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (volume : Measure E) :=
  addHaar_eq_smul_volume μ

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (orthonormalBasisPiMeasEquiv b)
      (volume : Measure (Fin d → ℝ)) (volume : Measure E) :=
  measurePreserving_orthonormalBasisPiMeasEquiv b

example {α : Type*} [MeasurableSpace α] {k : ℕ} (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
    {f : Fin k → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ s : Fin k → α, ∏ i : Fin k, f i (s i) ∂Measure.pi μ =
      ∏ i : Fin k, ∫⁻ x : α, f i x ∂μ i :=
  lintegral_pi_prod_fin μ hf

example {α : Type*} [MeasurableSpace α] (k : ℕ) (c : ℝ≥0∞) (μ : Measure α) [IsFiniteMeasure μ]
    (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin k => c • μ) = c ^ k • Measure.pi (fun _ : Fin k => μ) :=
  measure_pi_smul_fin k c μ hc

example {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) :=
  lintegral_Ioo_rpow_mul_one_sub_rpow hα hβ

example {a b : ℝ} {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_zero : ∀ t, t ∉ Icc a b → f t = 0) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * f t) volume ∧
      ∫ t, f t = (∫ t in Iio (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t :=
  ⟨integrable_pow_mul_of_eq_zero_outside_Icc hf_int hf_zero k,
    integral_Iio_zero_add_Ioi_zero hf_int⟩

end ConvexGeomChecks
