/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexAnalysis

/-!
# The uniform measure on a full-dimensional simplex in any finite-dimensional space

`ConvexGeom.setAverage_convexHull_simplex_eq_integral_stdSimplexProb` identifies the uniform
measure on a nondegenerate simplex in `Fin d → ℝ` with the pushforward of `stdSimplexProb d`
under `simplexBaryMap`. This file proves the same for a simplex in any finite-dimensional real
normed space with any additive Haar measure, in `ℝ≥0∞`-integral form and for every integrand.
A typical use is a facet of a polytope, parametrized by Lebesgue measure on the hyperplane
`(ℝ ∙ ξ)ᗮ`.

## Main declarations

* `ConvexGeom.lintegral_convexHull_simplex_eq_mul_lintegral_stdSimplexProb`:
  `∫_{conv v} g dμ = μ(conv v) · E g(Σ Λ_i v_i)`, `Λ ∼ stdSimplexProb m`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace ConvexGeom

public section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Uniform measure on a simplex**: for `v_0, …, v_m` in an `m`-dimensional real normed space
whose edges `v_{j+1} − v_0` are linearly independent, an additive Haar measure `μ` and any
`g ≥ 0`, `μ(conv v) · ∫ g(simplexBaryMap v y) d(stdSimplexProb m)(y) = ∫_{conv v} g dμ`. -/
theorem lintegral_convexHull_simplex_eq_mul_lintegral_stdSimplexProb
    (μ : Measure F) [μ.IsAddHaarMeasure] {m : ℕ} (hm : Module.finrank ℝ F = m)
    {v : Fin (m + 1) → F} (hv : LinearIndependent ℝ fun j : Fin m => v j.succ - v 0)
    (g : F → ℝ≥0∞) :
    μ (convexHull ℝ (range v)) * ∫⁻ y, g (simplexBaryMap v y) ∂(stdSimplexProb m) =
      ∫⁻ x in convexHull ℝ (range v), g x ∂μ := by
  -- the edge map is a linear equivalence `(Fin m → ℝ) ≃ F`
  let L : (Fin m → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ fun j : Fin m => v j.succ - v 0
  have hinj : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hm])).mp hinj
  let e : (Fin m → ℝ) ≃L[ℝ] F := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  -- the barycentric map is `y ↦ v 0 + e y`
  let T : (Fin m → ℝ) ≃ₜ F := e.toHomeomorph.trans (Homeomorph.addLeft (v 0))
  have hT : ∀ y, T y = simplexBaryMap v y := fun y => by
    rw [simplexBaryMap_eq_vadd]
    change v 0 + L y = _
    simp [L, Fintype.linearCombination_apply]
  let Tm : (Fin m → ℝ) ≃ᵐ F := T.toMeasurableEquiv
  -- `T` pushes Lebesgue measure to a multiple of `μ`
  have hmap : volume.map Tm = volume.map (e : (Fin m → ℝ) → F) := by
    have hm' : volume.map Tm = (volume.map (e : (Fin m → ℝ) → F)).map (v 0 + ·) := by
      rw [Measure.map_map (measurable_const_add _) e.continuous.measurable]
      rfl
    rw [hm', map_add_left_eq_self]
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, volume.map Tm = c • μ :=
    ⟨_, hmap.trans (Measure.isAddLeftInvariant_eq_smul (volume.map (e : (Fin m → ℝ) → F)) μ)⟩
  have himg : Tm '' solidSimplex m = convexHull ℝ (range v) := by
    rw [← image_solidSimplex_simplexBaryMap]
    exact image_congr fun y _ => hT y
  have hpre : Tm ⁻¹' convexHull ℝ (range v) = solidSimplex m := by
    rw [← himg, Tm.preimage_image]
  have hC : MeasurableSet (convexHull ℝ (range v)) :=
    ((finite_range v).isCompact_convexHull ℝ).isClosed.measurableSet
  -- `c μ(C) = vol(solid)` and `∫_{solid} g ∘ T = c ∫_C g dμ`
  have hvolC : c * μ (convexHull ℝ (range v)) = volume (solidSimplex m) := by
    rw [← smul_eq_mul, ← smul_apply, ← hc, Tm.map_apply, hpre]
  have hint : ∫⁻ y in solidSimplex m, g (simplexBaryMap v y) =
      c * ∫⁻ x in convexHull ℝ (range v), g x ∂μ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul, ← hc,
      Tm.restrict_map, hpre, lintegral_map_equiv]
    exact setLIntegral_congr_fun (measurableSet_solidSimplex m) fun y _ => by
      rw [← hT y]; rfl
  have hfact : (m.factorial : ℝ≥0∞) * volume (solidSimplex m) = 1 := by
    have := (instIsProbabilityMeasure_stdSimplexProb m).measure_univ
    rwa [stdSimplexProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at this
  rw [stdSimplexProb, lintegral_smul_measure, hint, smul_eq_mul]
  calc μ (convexHull ℝ (range v)) * (m.factorial * (c * ∫⁻ x in convexHull ℝ (range v), g x ∂μ))
      = (m.factorial * (c * μ (convexHull ℝ (range v)))) *
          ∫⁻ x in convexHull ℝ (range v), g x ∂μ := by ring
    _ = ∫⁻ x in convexHull ℝ (range v), g x ∂μ := by rw [hvolC, hfact, one_mul]

end

end ConvexGeom
