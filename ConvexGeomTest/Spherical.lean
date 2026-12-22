/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Spherical

/-! Checks for `ConvexGeom.Spherical`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Metric ProbabilityTheory
open scoped ENNReal

/-- Haar-rescaling invariance of `sphereProb`. -/
example : sphereProb ((2 : ℝ≥0∞) • (volume : Measure ℝ)) = sphereProb volume :=
  sphereProb_smul volume (by norm_num) (by norm_num)

/-- Mean breadth equals `2 * meanWidth` on `bodyClosedBall 0 3`. -/
example :
    ∫ u : sphere (0 : ℝ) 1, width (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)) u.val
      ∂(sphereProb (volume : Measure ℝ)) = 6 := by
  rw [integral_width_eq_two_mul_meanWidth, meanWidth_bodyClosedBall]
  norm_num

/-- Uniqueness of the `O(E)`-invariant Borel probability measure on `Metric.sphere 0 1`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν = ν) :
    ν = sphereProb (volume : Measure E) :=
  eq_sphereProb_of_isOrthogonalInvariant ν hinv

/-- Normalized `(d - 1)`-dimensional Euclidean Hausdorff measure on `S^{d-1}` equals
`sphereProb volume`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ((μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) =
    sphereProb (volume : Measure E) :=
  normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb

/-- Ball's exponential spherical cap bound and small-cap bound (`Caps`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {h : ℝ} (hh0 : 1 / 2 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
        (1 - h ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) ∧
      (sphereProb (volume : Measure E)).real (sphereCap e h) ≤
        Real.exp (-(Module.finrank ℝ E : ℝ) * h ^ 2 / 2) :=
  ⟨sphereProb_sphereCap_le_rpow hd he hh0 hh1,
    sphereProb_sphereCap_le_exp he (by linarith) hh1⟩

/-- Gaussian radial symmetric-difference comparison and hyperplane cone volume (`FacetCone`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {R : ℝ} (hR : 0 < R) :
    (stdGaussian E).real (symmDiff (K : Set E) (closedBall (0 : E) R)) ≤
      ((stdGaussian E).real (closedBall (0 : E) R) / volume.real (closedBall (0 : E) R)) *
        volume.real (symmDiff (K : Set E) (closedBall (0 : E) R)) :=
  stdGaussian_symmDiff_closedBall_le K h0 hR

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀) :
    volume (hyperplaneCone ξ p F₀) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) * volume F₀ :=
  volume_hyperplaneCone hξ hp hF₀

/-- Miles's second moment of a random spherical simplex (`Moments`). -/
example {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := Measure.pi (fun _ : Fin (d + 1) => sphereProb (volume : Measure F))
    ∫ U : Fin (d + 1) → sphere (0 : F) 1,
      (volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 ∂μ =
      ((d : ℝ) + 1) / ((d.factorial : ℝ) * (d : ℝ) ^ d) :=
  integral_volume_sq_random_spherical_simplex

/-- Affine and Spherical Blaschke–Petkantschin formulas. -/
example {n : ℕ} {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hf : Measurable f) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    ∫⁻ x : Fin (n + 1) → E, f x =
      (2 : ℝ≥0∞)⁻¹ *
        ∫⁻ u : sphere (0 : E) 1,
          (∫⁻ p : ℝ,
            ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
              ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap u p y))
        ∂(volume : Measure E).toSphere :=
  lintegral_affineBlaschkePetkantschin hf

/-- The spherical Blaschke–Petkantschin formula for a continuous integrand. -/
example {m : ℕ} {g : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) → ℝ}
    (hg : Continuous g) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    ∫ w : Fin (m + 2) → sphere (0 : E) 1, g w
        ∂Measure.pi (fun _ => sphereProb (volume : Measure E)) =
      (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2) /
          (2 * ((volume : Measure E).toSphere.real Set.univ) ^ (m + 1))) *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Set.Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).val.ofLp)).det| * g (sphericalBPPoint u p v)
              ∂Measure.pi (fun _ => sphereProb (volume : Measure F)))
          ∂volume ∂sphereProb (volume : Measure E) :=
  integral_sphericalBlaschkePetkantschin_sphereProb
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The spherical Blaschke–Petkantschin formula for an indicator integrand. -/
example {m : ℕ} {S : Set (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)}
    (hS : MeasurableSet S) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    Measure.pi (fun _ => sphereProb (volume : Measure E)) S =
      ENNReal.ofReal (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2) /
          (2 * ((volume : Measure E).toSphere.real Set.univ) ^ (m + 1))) *
        ∫⁻ u : sphere (0 : E) 1,
          ∫⁻ p in Set.Ioo (-1 : ℝ) 1,
            ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
              ∫⁻ v : Fin (m + 2) → sphere (0 : F) 1,
                ENNReal.ofReal |(simplexEdgeMatrix (fun i => (v i).val.ofLp)).det| *
                  S.indicator 1 (sphericalBPPoint u p v)
              ∂Measure.pi (fun _ => sphereProb (volume : Measure F))
            ∂volume ∂sphereProb (volume : Measure E) := by
  intro E F
  rw [← lintegral_indicator_one hS]
  exact lintegral_sphericalBlaschkePetkantschin_sphereProb (measurable_one.indicator hS)

/-- General polar-coordinate Bochner integration (`Polar`, `Integration`). -/
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : Integrable f μ) :
    (∫ x : E, f x ∂μ =
        ∫ u : sphere (0 : E) 1,
          (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r • u.val)) ∂μ.toSphere) ∧
      (∫ x : E, f x ∂μ =
        ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1)) •
          ∫ u : sphere (0 : E) 1,
            (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r • u.val))
              ∂(sphereProb μ)) :=
  ⟨integral_polar_toSphere μ hf, integral_polar_sphereProb μ hf⟩

/-- General even spherical inner-product moments (`Moments`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (m : ℕ) (v : E) :
    ∫ u : sphere (0 : E) 1, inner ℝ u.val v ^ (2 * m) ∂(sphereProb (volume : Measure E)) =
      (∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)) * ‖v‖ ^ (2 * m) /
        ∏ j ∈ Finset.range m, ((Module.finrank ℝ E : ℝ) + 2 * (j : ℝ)) :=
  integral_inner_pow_two_mul_sphereProb m v

end ConvexGeomChecks
