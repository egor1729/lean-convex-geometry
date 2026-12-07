/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.FacetCone

/-!
# Radial projection from a hyperplane: the Jacobian for general integrands

`ConvexGeom.volume_closedBall_mul_sphereProb_hyperplaneRadialProj` computes the spherical measure
of the radial projection of a measurable base `p • ξ + F₀` (`F₀ ⊆ (ℝ ∙ ξ)ᗮ`). This file extends
it from indicators to every measurable integrand `g ≥ 0` on the sphere:
$$\mathrm{vol}(B_1) \int_{S(F_0)} g\,d\sigma
  = \frac{p}{d} \int_{F_0} (p^2 + \|y\|^2)^{-d/2}\,
    g\Bigl(\frac{p\xi + y}{\|p\xi + y\|}\Bigr)\,dy.$$
Since `vol(B_1) = κ_d` and the surface area is `d κ_d`, this is the Jacobian `p |x|^{−d}` of the
radial projection `x ↦ x/|x|` from the hyperplane `⟨x, ξ⟩ = p`, in hyperplane coordinates
(Lebesgue measure on `(ℝ ∙ ξ)ᗮ`).

## Main declarations

* `ConvexGeom.hyperplaneRadialPoint`: the radial projection `y ↦ (pξ + y)/|pξ + y|`;
* `ConvexGeom.lintegral_sphereProb_hyperplaneRadialProj`: the Jacobian formula.
-/

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hyperplane_add_ne_zero {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    (y : (ℝ ∙ ξ)ᗮ) : p • ξ + (y : E) ≠ 0 := by
  intro h
  have h1 : ⟪p • ξ + (y : E), ξ⟫ = p := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
    ring
  rw [h, inner_zero_left] at h1
  exact hp.ne' h1.symm

/-- The radial projection `y ↦ (pξ + y)/|pξ + y|` of the hyperplane `p • ξ + (ℝ ∙ ξ)ᗮ` onto the
unit sphere (for `‖ξ‖ = 1`, `p > 0`). -/
@[expose]
def hyperplaneRadialPoint {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) (y : (ℝ ∙ ξ)ᗮ) :
    sphere (0 : E) 1 :=
  ⟨‖p • ξ + (y : E)‖⁻¹ • (p • ξ + (y : E)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y))]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_hyperplaneRadialPoint {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) :
    Continuous (hyperplaneRadialPoint hξ hp) := by
  have hc : Continuous fun y : (ℝ ∙ ξ)ᗮ => p • ξ + (y : E) :=
    continuous_const.add continuous_subtype_val
  exact (((hc.norm).inv₀ fun y => norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y)).smul
    hc).subtype_mk _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point of `S(F₀)` is the radial projection of its base point. -/
private lemma mem_hyperplaneRadialProj_iff {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p)
    {F₀ : Set (ℝ ∙ ξ)ᗮ} (u : sphere (0 : E) 1) :
    u ∈ hyperplaneRadialProj ξ p F₀ ↔ ∃ y ∈ F₀, hyperplaneRadialPoint hξ hp y = u := by
  constructor
  · rintro ⟨t, ht, y, hy, hu⟩
    refine ⟨y, hy, Subtype.ext ?_⟩
    have hn : ‖p • ξ + (y : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (hyperplane_add_ne_zero hξ hp y)
    have h1 : t * ‖p • ξ + (y : E)‖ = 1 := by
      have := congrArg norm hu
      rw [mem_sphere_zero_iff_norm.mp u.2, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at this
      exact this.symm
    have ht' : t = ‖p • ξ + (y : E)‖⁻¹ := eq_inv_of_mul_eq_one_left h1
    simp only [hyperplaneRadialPoint, hu, ht']
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, inv_pos.mpr (norm_pos_iff.mpr (hyperplane_add_ne_zero hξ hp y)), y, hy, rfl⟩

/-- **Radial-projection Jacobian for general integrands**: for `‖ξ‖ = 1`, `p > 0`, measurable
`F₀ ⊆ (ℝ ∙ ξ)ᗮ` and measurable `g ≥ 0` on the sphere,
`vol(B₁) ∫_{S(F₀)} g dσ = (p/d) ∫_{F₀} (p² + |y|²)^{−d/2} g((pξ + y)/|pξ + y|) dy`. -/
theorem lintegral_sphereProb_hyperplaneRadialProj [Nontrivial E]
    {ξ : E} (hξ : ‖ξ‖ = 1) {p : ℝ} (hp : 0 < p) {F₀ : Set (ℝ ∙ ξ)ᗮ} (hF₀ : MeasurableSet F₀)
    {g : sphere (0 : E) 1 → ℝ≥0∞} (hg : Measurable g) :
    volume (closedBall (0 : E) 1) *
        ∫⁻ u in hyperplaneRadialProj ξ p F₀, g u ∂sphereProb (volume : Measure E) =
      ENNReal.ofReal (p / (Module.finrank ℝ E : ℝ)) *
        ∫⁻ y in F₀, ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          g (hyperplaneRadialPoint hξ hp y) := by
  set d := Module.finrank ℝ E
  set π := hyperplaneRadialPoint hξ hp
  have hπ : Measurable π := (continuous_hyperplaneRadialPoint hξ hp).measurable
  set ρ : (ℝ ∙ ξ)ᗮ → ℝ≥0∞ := fun y => ENNReal.ofReal ((p ^ 2 + ‖(y : E)‖ ^ 2) ^ (-(d : ℝ) / 2))
  have hρ : Measurable ρ := by fun_prop
  -- the two sides are integrals of `g` against two measures, which agree on measurable sets
  have hmeas : volume (closedBall (0 : E) 1) •
      (sphereProb (volume : Measure E)).restrict (hyperplaneRadialProj ξ p F₀) =
      Measure.map π (ENNReal.ofReal (p / d) • ((volume.restrict F₀).withDensity ρ)) := by
    ext A hA
    rw [Measure.map_apply hπ hA, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.restrict_apply hA, withDensity_apply _ (hπ hA),
      Measure.restrict_restrict (hπ hA)]
    have hset : A ∩ hyperplaneRadialProj ξ p F₀ = hyperplaneRadialProj ξ p (π ⁻¹' A ∩ F₀) := by
      ext u
      simp only [mem_inter_iff, mem_hyperplaneRadialProj_iff hξ hp, mem_preimage]
      constructor
      · rintro ⟨huA, y, hy, rfl⟩; exact ⟨y, ⟨huA, hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyA, hy⟩, rfl⟩; exact ⟨hyA, y, hy, rfl⟩
    rw [hset, volume_closedBall_mul_sphereProb_hyperplaneRadialProj hξ hp ((hπ hA).inter hF₀)]
  have hL := congrArg (fun μ => ∫⁻ u, g u ∂μ) hmeas
  simp only [lintegral_smul_measure, smul_eq_mul] at hL
  rw [hL, lintegral_map hg hπ, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ hρ (hg.comp hπ)

end

end ConvexGeom
