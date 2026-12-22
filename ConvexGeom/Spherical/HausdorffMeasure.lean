/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Integration
public import ConvexGeom.Volume.HausdorffMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Uniqueness of the Orthogonally Invariant Spherical Measure & Hausdorff Measure Bridge

This file closes two foundational measure bridges on the Euclidean unit sphere
`Metric.sphere (0 : E) 1` of a nontrivial finite-dimensional real inner product space `E` of
dimension `d = Module.finrank ℝ E`:

1. **Uniqueness of the `O(E)`-invariant Borel probability measure:**
   identifying the orthogonal group `O(E)` with the compact topological group
   `unitary (E →L[ℝ] E)`, its normalized Haar probability measure is both left- and
   right-invariant; Tonelli's theorem combined with transitivity of hyperplane reflections on
   `Metric.sphere (0 : E) 1` forces every `O(E)`-invariant Borel probability measure to agree with
   the orbit pushforward of Haar measure, and hence with `ConvexGeom.sphereProb volume`.

2. **Hausdorff measure bridge on `S^{d-1}`:**
   using an orthogonal coordinate projection for the lower bound and `2 d` Lipschitz coordinate
   charts for the upper bound, we show `0 < μH[d - 1] (univ : Set (sphere (0 : E) 1)) < ⊤`.
   Since `sphereMap U` is an isometry of the unit sphere, normalized `(d - 1)`-dimensional
   Hausdorff measure (both `μH[d - 1]` and Euclidean-normalized `μHE[d - 1]`) is an
   `O(E)`-invariant Borel probability measure and therefore equals `sphereProb volume`.

## Main definitions

* `ConvexGeom.sphereIsometryEquiv`: isometric equivalence of `Metric.sphere (0 : E) 1` induced by
  a linear isometry `U : E ≃ₗᵢ[ℝ] E`.

## Main statements

* `ConvexGeom.isCompact_unitary_clm`: `unitary (E →L[ℝ] E)` is compact.
* `ConvexGeom.eq_of_isOrthogonalInvariant`: any two `O(E)`-invariant Borel probability measures
  on `Metric.sphere (0 : E) 1` coincide.
* `ConvexGeom.eq_sphereProb_of_isOrthogonalInvariant`: every `O(E)`-invariant Borel probability
  measure on `Metric.sphere (0 : E) 1` equals `sphereProb volume`.
* `ConvexGeom.hausdorffMeasure_sphere_pos`, `ConvexGeom.hausdorffMeasure_sphere_lt_top`:
  `(d - 1)`-dimensional Hausdorff measure of `Metric.sphere (0 : E) 1` is strictly positive and
  finite.
* `ConvexGeom.normalized_hausdorffMeasure_sphere_eq_sphereProb`,
  `ConvexGeom.normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb`: normalized
  `(d - 1)`-dimensional Hausdorff measure (`μH[d - 1]` or `μHE[d - 1]`) on
  `Metric.sphere (0 : E) 1` coincides with `sphereProb volume`.
* `ConvexGeom.map_subtype_sphereProb_eq_normalized_euclideanHausdorffMeasure`: ambient-space
  identification on `E` via `Subtype.val : sphere (0 : E) 1 → E`.

## References

* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995], Chapter 3
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], §1.7
-/

open MeasureTheory Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Isometric Action of `O(E)` on the Unit Sphere -/

/-- The isometric equivalence of `Metric.sphere (0 : E) 1` induced by `U : E ≃ₗᵢ[ℝ] E`,
whose underlying map coincides with `sphereMap U`. -/
@[expose]
def sphereIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵢ sphere (0 : E) 1 where
  toEquiv := (sphereMap U).toEquiv
  isometry_toFun := fun u v => by
    change edist (sphereMap U u : E) (sphereMap U v : E) = edist u.val v.val
    rw [sphereMap_coe, sphereMap_coe]
    exact U.isometry u.val v.val

@[simp]
lemma coe_sphereIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) :
    (sphereIsometryEquiv U : sphere (0 : E) 1 → sphere (0 : E) 1) = sphereMap U :=
  rfl

lemma sphereMap_mul (U V : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    sphereMap (U * V) u = sphereMap U (sphereMap V u) := by
  ext
  simp only [sphereMap_coe]
  rfl

/-! ### 2. Compactness of `O(E)` and Uniqueness of `O(E)`-Invariant Probability Measure -/

variable [FiniteDimensional ℝ E]

/-- The orthogonal group `unitary (E →L[ℝ] E)` is a compact subset of `E →L[ℝ] E`. -/
theorem isCompact_unitary_clm :
    IsCompact (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E →L[ℝ] E) 1)
    isClosed_unitary fun u hu => ?_
  rw [mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound u zero_le_one fun x => ?_
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary hu]

private lemma exists_unitary_sphereMap_eq (u v : sphere (0 : E) 1) :
    ∃ g : unitary (E →L[ℝ] E), sphereMap (Unitary.linearIsometryEquiv g) u = v := by
  have hnorm : ‖u.val‖ = ‖v.val‖ := by
    rw [mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp v.property]
  let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u.val - v.val))ᗮ.reflection
  refine ⟨Unitary.linearIsometryEquiv.symm U, ?_⟩
  ext
  simp only [sphereMap_coe, MulEquiv.apply_symm_apply]
  exact Submodule.reflection_sub hnorm

variable [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness of the `O(E)`-Invariant Borel Probability Measure on `S^{d-1}`:**
any two `O(E)`-invariant Borel probability measures on `Metric.sphere (0 : E) 1` are equal. -/
theorem eq_of_isOrthogonalInvariant [Nontrivial E]
    (ν₁ ν₂ : Measure (sphere (0 : E) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν₁ = ν₁)
    (h₂ : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν₂ = ν₂) :
    ν₁ = ν₂ := by
  let G := unitary (E →L[ℝ] E)
  have hG_comp : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_unitary_clm
  let K₀ : PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μG : Measure G := Measure.haarMeasure K₀
  have hμG_prob : IsProbabilityMeasure μG := ⟨Measure.haarMeasure_self⟩
  -- Right-invariance of the normalized Haar probability measure on the compact group `G`.
  have hμG_right : ∀ h : G, Measure.map (· * h) μG = μG := by
    intro h
    let ν := Measure.map (· * h) μG
    have hmul_right_meas : Measurable (fun g : G => g * h) := (continuous_mul_const h).measurable
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hmul_right_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hν_left : ν.IsMulLeftInvariant := by
      refine ⟨fun g => ?_⟩
      have hmul_left_meas : Measurable (fun x : G => g * x) := (continuous_const_mul g).measurable
      change Measure.map (g * ·) (Measure.map (· * h) μG) = Measure.map (· * h) μG
      rw [Measure.map_map hmul_left_meas hmul_right_meas]
      have hcomp : (fun x : G => g * x) ∘ (fun x : G => x * h) =
          (fun x : G => x * h) ∘ (fun x : G => g * x) := by
        funext x
        exact (mul_assoc g x h).symm
      rw [hcomp, ← Measure.map_map hmul_right_meas hmul_left_meas,
        map_mul_left_eq_self μG g]
    have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μG
    have heval := congrArg (fun m : Measure G => m Set.univ) hsmul
    rw [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one] at heval
    have hfac : Measure.haarScalarFactor ν μG = 1 := by
      exact_mod_cast heval.symm
    change ν = μG
    rw [hsmul, hfac, one_smul]
  -- Pick an arbitrary base point `u₀ ∈ sphere (0 : E) 1`.
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let u₀ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  let act : G → sphere (0 : E) 1 → sphere (0 : E) 1 :=
    fun g u => sphereMap (Unitary.linearIsometryEquiv g) u
  have hact_cont : Continuous (fun p : G × sphere (0 : E) 1 => act p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun p : G × sphere (0 : E) 1 => (act p.1 p.2 : E))
    have hval : (fun p : G × sphere (0 : E) 1 => (act p.1 p.2 : E)) =
        fun p => (p.1 : E →L[ℝ] E) p.2.val := by
      funext ⟨g, u⟩
      dsimp only [act]
      rw [sphereMap_coe]
      change ((Unitary.linearIsometryEquiv g : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) u.val =
        (g : E →L[ℝ] E) u.val
      rw [Unitary.coe_linearIsometryEquiv_apply]
    rw [hval]
    exact Continuous.clm_apply (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)
  have hact_mul : ∀ (g h : G) (u : sphere (0 : E) 1), act (g * h) u = act g (act h u) := by
    intro g h u
    dsimp only [act]
    rw [map_mul, sphereMap_mul]
  -- Every `O(E)`-invariant probability measure equals the orbit pushforward of `μG`.
  have horbit : ∀ (ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure ν]
      (_ : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν = ν)
      (s : Set (sphere (0 : E) 1)), MeasurableSet s →
      ν s = ∫⁻ g : G, s.indicator (fun _ => (1 : ℝ≥0∞)) (act g u₀) ∂μG := by
    intro ν _ hinv s hs
    let ind : sphere (0 : E) 1 → ℝ≥0∞ := s.indicator (fun _ => 1)
    have hind_meas : Measurable ind := measurable_const.indicator hs
    have hjoint : Measurable (fun p : G × sphere (0 : E) 1 => ind (act p.1 p.2)) :=
      hind_meas.comp hact_cont.measurable
    have hinner_const : ∀ u : sphere (0 : E) 1,
        ∫⁻ g : G, ind (act g u) ∂μG = ∫⁻ g : G, ind (act g u₀) ∂μG := by
      intro u
      obtain ⟨h, rfl⟩ := exists_unitary_sphereMap_eq u₀ u
      have hmeas_f : Measurable (fun g : G => ind (act g u₀)) :=
        hind_meas.comp (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
      calc
        ∫⁻ g : G, ind (act g (act h u₀)) ∂μG
            = ∫⁻ g : G, ind (act (g * h) u₀) ∂μG := by simp_rw [hact_mul]
        _ = ∫⁻ g : G, ind (act g u₀) ∂(Measure.map (· * h) μG) :=
              (lintegral_map hmeas_f (continuous_mul_const h).measurable).symm
        _ = ∫⁻ g : G, ind (act g u₀) ∂μG := by rw [hμG_right h]
    have hswap : ∫⁻ g : G, (∫⁻ u : sphere (0 : E) 1, ind (act g u) ∂ν) ∂μG =
        ∫⁻ u : sphere (0 : E) 1, (∫⁻ g : G, ind (act g u) ∂μG) ∂ν :=
      lintegral_lintegral_swap hjoint.aemeasurable
    have hlhs : ∫⁻ g : G, (∫⁻ u : sphere (0 : E) 1, ind (act g u) ∂ν) ∂μG = ν s := by
      have hinner : ∀ g : G, ∫⁻ u : sphere (0 : E) 1, ind (act g u) ∂ν = ν s := by
        intro g
        let U := Unitary.linearIsometryEquiv g
        calc
          ∫⁻ u : sphere (0 : E) 1, ind (sphereMap U u) ∂ν
              = ∫⁻ u : sphere (0 : E) 1, ind u ∂(Measure.map (sphereMap U) ν) :=
                (lintegral_map hind_meas (sphereMap U).continuous.measurable).symm
          _ = ∫⁻ u : sphere (0 : E) 1, ind u ∂ν := by rw [hinv U]
          _ = ν s := by
                dsimp only [ind]
                rw [lintegral_indicator hs, setLIntegral_one]
      simp_rw [hinner]
      rw [lintegral_const, measure_univ, mul_one]
    have hrhs : ∫⁻ u : sphere (0 : E) 1, (∫⁻ g : G, ind (act g u) ∂μG) ∂ν =
        ∫⁻ g : G, ind (act g u₀) ∂μG := by
      simp_rw [hinner_const]
      rw [lintegral_const, measure_univ, mul_one]
    rw [← hlhs, hswap, hrhs]
  ext s hs
  rw [horbit ν₁ h₁ s hs, horbit ν₂ h₂ s hs]

/-- **Characterization of `sphereProb`:**
every `O(E)`-invariant Borel probability measure on `Metric.sphere (0 : E) 1` coincides with
`sphereProb volume`. -/
theorem eq_sphereProb_of_isOrthogonalInvariant [Nontrivial E]
    (ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν = ν) :
    ν = sphereProb (volume : Measure E) :=
  eq_of_isOrthogonalInvariant ν (sphereProb (volume : Measure E)) hinv fun U =>
    (measurePreserving_sphereMap_sphereProb (volume : Measure E) U U.measurePreserving).map_eq

/-- Every `O(E)`-invariant Borel probability measure on `Metric.sphere (0 : E) 1` coincides with
`sphereProb μ` for any additive Haar measure `μ` on `E`. -/
theorem eq_sphereProb_of_isOrthogonalInvariant_addHaar [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E, Measure.map (sphereMap U) ν = ν) :
    ν = sphereProb μ := by
  rw [eq_sphereProb_of_isOrthogonalInvariant ν hinv,
    sphereProb_eq_of_isAddHaarMeasure (volume : Measure E) μ]

/-! ### 3. Hausdorff Measure of `S^{d-1}` and Identification with `sphereProb` -/

private lemma hausdorffMeasure_sphere_euclidean_pos (k : ℕ) :
    0 < (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ := by
  let π : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin k) :=
    fun x => WithLp.toLp 2 (Fin.removeNth (Fin.last k) x.val)
  have hπ_lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    have hsq : dist (π x) (π y) ^ 2 ≤ dist x y ^ 2 := by
      change ‖π x - π y‖ ^ 2 ≤ ‖x.val - y.val‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      rw [Fin.sum_univ_succAbove _ (Fin.last k)]
      have hterm : ∑ i : Fin k, ‖(π x - π y) i‖ ^ 2 =
          ∑ i : Fin k, ‖(x.val - y.val) ((Fin.last k).succAbove i)‖ ^ 2 := rfl
      rw [hterm]
      exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [dist_nonneg (x := π x) (y := π y), dist_nonneg (x := x) (y := y)]
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ π '' Set.univ := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    let xvec : EuclideanSpace ℝ (Fin (k + 1)) :=
      WithLp.toLp 2 (Fin.insertNth (Fin.last k) (Real.sqrt (1 - ‖y‖ ^ 2)) y)
    have hx_norm : ‖xvec‖ = 1 := by
      have hsq : ‖xvec‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succAbove _ (Fin.last k)]
        simp only [xvec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (sub_nonneg.mpr hy_sq)]
        have hy_sum : ∑ i : Fin k, (y i) ^ 2 = ‖y‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hy_sum]
        ring
      nlinarith [norm_nonneg xvec]
    refine ⟨⟨xvec, mem_sphere_zero_iff_norm.mpr hx_norm⟩, trivial, ?_⟩
    ext i
    simp [π, xvec, Fin.removeNth, Fin.insertNth_apply_succAbove]
  have hball_pos : 0 < (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k)))
      (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
    have hval := hausdorffMeasure_closedBall_eq_two_pow (E := EuclideanSpace ℝ (Fin k))
    rw [hfin] at hval
    rw [hval]
    positivity
  have hle : (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k)))
      (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) ≤
      (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ := by
    calc
      (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k)))
          (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
          ≤ (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k))) (π '' Set.univ) :=
            measure_mono hsub
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (k : ℝ) *
            (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ :=
            hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg k) Set.univ
      _ = (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ := by
            simp
  exact lt_of_lt_of_le hball_pos hle

private lemma hausdorffMeasure_sphere_euclidean_lt_top (k : ℕ) :
    (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ < ⊤ := by
  set d : ℝ := (k : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  set r : ℝ := Real.sqrt (1 - 1 / d)
  set B : Set (EuclideanSpace ℝ (Fin k)) := closedBall 0 r
  have hr_sq : r ^ 2 = 1 - 1 / d := by
    refine Real.sq_sqrt ?_
    have hd1 : (1 : ℝ) ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : 1 / d ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
    linarith
  -- Coordinate chart embedding `B` into `EuclideanSpace ℝ (Fin (k + 1))`.
  let ψ : Fin (k + 1) → ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun j s y => WithLp.toLp 2 (Fin.insertNth j (s * Real.sqrt (1 - ‖y‖ ^ 2)) y)
  have hψ_lip : ∀ (j : Fin (k + 1)) (s : ℝ), |s| = 1 →
      LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + d))) (ψ j s) B := by
    intro j s hs
    have hK_nn : 0 ≤ Real.sqrt (1 + d) := Real.sqrt_nonneg _
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    rw [Real.coe_toNNReal _ hK_nn]
    have hy1_le : ‖y₁‖ ^ 2 ≤ 1 - 1 / d := by
      have h1 : ‖y₁‖ ≤ r := by simpa [B, mem_closedBall, dist_zero_right] using hy₁
      calc
        ‖y₁‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg y₁, Real.sqrt_nonneg (1 - 1 / d)]) h1
        _ = 1 - 1 / d := hr_sq
    have hy2_le : ‖y₂‖ ^ 2 ≤ 1 - 1 / d := by
      have h2 : ‖y₂‖ ≤ r := by simpa [B, mem_closedBall, dist_zero_right] using hy₂
      calc
        ‖y₂‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg y₂, Real.sqrt_nonneg (1 - 1 / d)]) h2
        _ = 1 - 1 / d := hr_sq
    have h1y1 : 1 / d ≤ 1 - ‖y₁‖ ^ 2 := by linarith
    have h1y2 : 1 / d ≤ 1 - ‖y₂‖ ^ 2 := by linarith
    have hy1_1 : ‖y₁‖ ≤ 1 := by
      have hle1 : ‖y₁‖ ^ 2 ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
      nlinarith [norm_nonneg y₁]
    have hy2_1 : ‖y₂‖ ≤ 1 := by
      have hle1 : ‖y₂‖ ^ 2 ≤ 1 := by linarith [div_pos zero_lt_one hd_pos]
      nlinarith [norm_nonneg y₂]
    set z₁ := Real.sqrt (1 - ‖y₁‖ ^ 2)
    set z₂ := Real.sqrt (1 - ‖y₂‖ ^ 2)
    have hz1_ge : Real.sqrt (1 / d) ≤ z₁ := Real.sqrt_le_sqrt h1y1
    have hz2_ge : Real.sqrt (1 / d) ≤ z₂ := Real.sqrt_le_sqrt h1y2
    have hsum_pos : 0 < z₁ + z₂ := by
      have hrt : 0 < Real.sqrt (1 / d) := Real.sqrt_pos.mpr (div_pos zero_lt_one hd_pos)
      linarith
    have hz_diff : |z₁ - z₂| ≤ Real.sqrt d * ‖y₁ - y₂‖ := by
      have hmul : |z₁ - z₂| * (z₁ + z₂) = |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul]
        congr 1
        have hsq1 : z₁ ^ 2 = 1 - ‖y₁‖ ^ 2 := Real.sq_sqrt (by linarith [div_pos zero_lt_one hd_pos])
        have hsq2 : z₂ ^ 2 = 1 - ‖y₂‖ ^ 2 := Real.sq_sqrt (by linarith [div_pos zero_lt_one hd_pos])
        nlinarith
      have hnum : |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| ≤ 2 * ‖y₁ - y₂‖ := by
        have hfac : ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = (‖y₂‖ - ‖y₁‖) * (‖y₂‖ + ‖y₁‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y₂) (norm_nonneg y₁))]
        have hrev : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le y₁ y₂
        nlinarith [abs_nonneg (‖y₂‖ - ‖y₁‖)]
      have hden : 2 / Real.sqrt d ≤ z₁ + z₂ := by
        have hsqrt_div : Real.sqrt (1 / d) = 1 / Real.sqrt d := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have h2 : 2 / Real.sqrt d = 1 / Real.sqrt d + 1 / Real.sqrt d := by ring
        linarith
      have hrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
      have hstep : |z₁ - z₂| * (2 / Real.sqrt d) ≤ 2 * ‖y₁ - y₂‖ := by
        calc
          |z₁ - z₂| * (2 / Real.sqrt d) ≤ |z₁ - z₂| * (z₁ + z₂) :=
            mul_le_mul_of_nonneg_left hden (abs_nonneg _)
          _ = |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| := hmul
          _ ≤ 2 * ‖y₁ - y₂‖ := hnum
      have hstep2 : |z₁ - z₂| ≤ (2 * ‖y₁ - y₂‖) / (2 / Real.sqrt d) :=
        (le_div_iff₀ (div_pos two_pos hrt_d_pos)).mpr hstep
      have hsimp : (2 * ‖y₁ - y₂‖) / (2 / Real.sqrt d) = Real.sqrt d * ‖y₁ - y₂‖ := by
        field_simp [hrt_d_pos.ne']
      linarith
    have hsq_dist : dist (ψ j s y₁) (ψ j s y₂) ^ 2 ≤ (Real.sqrt (1 + d) * dist y₁ y₂) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succAbove _ j]
      simp only [ψ, PiLp.sub_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, Real.norm_eq_abs, sq_abs]
      have hysum : ∑ i : Fin k, (y₁ i - y₂ i) ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hysum]
      have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hzs : (s * z₁ - s * z₂) ^ 2 = (z₁ - z₂) ^ 2 := by
        calc
          (s * z₁ - s * z₂) ^ 2 = s ^ 2 * (z₁ - z₂) ^ 2 := by ring
          _ = (z₁ - z₂) ^ 2 := by rw [hs2, one_mul]
      rw [hzs]
      have hzsq : (z₁ - z₂) ^ 2 ≤ d * ‖y₁ - y₂‖ ^ 2 := by
        have hnn : 0 ≤ Real.sqrt d * ‖y₁ - y₂‖ :=
          mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg (y₁ - y₂))
        calc
          (z₁ - z₂) ^ 2 = |z₁ - z₂| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt d * ‖y₁ - y₂‖) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (z₁ - z₂)]) hz_diff
          _ = d * ‖y₁ - y₂‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + d)]
      linarith
    nlinarith [dist_nonneg (x := ψ j s y₁) (y := ψ j s y₂),
      mul_nonneg hK_nn (dist_nonneg (x := y₁) (y := y₂))]
  -- Cover `sphere 0 1` by the `2 * (k + 1)` chart images `ψ j (±1) '' B`.
  have hcover : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ⊆
      ⋃ j : Fin (k + 1), (ψ j 1 '' B ∪ ψ j (-1) '' B) := by
    intro x hx
    have hx_sum : ∑ j : Fin (k + 1), (x j) ^ 2 = 1 := by
      have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hex : ∃ j : Fin (k + 1), 1 / d ≤ (x j) ^ 2 := by
      by_contra h
      push Not at h
      have hlt : ∑ j : Fin (k + 1), (x j) ^ 2 < ∑ _j : Fin (k + 1), (1 / d) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
      have hconst : ∑ _j : Fin (k + 1), (1 / d) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        exact mul_one_div_cancel hd_pos.ne'
      linarith
    rcases hex with ⟨j, hj⟩
    let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Fin.removeNth j x)
    have hy_sq : ‖y‖ ^ 2 + (x j) ^ 2 = 1 := by
      have hsq : ∑ i : Fin (k + 1), (x i) ^ 2 = (x j) ^ 2 + ∑ i : Fin k, (x (j.succAbove i)) ^ 2 :=
        Fin.sum_univ_succAbove (fun i => (x i) ^ 2) j
      have hynorm : ‖y‖ ^ 2 = ∑ i : Fin k, (x (j.succAbove i)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [y, Fin.removeNth, Real.norm_eq_abs, sq_abs]
      linarith
    have hyB : y ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      have hle : ‖y‖ ^ 2 ≤ r ^ 2 := by linarith
      nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - 1 / d)]
    have hsqrt_eq : Real.sqrt (1 - ‖y‖ ^ 2) = |x j| := by
      rw [show 1 - ‖y‖ ^ 2 = (x j) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rcases le_total 0 (x j) with hx0 | hx0
    · left
      refine ⟨y, hyB, ?_⟩
      ext i
      refine Fin.succAboveCases j ?_ ?_ i
      · simp [ψ, hsqrt_eq, abs_of_nonneg hx0]
      · intro m
        simp [ψ, y, Fin.removeNth, Fin.insertNth_apply_succAbove]
    · right
      refine ⟨y, hyB, ?_⟩
      ext i
      refine Fin.succAboveCases j ?_ ?_ i
      · simp [ψ, hsqrt_eq, abs_of_nonpos hx0]
      · intro m
        simp [ψ, y, Fin.removeNth, Fin.insertNth_apply_succAbove]
  -- Compare with the ambient Hausdorff measure via `Isometry.hausdorffMeasure_image`.
  have hsub_eq : (μH[(k : ℝ)] : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) Set.univ =
      (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
        (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
    have himg := isometry_subtypeVal.hausdorffMeasure_image (d := (k : ℝ))
      (Or.inl (Nat.cast_nonneg k))
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
    rw [Set.image_univ, Subtype.range_coe] at himg
    exact himg.symm
  rw [hsub_eq]
  have hB_lt : (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin k))) B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r).measure_lt_top
  have hterm_lt : ∀ (j : Fin (k + 1)) (s : ℝ), |s| = 1 →
      (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin (k + 1)))) (ψ j s '' B) < ⊤ := by
    intro j s hs
    refine lt_of_le_of_lt ((hψ_lip j s hs).hausdorffMeasure_image_le (Nat.cast_nonneg k)) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg k) ENNReal.coe_ne_top)
      hB_lt
  calc
    (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
        (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        ≤ (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
            (⋃ j : Fin (k + 1), (ψ j 1 '' B ∪ ψ j (-1) '' B)) := measure_mono hcover
    _ ≤ ∑ j : Fin (k + 1),
          (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
            (ψ j 1 '' B ∪ ψ j (-1) '' B) := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun j _ =>
          lt_of_le_of_lt (measure_union_le _ _)
            (ENNReal.add_lt_top.mpr ⟨hterm_lt j 1 (by norm_num), hterm_lt j (-1) (by norm_num)⟩)

private noncomputable def sphereEquivEuclidean [Nontrivial E] :
    sphere (0 : E) 1 ≃ᵢ
      sphere (0 : EuclideanSpace ℝ (Fin ((Module.finrank ℝ E - 1) + 1))) 1 := by
  have hk : (Module.finrank ℝ E - 1) + 1 = Module.finrank ℝ E :=
    Nat.sub_add_cancel Module.finrank_pos
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((Module.finrank ℝ E - 1) + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hk.symm)).repr
  exact
    { toFun := fun u => ⟨e u.val, by
        rw [mem_sphere_zero_iff_norm, e.norm_map]
        exact mem_sphere_zero_iff_norm.mp u.property⟩
      invFun := fun u => ⟨e.symm u.val, by
        rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
        exact mem_sphere_zero_iff_norm.mp u.property⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.val)
      isometry_toFun := fun u v => by
        change edist (e u.val) (e v.val) = edist u.val v.val
        exact e.isometry u.val v.val }

/-- The `(d - 1)`-dimensional Hausdorff measure of `Metric.sphere (0 : E) 1` is strictly
positive. -/
theorem hausdorffMeasure_sphere_pos [Nontrivial E] :
    0 < (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ := by
  set k := Module.finrank ℝ E - 1
  let eS := sphereEquivEuclidean (E := E)
  have hmap := eS.map_hausdorffMeasure (k : ℝ)
  have heval := congrArg
    (fun m : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) => m Set.univ) hmap
  rw [Measure.map_apply eS.continuous.measurable MeasurableSet.univ, preimage_univ] at heval
  rw [heval]
  exact hausdorffMeasure_sphere_euclidean_pos k

/-- The `(d - 1)`-dimensional Hausdorff measure of `Metric.sphere (0 : E) 1` is finite. -/
theorem hausdorffMeasure_sphere_lt_top [Nontrivial E] :
    (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ < ⊤ := by
  set k := Module.finrank ℝ E - 1
  let eS := sphereEquivEuclidean (E := E)
  have hmap := eS.map_hausdorffMeasure (k : ℝ)
  have heval := congrArg
    (fun m : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) => m Set.univ) hmap
  rw [Measure.map_apply eS.continuous.measurable MeasurableSet.univ, preimage_univ] at heval
  rw [heval]
  exact hausdorffMeasure_sphere_euclidean_lt_top k

/-- **Hausdorff Measure Bridge on `S^{d-1}` (unnormalized `μH[d - 1]`):**
normalized `(d - 1)`-dimensional Hausdorff measure on `Metric.sphere (0 : E) 1` coincides with
`sphereProb volume`. -/
theorem normalized_hausdorffMeasure_sphere_eq_sphereProb [Nontrivial E] :
    ((μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] : Measure (sphere (0 : E) 1)) =
    sphereProb (volume : Measure E) := by
  set k := Module.finrank ℝ E - 1
  have hpos : 0 < (μH[(k : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ :=
    hausdorffMeasure_sphere_pos
  have hlt : (μH[(k : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ < ⊤ :=
    hausdorffMeasure_sphere_lt_top
  let ν : Measure (sphere (0 : E) 1) :=
    ((μH[(k : ℝ)] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μH[(k : ℝ)] : Measure (sphere (0 : E) 1))
  have hprob : IsProbabilityMeasure ν :=
    ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hlt.ne]⟩
  refine eq_sphereProb_of_isOrthogonalInvariant ν fun U => ?_
  dsimp only [ν]
  rw [Measure.map_smul _ (sphereMap U).continuous.aemeasurable]
  congr 1
  exact (sphereIsometryEquiv U).map_hausdorffMeasure (k : ℝ)

/-- **Hausdorff Measure Bridge on `S^{d-1}` (Euclidean-normalized `μHE[d - 1]`):**
normalized `(d - 1)`-dimensional Euclidean Hausdorff measure on `Metric.sphere (0 : E) 1`
coincides with `sphereProb volume`. -/
theorem normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb [Nontrivial E] :
    ((μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) Set.univ)⁻¹ •
      (μHE[Module.finrank ℝ E - 1] : Measure (sphere (0 : E) 1)) =
    sphereProb (volume : Measure E) := by
  set k := Module.finrank ℝ E - 1
  set c : ℝ≥0 :=
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k))) μH[k]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero k
  rw [Measure.euclideanHausdorffMeasure_def]
  have hsmul : ∀ (μ : Measure (sphere (0 : E) 1)),
      ((c • μ) Set.univ)⁻¹ • (c • μ) = (μ Set.univ)⁻¹ • μ := by
    intro μ
    ext s _
    rw [smul_apply, smul_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
    calc
      ((c : ℝ≥0∞)⁻¹ * (μ Set.univ)⁻¹) * ((c : ℝ≥0∞) * μ s)
          = ((c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) * ((μ Set.univ)⁻¹ * μ s) := by ring
      _ = (μ Set.univ)⁻¹ * μ s := by
          rw [ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]
  rw [hsmul]
  exact normalized_hausdorffMeasure_sphere_eq_sphereProb

/-- **Ambient-Space Hausdorff Measure Bridge for `sphereProb`:**
pushing `sphereProb volume` forward along the subtype inclusion `sphere (0 : E) 1 → E` yields
normalized `(d - 1)`-dimensional Euclidean Hausdorff measure restricted to
`Metric.sphere (0 : E) 1`. -/
theorem map_subtype_sphereProb_eq_normalized_euclideanHausdorffMeasure [Nontrivial E] :
    Measure.map (Subtype.val : sphere (0 : E) 1 → E) (sphereProb (volume : Measure E)) =
      ((μHE[Module.finrank ℝ E - 1] : Measure E) (sphere (0 : E) 1))⁻¹ •
        ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) 1)) := by
  set k := Module.finrank ℝ E - 1
  rw [← normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb,
    Measure.map_smul _ continuous_subtypeVal.aemeasurable,
    isometry_subtypeVal.map_euclideanHausdorffMeasure]
  have hrange : Set.range (Subtype.val : sphere (0 : E) 1 → E) = sphere (0 : E) 1 :=
    Subtype.range_coe
  have huniv : (μHE[k] : Measure (sphere (0 : E) 1)) Set.univ =
      (μHE[k] : Measure E) (sphere (0 : E) 1) := by
    have himg := isometry_subtypeVal.euclideanHausdorffMeasure_image (d := k)
      (Set.univ : Set (sphere (0 : E) 1))
    simpa [Set.image_univ, hrange] using himg.symm
  rw [hrange, huniv]

end

end ConvexGeom
