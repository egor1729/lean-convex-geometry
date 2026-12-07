/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnEllipsoid
public import ConvexGeom.Probability.LogConcave1D
public import ConvexGeom.Volume.Centroid

import ConvexGeom.Volume.SliceDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Covariance Operator, Isotropic Position, Isotropic Constant, and Hensley's Theorem

This module develops the coordinate-free covariance operator `covarianceOp`, the affine-invariant
isotropic constant `isotropicConstant` (`L_K`), isotropic position `IsIsotropicPosition`, the sharp
ball lower bound and John upper bounds on `L_K`, Fradelizi's central hyperplane section bound, and
**Hensley's Hyperplane-Slice Comparison Theorem (1980)**.

## Main definitions

* `ConvexGeom.covarianceOp`: coordinate-free covariance operator
  `v ↦ ⨍ x in K, ⟪x - centroid μ K, v⟫ • (x - centroid μ K) ∂μ`.
* `ConvexGeom.isotropicConstant`: the affine-invariant isotropic constant
  `L_K = (det Cov(K))^(1 / (2d)) / vol(K)^(1 / d)`.
* `ConvexGeom.IsIsotropicPosition`: `vol(K) = 1`, `centroid K = 0`, and `Cov(K) = L_K² · id`.

## Main statements

* `ConvexGeom.covarianceOp_isSymmetric`, `ConvexGeom.inner_covarianceOp_self_pos`,
  `ConvexGeom.trace_covarianceOp`, `ConvexGeom.covarianceOp_affineEquiv_eq`: spectral and
  affine-equivariance properties of the covariance operator.
* `ConvexGeom.isotropicConstant_affineEquiv_eq`: full affine invariance `L_{A(K)} = L_K`.
* `ConvexGeom.exists_isotropicPosition`, `ConvexGeom.isIsotropicPosition_unique_orthogonal`,
  `ConvexGeom.isIsotropicPosition_minimizes_secondMoment`: existence, `O(E)`-uniqueness, and
  second-moment minimization characterization of isotropic position.
* `ConvexGeom.isotropicConstant_ball_le`: sharp lower bound `L_{B₁} ≤ L_K`.
* `ConvexGeom.isotropicConstant_le_of_isOriginSymmetric`, `ConvexGeom.isotropicConstant_le`:
  John-ellipsoid upper bounds `L_K ≤ √d / 2` (origin-symmetric) and `L_K ≤ d / 2` (general).
* `ConvexGeom.fradelizi_one_dim`, `ConvexGeom.fradelizi_central_section`: **Fradelizi's Theorem**
  bounding every parallel hyperplane section by `e` times the central section through the centroid.
* `ConvexGeom.hensley_slice_bounds_symmetric`, `ConvexGeom.hensley_slice_bounds`,
  `ConvexGeom.hensley_isotropic_slice_bounds_symmetric`,
  `ConvexGeom.hensley_isotropic_slice_bounds`: **Hensley's Theorem** equating `L_K⁻¹` and central
  hyperplane section volumes up to universal constants.

## References

* [D. Hensley, *Slicing convex bodies — bounds for slice area in terms of the body's covariance*,
  Proc. Amer. Math. Soc. 79 (1980), 619–625][hensley1980].
* [V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit
  ball of a normed `n`-dimensional space*, GAFA (1989), 64–104][milmanpajor1989].
* [M. Fradelizi, *Sections of convex bodies through their centroid*, Arch. Math. 69 (1997),
  515–522][fradelizi1997].
* [S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, AMS, 2014][bgvv2014], Ch. 2–3.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexGeom

public section

/-! ### 1. Coordinate-Free Covariance Operator -/

section CovarianceOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinate-free covariance operator of a convex body `K` with respect to `μ`:
`covarianceOp μ K v = ⨍ x in K, ⟪x - centroid μ K, v⟫ • (x - centroid μ K) ∂μ`. -/
noncomputable def covarianceOp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) : E →ₗ[ℝ] E where
  toFun v := ⨍ x in (K : Set E), ⟪x - centroid μ K, v⟫ • (x - centroid μ K) ∂μ
  map_add' v w := by
    have hv : IntegrableOn (fun x : E => ⟪x - centroid μ K, v⟫ • (x - centroid μ K))
        (K : Set E) μ :=
      (((continuous_id.sub continuous_const).inner continuous_const).smul
        (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact K.isCompact
    have hw : IntegrableOn (fun x : E => ⟪x - centroid μ K, w⟫ • (x - centroid μ K))
        (K : Set E) μ :=
      (((continuous_id.sub continuous_const).inner continuous_const).smul
        (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact K.isCompact
    have heq : (fun x : E => ⟪x - centroid μ K, v + w⟫ • (x - centroid μ K)) =
        fun x => ⟪x - centroid μ K, v⟫ • (x - centroid μ K) +
          ⟪x - centroid μ K, w⟫ • (x - centroid μ K) := by
      ext x; rw [inner_add_right, add_smul]
    rw [heq, setAverage_eq, setAverage_eq, setAverage_eq, integral_add hv hw, smul_add]
  map_smul' c v := by
    have heq : (fun x : E => ⟪x - centroid μ K, c • v⟫ • (x - centroid μ K)) =
        fun x => c • (⟪x - centroid μ K, v⟫ • (x - centroid μ K)) := by
      ext x; rw [inner_smul_right, mul_smul]
    rw [heq, setAverage_eq, setAverage_eq, integral_smul, smul_comm]
    rfl

omit [FiniteDimensional ℝ E] in
lemma covarianceOp_apply (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (v : E) :
    covarianceOp μ K v = ⨍ x in (K : Set E), ⟪x - centroid μ K, v⟫ • (x - centroid μ K) ∂μ := by
  rfl

/-- Bilinear form of the covariance operator:
`⟪covarianceOp μ K v, w⟫ = ⨍ x in K, ⟪x - centroid μ K, v⟫ * ⟪x - centroid μ K, w⟫ ∂μ`. -/
theorem inner_covarianceOp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (v w : E) :
    ⟪covarianceOp μ K v, w⟫ =
      ⨍ x in (K : Set E), ⟪x - centroid μ K, v⟫ * ⟪x - centroid μ K, w⟫ ∂μ := by
  let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) w
  have hi : IntegrableOn (fun x : E => ⟪x - centroid μ K, v⟫ • (x - centroid μ K))
      (K : Set E) μ :=
    (((continuous_id.sub continuous_const).inner continuous_const).smul
      (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact K.isCompact
  have hLw : ∀ y : E, ⟪y, w⟫ = L y := fun y => by simp [L, real_inner_comm]
  rw [covarianceOp_apply, setAverage_eq, setAverage_eq, hLw, map_smul, ← L.integral_comp_comm hi]
  congr 1
  refine setIntegral_congr_fun K.isClosed.measurableSet fun x _ => ?_
  rw [← hLw, inner_smul_left, RCLike.conj_to_real]

/-- Quadratic form of the covariance operator:
`⟪covarianceOp μ K v, v⟫ = ⨍ x in K, ⟪x - centroid μ K, v⟫ ^ 2 ∂μ`. -/
theorem inner_covarianceOp_self (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (v : E) :
    ⟪covarianceOp μ K v, v⟫ = ⨍ x in (K : Set E), ⟪x - centroid μ K, v⟫ ^ 2 ∂μ := by
  simp_rw [inner_covarianceOp, sq]

/-- The covariance operator is symmetric. -/
theorem covarianceOp_isSymmetric (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) : (covarianceOp μ K).IsSymmetric := by
  intro v w
  rw [inner_covarianceOp, real_inner_comm (covarianceOp μ K w) v, inner_covarianceOp]
  congr 1; ext x; ring

/-- The covariance operator is positive semidefinite. -/
theorem inner_covarianceOp_self_nonneg (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) (v : E) : 0 ≤ ⟪covarianceOp μ K v, v⟫ := by
  rw [inner_covarianceOp_self, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg K.isClosed.measurableSet fun _ _ => sq_nonneg _)

/-- For a convex body of positive add-Haar measure, the covariance operator is strictly positive
definite. -/
theorem inner_covarianceOp_self_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) {v : E} (hv : v ≠ 0) :
    0 < ⟪covarianceOp μ K v, v⟫ := by
  have hfin : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hreal_pos : 0 < μ.real (K : Set E) := ENNReal.toReal_pos hK hfin
  rw [inner_covarianceOp_self, setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.mpr hreal_pos) ?_
  have hc_int : centroid μ K ∈ interior (K : Set E) := centroid_mem_interior μ K hK
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (centroid μ K) hc_int
  set y : E := centroid μ K + (r / 2) • (‖v‖⁻¹ • v)
  have hy_ball : y ∈ ball (centroid μ K) r := by
    rw [mem_ball, dist_eq_norm]
    have hsub : y - centroid μ K = (r / 2) • (‖v‖⁻¹ • v) := by simp [y]
    rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
    exact half_lt_self hr_pos
  have hy_inner : 0 < ⟪y - centroid μ K, v⟫ := by
    have hsub : y - centroid μ K = (r / 2) • (‖v‖⁻¹ • v) := by simp [y]
    rw [hsub, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmul : r / 2 * (‖v‖⁻¹ * ‖v‖ ^ 2) = r / 2 * ‖v‖ := by field_simp [hv_pos.ne']
    rw [hmul]
    positivity
  set U : Set E := ball (centroid μ K) r ∩ {x : E | 0 < ⟪x - centroid μ K, v⟫}
  have hU_open : IsOpen U :=
    isOpen_ball.inter (isOpen_lt continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const))
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨y, hy_ball, hy_inner⟩
  have hU_sub : U ⊆ (K : Set E) := fun x hx => interior_subset (hr_sub hx.1)
  have hint_nn : 0 ≤ ∫ x in (K : Set E), ⟪x - centroid μ K, v⟫ ^ 2 ∂μ :=
    setIntegral_nonneg K.isClosed.measurableSet fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hint_nn fun heq => ?_
  have hint_sq : IntegrableOn (fun x : E => ⟪x - centroid μ K, v⟫ ^ 2) (K : Set E) μ :=
    (((continuous_id.sub continuous_const).inner continuous_const).pow
      2).continuousOn.integrableOn_compact K.isCompact
  have hae0 : (fun x : E => ⟪x - centroid μ K, v⟫ ^ 2) =ᵐ[μ.restrict (K : Set E)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint_sq).mp heq.symm
  have hsub_ne : U ⊆ {x : E | ⟪x - centroid μ K, v⟫ ^ 2 ≠ 0} := fun x hx =>
    pow_ne_zero 2 (show 0 < ⟪x - centroid μ K, v⟫ from hx.2).ne'
  have h1 : μ.restrict (K : Set E) {x : E | ⟪x - centroid μ K, v⟫ ^ 2 ≠ 0} = 0 := ae_iff.mp hae0
  have h2 : μ U ≤ μ.restrict (K : Set E) {x : E | ⟪x - centroid μ K, v⟫ ^ 2 ≠ 0} := by
    rw [Measure.restrict_apply' K.isClosed.measurableSet]
    exact measure_mono (subset_inter hsub_ne hU_sub)
  exact hU_pos.ne' (le_antisymm (h2.trans_eq h1) bot_le)

omit [FiniteDimensional ℝ E] in
/-- Scaling the measure by a positive finite constant preserves the covariance operator. -/
theorem covarianceOp_smul_measure (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    [IsFiniteMeasureOnCompacts (c • μ)] :
    covarianceOp (c • μ) K = covarianceOp μ K := by
  ext v
  rw [covarianceOp_apply, covarianceOp_apply, centroid_smul_measure μ K hc hct,
    setAverage_eq', setAverage_eq', smul_apply, smul_eq_mul, Measure.restrict_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hct), smul_smul, mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc hct, mul_one]

/-- All additive Haar measures on `E` yield the same covariance operator. -/
theorem covarianceOp_addHaar_eq_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) : covarianceOp μ K = covarianceOp volume K := by
  obtain ⟨c, hc0, hct, hμ⟩ := addHaar_eq_smul_volume μ
  ext v
  rw [covarianceOp_apply, covarianceOp_apply, centroid_addHaar_eq_volume μ K, hμ,
    setAverage_eq', setAverage_eq', smul_apply, smul_eq_mul, Measure.restrict_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), smul_smul, mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc0 hct, mul_one]

/-- The trace of the covariance operator equals the centered mean squared norm:
`trace (covarianceOp μ K) = ⨍ x in K, ‖x - centroid μ K‖ ^ 2 ∂μ`. -/
theorem trace_covarianceOp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : ConvexBody E) :
    LinearMap.trace ℝ E (covarianceOp μ K) =
      ⨍ x in (K : Set E), ‖x - centroid μ K‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  have hdiag : ∀ i, LinearMap.toMatrix b.toBasis b.toBasis (covarianceOp μ K) i i =
      ⟪covarianceOp μ K (b i), b i⟫ := fun i => by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  simp_rw [Matrix.diag_apply, hdiag, inner_covarianceOp_self, setAverage_eq]
  have hint_i : ∀ i : Fin (Module.finrank ℝ E),
      IntegrableOn (fun x : E => ⟪x - centroid μ K, b i⟫ ^ 2) (K : Set E) μ := fun i =>
    (((continuous_id.sub continuous_const).inner continuous_const).pow
      2).continuousOn.integrableOn_compact K.isCompact
  have hsum_int : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      IntegrableOn (fun x : E => ∑ i ∈ s, ⟪x - centroid μ K, b i⟫ ^ 2) (K : Set E) μ ∧
        ∑ i ∈ s, ∫ x in (K : Set E), ⟪x - centroid μ K, b i⟫ ^ 2 ∂μ =
          ∫ x in (K : Set E), ∑ i ∈ s, ⟪x - centroid μ K, b i⟫ ^ 2 ∂μ := fun s => by
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨by simp, by simp⟩
    | cons a s ha ih =>
      have hadd : IntegrableOn
          (fun x : E => ⟪x - centroid μ K, b a⟫ ^ 2 + ∑ i ∈ s, ⟪x - centroid μ K, b i⟫ ^ 2)
          (K : Set E) μ := (hint_i a).add ih.1
      have hcons : (fun x : E => ∑ i ∈ s.cons a ha, ⟪x - centroid μ K, b i⟫ ^ 2) =
          fun x => ⟪x - centroid μ K, b a⟫ ^ 2 + ∑ i ∈ s, ⟪x - centroid μ K, b i⟫ ^ 2 := by
        ext x; exact Finset.sum_cons ha
      refine ⟨hcons ▸ hadd, ?_⟩
      rw [Finset.sum_cons, ih.2, hcons, integral_add (hint_i a) ih.1]
  rw [← Finset.smul_sum, (hsum_int Finset.univ).2]
  congr 1
  refine setIntegral_congr_fun K.isClosed.measurableSet fun x _ => ?_
  have hparseval := b.sum_inner_mul_inner (x - centroid μ K) (x - centroid μ K)
  rw [real_inner_self_eq_norm_sq] at hparseval
  simpa only [sq, real_inner_comm (b _)] using hparseval

/-- Affine equivariance of the covariance operator:
for `K' = A '' K` (`A : E ≃ᵃ[ℝ] E`) and `μ K ≠ 0`,
`covarianceOp μ K' = A.linear ∘ₗ covarianceOp μ K ∘ₗ A.linear†`. -/
theorem covarianceOp_affineEquiv_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {K K' : ConvexBody E} (A : E ≃ᵃ[ℝ] E) (hK : μ (K : Set E) ≠ 0)
    (hK' : (K' : Set E) = A '' (K : Set E)) :
    covarianceOp μ K' =
      (A.linear : E →ₗ[ℝ] E).comp
        ((covarianceOp μ K).comp (LinearMap.adjoint (A.linear : E →ₗ[ℝ] E))) := by
  have hc' : centroid μ K' = A (centroid μ K) := centroid_affineEquiv_eq μ A hK hK'
  ext v
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_covarianceOp, hK', hc',
    setAverage_image_affineEquiv μ A K.isClosed.measurableSet
      (fun y => ⟪y - A (centroid μ K), v⟫ * ⟪y - A (centroid μ K), w⟫)]
  have hsub : ∀ x : E, A x - A (centroid μ K) = (A.linear : E →ₗ[ℝ] E) (x - centroid μ K) :=
    fun x => by
      have h := A.map_vadd (centroid μ K) (x - centroid μ K)
      have hadd : (x - centroid μ K) +ᵥ centroid μ K = x := by
        rw [vadd_eq_add, sub_add_cancel]
      rw [hadd, vadd_eq_add] at h
      exact (eq_sub_of_add_eq h.symm).symm
  have hrew : (fun x : E => ⟪A x - A (centroid μ K), v⟫ * ⟪A x - A (centroid μ K), w⟫) =
      fun x => ⟪x - centroid μ K, LinearMap.adjoint (A.linear : E →ₗ[ℝ] E) v⟫ *
        ⟪x - centroid μ K, LinearMap.adjoint (A.linear : E →ₗ[ℝ] E) w⟫ := by
    ext x
    rw [hsub x, ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right]
  rw [hrew, ← inner_covarianceOp, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

@[deprecated det_adjoint_eq_det (since := "2026-12-07")]
alias det_adjoint_real := det_adjoint_eq_det

/-- Determinant of the covariance operator is strictly positive when `μ K ≠ 0`. -/
theorem det_covarianceOp_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (hK : μ (K : Set E) ≠ 0) :
    0 < LinearMap.det (covarianceOp μ K) := by
  have hsymm := covarianceOp_isSymmetric μ K
  rw [isSymmetric_det_eq_prod_eigenvalues hsymm]
  refine Finset.prod_pos fun i _ => ?_
  let b := hsymm.eigenvectorBasis rfl
  have hbi_ne : b i ≠ 0 := by
    intro h0
    have hnorm := b.orthonormal.1 i
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hpos := inner_covarianceOp_self_pos μ K hK hbi_ne
  rw [hsymm.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hpos
  exact hpos

/-- Scaling of the covariance determinant under an affine equivalence `A : E ≃ᵃ[ℝ] E`:
`det Cov(A(K)) = (det A.linear)² * det Cov(K)`. -/
theorem det_covarianceOp_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {K K' : ConvexBody E} (A : E ≃ᵃ[ℝ] E) (hK : μ (K : Set E) ≠ 0)
    (hK' : (K' : Set E) = A '' (K : Set E)) :
    LinearMap.det (covarianceOp μ K') =
      LinearMap.det (A.linear : E →ₗ[ℝ] E) ^ 2 * LinearMap.det (covarianceOp μ K) := by
  rw [covarianceOp_affineEquiv_eq μ A hK hK', LinearMap.det_comp, LinearMap.det_comp,
    det_adjoint_eq_det]
  ring

end CovarianceOperator

/-! ### 2. The Isotropic Constant `L_K` and Affine Invariance -/

section IsotropicConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **isotropic constant** `L_K` of a convex body `K : ConvexBody E`:
$$L_K := \frac{(\det \operatorname{Cov}(K))^{1 / (2d)}}{\operatorname{vol}(K)^{1 / d}}.$$ -/
noncomputable def isotropicConstant (K : ConvexBody E) : ℝ :=
  LinearMap.det (covarianceOp volume K) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) /
    volume.real (K : Set E) ^ (1 / (Module.finrank ℝ E : ℝ))

/-- `L_K > 0` for every convex body of positive volume. -/
theorem isotropicConstant_pos (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    0 < isotropicConstant K := by
  unfold isotropicConstant
  have hdet := det_covarianceOp_pos volume K hK
  have hvol := ENNReal.toReal_pos hK K.isCompact.measure_lt_top.ne
  exact div_pos (Real.rpow_pos_of_pos hdet _) (Real.rpow_pos_of_pos hvol _)

/-- Square of the isotropic constant:
`L_K² = (det Cov(K))^(1 / d) / vol(K)^(2 / d)`. -/
theorem isotropicConstant_sq [Nontrivial E] (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    isotropicConstant K ^ 2 =
      LinearMap.det (covarianceOp volume K) ^ (1 / (Module.finrank ℝ E : ℝ)) /
        volume.real (K : Set E) ^ (2 / (Module.finrank ℝ E : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hdet_nn : 0 ≤ LinearMap.det (covarianceOp volume K) :=
    (det_covarianceOp_pos volume K hK).le
  have hvol_nn : 0 ≤ volume.real (K : Set E) := measureReal_nonneg
  unfold isotropicConstant
  rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hdet_nn, ← Real.rpow_mul hvol_nn]
  congr 1
  · congr 1; push_cast; dsimp only [d]; field_simp [hd_pos.ne']
  · congr 1; push_cast; ring

/-- **Affine invariance of the isotropic constant:**
for any invertible affine map `A : E ≃ᵃ[ℝ] E` and positive-volume convex body `K`,
`isotropicConstant (A '' K) = isotropicConstant K`. -/
theorem isotropicConstant_affineEquiv_eq [Nontrivial E]
    {K K' : ConvexBody E} (A : E ≃ᵃ[ℝ] E) (hK : volume (K : Set E) ≠ 0)
    (hK' : (K' : Set E) = A '' (K : Set E)) :
    isotropicConstant K' = isotropicConstant K := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hdetA_ne : |LinearMap.det (A.linear : E →ₗ[ℝ] E)| ≠ 0 := by
    have hdet_mul : LinearMap.det (A.linear.symm : E →ₗ[ℝ] E) *
        LinearMap.det (A.linear : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (A.linear.symm : E →ₗ[ℝ] E) ∘ₗ (A.linear : E →ₗ[ℝ] E) = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    exact abs_ne_zero.mpr fun h0 => by simp [h0] at hdet_mul
  have hdetA_pos : 0 < |LinearMap.det (A.linear : E →ₗ[ℝ] E)| :=
    lt_of_le_of_ne (abs_nonneg _) hdetA_ne.symm
  have hvol' : volume.real (K' : Set E) =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * volume.real (K : Set E) := by
    have hAimg : (K' : Set E) = A 0 +ᵥ (A.linear : E →ₗ[ℝ] E) '' (K : Set E) := by
      rw [hK']
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
        simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) x).symm
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
    rw [Measure.real, hAimg, measure_vadd, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  have hdet' := det_covarianceOp_affineEquiv volume A hK hK'
  have hsq_abs : LinearMap.det (A.linear : E →ₗ[ℝ] E) ^ 2 =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| ^ 2 := (sq_abs _).symm
  have hdetK_pos := det_covarianceOp_pos volume K hK
  have hvolK_pos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos hK K.isCompact.measure_lt_top.ne
  unfold isotropicConstant
  rw [hdet', hsq_abs, hvol', Real.mul_rpow (sq_nonneg _) hdetK_pos.le,
    Real.mul_rpow hdetA_pos.le hvolK_pos.le]
  have hrpow_sq : (|LinearMap.det (A.linear : E →ₗ[ℝ] E)| ^ 2) ^ (1 / (2 * (d : ℝ))) =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdetA_pos.le]
    congr 1; push_cast; field_simp [hd_pos.ne']
  rw [hrpow_sq]
  have hfac_ne : |LinearMap.det (A.linear : E →ₗ[ℝ] E)| ^ (1 / (d : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hdetA_pos _).ne'
  exact mul_div_mul_left _ _ hfac_ne

/-- **AM–GM Second-Moment Upper Bound on `L_K`:**
for every convex body `K` of positive volume in dimension `d ≥ 1`,
`d * L_K² ≤ (⨍ x in K, ‖x - centroid K‖²) / vol(K)^(2 / d)`. -/
theorem finrank_mul_isotropicConstant_sq_le [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    (Module.finrank ℝ E : ℝ) * isotropicConstant K ^ 2 ≤
      (⨍ x in (K : Set E), ‖x - centroid volume K‖ ^ 2) /
        volume.real (K : Set E) ^ (2 / (Module.finrank ℝ E : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsymm := covarianceOp_isSymmetric volume K
  let lam : Fin d → ℝ := hsymm.eigenvalues rfl
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i => by
    let b := hsymm.eigenvectorBasis rfl
    have hnn := inner_covarianceOp_self_nonneg volume K (b i)
    rw [hsymm.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hnn
    exact hnn
  have hamgm : (∏ i : Fin d, lam i) ^ (1 / (d : ℝ)) ≤ (∑ i : Fin d, lam i) / (d : ℝ) := by
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ) / (d : ℝ)) lam
      (fun _ _ => by positivity)
      (by simp [hd_pos.ne'])
      (fun i _ => hlam_nn i)
    have hprod_rpow : ∀ s : Finset (Fin d),
        ∏ i ∈ s, lam i ^ (1 / (d : ℝ)) = (∏ i ∈ s, lam i) ^ (1 / (d : ℝ)) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hlam_nn a) (Finset.prod_nonneg fun i _ => hlam_nn i)]
    have hlhs := hprod_rpow Finset.univ
    have hrhs : ∑ i : Fin d, (1 / (d : ℝ)) * lam i = (∑ i : Fin d, lam i) / (d : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rwa [hlhs, hrhs] at h
  have hdet_le : (d : ℝ) * LinearMap.det (covarianceOp volume K) ^ (1 / (d : ℝ)) ≤
      ⨍ x in (K : Set E), ‖x - centroid volume K‖ ^ 2 := by
    rw [isSymmetric_det_eq_prod_eigenvalues hsymm, ← trace_covarianceOp volume K,
      isSymmetric_trace_eq_sum_eigenvalues hsymm]
    exact (le_div_iff₀' hd_pos).mp hamgm
  rw [isotropicConstant_sq K hK, mul_div_assoc']
  exact div_le_div_of_nonneg_right hdet_le (Real.rpow_nonneg measureReal_nonneg _)

end IsotropicConstant

/-! ### 3. Isotropic Position: Existence, `O(E)`-Uniqueness, and Second-Moment Minimization -/

section IsotropicPosition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A convex body `K : ConvexBody E` is in **isotropic position** if it has unit volume, centroid
at the origin, and scalar covariance operator `Cov(K) = L_K² · id`. -/
@[expose]
def IsIsotropicPosition (K : ConvexBody E) : Prop :=
  volume.real (K : Set E) = 1 ∧
  centroid volume K = 0 ∧
  covarianceOp volume K = (isotropicConstant K ^ 2) • LinearMap.id

lemma IsIsotropicPosition.volume_ne_zero {K : ConvexBody E} (hK : IsIsotropicPosition K) :
    volume (K : Set E) ≠ 0 := by
  intro h0
  have h1 := hK.1
  rw [Measure.real, h0, ENNReal.toReal_zero] at h1
  norm_num at h1

/-- In isotropic position, the directional second moment in any direction `u` is `L_K² ‖u‖²`. -/
theorem IsIsotropicPosition.integral_inner_sq {K : ConvexBody E} (hK : IsIsotropicPosition K)
    (u : E) :
    ∫ x in (K : Set E), ⟪x, u⟫ ^ 2 = isotropicConstant K ^ 2 * ‖u‖ ^ 2 := by
  have hcov := inner_covarianceOp_self volume K u
  rw [hK.2.2, hK.2.1, setAverage_eq, hK.1, inv_one, one_smul] at hcov
  simp only [sub_zero, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hcov
  exact hcov.symm

/-- In isotropic position, the second moment equals `d * L_K²`. -/
theorem IsIsotropicPosition.secondMoment_eq {K : ConvexBody E} (hK : IsIsotropicPosition K) :
    ∫ x in (K : Set E), ‖x‖ ^ 2 = (Module.finrank ℝ E : ℝ) * isotropicConstant K ^ 2 := by
  have htr := trace_covarianceOp volume K
  rw [hK.2.2, hK.2.1, setAverage_eq, hK.1, inv_one, one_smul, map_smul, LinearMap.trace_id,
    smul_eq_mul] at htr
  simpa only [sub_zero, mul_comm] using htr.symm

/-- **Existence of Isotropic Position:**
every convex body `K` of positive volume in positive dimension has an affine image `K' = A '' K`
in isotropic position. -/
theorem exists_isotropicPosition [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    ∃ (A : E ≃ᵃ[ℝ] E) (K' : ConvexBody E),
      (K' : Set E) = A '' (K : Set E) ∧ IsIsotropicPosition K' := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsymm := covarianceOp_isSymmetric volume K
  let b := hsymm.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hsymm.eigenvalues rfl
  have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i => by
    have hbi_ne : b i ≠ 0 := by
      intro h0
      have hn := b.orthonormal.1 i
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hp := inner_covarianceOp_self_pos volume K hK hbi_ne
    rw [hsymm.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hp
    exact hp
  -- Construct `T = Cov(K)^(-1/2)` and scale by `α` to achieve unit volume.
  set detCov : ℝ := LinearMap.det (covarianceOp volume K)
  have hdetCov_pos : 0 < detCov := det_covarianceOp_pos volume K hK
  have hvol_pos : 0 < volume.real (K : Set E) := ENNReal.toReal_pos hK K.isCompact.measure_lt_top.ne
  set α : ℝ := isotropicConstant K
  have hα_pos : 0 < α := isotropicConstant_pos K hK
  let w : Fin d → ℝ := fun i => α * (Real.sqrt (lam i))⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i => by
    have := Real.sqrt_pos.mpr (hlam_pos i); positivity
  let Lmap : E →ₗ[ℝ] E := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal w)
  let Linv : E →ₗ[ℝ] E := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun i => (w i)⁻¹)
  have hL_apply : ∀ i, Lmap (b i) = w i • b i := fun i => by
    change Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal w) (b.toBasis i) = _
    rw [Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  have hLinv_apply : ∀ i, Linv (b i) = (w i)⁻¹ • b i := fun i => by
    change Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun i => (w i)⁻¹) (b.toBasis i) = _
    rw [Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  let L : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap Lmap Linv
    (b.toBasis.ext fun i => by
      change Lmap (Linv (b i)) = b i
      rw [hLinv_apply, map_smul, hL_apply, smul_smul, inv_mul_cancel₀ (hw_pos i).ne', one_smul])
    (b.toBasis.ext fun i => by
      change Linv (Lmap (b i)) = b i
      rw [hL_apply, map_smul, hLinv_apply, smul_smul, mul_inv_cancel₀ (hw_pos i).ne', one_smul])
  have hL_symm : (L : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have hinner : ∀ u v : E, ⟪L u, v⟫ = ∑ i, w i * ⟪b i, u⟫ * ⟪b i, v⟫ := fun u v => by
      conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
      simp only [map_sum, map_smul, show ∀ i, L (b i) = w i • b i from hL_apply, sum_inner,
        inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]; ring
      · intro j _ hji; rw [b.orthonormal.2 hji, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change ⟪L x, y⟫ = ⟪x, L y⟫
    rw [hinner x y, real_inner_comm (L y) x, hinner y x]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hL_adj : LinearMap.adjoint (L : E →ₗ[ℝ] E) = (L : E →ₗ[ℝ] E) :=
    LinearMap.IsSymmetric.adjoint_eq hL_symm
  have hdetL : LinearMap.det (L : E →ₗ[ℝ] E) = (volume.real (K : Set E))⁻¹ := by
    change LinearMap.det Lmap = _
    rw [← LinearMap.det_toMatrix b.toBasis]
    simp only [Lmap, LinearMap.toMatrix_toLin, Matrix.det_diagonal]
    have hprod_w : ∏ i : Fin d, w i = α ^ d * (∏ i : Fin d, Real.sqrt (lam i))⁻¹ := by
      simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib]
    have hprod_sqrt : ∏ i : Fin d, Real.sqrt (lam i) = Real.sqrt detCov := by
      rw [show detCov = ∏ i : Fin d, lam i from isSymmetric_det_eq_prod_eigenvalues hsymm]
      exact (Real.sqrt_prod (Finset.univ : Finset (Fin d)) (fun i _ => (hlam_pos i).le)).symm
    have hα_pow : α ^ d = Real.sqrt detCov / volume.real (K : Set E) := by
      dsimp only [α, isotropicConstant]
      rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul hdetCov_pos.le, ← Real.rpow_mul hvol_pos.le,
        one_div_mul_cancel hd_pos.ne', Real.rpow_one, Real.sqrt_eq_rpow]
      congr 1
      have hexp : 1 / (2 * (d : ℝ)) * (d : ℝ) = 1 / 2 := by field_simp [hd_pos.ne']
      rw [hexp]
    rw [hprod_w, hprod_sqrt, hα_pow, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hdetCov_pos).ne', one_div]
  let A : E ≃ᵃ[ℝ] E :=
    (AffineEquiv.constVAdd ℝ E (-(centroid volume K))).trans L.toAffineEquiv
  have hA_apply : ∀ x : E, A x = L (x - centroid volume K) := fun x => by
    simp [A, vadd_eq_add, neg_add_eq_sub]
  have hA_lin : A.linear = L := by
    ext x
    have h1 := A.map_vadd (0 : E) x
    rw [vadd_eq_add, add_zero, hA_apply x, hA_apply 0, zero_sub, map_sub, map_neg,
      vadd_eq_add, ← sub_eq_add_neg] at h1
    exact (sub_left_inj.mp h1).symm
  have hA_eq_add : ∀ x : E, A x = L x + A 0 := fun x => by
    rw [hA_apply x, hA_apply 0, zero_sub, map_sub, map_neg, sub_eq_add_neg]
  let K' : ConvexBody E := mapLinear L.toContinuousLinearMap K + bodySingleton (A 0)
  have hK'_coe : (K' : Set E) = A '' (K : Set E) := by
    ext y
    simp only [K', ConvexBody.coe_add, coe_mapLinear, coe_bodySingleton, Set.mem_add,
      Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      exact ⟨x, hx, hA_eq_add x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, A 0, rfl, (hA_eq_add x).symm⟩
  refine ⟨A, K', hK'_coe, ?_, ?_, ?_⟩
  · -- Unit volume
    have hAimg : (K' : Set E) = A 0 +ᵥ (L : E →ₗ[ℝ] E) '' (K : Set E) := by
      rw [hK'_coe]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨L x, ⟨x, hx, rfl⟩, by dsimp only; rw [vadd_eq_add, add_comm, hA_eq_add x]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by dsimp only; rw [vadd_eq_add, add_comm, hA_eq_add x]; rfl⟩
    rw [Measure.real, hAimg, measure_vadd, Measure.addHaar_image_linearMap, hdetL,
      abs_of_pos (inv_pos.mpr hvol_pos), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hvol_pos.le), ← Measure.real,
      inv_mul_cancel₀ hvol_pos.ne']
  · -- Centroid at 0
    rw [centroid_affineEquiv_eq volume A hK hK'_coe, hA_apply, sub_self, map_zero]
  · -- Covariance operator = `L_{K'}² • id`
    rw [isotropicConstant_affineEquiv_eq A hK hK'_coe,
      covarianceOp_affineEquiv_eq volume A hK hK'_coe, hA_lin, hL_adj]
    apply b.toBasis.ext
    intro i
    change L (covarianceOp volume K (L (b i))) = (α ^ 2) • b i
    rw [show L (b i) = w i • b i from hL_apply i, map_smul,
      hsymm.apply_eigenvectorBasis rfl i, map_smul, map_smul,
      show L (b i) = w i • b i from hL_apply i, smul_smul, smul_smul]
    congr 1
    dsimp only [w]
    have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_pos i).le
    change α * (Real.sqrt (lam i))⁻¹ * lam i * (α * (Real.sqrt (lam i))⁻¹) = α ^ 2
    calc
      α * (Real.sqrt (lam i))⁻¹ * lam i * (α * (Real.sqrt (lam i))⁻¹)
        = α ^ 2 * (lam i / Real.sqrt (lam i) ^ 2) := by ring
      _ = α ^ 2 * 1 := by rw [hsq, div_self (hlam_pos i).ne']
      _ = α ^ 2 := mul_one _

/-- **`O(E)`-Uniqueness of Isotropic Position:**
if both `K` and `K' = A '' K` are in isotropic position, then `A` is a linear orthogonal
transformation (`A 0 = 0` and `‖A.linear x‖ = ‖x‖` for all `x`). -/
theorem isIsotropicPosition_unique_orthogonal [Nontrivial E]
    {K K' : ConvexBody E} {A : E ≃ᵃ[ℝ] E}
    (hK : IsIsotropicPosition K) (hK' : IsIsotropicPosition K')
    (himg : (K' : Set E) = A '' (K : Set E)) :
    A 0 = 0 ∧ ∀ x : E, ‖A.linear x‖ = ‖x‖ := by
  have hK0 : volume (K : Set E) ≠ 0 := hK.volume_ne_zero
  have hA0 : A 0 = 0 := by
    have hc := centroid_affineEquiv_eq volume A hK0 himg
    rw [hK.2.1, hK'.2.1] at hc
    exact hc.symm
  have hL_eq : isotropicConstant K' = isotropicConstant K :=
    isotropicConstant_affineEquiv_eq A hK0 himg
  have hL_pos : 0 < isotropicConstant K := isotropicConstant_pos K hK0
  have hcov := covarianceOp_affineEquiv_eq volume A hK0 himg
  rw [hK'.2.2, hK.2.2, hL_eq] at hcov
  have hcomp : (A.linear : E →ₗ[ℝ] E).comp (LinearMap.adjoint (A.linear : E →ₗ[ℝ] E)) =
      LinearMap.id := by
    ext v
    have hv := LinearMap.congr_fun hcov v
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, map_smul] at hv
    exact (smul_right_injective E (pow_ne_zero 2 hL_pos.ne')) hv.symm
  have hcomp_left : (LinearMap.adjoint (A.linear : E →ₗ[ℝ] E)).comp (A.linear : E →ₗ[ℝ] E) =
      LinearMap.id := by
    have h1 : ((A.linear.symm : E →ₗ[ℝ] E).comp (A.linear : E →ₗ[ℝ] E)).comp
        (LinearMap.adjoint (A.linear : E →ₗ[ℝ] E)) = (A.linear.symm : E →ₗ[ℝ] E) := by
      rw [LinearMap.comp_assoc, hcomp, LinearMap.comp_id]
    have hinv : (A.linear.symm : E →ₗ[ℝ] E).comp (A.linear : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; simp
    rw [hinv, LinearMap.id_comp] at h1
    rw [h1]
    exact hinv
  refine ⟨hA0, fun x => ?_⟩
  have hsq : ‖A.linear x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪(A.linear : E →ₗ[ℝ] E) x, (A.linear : E →ₗ[ℝ] E) x⟫ = ⟪x, x⟫
    rw [← LinearMap.adjoint_inner_left]
    have hx := LinearMap.congr_fun hcomp_left x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx
    rw [hx]
  nlinarith [norm_nonneg (A.linear x), norm_nonneg x]

/-- **Second-Moment Minimization Characterization of Isotropic Position:**
among all unit-volume affine images of `K`, isotropic position minimizes `∫ x in K', ‖x‖²`. -/
theorem isIsotropicPosition_minimizes_secondMoment [Nontrivial E]
    {K K' : ConvexBody E} {A : E ≃ᵃ[ℝ] E}
    (hK : IsIsotropicPosition K) (himg : (K' : Set E) = A '' (K : Set E))
    (hvol' : volume.real (K' : Set E) = 1) :
    ∫ x in (K : Set E), ‖x‖ ^ 2 ≤ ∫ x in (K' : Set E), ‖x‖ ^ 2 := by
  have hK0 : volume (K : Set E) ≠ 0 := hK.volume_ne_zero
  have hK'0 : volume (K' : Set E) ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hvol'; norm_num at hvol'
  have h1 := finrank_mul_isotropicConstant_sq_le K' hK'0
  rw [hvol', Real.one_rpow, div_one, setAverage_eq, hvol', inv_one, one_smul,
    isotropicConstant_affineEquiv_eq A hK0 himg, ← hK.secondMoment_eq] at h1
  set c := centroid volume K'
  have hsq_eq : ∀ x : E, ‖x - c‖ ^ 2 = (‖x‖ ^ 2 - 2 * ⟪x - c, c⟫) - ‖c‖ ^ 2 := fun x => by
    have := norm_sub_sq_real x c
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hi_norm : IntegrableOn (fun x : E => ‖x‖ ^ 2) (K' : Set E) volume :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact K'.isCompact
  have hi_in : IntegrableOn (fun x : E => 2 * ⟪x - c, c⟫) (K' : Set E) volume :=
    (continuous_const.mul ((continuous_id.sub continuous_const).inner
      continuous_const)).continuousOn.integrableOn_compact K'.isCompact
  have hi_diff : IntegrableOn (fun x : E => ‖x‖ ^ 2 - 2 * ⟪x - c, c⟫) (K' : Set E) volume :=
    hi_norm.sub hi_in
  have hi_const : IntegrableOn (fun _ : E => ‖c‖ ^ 2) (K' : Set E) volume :=
    integrableOn_const K'.isCompact.measure_lt_top.ne
  have hcent0 : ∫ x in (K' : Set E), (2 * ⟪x - c, c⟫) = 0 := by
    rw [integral_const_mul, integral_inner_sub_centroid_eq_zero volume K' hK'0 c, mul_zero]
  have hexp : ∫ x in (K' : Set E), ‖x - c‖ ^ 2 =
      (∫ x in (K' : Set E), ‖x‖ ^ 2) - ‖c‖ ^ 2 := by
    simp_rw [hsq_eq]
    rw [integral_sub hi_diff hi_const, integral_sub hi_norm hi_in, hcent0, sub_zero,
      setIntegral_const, hvol', smul_eq_mul, one_mul]
  rw [hexp] at h1
  nlinarith [sq_nonneg ‖c‖]

end IsotropicPosition

/-! ### 4. Sharp Ball Lower Bound and John Upper Bounds on `L_K` -/

section IsotropicBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The covariance operator of a centered Euclidean unit ball is a positive scalar multiple of the
identity. -/
theorem covarianceOp_bodyClosedBall_eq_smul_id [Nontrivial E] :
    ∃ c : ℝ, 0 < c ∧
      covarianceOp volume (bodyClosedBall (0 : E) zero_le_one) = c • LinearMap.id := by
  let B : ConvexBody E := bodyClosedBall (0 : E) zero_le_one
  have hB0 : volume (B : Set E) ≠ 0 := by
    rw [coe_bodyClosedBall]; exact (measure_closedBall_pos volume 0 one_pos).ne'
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set u₀ : E := ‖v₀‖⁻¹ • v₀
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set c : ℝ := ⟪covarianceOp volume B u₀, u₀⟫
  have hc_pos : 0 < c := inner_covarianceOp_self_pos volume B hB0 (by
    intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀)
  -- For any unit vector `v`, a Householder reflection maps `u₀` to `v` and fixes `B`.
  have hunit : ∀ v : E, ‖v‖ = 1 → ⟪covarianceOp volume B v, v⟫ = c := fun v hv => by
    by_cases hvu : v = u₀
    · rw [hvu]
    · set w : E := ‖u₀ - v‖⁻¹ • (u₀ - v)
      have hne : u₀ - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvu)
      have hwn : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      let R : E ≃ₗ[ℝ] E := (reflectHyperplane hwn).toLinearEquiv
      have hR_img : (B : Set E) = R.toAffineEquiv '' (B : Set E) := by
        rw [coe_bodyClosedBall]
        ext y
        simp only [LinearEquiv.coe_toAffineEquiv, mem_image, mem_closedBall_zero_iff]
        constructor
        · intro hy
          refine ⟨R y, ?_, reflectHyperplane_involutive hwn y⟩
          change ‖reflectHyperplane hwn y‖ ≤ 1
          rwa [(reflectHyperplane hwn).norm_map y]
        · rintro ⟨x, hx, rfl⟩
          change ‖reflectHyperplane hwn x‖ ≤ 1
          rwa [(reflectHyperplane hwn).norm_map x]
      have hR_symm : (R : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
        change ⟪reflectHyperplane hwn x, y⟫ = ⟪x, reflectHyperplane hwn y⟫
        simp only [reflectHyperplane_apply, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        rw [real_inner_comm y w]
        ring
      have hR_adj : LinearMap.adjoint (R : E →ₗ[ℝ] E) = (R : E →ₗ[ℝ] E) :=
        LinearMap.IsSymmetric.adjoint_eq hR_symm
      have hRu : R u₀ = v := by
        change reflectHyperplane hwn u₀ = v
        rw [reflectHyperplane_apply]
        dsimp only [w]
        have hdot : ⟪u₀, ‖u₀ - v‖⁻¹ • (u₀ - v)⟫ = ‖u₀ - v‖ / 2 := by
          rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu₀, one_pow]
          have hnorm_sq : ‖u₀ - v‖ ^ 2 = 2 - 2 * ⟪u₀, v⟫ := by
            rw [norm_sub_sq_real, hu₀, hv]; ring
          have hne_n : ‖u₀ - v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
          have h1 : 1 - ⟪u₀, v⟫ = ‖u₀ - v‖ ^ 2 / 2 := by linarith
          rw [h1]; field_simp [hne_n]
        rw [hdot, smul_smul]
        have hne_n : ‖u₀ - v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        have hcoef : 2 * (‖u₀ - v‖ / 2) * ‖u₀ - v‖⁻¹ = 1 := by field_simp [hne_n]
        rw [hcoef, one_smul, sub_sub_cancel]
      have hcov := covarianceOp_affineEquiv_eq volume R.toAffineEquiv hB0 hR_img
      have hRlin : R.toAffineEquiv.linear = R := rfl
      rw [hRlin, hR_adj] at hcov
      have h1 : ⟪covarianceOp volume B u₀, u₀⟫ =
          ⟪(R : E →ₗ[ℝ] E) (covarianceOp volume B (R u₀)), u₀⟫ := by
        conv_lhs => rw [hcov]
        rfl
      rw [hRu, hR_symm, show (R : E →ₗ[ℝ] E) u₀ = v from hRu] at h1
      exact h1.symm
  -- Polarization recovers `Cov B = c • id`.
  set T : E →ₗ[ℝ] E := covarianceOp volume B - c • LinearMap.id
  have hquad : ∀ x : E, ⟪T x, x⟫ = 0 := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · set u : E := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hxu : x = ‖x‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      dsimp only [T]
      rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      conv_lhs => rw [hxu]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hunit u hu, ← hxu]
      ring
  refine ⟨c, hc_pos, ?_⟩
  have hT_symm : T.IsSymmetric := fun x y => by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [covarianceOp_isSymmetric volume B x y]
  have hT_zero : T = 0 := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    have hxy := hquad (x + y)
    have hx := hquad x
    have hy := hquad y
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hx, hy,
      real_inner_comm x (T y), ← hT_symm x y] at hxy
    simp only [LinearMap.zero_apply, inner_zero_left]
    linarith
  exact sub_eq_zero.mp hT_zero

/-- **Sharp Ball Lower Bound on the Isotropic Constant (`L_{B₁} ≤ L_K`):**
among all convex bodies of positive volume in `E`, Euclidean balls (and ellipsoids) minimize the
isotropic constant `L_K`. -/
theorem isotropicConstant_ball_le [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    isotropicConstant (bodyClosedBall (0 : E) zero_le_one) ≤ isotropicConstant K := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  -- Place `K` in isotropic position `K'`.
  obtain ⟨A, K', hK'_img, hK'_iso⟩ := exists_isotropicPosition K hK
  -- Scale the Euclidean unit ball to unit volume `B_r = closedBall 0 r`.
  set vB : ℝ := volume.real (closedBall (0 : E) 1)
  have hvB_pos : 0 < vB :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  set r : ℝ := vB ^ (-(1 / (d : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hvB_pos _
  let Br : ConvexBody E := bodyClosedBall (0 : E) hr_pos.le
  have hBr_img : (Br : Set E) =
      (LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne').toAffineEquiv ''
        (bodyClosedBall (0 : E) zero_le_one : Set E) := by
    simp [Br, smul_closedBall _ _ zero_le_one, abs_of_pos hr_pos]
  have hBr_vol : volume.real (Br : Set E) = 1 := by
    rw [coe_bodyClosedBall, Measure.real,
      show closedBall (0 : E) r = r • closedBall (0 : E) 1 by
        rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hr_pos,
          mul_one],
      Measure.addHaar_smul_of_nonneg volume hr_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)]
    change r ^ d * vB = 1
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hvB_pos.le]
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hvB_pos.ne']
  have hBr_iso : IsIsotropicPosition Br := by
    obtain ⟨c, hc_pos, hcovB⟩ := covarianceOp_bodyClosedBall_eq_smul_id (E := E)
    have hB0 : volume (bodyClosedBall (0 : E) zero_le_one : Set E) ≠ 0 := by
      rw [coe_bodyClosedBall]; exact (measure_closedBall_pos volume 0 one_pos).ne'
    have hcovBr := covarianceOp_affineEquiv_eq volume
      (LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne').toAffineEquiv hB0 hBr_img
    have hadj : LinearMap.adjoint
        ((LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne' : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        r • LinearMap.id := by
      ext x
      refine ext_inner_right ℝ fun y => ?_
      rw [LinearMap.adjoint_inner_left]
      simp [inner_smul_left, inner_smul_right]
    have hlin : ((LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne' : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        r • LinearMap.id := by ext x; simp
    have hSlin : (LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne').toAffineEquiv.linear =
        LinearEquiv.smulOfNeZero ℝ E r hr_pos.ne' := rfl
    rw [hSlin, hcovB, hadj, hlin] at hcovBr
    have hcovBr_smul : covarianceOp volume Br = (r ^ 2 * c) • LinearMap.id := by
      rw [hcovBr]
      ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      congr 1; ring
    have hdetBr : LinearMap.det (covarianceOp volume Br) = (r ^ 2 * c) ^ d := by
      rw [hcovBr_smul, LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hLBr_sq : isotropicConstant Br ^ 2 = r ^ 2 * c := by
      have hBr0 : volume (Br : Set E) ≠ 0 := by
        rw [coe_bodyClosedBall]; exact (measure_closedBall_pos volume 0 hr_pos).ne'
      rw [isotropicConstant_sq Br hBr0, hdetBr, hBr_vol, Real.one_rpow, div_one,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne',
        Real.rpow_one]
    refine ⟨hBr_vol, centroid_bodyClosedBall volume 0 hr_pos, ?_⟩
    rw [hLBr_sq]; exact hcovBr_smul
  -- Ball-swap inequality: `∫_{Br} ‖x‖² ≤ ∫_{K'} ‖x‖²`.
  have hswap : ∫ x in (Br : Set E), ‖x‖ ^ 2 ≤ ∫ x in (K' : Set E), ‖x‖ ^ 2 := by
    have hK'_meas : MeasurableSet (K' : Set E) := K'.isClosed.measurableSet
    have hBr_meas : MeasurableSet (Br : Set E) := Br.isClosed.measurableSet
    have hK'_sdiff : MeasurableSet ((K' : Set E) \ (Br : Set E)) := hK'_meas.diff hBr_meas
    have hBr_sdiff : MeasurableSet ((Br : Set E) \ (K' : Set E)) := hBr_meas.diff hK'_meas
    have hi_K' : IntegrableOn (fun x : E => ‖x‖ ^ 2) (K' : Set E) volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact K'.isCompact
    have hi_Br : IntegrableOn (fun x : E => ‖x‖ ^ 2) (Br : Set E) volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact Br.isCompact
    have hsplit_K' : ∫ x in (K' : Set E), ‖x‖ ^ 2 =
        (∫ x in (K' : Set E) ∩ (Br : Set E), ‖x‖ ^ 2) +
          ∫ x in (K' : Set E) \ (Br : Set E), ‖x‖ ^ 2 := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        hK'_sdiff (hi_K'.mono_set inter_subset_left) (hi_K'.mono_set sdiff_subset),
        inter_union_sdiff]
    have hsplit_Br : ∫ x in (Br : Set E), ‖x‖ ^ 2 =
        (∫ x in (K' : Set E) ∩ (Br : Set E), ‖x‖ ^ 2) +
          ∫ x in (Br : Set E) \ (K' : Set E), ‖x‖ ^ 2 := by
      rw [inter_comm (K' : Set E) (Br : Set E),
        ← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          hBr_sdiff (hi_Br.mono_set inter_subset_left) (hi_Br.mono_set sdiff_subset),
        inter_union_sdiff]
    have hmeas_eq : volume.real ((K' : Set E) \ (Br : Set E)) =
        volume.real ((Br : Set E) \ (K' : Set E)) := by
      have h1 : volume.real (K' : Set E) =
          volume.real ((K' : Set E) ∩ (Br : Set E)) +
            volume.real ((K' : Set E) \ (Br : Set E)) := by
        rw [← measureReal_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hK'_sdiff
          ((measure_mono inter_subset_left).trans_lt K'.isCompact.measure_lt_top).ne
          ((measure_mono sdiff_subset).trans_lt K'.isCompact.measure_lt_top).ne,
          inter_union_sdiff]
      have h2 : volume.real (Br : Set E) =
          volume.real ((K' : Set E) ∩ (Br : Set E)) +
            volume.real ((Br : Set E) \ (K' : Set E)) := by
        rw [inter_comm (K' : Set E) (Br : Set E),
          ← measureReal_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hBr_sdiff
            ((measure_mono inter_subset_left).trans_lt Br.isCompact.measure_lt_top).ne
            ((measure_mono sdiff_subset).trans_lt Br.isCompact.measure_lt_top).ne,
          inter_union_sdiff]
      linarith [hK'_iso.1, hBr_vol]
    have hge_out : r ^ 2 * volume.real ((K' : Set E) \ (Br : Set E)) ≤
        ∫ x in (K' : Set E) \ (Br : Set E), ‖x‖ ^ 2 := by
      have hc_int : IntegrableOn (fun _ : E => r ^ 2) ((K' : Set E) \ (Br : Set E)) volume :=
        integrableOn_const ((measure_mono sdiff_subset).trans_lt K'.isCompact.measure_lt_top).ne
      have hle := setIntegral_mono_on hc_int (hi_K'.mono_set sdiff_subset) hK'_sdiff
        fun x hx => by
          have hxnot : x ∉ closedBall (0 : E) r := by
            simpa [Br] using hx.2
          rw [mem_closedBall_zero_iff, not_le] at hxnot
          exact pow_le_pow_left₀ hr_pos.le hxnot.le 2
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle
    have hle_in : ∫ x in (Br : Set E) \ (K' : Set E), ‖x‖ ^ 2 ≤
        r ^ 2 * volume.real ((Br : Set E) \ (K' : Set E)) := by
      have hc_int : IntegrableOn (fun _ : E => r ^ 2) ((Br : Set E) \ (K' : Set E)) volume :=
        integrableOn_const ((measure_mono sdiff_subset).trans_lt Br.isCompact.measure_lt_top).ne
      have hle := setIntegral_mono_on (hi_Br.mono_set sdiff_subset) hc_int hBr_sdiff
        fun x hx => by
          have hxmem : x ∈ closedBall (0 : E) r := by
            simpa [Br] using hx.1
          rw [mem_closedBall_zero_iff] at hxmem
          exact pow_le_pow_left₀ (norm_nonneg x) hxmem 2
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle
    rw [hmeas_eq] at hge_out
    linarith
  rw [hBr_iso.secondMoment_eq, hK'_iso.secondMoment_eq] at hswap
  have hB0 : volume (bodyClosedBall (0 : E) zero_le_one : Set E) ≠ 0 := by
    rw [coe_bodyClosedBall]; exact (measure_closedBall_pos volume 0 one_pos).ne'
  rw [isotropicConstant_affineEquiv_eq _ hB0 hBr_img,
    isotropicConstant_affineEquiv_eq A hK hK'_img] at hswap
  have hsq_le : isotropicConstant (bodyClosedBall (0 : E) zero_le_one) ^ 2 ≤
      isotropicConstant K ^ 2 := le_of_mul_le_mul_left hswap hd_pos
  nlinarith [isotropicConstant_pos (bodyClosedBall (0 : E) zero_le_one) hB0,
    isotropicConstant_pos K hK]

/-- The closed Euclidean unit ball contains the hypercube `[-1 / √d, 1 / √d]^d`, so
`(2 / √d)^d ≤ vol(B₁)`. -/
theorem volume_closedBall_ge_cube [Nontrivial E] :
    (2 / Real.sqrt (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E ≤
      volume.real (closedBall (0 : E) 1) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let e := orthonormalBasisPiMeasEquiv (stdOrthonormalBasis ℝ E)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-(1 / Real.sqrt d)) (1 / Real.sqrt d)
  let Q_E : Set E := e '' Q
  have hQ_sub : Q_E ⊆ closedBall (0 : E) 1 := by
    rintro _ ⟨v, hvQ, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖e v‖ ^ 2 ≤ 1 := by
      rw [orthonormalBasisPiMeasEquiv_norm_sq]
      calc
        ∑ i : Fin d, (v i) ^ 2 ≤ ∑ _i : Fin d, (1 / Real.sqrt d) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hvi : |v i| ≤ 1 / Real.sqrt d := abs_le.mpr (hvQ i (mem_univ i))
          rw [← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hvi 2
        _ = (d : ℝ) * (1 / Real.sqrt d) ^ 2 := by simp
        _ = 1 := by
          rw [one_div, inv_pow, Real.sq_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne']
    nlinarith [norm_nonneg (e v)]
  have hQ_vol : volume Q_E = ENNReal.ofReal ((2 / Real.sqrt d) ^ d) := by
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hQE_meas : MeasurableSet Q_E := e.measurableEmbedding.measurableSet_image.mpr hQ_meas
    rw [← (measurePreserving_orthonormalBasisPiMeasEquiv _).measure_preimage
      hQE_meas.nullMeasurableSet, Set.preimage_image_eq Q e.injective, volume_pi_pi]
    simp only [Real.volume_Icc]
    have hlen : 1 / Real.sqrt d - -(1 / Real.sqrt d) = 2 / Real.sqrt d := by ring
    simp_rw [hlen]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
  have hle : volume Q_E ≤ volume (closedBall (0 : E) 1) := measure_mono hQ_sub
  rw [hQ_vol] at hle
  have hreal := ENNReal.toReal_mono (isCompact_closedBall (0 : E) 1).measure_lt_top.ne hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- Helper bounding `L_K` for any body sandwiched between `B₁` and `R • B₁`. -/
private lemma isotropicConstant_le_of_sandwich [Nontrivial E]
    (K : ConvexBody E) {R : ℝ} (hR : 0 < R)
    (hB_sub : closedBall (0 : E) 1 ⊆ (K : Set E))
    (hK_sub : (K : Set E) ⊆ R • closedBall (0 : E) 1) :
    isotropicConstant K ≤ R / 2 := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hK0 : volume (K : Set E) ≠ 0 :=
    ((measure_closedBall_pos volume 0 one_pos).trans_le (measure_mono hB_sub)).ne'
  have hvol_ge : (2 / Real.sqrt d) ^ d ≤ volume.real (K : Set E) :=
    volume_closedBall_ge_cube.trans (measureReal_mono hB_sub K.isCompact.measure_lt_top.ne)
  have hvol_rpow : 2 / Real.sqrt d ≤ volume.real (K : Set E) ^ (1 / (d : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hvol_ge (one_div_nonneg.mpr hd_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne',
      Real.rpow_one] at h
  have hmean_le : ⨍ x in (K : Set E), ‖x - centroid volume K‖ ^ 2 ≤ R ^ 2 := by
    set c := centroid volume K
    have hsq_eq : ∀ x : E, ‖x - c‖ ^ 2 = (‖x‖ ^ 2 - 2 * ⟪x - c, c⟫) - ‖c‖ ^ 2 := fun x => by
      have := norm_sub_sq_real x c
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hi_norm : IntegrableOn (fun x : E => ‖x‖ ^ 2) (K : Set E) volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact K.isCompact
    have hi_in : IntegrableOn (fun x : E => 2 * ⟪x - c, c⟫) (K : Set E) volume :=
      (continuous_const.mul ((continuous_id.sub continuous_const).inner
        continuous_const)).continuousOn.integrableOn_compact K.isCompact
    have hi_diff : IntegrableOn (fun x : E => ‖x‖ ^ 2 - 2 * ⟪x - c, c⟫) (K : Set E) volume :=
      hi_norm.sub hi_in
    have hi_const : IntegrableOn (fun _ : E => ‖c‖ ^ 2) (K : Set E) volume :=
      integrableOn_const K.isCompact.measure_lt_top.ne
    have hcent0 : ∫ x in (K : Set E), (2 * ⟪x - c, c⟫) = 0 := by
      rw [integral_const_mul, integral_inner_sub_centroid_eq_zero volume K hK0 c, mul_zero]
    have hreal_pos : 0 < volume.real (K : Set E) :=
      ENNReal.toReal_pos hK0 K.isCompact.measure_lt_top.ne
    have hle_norm : ∫ x in (K : Set E), ‖x - c‖ ^ 2 ≤ ∫ x in (K : Set E), ‖x‖ ^ 2 := by
      simp_rw [hsq_eq]
      rw [integral_sub hi_diff hi_const, integral_sub hi_norm hi_in, hcent0, sub_zero,
        setIntegral_const, smul_eq_mul]
      nlinarith [sq_nonneg ‖c‖]
    have hR_bound : ∫ x in (K : Set E), ‖x‖ ^ 2 ≤ R ^ 2 * volume.real (K : Set E) := by
      have hR_const : IntegrableOn (fun _ : E => R ^ 2) (K : Set E) volume :=
        integrableOn_const K.isCompact.measure_lt_top.ne
      have hle := setIntegral_mono_on hi_norm hR_const K.isClosed.measurableSet
        fun x hx => by
          have hxR : x ∈ closedBall (0 : E) R := by
            have hm := hK_sub hx
            rwa [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hR,
              mul_one] at hm
          exact pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hxR) 2
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle
    rw [setAverage_eq, smul_eq_mul]
    calc
      (volume.real (K : Set E))⁻¹ * ∫ x in (K : Set E), ‖x - c‖ ^ 2
        ≤ (volume.real (K : Set E))⁻¹ * (R ^ 2 * volume.real (K : Set E)) := by
          gcongr; exact hle_norm.trans hR_bound
      _ = R ^ 2 := by field_simp [hreal_pos.ne']
  have h1 := finrank_mul_isotropicConstant_sq_le K hK0
  have hvol_sq : (2 / Real.sqrt d) ^ 2 ≤ volume.real (K : Set E) ^ (2 / (d : ℝ)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hvol_rpow 2
    rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul measureReal_nonneg,
      show (1 / (d : ℝ)) * (2 : ℕ) = 2 / (d : ℝ) by push_cast; ring] at hsq
  have hvol_rpow2_pos : 0 < volume.real (K : Set E) ^ (2 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hK0 K.isCompact.measure_lt_top.ne) _
  have hbound : (d : ℝ) * isotropicConstant K ^ 2 ≤ R ^ 2 / (2 / Real.sqrt d) ^ 2 :=
    h1.trans ((div_le_div_of_nonneg_right hmean_le hvol_rpow2_pos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hvol_sq))
  have hrhs_eq : R ^ 2 / (2 / Real.sqrt d) ^ 2 = (d : ℝ) * (R / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hd_pos.ne']
  rw [hrhs_eq] at hbound
  have hsq_le : isotropicConstant K ^ 2 ≤ (R / 2) ^ 2 := le_of_mul_le_mul_left hbound hd_pos
  nlinarith [isotropicConstant_pos K hK0]

/-- **John-Ellipsoid Upper Bound on `L_K` (Origin-Symmetric Bodies):**
for every origin-symmetric convex body `K` of positive volume in dimension `d ≥ 1`,
`L_K ≤ √d / 2`. -/
theorem isotropicConstant_le_of_isOriginSymmetric [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hK : volume (K : Set E) ≠ 0) :
    isotropicConstant K ≤ Real.sqrt (Module.finrank ℝ E : ℝ) / 2 := by
  have h0 : (0 : E) ∈ interior (K : Set E) := by
    rw [← centroid_eq_zero_of_isOriginSymmetric volume K hsym]
    exact centroid_mem_interior volume K hK
  obtain ⟨T, _, hB_sub, hT_sub⟩ := john_theorem_symmetric K hsym h0
  let KT : ConvexBody E := mapLinear T.toContinuousLinearMap K
  have hKT_coe : (KT : Set E) = T.toAffineEquiv '' (K : Set E) := coe_mapLinear _ K
  rw [← isotropicConstant_affineEquiv_eq T.toAffineEquiv hK hKT_coe]
  exact isotropicConstant_le_of_sandwich KT
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    (hKT_coe ▸ hB_sub) (hKT_coe ▸ hT_sub)

/-- **John-Ellipsoid Upper Bound on `L_K` (General Convex Bodies):**
for every convex body `K` of positive volume in dimension `d ≥ 1`, `L_K ≤ d / 2`. -/
theorem isotropicConstant_le [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    isotropicConstant K ≤ (Module.finrank ℝ E : ℝ) / 2 := by
  have hint : (interior (K : Set E)).Nonempty :=
    ⟨centroid volume K, centroid_mem_interior volume K hK⟩
  obtain ⟨A, _, hB_sub, hA_sub⟩ := john_theorem K hint
  let KA : ConvexBody E := mapLinear A.linear.toContinuousLinearMap K + bodySingleton (A 0)
  have hKA_coe : (KA : Set E) = A '' (K : Set E) := by
    ext y
    simp only [KA, ConvexBody.coe_add, coe_mapLinear, coe_bodySingleton, Set.mem_add,
      Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      refine ⟨x, hx, ?_⟩
      simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.linear x, ⟨x, hx, rfl⟩, A 0, rfl, ?_⟩
      simpa [vadd_eq_add, add_comm] using (A.map_vadd (0 : E) x).symm
  rw [← isotropicConstant_affineEquiv_eq A hK hKA_coe]
  exact isotropicConstant_le_of_sandwich KA (Nat.cast_pos.mpr Module.finrank_pos)
    (hKA_coe ▸ hB_sub) (hKA_coe ▸ hA_sub)

end IsotropicBounds

/-! ### 5. Fradelizi's Central Section Theorem and Hensley's Hyperplane-Slice Theorem -/

section Hensley

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper connecting the centered orthogonal slice density of `K` along unit vector `u` to the 1D
hypotheses of Fradelizi and Hensley. -/
private lemma centered_slice_density_props
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) :
    let c := centroid volume K
    let H := orthoHyperplane u
    let Φ := orthoSplitProd hu
    let K' : Set (ℝ × H) := Φ '' ((-c) +ᵥ (K : Set E))
    let f : ℝ → ℝ := fun t => volume.real (slice K' t) / volume.real (K : Set E)
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      (∀ t, 0 ≤ f t) ∧
      (∀ t, t ∉ Icc a b → f t = 0) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)) ∧
      Integrable f volume ∧
      0 < f 0 ∧
      (∫ t, f t = 1) ∧
      (∫ t, t * f t = 0) ∧
      (∫ t, t ^ 2 * f t = ⟪covarianceOp volume K u, u⟫) ∧
      (Real.exp (-1) ≤ ∫ t in Ioi (0 : ℝ), f t) ∧
      (Real.exp (-1) ≤ ∫ t in Iio (0 : ℝ), f t) := by
  intro c H Φ K' f
  have hvol_pos : 0 < volume.real (K : Set E) := ENNReal.toReal_pos hK K.isCompact.measure_lt_top.ne
  set Kc : Set E := (-c) +ᵥ (K : Set E)
  have hKc_comp : IsCompact Kc := K.isCompact.vadd (-c)
  have hKc_conv : Convex ℝ Kc := K.convex.vadd (-c)
  have hKc_ne : Kc.Nonempty := by
    obtain ⟨x0, hx0⟩ := K.nonempty
    exact ⟨-c + x0, ⟨x0, hx0, rfl⟩⟩
  set g : ℝ → ℝ := sliceProfile hu Kc
  have hf_eq : ∀ t : ℝ, f t = g t / volume.real (K : Set E) := fun _ => rfl
  have hg_int : Integrable g volume := integrable_sliceProfile hu hKc_comp
  have hf_int : Integrable f volume := hg_int.div_const (volume.real (K : Set E))
  have hg_tot : ∫ t, g t = volume.real (K : Set E) := by
    rw [integral_sliceProfile hu hKc_comp, Measure.real, measure_vadd]
    rfl
  have hf_one : ∫ t, f t = 1 := by
    simp_rw [hf_eq]
    rw [integral_div, hg_tot, div_self hvol_pos.ne']
  have hg_cent : ∫ t, t * g t = 0 := by
    rw [integral_id_mul_sliceProfile hu hKc_comp,
      setIntegral_vadd volume K.isClosed.measurableSet (-c)]
    have hsub : (fun x : E => ⟪-c + x, u⟫) = fun x => ⟪x - c, u⟫ := by
      ext x; rw [neg_add_eq_sub]
    rw [hsub]
    exact integral_inner_sub_centroid_eq_zero volume K hK u
  have hf_cent : ∫ t, t * f t = 0 := by
    have heq : (fun t : ℝ => t * f t) = fun t => (t * g t) / volume.real (K : Set E) := by
      ext t; dsimp only [f, g, sliceProfile]; ring
    rw [heq, integral_div, hg_cent, zero_div]
  have hf_sq : ∫ t, t ^ 2 * f t = ⟪covarianceOp volume K u, u⟫ := by
    have heq : (fun t : ℝ => t ^ 2 * f t) =
        fun t => (t ^ 2 * g t) / volume.real (K : Set E) := by
      ext t; dsimp only [f, g, sliceProfile]; ring
    rw [heq, integral_div, inner_covarianceOp_self, setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    congr 1
    rw [integral_sq_mul_sliceProfile hu hKc_comp,
      setIntegral_vadd volume K.isClosed.measurableSet (-c)]
    refine setIntegral_congr_fun K.isClosed.measurableSet fun x _ => ?_
    rw [neg_add_eq_sub]
  -- Support interval `Icc a b`, strict bounds `a < 0 < b`, and `f 0 > 0`.
  obtain ⟨a, b, _, hP_eq, _, hg_zero⟩ :=
    exists_support_Icc_sliceProfile hu hKc_comp hKc_conv hKc_ne
  have hf_zero : ∀ t, t ∉ Icc a b → f t = 0 := fun t ht => by
    rw [hf_eq, show g t = sliceProfile hu Kc t from rfl, hg_zero t ht, zero_div]
  have hc_int : c ∈ interior (K : Set E) := centroid_mem_interior volume K hK
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior c hc_int
  have h0_int_Kc : ball (0 : E) ρ ⊆ Kc := fun x hx => by
    have hcx : c + x ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hx
    refine ⟨c + x, interior_subset (hρ_sub hcx), ?_⟩
    simp [vadd_eq_add]
  obtain ⟨ha_neg, hb_pos, hg0_pos⟩ :=
    sliceProfile_bounds_of_ball_subset hu hKc_comp hρ_pos h0_int_Kc hP_eq
  have hf0_pos : 0 < f 0 := div_pos hg0_pos hvol_pos
  -- Log-concavity of `f` from `sliceProfile_logConcave`.
  have hf_lc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ θ : ℝ, 0 < θ → θ < 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y) := fun x _ y _ θ hθ0 hθ1 => by
    have hreal := sliceProfile_logConcave hu hKc_comp hKc_conv x y hθ0 hθ1
    dsimp only [f]
    rw [Real.div_rpow measureReal_nonneg hvol_pos.le,
      Real.div_rpow measureReal_nonneg hvol_pos.le, div_mul_div_comm,
      ← Real.rpow_add hvol_pos, sub_add_cancel, Real.rpow_one]
    exact div_le_div_of_nonneg_right hreal hvol_pos.le
  -- Half-line mass bounds `≥ exp (-1)` from Grünbaum's inequality.
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hhalf_set : ∀ {I : Set ℝ}, MeasurableSet I →
      ∫ t in I, g t = volume.real {x ∈ (K : Set E) | ⟪x - c, u⟫ ∈ I} := fun {I} hI => by
    rw [setIntegral_sliceProfile hu hKc_comp hI]
    have hset : {x ∈ Kc | ⟪x, u⟫ ∈ I} = (-c) +ᵥ {x ∈ (K : Set E) | ⟪x - c, u⟫ ∈ I} := by
      ext x
      simp only [Kc, mem_vadd_set, mem_ofPred_eq, vadd_eq_add]
      constructor
      · rintro ⟨⟨y, hyK, rfl⟩, hyI⟩
        exact ⟨y, ⟨hyK, by rwa [← neg_add_eq_sub]⟩, rfl⟩
      · rintro ⟨y, ⟨hyK, hyI⟩, rfl⟩
        exact ⟨⟨y, hyK, rfl⟩, by rwa [neg_add_eq_sub]⟩
    rw [hset, Measure.real, measure_vadd]
    rfl
  have hI_pos_ge : Real.exp (-1) ≤ ∫ t in Ioi (0 : ℝ), f t := by
    have hgr := grunbaum_inequality_exp volume K u
    have hgr_real : Real.exp (-1) * volume.real (K : Set E) ≤
        volume.real {x ∈ (K : Set E) | 0 ≤ ⟪x - c, u⟫} := by
      have hfin_sub : volume {x ∈ (K : Set E) | 0 ≤ ⟪x - c, u⟫} ≠ ⊤ :=
        ((measure_mono (show {x ∈ (K : Set E) | 0 ≤ ⟪x - c, u⟫} ⊆ (K : Set E)
          from fun _ hx => hx.1)).trans_lt K.isCompact.measure_lt_top).ne
      have hto := ENNReal.toReal_mono hfin_sub hgr
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have hIoi_eq : ∫ t in Ioi (0 : ℝ), f t =
        (∫ t in Ici (0 : ℝ), g t) / volume.real (K : Set E) := by
      simp_rw [hf_eq]
      rw [integral_div, integral_Ici_eq_integral_Ioi]
    rw [hIoi_eq, hhalf_set measurableSet_Ici, le_div_iff₀ hvol_pos]
    exact hgr_real
  have hI_neg_ge : Real.exp (-1) ≤ ∫ t in Iio (0 : ℝ), f t := by
    have hgr := grunbaum_inequality_exp volume K (-u)
    have hgr_real : Real.exp (-1) * volume.real (K : Set E) ≤
        volume.real {x ∈ (K : Set E) | ⟪x - c, u⟫ ≤ 0} := by
      have hset : {x ∈ (K : Set E) | 0 ≤ ⟪x - c, -u⟫} =
          {x ∈ (K : Set E) | ⟪x - c, u⟫ ≤ 0} := by
        ext x; simp [inner_neg_right]
      rw [hset] at hgr
      have hfin_sub : volume {x ∈ (K : Set E) | ⟪x - c, u⟫ ≤ 0} ≠ ⊤ :=
        ((measure_mono (show {x ∈ (K : Set E) | ⟪x - c, u⟫ ≤ 0} ⊆ (K : Set E)
          from fun _ hx => hx.1)).trans_lt K.isCompact.measure_lt_top).ne
      have hto := ENNReal.toReal_mono hfin_sub hgr
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have hIio_eq : ∫ t in Iio (0 : ℝ), f t =
        (∫ t in Iic (0 : ℝ), g t) / volume.real (K : Set E) := by
      simp_rw [hf_eq]
      rw [integral_div, integral_Iic_eq_integral_Iio]
    rw [hIio_eq, hhalf_set measurableSet_Iic, le_div_iff₀ hvol_pos]
    exact hgr_real
  exact ⟨a, b, ha_neg, hb_pos, fun _ => div_nonneg measureReal_nonneg hvol_pos.le,
    hf_zero, hf_lc, hf_int, hf0_pos, hf_one, hf_cent, hf_sq, hI_pos_ge, hI_neg_ge⟩

/-- **Fradelizi's Central Hyperplane Section Theorem (1997):**
for any convex body `K` of positive volume in dimension `d ≥ 2`, any unit direction `u`, and any
height `t : ℝ`, the `(d - 1)`-dimensional volume of the parallel section at height `t` is at most
`e` times the central section through the centroid. -/
theorem fradelizi_central_section
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) t) ≤
      Real.exp 1 *
        volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) 0) := by
  have hvol_pos : 0 < volume.real (K : Set E) := ENNReal.toReal_pos hK K.isCompact.measure_lt_top.ne
  obtain ⟨a, b, ha, hb, hf_nn, hf_zero, hf_lc, hf_int, hf0, _, hf_cent, _, _, _⟩ :=
    centered_slice_density_props K hK hu hd2
  have hfr := fradelizi_one_dim ha hb hf_nn hf_zero hf_lc hf_int hf0 hf_cent t
  rw [← mul_div_assoc] at hfr
  exact (div_le_div_iff_of_pos_right hvol_pos).mp hfr

/-- **Hensley's Hyperplane-Slice Comparison Theorem (Origin-Symmetric Bodies, Sharp Constants):**
for an origin-symmetric convex body `K` of positive volume in dimension `d ≥ 2` and any unit vector
`u`, with normalized central slice area `S_u = vol_{d-1}(K ∩ u⊥) / vol_d(K)` and directional
variance `σ_u² = ⟪Cov(K) u, u⟫`,
$$\frac{1}{12} \le S_u^2 \cdot \sigma_u^2 \le \frac{1}{2}.$$ -/
theorem hensley_slice_bounds_symmetric
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hK : volume (K : Set E) ≠ 0)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u := volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) / volume.real (K : Set E)
    1 / 12 ≤ S_u ^ 2 * ⟪covarianceOp volume K u, u⟫ ∧
      S_u ^ 2 * ⟪covarianceOp volume K u, u⟫ ≤ 1 / 2 := by
  have hc0 : centroid volume K = 0 := centroid_eq_zero_of_isOriginSymmetric volume K hsym
  obtain ⟨a, b, ha, hb, hf_nn, hf_zero, hf_lc, hf_int, hf0, hf_one, _, hf_sq, _, _⟩ :=
    centered_slice_density_props K hK hu hd2
  set f : ℝ → ℝ := fun t =>
    volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) t) /
      volume.real (K : Set E)
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t => by
    dsimp only [f]
    rw [hc0, neg_zero, zero_vadd]
    exact congrArg (· / volume.real (K : Set E))
      (sliceProfile_neg_of_isOriginSymmetric hu hsym t)
  -- For even log-concave `f`, `f t ≤ f 0` everywhere.
  have hf_le0 : ∀ t : ℝ, f t ≤ f 0 := fun t => by
    by_cases ht : t ∈ Icc a b
    · by_cases hmt : -t ∈ Icc a b
      · have hcomb := hf_lc t ht (-t) hmt (1 / 2 : ℝ) (by norm_num) (by norm_num)
        have harg : (1 - (1 / 2 : ℝ)) * t + (1 / 2 : ℝ) * -t = 0 := by ring
        rw [harg, hf_even t, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          ← Real.rpow_add' (hf_nn t) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          Real.rpow_one] at hcomb
        exact hcomb
      · have h0 := hf_zero (-t) hmt
        rw [hf_even t] at h0
        rw [h0]
        exact hf0.le
    · rw [hf_zero t ht]; exact hf0.le
  have hlow := hensley_lower_one_dim hf0 hf_nn hf_le0 hf_zero hf_int hf_one
  -- Split integrals into `Iio 0` and `Ioi 0`; by evenness both halves equal `1/2` and `σ²/2`.
  have hneg_eq_pos : ∀ {ϕ : ℝ → ℝ}, (∀ t, ϕ (-t) = ϕ t) →
      ∫ t in Iio (0 : ℝ), ϕ t = ∫ t in Ioi (0 : ℝ), ϕ t := fun {ϕ} hev => by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Ioi (0 : ℝ)).indicator ϕ) volume]
    congr 1; ext t
    by_cases ht : t < 0
    · rw [indicator_of_mem ht, indicator_of_mem (neg_pos.mpr ht), hev]
    · rw [indicator_of_notMem ht, indicator_of_notMem (by linarith : ¬ 0 < -t)]
  have hI_pos_eq : ∫ t in Ioi (0 : ℝ), f t = 1 / 2 := by
    have hsp := integral_Iio_zero_add_Ioi_zero hf_int
    rw [hf_one, hneg_eq_pos hf_even] at hsp
    linarith
  have htf2_int : Integrable (fun t : ℝ => t ^ 2 * f t) volume :=
    integrable_pow_mul_of_eq_zero_outside_Icc hf_int hf_zero 2
  have hsq_half := hensley_upper_half_one_dim ha hb hf_nn hf_zero hf_lc hf_int hf0
    (by rw [hI_pos_eq]; norm_num)
  rw [hI_pos_eq] at hsq_half
  have hsq_tot : ∫ t, t ^ 2 * f t ≤ 1 / (2 * f 0 ^ 2) := by
    have hsp := integral_Iio_zero_add_Ioi_zero htf2_int
    rw [hneg_eq_pos (fun t => by rw [neg_sq, hf_even t])] at hsp
    have h1 : 2 * (1 / 2 : ℝ) ^ 3 / f 0 ^ 2 = 1 / (4 * f 0 ^ 2) := by ring
    have h2 : 1 / (4 * f 0 ^ 2) + 1 / (4 * f 0 ^ 2) = 1 / (2 * f 0 ^ 2) := by ring
    rw [h1] at hsq_half
    linarith
  have hSu_eq : volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) /
      volume.real (K : Set E) = f 0 := by
    simp [f, hc0]
  dsimp only
  rw [hSu_eq, ← hf_sq]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow (sq_nonneg (f 0))
    have h1 : f 0 ^ 2 * (1 / (12 * f 0 ^ 2)) = 1 / 12 := by field_simp [hf0.ne']
    rwa [h1] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hsq_tot (sq_nonneg (f 0))
    have h1 : f 0 ^ 2 * (1 / (2 * f 0 ^ 2)) = 1 / 2 := by field_simp [hf0.ne']
    rwa [h1] at hmul

/-- **Hensley's Hyperplane-Slice Comparison Theorem (General Convex Bodies):**
for any convex body `K` of positive volume in dimension `d ≥ 2` and any unit vector `u`, with
normalized central slice area
`S_u = vol_{d-1}(K ∩ (centroid K + u⊥)) / vol_d(K)` and directional variance `σ_u² = ⟪Cov(K) u, u⟫`,
$$\frac{1}{12 e^2} \le S_u^2 \cdot \sigma_u^2 \le \frac{2}{3}.$$ -/
theorem hensley_slice_bounds
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u :=
      volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) 0) /
        volume.real (K : Set E)
    1 / (12 * Real.exp 2) ≤ S_u ^ 2 * ⟪covarianceOp volume K u, u⟫ ∧
      S_u ^ 2 * ⟪covarianceOp volume K u, u⟫ ≤ 2 / 3 := by
  obtain ⟨a, b, ha, hb, hf_nn, hf_zero, hf_lc, hf_int, hf0, hf_one, hf_cent, hf_sq,
    hI_pos_ge, hI_neg_ge⟩ := centered_slice_density_props K hK hu hd2
  set f : ℝ → ℝ := fun t =>
    volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) t) /
      volume.real (K : Set E)
  -- Lower bound via Fradelizi + 1D Hensley lower bound.
  have hf_le : ∀ t : ℝ, f t ≤ Real.exp 1 * f 0 :=
    fradelizi_one_dim ha hb hf_nn hf_zero hf_lc hf_int hf0 hf_cent
  have hlow :=
    hensley_lower_one_dim (mul_pos (Real.exp_pos 1) hf0) hf_nn hf_le hf_zero hf_int hf_one
  -- Upper bound via half-line Hensley on both sides + Grünbaum (`I_+, I_- ≥ e⁻¹ > 1/3`).
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), f t := (Real.exp_pos (-1)).trans_le hI_pos_ge
  have hI_neg : 0 < ∫ t in Iio (0 : ℝ), f t := (Real.exp_pos (-1)).trans_le hI_neg_ge
  have hpos_up := hensley_upper_half_one_dim ha hb hf_nn hf_zero hf_lc hf_int hf0 hI_pos
  -- Reflect `f` to bound the negative half-line.
  let g : ℝ → ℝ := fun s => f (-s)
  have hg_nn : ∀ s, 0 ≤ g s := fun s => hf_nn (-s)
  have hg_zero : ∀ s, s ∉ Icc (-b) (-a) → g s = 0 := fun s hs =>
    hf_zero (-s) fun hm => hs ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hg_lc : ∀ x ∈ Icc (-b) (-a), ∀ y ∈ Icc (-b) (-a), ∀ θ : ℝ, 0 < θ → θ < 1 →
      g x ^ (1 - θ) * g y ^ θ ≤ g ((1 - θ) * x + θ * y) := fun x hx y hy θ hθ0 hθ1 => by
    have h1 := hf_lc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ θ hθ0 hθ1
    have harg : (1 - θ) * -x + θ * -y = -((1 - θ) * x + θ * y) := by ring
    simpa only [g, harg] using h1
  have hneg_Ioi : ∫ s in Ioi (0 : ℝ), g s = ∫ t in Iio (0 : ℝ), f t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator f) volume]
    congr 1; ext s
    by_cases hs : 0 < s
    · rw [indicator_of_mem hs, indicator_of_mem (neg_lt_zero.mpr hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (by linarith : ¬ -s < 0)]
  have hneg_sq_Ioi : ∫ s in Ioi (0 : ℝ), s ^ 2 * g s = ∫ t in Iio (0 : ℝ), t ^ 2 * f t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator fun t => t ^ 2 * f t) volume]
    congr 1; ext s
    by_cases hs : 0 < s
    · rw [indicator_of_mem hs, indicator_of_mem (neg_lt_zero.mpr hs), neg_sq]
    · rw [indicator_of_notMem hs, indicator_of_notMem (by linarith : ¬ -s < 0)]
  have hneg_up := hensley_upper_half_one_dim (neg_lt_zero.mpr hb) (neg_pos.mpr ha)
    hg_nn hg_zero hg_lc hf_int.comp_neg (by simpa [g] using hf0)
    (by rwa [hneg_Ioi])
  rw [hneg_sq_Ioi, hneg_Ioi] at hneg_up
  simp only [g, neg_zero] at hneg_up
  have htf2_int : Integrable (fun t : ℝ => t ^ 2 * f t) volume :=
    integrable_pow_mul_of_eq_zero_outside_Icc hf_int hf_zero 2
  have hI_sum : (∫ t in Iio (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), f t) = 1 := by
    rw [← integral_Iio_zero_add_Ioi_zero hf_int, hf_one]
  -- Since `e < 3`, `1 / 3 ≤ I_+, I_- ≤ 2 / 3`, hence `2 * (I_+³ + I_-³) ≤ 2 / 3`.
  have hexp_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hcube_le : 2 * ((∫ t in Iio (0 : ℝ), f t) ^ 3 + (∫ t in Ioi (0 : ℝ), f t) ^ 3) ≤ 2 / 3 := by
    set x := ∫ t in Ioi (0 : ℝ), f t
    have hx1 : (1 / 3 : ℝ) ≤ x := hexp_ge_third.trans hI_pos_ge
    have hx2 : x ≤ 2 / 3 := by linarith [hexp_ge_third.trans hI_neg_ge]
    have hneg_eq : ∫ t in Iio (0 : ℝ), f t = 1 - x := by linarith
    rw [hneg_eq]
    nlinarith [sq_nonneg (x - 1 / 2)]
  dsimp only
  rw [← hf_sq]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow (sq_nonneg (f 0))
    have h1 : f 0 ^ 2 * (1 / (12 * (Real.exp 1 * f 0) ^ 2)) =
        1 / (12 * Real.exp 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
      field_simp [hf0.ne', (Real.exp_pos 2).ne']
    rwa [h1] at hmul
  · have htot_le : ∫ t, t ^ 2 * f t ≤
        (2 * ((∫ t in Iio (0 : ℝ), f t) ^ 3 + (∫ t in Ioi (0 : ℝ), f t) ^ 3)) / f 0 ^ 2 := by
      rw [integral_Iio_zero_add_Ioi_zero htf2_int]
      have hsum := add_le_add hneg_up hpos_up
      convert hsum using 1; ring
    have hmul := mul_le_mul_of_nonneg_left htot_le (sq_nonneg (f 0))
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hf0.ne')] at hmul
    exact hmul.trans hcube_le

/-- **Hensley's Theorem in Isotropic Position (Origin-Symmetric Bodies):**
for an origin-symmetric convex body `K` in isotropic position (`d ≥ 2`) and any unit direction `u`,
`1 / 12 ≤ (vol_{d-1}(K ∩ u⊥) * L_K)² ≤ 1 / 2`. -/
theorem hensley_isotropic_slice_bounds_symmetric
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hiso : IsIsotropicPosition K)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u := volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0)
    1 / 12 ≤ (S_u * isotropicConstant K) ^ 2 ∧
      (S_u * isotropicConstant K) ^ 2 ≤ 1 / 2 := by
  have h := hensley_slice_bounds_symmetric K hsym hiso.volume_ne_zero hu hd2
  have hcov : ⟪covarianceOp volume K u, u⟫ = isotropicConstant K ^ 2 := by
    rw [hiso.2.2, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  simpa only [hiso.1, div_one, hcov, mul_pow] using h

/-- **Hensley's Theorem in Isotropic Position (General Convex Bodies):**
for any convex body `K` in isotropic position (`d ≥ 2`) and any unit direction `u`,
`1 / (12 * e²) ≤ (vol_{d-1}(K ∩ u⊥) * L_K)² ≤ 2 / 3`. -/
theorem hensley_isotropic_slice_bounds
    (K : ConvexBody E) (hiso : IsIsotropicPosition K)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u := volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0)
    1 / (12 * Real.exp 2) ≤ (S_u * isotropicConstant K) ^ 2 ∧
      (S_u * isotropicConstant K) ^ 2 ≤ 2 / 3 := by
  have h := hensley_slice_bounds K hiso.volume_ne_zero hu hd2
  have hcov : ⟪covarianceOp volume K u, u⟫ = isotropicConstant K ^ 2 := by
    rw [hiso.2.2, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  simpa only [hiso.1, hiso.2.1, neg_zero, zero_vadd, div_one, hcov, mul_pow] using h

end Hensley

end

end ConvexGeom
