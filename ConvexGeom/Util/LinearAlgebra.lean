/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Linear Algebra and Inner-Product Utilities

Foundational, Mathlib-adjacent helpers for finite-dimensional real inner product spaces. This
module depends only on Mathlib (never on other `ConvexGeom` modules) so every layer of the
library can import it without cycle risk.

## Main definitions

* `ConvexGeom.orthoHyperplane`: the orthogonal hyperplane `(ℝ ∙ u)ᗮ`.
* `ConvexGeom.orthoSplit`: linear isometry `E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × orthoHyperplane u)`.
* `ConvexGeom.orthoSplitProd`: coordinate-splitting linear equivalence `E ≃ₗ[ℝ] ℝ × u⊥`.
* `ConvexGeom.orthoSplitHomeomorph`: `orthoSplitProd` as a homeomorphism `E ≃ₜ ℝ × u⊥`.
* `ConvexGeom.orthoSplitMeasurableEquiv`: `orthoSplitProd` as a measurable equivalence
  `E ≃ᵐ ℝ × u⊥`.

## Main statements

* `ConvexGeom.det_adjoint_eq_det`: `det (f†) = det f` on finite-dimensional real inner product
  spaces.
* `ConvexGeom.mem_orthoHyperplane_iff`, `ConvexGeom.orthoSplitProd_apply`,
  `ConvexGeom.orthoSplitProd_symm_apply`, `ConvexGeom.orthoSplitProd_norm_sq`,
  `ConvexGeom.orthoSplitProd_inner`, `ConvexGeom.measurePreserving_orthoSplitProd`:
  algebraic, topological, and measure-theoretic API for splitting along a unit vector.
* `ConvexGeom.norm_inv_smul_eq_one`, `ConvexGeom.eq_norm_smul_normalize`,
  `ConvexGeom.eq_of_unit_of_homog`, `ConvexGeom.le_of_unit_of_posHomog`:
  unit-vector normalization and homogeneity reduction helpers.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Adjoint Determinant -/

section AdjointDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a finite-dimensional real inner product space, the adjoint has the same determinant:
`det (f†) = det f`. -/
theorem det_adjoint_eq_det [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose]
  simp

end AdjointDet

/-! ### 2. Orthogonal Splitting Along a Unit Vector -/

section OrthoSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal hyperplane `(ℝ ∙ u)ᗮ` associated to a vector `u : E`. -/
noncomputable abbrev orthoHyperplane (u : E) : Submodule ℝ E :=
  (Submodule.span ℝ ({u} : Set E))ᗮ

lemma mem_orthoHyperplane_iff {u x : E} :
    x ∈ orthoHyperplane u ↔ ⟪x, u⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left

/-- Explicit linear isometry splitting `E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ)` along a unit vector
`u : E` (`‖u‖ = 1`). -/
noncomputable def orthoSplit {u : E} (hu : ‖u‖ = 1) :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × orthoHyperplane u) where
  toFun x := WithLp.toLp 2 (⟪x, u⟫, ⟨x - ⟪x, u⟫ • u, by
    rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩)
  invFun p := (WithLp.ofLp p).1 • u + ((WithLp.ofLp p).2 : E)
  left_inv x := by
    change ⟪x, u⟫ • u + (x - ⟪x, u⟫ • u) = x
    abel
  right_inv p := by
    apply WithLp.ofLp_injective 2
    rcases p with ⟨⟨t, ⟨y, hy⟩⟩⟩
    have hyu : ⟪y, u⟫ = 0 := mem_orthoHyperplane_iff.mp hy
    have hinner : ⟪t • u + y, u⟫ = t := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, hyu, add_zero]
    ext
    · exact hinner
    · change t • u + y - ⟪t • u + y, u⟫ • u = y
      rw [hinner]; abel
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext
    · exact inner_add_left x y u
    · change (x + y) - ⟪x + y, u⟫ • u = (x - ⟪x, u⟫ • u) + (y - ⟪y, u⟫ • u)
      rw [inner_add_left, add_smul]; abel
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext
    · simp [inner_smul_left]
    · change c • x - ⟪c • x, u⟫ • u = c • (x - ⟪x, u⟫ • u)
      rw [inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (⟪x, u⟫, (⟨x - ⟪x, u⟫ • u, by
        rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩ : orthoHyperplane u))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖⟪x, u⟫‖ ^ 2 + ‖x - ⟪x, u⟫ • u‖ ^ 2 = ‖x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one,
        sq_abs, inner_smul_right]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate-splitting linear equivalence `E ≃ₗ[ℝ] ℝ × (ℝ ∙ u)ᗮ`. -/
noncomputable def orthoSplitProd {u : E} (hu : ‖u‖ = 1) :
    E ≃ₗ[ℝ] ℝ × orthoHyperplane u :=
  (orthoSplit hu).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ℝ × orthoHyperplane u))

lemma orthoSplitProd_apply {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitProd hu x = (⟪x, u⟫, ⟨x - ⟪x, u⟫ • u, by
      rw [mem_orthoHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩) := by
  simp [orthoSplitProd, orthoSplit]

lemma orthoSplitProd_symm_apply {u : E} (hu : ‖u‖ = 1) (p : ℝ × orthoHyperplane u) :
    (orthoSplitProd hu).symm p = p.1 • u + (p.2 : E) := by
  simp [orthoSplitProd, orthoSplit]

lemma orthoSplitProd_norm_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x‖ ^ 2 = (orthoSplitProd hu x).1 ^ 2 + ‖(orthoSplitProd hu x).2‖ ^ 2 := by
  have h := congrArg (fun r : ℝ => r ^ 2) ((orthoSplit hu).norm_map x)
  rw [WithLp.prod_norm_sq_eq_of_L2] at h
  simpa [orthoSplitProd_apply, orthoSplit, Real.norm_eq_abs, sq_abs] using h.symm

lemma orthoSplitProd_inner {u : E} (hu : ‖u‖ = 1) (x y : E) :
    ⟪x, y⟫ = (orthoSplitProd hu x).1 * (orthoSplitProd hu y).1 +
      ⟪(orthoSplitProd hu x).2, (orthoSplitProd hu y).2⟫ := by
  have h := (orthoSplit hu).inner_map_map x y
  rw [WithLp.prod_inner_apply] at h
  simpa [orthoSplitProd_apply, orthoSplit, RCLike.inner_apply, mul_comm] using h.symm

/-- `orthoSplitProd hu` as a homeomorphism `E ≃ₜ ℝ × orthoHyperplane u`. -/
noncomputable def orthoSplitHomeomorph {u : E} (hu : ‖u‖ = 1) :
    E ≃ₜ ℝ × orthoHyperplane u :=
  (orthoSplit hu).toHomeomorph.trans (WithLp.homeomorphProd 2 ℝ (orthoHyperplane u))

lemma orthoSplitHomeomorph_coe {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitHomeomorph hu x = orthoSplitProd hu x := by rfl

lemma orthoSplitHomeomorph_symm_coe {u : E} (hu : ‖u‖ = 1) (p : ℝ × orthoHyperplane u) :
    (orthoSplitHomeomorph hu).symm p = (orthoSplitProd hu).symm p := by rfl

lemma continuous_orthoSplitProd {u : E} (hu : ‖u‖ = 1) :
    Continuous (orthoSplitProd hu) :=
  (orthoSplitHomeomorph hu).continuous

lemma measurableEmbedding_orthoSplitProd [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (orthoSplitProd hu) :=
  (orthoSplitHomeomorph hu).measurableEmbedding

/-- `orthoSplitProd hu` as a measurable equivalence `E ≃ᵐ ℝ × orthoHyperplane u`. -/
noncomputable def orthoSplitMeasurableEquiv [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) : E ≃ᵐ ℝ × orthoHyperplane u :=
  (orthoSplitHomeomorph hu).toMeasurableEquiv

lemma orthoSplitMeasurableEquiv_apply [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthoSplitMeasurableEquiv hu x = orthoSplitProd hu x := by rfl

lemma orthoSplitMeasurableEquiv_symm_apply [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) (p : ℝ × orthoHyperplane u) :
    (orthoSplitMeasurableEquiv hu).symm p = p.1 • u + (p.2 : E) :=
  orthoSplitProd_symm_apply hu p

lemma measurePreserving_orthoSplitProd [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (orthoSplitProd hu) (volume : Measure E)
      (volume : Measure (ℝ × orthoHyperplane u)) :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := orthoHyperplane u)).comp
    (orthoSplit hu).measurePreserving

lemma measurePreserving_orthoSplitMeasurableEquiv_symm [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (orthoSplitMeasurableEquiv hu).symm
      (volume.prod (volume : Measure (orthoHyperplane u))) (volume : Measure E) := by
  have h := (measurePreserving_orthoSplitProd hu).symm (orthoSplitMeasurableEquiv hu)
  simpa only [Measure.volume_eq_prod] using h

end OrthoSplit

/-! ### 3. Unit-Vector Normalization and Homogeneity Reduction -/

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_inv_smul_eq_one {v : E} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']

lemma eq_norm_smul_normalize {v : E} (hv : v ≠ 0) :
    v = ‖v‖ • (‖v‖⁻¹ • v) := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Reduce an identity `P v = ‖v‖ ^ k * c` for a positively `k`-homogeneous functional (`k ≠ 0`)
to unit vectors `‖u‖ = 1`. -/
lemma eq_of_unit_of_homog {P : E → ℝ} {c : ℝ} {k : ℕ} (hk : k ≠ 0) (h0 : P 0 = 0)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ u : E, P (r • u) = r ^ k * P u)
    (hunit : ∀ {u : E}, ‖u‖ = 1 → P u = c) (v : E) :
    P v = ‖v‖ ^ k * c := by
  by_cases hv : v = 0
  · subst hv; simp [h0, zero_pow hk]
  · conv_lhs => rw [eq_norm_smul_normalize hv]
    rw [hsmul ‖v‖ (norm_nonneg v), hunit (norm_inv_smul_eq_one hv)]

/-- Reduce an inequality `P v ≤ Q v` between positively `1`-homogeneous functionals to unit vectors
`‖u‖ = 1`. -/
lemma le_of_unit_of_posHomog {P Q : E → ℝ} (h0 : P 0 ≤ Q 0)
    (hP : ∀ {r : ℝ}, 0 ≤ r → ∀ u : E, P (r • u) = r * P u)
    (hQ : ∀ {r : ℝ}, 0 ≤ r → ∀ u : E, Q (r • u) = r * Q u)
    (hunit : ∀ {u : E}, ‖u‖ = 1 → P u ≤ Q u) (v : E) :
    P v ≤ Q v := by
  by_cases hv : v = 0
  · subst hv; exact h0
  · conv_lhs => rw [eq_norm_smul_normalize hv]
    conv_rhs => rw [eq_norm_smul_normalize hv]
    rw [hP (norm_nonneg v), hQ (norm_nonneg v)]
    exact mul_le_mul_of_nonneg_left (hunit (norm_inv_smul_eq_one hv)) (norm_nonneg v)

end Homogeneity

end

end ConvexGeom
