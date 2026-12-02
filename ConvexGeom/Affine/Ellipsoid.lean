/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.OriginSymmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ellipsoids

Centered and affine ellipsoids as linear and affine images of the Euclidean closed unit ball,
together with their basic geometric properties, polar bodies, add-Haar volumes, and equivalence
bridges to the translated-linear-image representation `x ↦ T x + c`.

## Main definitions

* `ConvexGeom.ellipsoid`: centered ellipsoid `T '' closedBall 0 1` for `T : E ≃ₗ[ℝ] E`.
* `ConvexGeom.affineEllipsoid`: affine ellipsoid `A '' closedBall 0 1` for `A : E ≃ᵃ[ℝ] E`.
* `ConvexGeom.IsEllipsoid`: predicate `∃ L : E ≃ₗ[ℝ] E, K = ellipsoid L`.
* `ConvexGeom.IsAffineEllipsoid`: predicate `∃ A : E ≃ᵃ[ℝ] E, K = affineEllipsoid A`.
* `ConvexGeom.bodyEllipsoid`, `ConvexGeom.bodyAffineEllipsoid`: bundled `ConvexBody E`
  constructors for centered and affine ellipsoids.

## Main statements

* `ConvexGeom.polarBody_ellipsoid`: `(T(B₁))° = (T⁻¹)†(B₁)`.
* `ConvexGeom.addHaar_ellipsoid`, `ConvexGeom.addHaar_affineEllipsoid`:
  `μ (A(B₁)) = |det A.linear| * μ (B₁)`.
* `ConvexGeom.isAffineEllipsoid_iff_vadd_ellipsoid`,
  `ConvexGeom.isAffineEllipsoid_iff_add_image`: bridges between `AffineEquiv`, `c +ᵥ ellipsoid T`,
  and `(fun x => T x + c) '' closedBall 0 1`.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Centered and Affine Ellipsoids -/

/-- A centered ellipsoid in `E`: the image of the closed unit ball under `T : E ≃ₗ[ℝ] E`. -/
@[expose]
def ellipsoid (T : E ≃ₗ[ℝ] E) : Set E :=
  T '' closedBall (0 : E) 1

/-- An affine ellipsoid in `E`: the image of the closed unit ball under `A : E ≃ᵃ[ℝ] E`. -/
@[expose]
def affineEllipsoid (A : E ≃ᵃ[ℝ] E) : Set E :=
  A '' closedBall (0 : E) 1

/-- A set `K ⊆ E` is a *(centered) ellipsoid* if it is the image of the closed unit ball under an
invertible linear map `L : E ≃ₗ[ℝ] E`. -/
@[expose]
def IsEllipsoid (K : Set E) : Prop :=
  ∃ L : E ≃ₗ[ℝ] E, K = L '' closedBall (0 : E) 1

/-- A set `K ⊆ E` is an *affine ellipsoid* if it is the image of the closed unit ball under an
invertible affine map `A : E ≃ᵃ[ℝ] E`. -/
@[expose]
def IsAffineEllipsoid (K : Set E) : Prop :=
  ∃ A : E ≃ᵃ[ℝ] E, K = A '' closedBall (0 : E) 1

@[simp]
lemma affineEllipsoid_toAffineEquiv (T : E ≃ₗ[ℝ] E) :
    affineEllipsoid T.toAffineEquiv = ellipsoid T := rfl

lemma affineEllipsoid_eq_vadd_ellipsoid (A : E ≃ᵃ[ℝ] E) :
    affineEllipsoid A = A 0 +ᵥ ellipsoid A.linear := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
    have h := A.map_vadd (0 : E) x
    simpa [vadd_eq_add, add_comm] using h.symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    have h := A.map_vadd (0 : E) x
    simpa [vadd_eq_add, add_comm] using h

lemma affineEllipsoid_constVAdd (T : E ≃ₗ[ℝ] E) (c : E) :
    affineEllipsoid (T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)) =
      (fun x => T x + c) '' closedBall (0 : E) 1 := by
  ext y
  simp [affineEllipsoid, vadd_eq_add, add_comm]

lemma isEllipsoid_ellipsoid (T : E ≃ₗ[ℝ] E) : IsEllipsoid (ellipsoid T) :=
  ⟨T, rfl⟩

lemma isAffineEllipsoid_affineEllipsoid (A : E ≃ᵃ[ℝ] E) : IsAffineEllipsoid (affineEllipsoid A) :=
  ⟨A, rfl⟩

lemma IsEllipsoid.isAffineEllipsoid {K : Set E} (hK : IsEllipsoid K) : IsAffineEllipsoid K := by
  rcases hK with ⟨L, rfl⟩
  exact ⟨L.toAffineEquiv, rfl⟩

lemma isAffineEllipsoid_iff_vadd_ellipsoid {K : Set E} :
    IsAffineEllipsoid K ↔ ∃ (c : E) (T : E ≃ₗ[ℝ] E), K = c +ᵥ ellipsoid T := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A 0, A.linear, affineEllipsoid_eq_vadd_ellipsoid A⟩
  · rintro ⟨c, T, rfl⟩
    refine ⟨T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c), ?_⟩
    ext y
    simp [ellipsoid, vadd_eq_add, mem_vadd_set]

lemma isAffineEllipsoid_iff_add_image {K : Set E} :
    IsAffineEllipsoid K ↔
      ∃ (c : E) (T : E ≃ₗ[ℝ] E), K = (fun x => T x + c) '' closedBall (0 : E) 1 := by
  rw [isAffineEllipsoid_iff_vadd_ellipsoid]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, T, rfl⟩
    refine ⟨c, T, ?_⟩
    ext y
    simp [ellipsoid, mem_vadd_set, vadd_eq_add, add_comm]
  · rintro ⟨c, T, rfl⟩
    refine ⟨c, T, ?_⟩
    ext y
    simp [ellipsoid, mem_vadd_set, vadd_eq_add, add_comm]

lemma isEllipsoid_closedBall {r : ℝ} (hr : 0 < r) :
    IsEllipsoid (closedBall (0 : E) r) := by
  refine ⟨LinearEquiv.smulOfNeZero ℝ E r hr.ne', ?_⟩
  simp [smul_closedBall _ _ zero_le_one, abs_of_pos hr]

lemma isAffineEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsAffineEllipsoid (closedBall c r) := by
  rw [isAffineEllipsoid_iff_vadd_ellipsoid]
  rcases isEllipsoid_closedBall (E := E) hr with ⟨T, hT⟩
  refine ⟨c, T, ?_⟩
  rw [ellipsoid, ← hT, Metric.vadd_closedBall, vadd_eq_add, add_zero]

/-! ### 2. Basic Geometric Properties and Affine Equivariance -/

lemma convex_ellipsoid (T : E ≃ₗ[ℝ] E) : Convex ℝ (ellipsoid T) :=
  (convex_closedBall (0 : E) 1).linear_image T.toLinearMap

lemma convex_affineEllipsoid (A : E ≃ᵃ[ℝ] E) : Convex ℝ (affineEllipsoid A) :=
  (convex_closedBall (0 : E) 1).affine_image A.toAffineMap

lemma isOriginSymmetric_ellipsoid (T : E ≃ₗ[ℝ] E) : IsOriginSymmetric (ellipsoid T) :=
  isOriginSymmetric_linearMap_image T.toLinearMap (isOriginSymmetric_closedBall 1)

lemma nonempty_ellipsoid (T : E ≃ₗ[ℝ] E) : (ellipsoid T).Nonempty :=
  (nonempty_closedBall.mpr zero_le_one).image T

lemma nonempty_affineEllipsoid (A : E ≃ᵃ[ℝ] E) : (affineEllipsoid A).Nonempty :=
  (nonempty_closedBall.mpr zero_le_one).image A

lemma isCompact_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    IsCompact (ellipsoid T) :=
  (isCompact_closedBall (0 : E) 1).image T.toContinuousLinearEquiv.continuous

lemma isCompact_affineEllipsoid [FiniteDimensional ℝ E] (A : E ≃ᵃ[ℝ] E) :
    IsCompact (affineEllipsoid A) := by
  rw [affineEllipsoid_eq_vadd_ellipsoid]
  exact (isCompact_ellipsoid A.linear).vadd (A 0)

lemma zero_mem_interior_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    (0 : E) ∈ interior (ellipsoid T) := by
  let hT : E ≃ₜ E := T.toContinuousLinearEquiv.toHomeomorph
  have heq : ellipsoid T = hT '' closedBall (0 : E) 1 := rfl
  rw [heq, ← hT.image_interior]
  refine ⟨0, ?_, map_zero T⟩
  exact mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall, isOpen_ball,
    mem_ball_self zero_lt_one⟩

lemma center_mem_interior_affineEllipsoid [FiniteDimensional ℝ E] (A : E ≃ᵃ[ℝ] E) :
    A 0 ∈ interior (affineEllipsoid A) := by
  rw [affineEllipsoid_eq_vadd_ellipsoid, interior_vadd]
  exact ⟨0, zero_mem_interior_ellipsoid A.linear, by simp [vadd_eq_add]⟩

lemma image_linearEquiv_ellipsoid (S T : E ≃ₗ[ℝ] E) :
    S '' ellipsoid T = ellipsoid (T.trans S) := by
  ext y
  simp [ellipsoid]

lemma image_affineEquiv_affineEllipsoid (B A : E ≃ᵃ[ℝ] E) :
    B '' affineEllipsoid A = affineEllipsoid (A.trans B) := by
  ext y
  simp [affineEllipsoid]

lemma IsEllipsoid.image_linearEquiv {K : Set E} (hK : IsEllipsoid K) (S : E ≃ₗ[ℝ] E) :
    IsEllipsoid (S '' K) := by
  rcases hK with ⟨T, rfl⟩
  exact ⟨T.trans S, image_linearEquiv_ellipsoid S T⟩

lemma IsAffineEllipsoid.image_affineEquiv {K : Set E} (hK : IsAffineEllipsoid K) (B : E ≃ᵃ[ℝ] E) :
    IsAffineEllipsoid (B '' K) := by
  rcases hK with ⟨A, rfl⟩
  exact ⟨A.trans B, image_affineEquiv_affineEllipsoid B A⟩

/-- Bundled `ConvexBody E` for a centered ellipsoid `ellipsoid T`. -/
noncomputable def bodyEllipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) : ConvexBody E :=
  ⟨ellipsoid T, convex_ellipsoid T, isCompact_ellipsoid T, nonempty_ellipsoid T⟩

/-- Bundled `ConvexBody E` for an affine ellipsoid `affineEllipsoid A`. -/
noncomputable def bodyAffineEllipsoid [FiniteDimensional ℝ E] (A : E ≃ᵃ[ℝ] E) : ConvexBody E :=
  ⟨affineEllipsoid A, convex_affineEllipsoid A, isCompact_affineEllipsoid A,
    nonempty_affineEllipsoid A⟩

@[simp]
lemma coe_bodyEllipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    (bodyEllipsoid T : Set E) = ellipsoid T := by
  rfl

@[simp]
lemma coe_bodyAffineEllipsoid [FiniteDimensional ℝ E] (A : E ≃ᵃ[ℝ] E) :
    (bodyAffineEllipsoid A : Set E) = affineEllipsoid A := by
  rfl

/-! ### 3. Polar Bodies and Add-Haar Volume -/

/-- The polar of an ellipsoid is the dual ellipsoid:
`(T(B₁))° = (T⁻¹)†(B₁)`. -/
theorem polarBody_ellipsoid [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) :
    polarBody (ellipsoid T) = ellipsoid (adjointLinearEquiv T.symm) := by
  rw [ellipsoid, polarBody_linearEquiv_image, polarBody_closedBall one_pos, inv_one, ellipsoid]

/-- Add-Haar volume of a centered ellipsoid: `μ (T(B₁)) = |det T| * μ (B₁)`. -/
theorem addHaar_ellipsoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃ₗ[ℝ] E) :
    μ (ellipsoid T) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| * μ (closedBall (0 : E) 1) := by
  change μ ((T : E →ₗ[ℝ] E) '' closedBall (0 : E) 1) = _
  exact Measure.addHaar_image_linearMap μ (T : E →ₗ[ℝ] E) (closedBall (0 : E) 1)

/-- Add-Haar volume of an affine ellipsoid: `μ (A(B₁)) = |det A.linear| * μ (B₁)`. -/
theorem addHaar_affineEllipsoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃ᵃ[ℝ] E) :
    μ (affineEllipsoid A) =
      ENNReal.ofReal |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * μ (closedBall (0 : E) 1) := by
  rw [affineEllipsoid_eq_vadd_ellipsoid, measure_vadd, addHaar_ellipsoid]

/-- Every affine ellipsoid has strictly positive add-Haar measure. -/
theorem addHaar_affineEllipsoid_pos [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃ᵃ[ℝ] E) :
    0 < μ (affineEllipsoid A) :=
  (isOpen_interior.measure_pos μ ⟨A 0, center_mem_interior_affineEllipsoid A⟩).trans_le
    (measure_mono interior_subset)

end

end ConvexGeom
