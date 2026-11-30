/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Polarity
public import ConvexGeom.Volume.Symmetrization

/-!
# Origin-symmetric sets

Origin symmetry of convex sets and its relation to balancedness, the Minkowski gauge,
the polar body, and symmetrization.
-/

open Set Metric
open scoped RealInnerProductSpace Pointwise

namespace ConvexGeom

public section

section OriginSymmetricBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- A set `S ⊆ E` is **origin-symmetric** if `x ∈ S → -x ∈ S`. -/
@[expose]
def IsOriginSymmetric (S : Set E) : Prop :=
  ∀ x ∈ S, -x ∈ S

lemma isOriginSymmetric_iff_neg_eq {S : Set E} :
    IsOriginSymmetric S ↔ -S = S := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_neg]
    exact ⟨fun hx => by simpa using h (-x) hx, fun hx => h x hx⟩
  · intro h x hx
    rw [← h]
    simpa using hx

lemma isOriginSymmetric_closedBall (r : ℝ) :
    IsOriginSymmetric (closedBall (0 : E) r) := by
  intro x hx
  simpa [mem_closedBall_zero_iff] using hx

lemma isOriginSymmetric_ball (r : ℝ) :
    IsOriginSymmetric (ball (0 : E) r) := by
  intro x hx
  simpa [mem_ball_zero_iff] using hx

lemma isOriginSymmetric_add {S T : Set E} (hS : IsOriginSymmetric S) (hT : IsOriginSymmetric T) :
    IsOriginSymmetric (S + T) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨-x, hS x hx, -y, hT y hy, (neg_add x y).symm⟩

lemma isOriginSymmetric_linearMap_image {F : Type*} [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) {S : Set E} (hS : IsOriginSymmetric S) :
    IsOriginSymmetric (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hS x hx, map_neg f x⟩

end OriginSymmetricBasic

section OriginSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex set in a real vector space is origin-symmetric if and only if it is `Balanced ℝ`. -/
theorem isOriginSymmetric_iff_balanced {S : Set E} (hconv : Convex ℝ S) :
    IsOriginSymmetric S ↔ Balanced ℝ S := by
  rw [balanced_iff_neg_mem hconv]
  rfl

/-- An origin-symmetric convex set is `Balanced ℝ`. -/
lemma IsOriginSymmetric.balanced {S : Set E} (hS : IsOriginSymmetric S) (hconv : Convex ℝ S) :
    Balanced ℝ S :=
  (isOriginSymmetric_iff_balanced hconv).mp hS

/-- Package the Minkowski gauge of an origin-symmetric, convex, absorbent set as Mathlib's
`gaugeSeminorm`. -/
@[expose]
noncomputable def originSymmetricGaugeSeminorm {S : Set E}
    (hS : IsOriginSymmetric S) (hconv : Convex ℝ S) (habs : Absorbent ℝ S) : Seminorm ℝ E :=
  gaugeSeminorm (hS.balanced hconv) hconv habs

@[simp]
lemma originSymmetricGaugeSeminorm_apply {S : Set E}
    (hS : IsOriginSymmetric S) (hconv : Convex ℝ S) (habs : Absorbent ℝ S) (x : E) :
    originSymmetricGaugeSeminorm hS hconv habs x = gauge S x :=
  rfl

lemma isOriginSymmetric_polarBody {S : Set E} (hS : IsOriginSymmetric S) :
    IsOriginSymmetric (polarBody S) := by
  intro y hy
  rw [mem_polarBody] at hy ⊢
  intro x hx
  have h1 := hy (-x) (hS x hx)
  simpa [inner_neg_left, inner_neg_right] using h1

lemma isOriginSymmetric_smul (c : ℝ) {S : Set E} (hS : IsOriginSymmetric S) :
    IsOriginSymmetric (c • S) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hS x hx, smul_neg c x⟩

lemma zero_mem_of_isOriginSymmetric {S : Set E} (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hsym : IsOriginSymmetric S) : (0 : E) ∈ S := by
  obtain ⟨x, hx⟩ := hne
  have hmid := hconv hx (hsym x hx) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg, add_neg_cancel] using hmid

lemma supportFn_neg_of_isOriginSymmetric {K : ConvexBody E}
    (hK : IsOriginSymmetric (K : Set E)) (u : E) :
    supportFn K (-u) = supportFn K u := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    intro x hx
    simpa [inner_neg_left, inner_neg_right] using inner_le_supportFn (hK x hx) u
  · rw [supportFn_le_iff]
    intro x hx
    simpa [inner_neg_left, inner_neg_right] using inner_le_supportFn (hK x hx) (-u)

/-- A convex body in a Hilbert space is origin-symmetric iff its support function is even. -/
theorem isOriginSymmetric_convexBody_iff_supportFn [CompleteSpace E] (K : ConvexBody E) :
    IsOriginSymmetric (K : Set E) ↔ ∀ u : E, supportFn K (-u) = supportFn K u := by
  constructor
  · exact supportFn_neg_of_isOriginSymmetric
  · intro heven
    have hbody : ((-1 : ℝ) • K : ConvexBody E) = K := by
      apply supportFn_injective
      ext u
      rw [supportFn_neg_one_smul, heven u]
    intro x hx
    have hmem : (-1 : ℝ) • x ∈ ((-1 : ℝ) • K : ConvexBody E) := by
      rw [← SetLike.mem_coe, ConvexBody.coe_smul]
      exact ⟨x, hx, rfl⟩
    rw [hbody] at hmem
    simpa using hmem

lemma isOriginSymmetric_centralSymm [CompleteSpace E] (K : ConvexBody E) :
    IsOriginSymmetric (centralSymm K : Set E) := by
  rw [isOriginSymmetric_convexBody_iff_supportFn]
  intro u
  rw [supportFn_centralSymm, supportFn_centralSymm, width_eq_supportFn_diff,
    width_eq_supportFn_diff, supportFn_minkowski_add, supportFn_minkowski_add,
    supportFn_neg_one_smul, supportFn_neg_one_smul, neg_neg, add_comm]

lemma isOriginSymmetric_minkowskiSymm [CompleteSpace E] {u : E} (hu : ‖u‖ = 1) (K : ConvexBody E)
    (hK : IsOriginSymmetric (K : Set E)) :
    IsOriginSymmetric (minkowskiSymm hu K : Set E) := by
  rw [isOriginSymmetric_convexBody_iff_supportFn]
  intro v
  rw [supportFn_minkowskiSymm, supportFn_minkowskiSymm, map_neg,
    supportFn_neg_of_isOriginSymmetric hK v,
    supportFn_neg_of_isOriginSymmetric hK (reflectHyperplane hu v)]

/-- For an origin-symmetric set `S`, the Minkowski gauge is even: `gauge S (-x) = gauge S x`. -/
lemma gauge_neg_of_isOriginSymmetric {S : Set E} (hS : IsOriginSymmetric S) (x : E) :
    gauge S (-x) = gauge S x :=
  gauge_neg hS x

/-- For an origin-symmetric set `S`, the Minkowski gauge is positively and negatively homogeneous:
`gauge S (c • x) = |c| * gauge S x` for all `c : ℝ`. -/
theorem gauge_smul_abs_of_isOriginSymmetric {S : Set E} (hS : IsOriginSymmetric S)
    (c : ℝ) (x : E) :
    gauge S (c • x) = |c| * gauge S x := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, gauge_smul_of_nonneg hc, smul_eq_mul]
  · rw [abs_of_nonpos hc]
    have hneg : c • x = (-c) • (-x) := by simp [smul_neg, neg_smul]
    rw [hneg, gauge_smul_of_nonneg (neg_nonneg.mpr hc), gauge_neg_of_isOriginSymmetric hS,
      smul_eq_mul]

/-- For an origin-symmetric set `S`, one-sided polarity coincides with the absolute polar:
`y ∈ polarBody S ↔ ∀ x ∈ S, |⟪x, y⟫| ≤ 1`. -/
theorem mem_polarBody_iff_abs_inner_le_one {S : Set E} (hS : IsOriginSymmetric S) (y : E) :
    y ∈ polarBody S ↔ ∀ x ∈ S, |⟪x, y⟫| ≤ 1 := by
  rw [mem_polarBody]
  constructor
  · intro hy x hx
    rw [abs_le]
    refine ⟨?_, hy x hx⟩
    have := hy (-x) (hS x hx)
    rw [inner_neg_left] at this
    linarith
  · intro h x hx
    exact (le_abs_self _).trans (h x hx)

end OriginSymmetric

end

end ConvexGeom
