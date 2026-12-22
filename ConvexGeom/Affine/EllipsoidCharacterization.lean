/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnEllipsoid

/-!
# Affine Characterization of Ellipsoids via Oblique Reflections

This module defines `obliqueReflection`, proves a 1D supergradient telescoping lemma, and proves
the affine characterization of ellipsoids: a convex body with nonempty interior invariant under an
affine oblique reflection in every direction is an affine ellipsoid
(`ConvexGeom.IsAffineEllipsoid`).

## Main statements

* `ConvexGeom.obliqueReflection`: linear oblique reflection `z ↦ z - 2 ⟪z, w⟫ • u`.
* `ConvexGeom.const_div_of_concave_supergradient_pair`: 1D supergradient telescoping lemma.
* `ConvexGeom.exists_eq_affine_ellipsoid_of_oblique_reflections`: affine characterization of
  ellipsoids via oblique reflections in every direction.
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear oblique reflection `z ↦ z - 2 ⟪z, w⟫ • u` along `u` across `w⊥`, for `⟪w, u⟫ = 1`. -/
noncomputable def obliqueReflection (u w : E) (hw : ⟪w, u⟫ = 1) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap
    { toFun := fun z => z - (2 * ⟪z, w⟫) • u
      map_add' := fun x y => by rw [inner_add_left]; module
      map_smul' := fun c x => by
        rw [inner_smul_left, RCLike.conj_to_real]; simp only [RingHom.id_apply]; module }
    { toFun := fun z => z - (2 * ⟪z, w⟫) • u
      map_add' := fun x y => by rw [inner_add_left]; module
      map_smul' := fun c x => by
        rw [inner_smul_left, RCLike.conj_to_real]; simp only [RingHom.id_apply]; module }
    (by
      ext z
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm w u, hw]
      module)
    (by
      ext z
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm w u, hw]
      module)

lemma obliqueReflection_apply (u w : E) (hw : ⟪w, u⟫ = 1) (z : E) :
    obliqueReflection u w hw z = z - (2 * ⟪z, w⟫) • u := by
  simp [obliqueReflection]

lemma obliqueReflection_self (u w : E) (hw : ⟪w, u⟫ = 1) :
    obliqueReflection u w hw u = -u := by
  rw [obliqueReflection_apply, real_inner_comm w u, hw]; module

lemma obliqueReflection_det (u w : E) (hw : ⟪w, u⟫ = 1) :
    |LinearMap.det (obliqueReflection u w hw : E →ₗ[ℝ] E)| = 1 := by
  have hsq : (obliqueReflection u w hw : E →ₗ[ℝ] E) ∘ₗ (obliqueReflection u w hw : E →ₗ[ℝ] E) =
      LinearMap.id := by
    ext z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      obliqueReflection_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm w u, hw]
    module
  have hdet2 : (LinearMap.det (obliqueReflection u w hw : E →ₗ[ℝ] E)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hsq, LinearMap.det_id]
  rcases sq_eq_one_iff.mp hdet2 with h | h <;> simp [h]

end Definitions

/-! ### 1. 1D Supergradient Telescoping Lemma -/

section Telescoping

/-- **1D Supergradient Telescoping Lemma:**
if `α, β : ℝ → ℝ` are concave on `Ioo a b` (`a < 0 < b`), `μ s := (β s - α s) / 2`, and at every
`s ∈ Ioo 0 b` there exist `p, q : ℝ` such that `p + q` is a supergradient of `β` at `s`, `p - q`
is a supergradient of `α` at `s`, and `μ s = q * s`, then `μ s / s` is constant on `Ioo 0 b`. -/
lemma const_div_of_concave_supergradient_pair {a b : ℝ} {α β : ℝ → ℝ}
    (hsupp : ∀ s ∈ Ioo 0 b, ∃ p q : ℝ,
      (∀ r ∈ Ioo a b, β r ≤ β s + (p + q) * (r - s)) ∧
      (∀ r ∈ Ioo a b, α r ≤ α s + (p - q) * (r - s)) ∧
      (β s - α s) / 2 = q * s)
    (ha : a ≤ 0) :
    ∀ s₁ ∈ Ioo 0 b, ∀ s₂ ∈ Ioo 0 b, ((β s₁ - α s₁) / 2) / s₁ = ((β s₂ - α s₂) / 2) / s₂ := by
  let μ : ℝ → ℝ := fun s => (β s - α s) / 2
  let φ : ℝ → ℝ := fun s => μ s / s
  suffices hmono : ∀ s₁ ∈ Ioo 0 b, ∀ s₂ ∈ Ioo 0 b, s₁ < s₂ → φ s₁ = φ s₂ by
    intro s₁ hs₁ s₂ hs₂
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact hmono s₁ hs₁ s₂ hs₂ hlt
    · rfl
    · exact (hmono s₂ hs₂ s₁ hs₁ hgt).symm
  intro s₁ hs₁ s₂ hs₂ hlt
  choose P Q hP_β hP_α hQ_eq using hsupp
  have hQ_val : ∀ s (hs : s ∈ Ioo 0 b), Q s hs = φ s := fun s hs => by
    dsimp only [φ, μ]; rw [hQ_eq s hs, mul_div_cancel_right₀ _ hs.1.ne']
  have hP_anti : ∀ s (hs : s ∈ Ioo 0 b), ∀ t (ht : t ∈ Ioo 0 b), s < t → P t ht ≤ P s hs := by
    intro s hs t ht hst
    have h1 := hP_β s hs t ⟨ha.trans_lt ht.1, ht.2⟩
    have h2 := hP_α s hs t ⟨ha.trans_lt ht.1, ht.2⟩
    have h3 := hP_β t ht s ⟨ha.trans_lt hs.1, hs.2⟩
    have h4 := hP_α t ht s ⟨ha.trans_lt hs.1, hs.2⟩
    nlinarith
  have hstep : ∀ s (hs : s ∈ Ioo 0 b), ∀ t (ht : t ∈ Ioo 0 b), s < t → s₁ ≤ s →
      |φ t - φ s| ≤ (P s hs - P t ht) * (t - s) / (2 * s₁) := by
    intro s hs t ht hst hs1_le
    have h1 := hP_β s hs t ⟨ha.trans_lt ht.1, ht.2⟩
    have h2 := hP_α s hs t ⟨ha.trans_lt ht.1, ht.2⟩
    have h3 := hP_β t ht s ⟨ha.trans_lt hs.1, hs.2⟩
    have h4 := hP_α t ht s ⟨ha.trans_lt hs.1, hs.2⟩
    rw [hQ_val s hs] at h1 h2
    rw [hQ_val t ht] at h3 h4
    have hμs : μ s = s * φ s := by dsimp only [φ]; field_simp [hs.1.ne']
    have hμt : μ t = t * φ t := by dsimp only [φ]; field_simp [ht.1.ne']
    have hid : 2 * (μ t - μ s) - (φ s + φ t) * (t - s) = (s + t) * (φ t - φ s) := by
      rw [hμs, hμt]; ring
    have hhi : (s + t) * (φ t - φ s) ≤ (P s hs - P t ht) * (t - s) := by
      rw [← hid]; dsimp only [μ]; linarith
    have hlo : -((P s hs - P t ht) * (t - s)) ≤ (s + t) * (φ t - φ s) := by
      rw [← hid]; dsimp only [μ]; linarith
    have habs : |(s + t) * (φ t - φ s)| ≤ (P s hs - P t ht) * (t - s) :=
      abs_le.mpr ⟨hlo, hhi⟩
    have hst_pos : 0 < s + t := by linarith [hs.1, ht.1]
    have h2s1_pos : 0 < 2 * s₁ := by linarith [hs₁.1]
    rw [abs_mul, abs_of_pos hst_pos] at habs
    have hge : 2 * s₁ * |φ t - φ s| ≤ (s + t) * |φ t - φ s| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact (le_div_iff₀ h2s1_pos).mpr (by linarith)
  -- Telescope on the uniform partition of `[s₁, s₂]` into `N` equal subintervals.
  have hbound : ∀ N : ℕ, 0 < N →
      |φ s₂ - φ s₁| ≤ (P s₁ hs₁ - P s₂ hs₂) * ((s₂ - s₁) / N) / (2 * s₁) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set h : ℝ := (s₂ - s₁) / N
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hN_pos
    let x : ℕ → ℝ := fun k => s₁ + k * h
    have hx_mem : ∀ k ≤ N, x k ∈ Ioo 0 b := fun k hk => by
      have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      have hkh_le : (k : ℝ) * h ≤ s₂ - s₁ := by
        dsimp only [h]
        calc
          (k : ℝ) * ((s₂ - s₁) / N) ≤ N * ((s₂ - s₁) / N) :=
            mul_le_mul_of_nonneg_right hk_le hh_pos.le
          _ = s₂ - s₁ := mul_div_cancel₀ _ hN_pos.ne'
      exact ⟨by dsimp only [x]; nlinarith [hs₁.1, Nat.cast_nonneg (α := ℝ) k],
        by dsimp only [x]; linarith [hs₂.2]⟩
    have hx0 : x 0 = s₁ := by simp [x]
    have hxN : x N = s₂ := by
      dsimp only [x, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    have htel : φ s₂ - φ s₁ = ∑ k ∈ Finset.range N, (φ (x (k + 1)) - φ (x k)) := by
      rw [Finset.sum_range_sub (fun k => φ (x k)), hxN, hx0]
    let P' : ℕ → ℝ := fun k => if hk : k ≤ N then P (x k) (hx_mem k hk) else 0
    have hP_tel : P s₁ hs₁ - P s₂ hs₂ = ∑ k ∈ Finset.range N, (P' k - P' (k + 1)) := by
      rw [Finset.sum_range_sub' P']
      dsimp only [P']
      simp only [Nat.zero_le, ↓reduceDIte, le_refl]
      congr 1
      · exact congrArg (fun p : {s // s ∈ Ioo 0 b} => P p.val p.property)
          (Subtype.ext (a1 := ⟨s₁, hs₁⟩) (a2 := ⟨x 0, hx_mem 0 (Nat.zero_le N)⟩) hx0.symm)
      · exact congrArg (fun p : {s // s ∈ Ioo 0 b} => P p.val p.property)
          (Subtype.ext (a1 := ⟨s₂, hs₂⟩) (a2 := ⟨x N, hx_mem N le_rfl⟩) hxN.symm)
    calc
      |φ s₂ - φ s₁|
        = |∑ k ∈ Finset.range N, (φ (x (k + 1)) - φ (x k))| := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range N, |φ (x (k + 1)) - φ (x k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (P' k - P' (k + 1)) * h / (2 * s₁) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have hP'k : P' k = P (x k) (hx_mem k hkN.le) := by simp [P', hkN.le]
          have hP'k1 : P' (k + 1) = P (x (k + 1)) (hx_mem (k + 1) hkN) := by simp [P', hkN]
          rw [hP'k, hP'k1]
          have hstep_k := hstep (x k) (hx_mem k hkN.le) (x (k + 1)) (hx_mem (k + 1) hkN)
            (by dsimp only [x]; push_cast; linarith)
            (by dsimp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
          simpa [x, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_add_left_eq_sub]
            using hstep_k
      _ = (∑ k ∈ Finset.range N, (P' k - P' (k + 1))) * h / (2 * s₁) := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (P s₁ hs₁ - P s₂ hs₂) * h / (2 * s₁) := by rw [← hP_tel]
  by_contra hne
  have hpos : 0 < |φ s₂ - φ s₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hC_nn : 0 ≤ (P s₁ hs₁ - P s₂ hs₂) * (s₂ - s₁) / (2 * s₁) := by
    have hP_nn : 0 ≤ P s₁ hs₁ - P s₂ hs₂ := sub_nonneg.mpr (hP_anti s₁ hs₁ s₂ hs₂ hlt)
    exact div_nonneg (mul_nonneg hP_nn (sub_pos.mpr hlt).le) (by linarith [hs₁.1])
  obtain ⟨N, hN⟩ := exists_nat_gt ((P s₁ hs₁ - P s₂ hs₂) * (s₂ - s₁) / (2 * s₁) / |φ s₂ - φ s₁|)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_nonneg hC_nn hpos.le]
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hb := hbound N hN_pos
  have hlt' : (P s₁ hs₁ - P s₂ hs₂) * ((s₂ - s₁) / N) / (2 * s₁) < |φ s₂ - φ s₁| := by
    have h1 := (div_lt_iff₀ hpos).mp hN
    have h2 : (P s₁ hs₁ - P s₂ hs₂) * ((s₂ - s₁) / N) / (2 * s₁) =
        ((P s₁ hs₁ - P s₂ hs₂) * (s₂ - s₁) / (2 * s₁)) / N := by ring
    rw [h2, div_lt_iff₀ hN_rpos]
    linarith
  linarith

end Telescoping

/-! ### 2. Affine Characterization of Ellipsoids via Oblique Reflections -/

section EllipsoidCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Conjugating affine oblique reflection invariance of a set `S` by an affine equivalence `A`
yields affine oblique reflection invariance of `A '' S` in every unit direction. -/
private lemma affineEquiv_oblique_reflections (S : Set E) (A : E ≃ᵃ[ℝ] E)
    (hrefl : ∀ u : E, ‖u‖ = 1 → ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' S = S) :
    ∀ u : E, ‖u‖ = 1 → ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' (A '' S) = A '' S := by
  intro u hu
  let u₀_raw : E := A.linear.symm u
  have hu₀_ne : u₀_raw ≠ 0 := by
    intro h0
    have : u = 0 := by simpa [u₀_raw] using congrArg A.linear h0
    rw [this, norm_zero] at hu; norm_num at hu
  set r : ℝ := ‖u₀_raw‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu₀_ne
  let u₀ : E := r⁻¹ • u₀_raw
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  obtain ⟨p₀, w₀, hw₀, hinv₀⟩ := hrefl u₀ hu₀
  let L : E →ₗ[ℝ] E := A.linear.symm.toLinearMap
  let w : E := r⁻¹ • (LinearMap.adjoint L w₀)
  have hw : ⟪w, u⟫ = 1 := by
    dsimp only [w]
    rw [inner_smul_left, RCLike.conj_to_real, LinearMap.adjoint_inner_left]
    change r⁻¹ * ⟪w₀, u₀_raw⟫ = 1
    have h1 : ⟪w₀, u₀⟫ = 1 := hw₀
    rw [show u₀ = r⁻¹ • u₀_raw from rfl, inner_smul_right] at h1
    exact h1
  refine ⟨A p₀, w, hw, ?_⟩
  have hconj : ∀ x : E,
      A p₀ + obliqueReflection u w hw (A x - A p₀) =
        A (p₀ + obliqueReflection u₀ w₀ hw₀ (x - p₀)) := fun x => by
    have hAx : A x - A p₀ = A.linear (x - p₀) := by
      simpa [vsub_eq_sub] using (A.toAffineMap.linear_apply_vsub x p₀).symm
    have hAp : A (p₀ + obliqueReflection u₀ w₀ hw₀ (x - p₀)) - A p₀ =
        A.linear (obliqueReflection u₀ w₀ hw₀ (x - p₀)) := by
      simpa [vsub_eq_sub, add_sub_cancel_left] using
        (A.toAffineMap.linear_apply_vsub (p₀ + obliqueReflection u₀ w₀ hw₀ (x - p₀)) p₀).symm
    have hip : ⟪A.linear (x - p₀), w⟫ = r⁻¹ * ⟪x - p₀, w₀⟫ := by
      dsimp only [w]
      rw [inner_smul_right, LinearMap.adjoint_inner_right]
      change r⁻¹ * ⟪A.linear.symm (A.linear (x - p₀)), w₀⟫ = r⁻¹ * ⟪x - p₀, w₀⟫
      rw [LinearEquiv.symm_apply_apply]
    have hAu₀ : A.linear u₀ = r⁻¹ • u := by
      dsimp only [u₀, u₀_raw]
      rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [eq_comm, ← sub_eq_iff_eq_add', hAp, hAx, obliqueReflection_apply,
      obliqueReflection_apply, map_sub, map_smul, hAu₀, hip, smul_smul]
    congr 1; congr 1
    ring
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hconj x]
    have hmem : p₀ + obliqueReflection u₀ w₀ hw₀ (x - p₀) ∈ S := by
      rw [← hinv₀]; exact ⟨x, hx, rfl⟩
    exact ⟨_, hmem, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hinv₀] at hx
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨A z, ⟨z, hz, rfl⟩, hconj z⟩

/-- Uniqueness of John's ellipsoid forces every affine oblique reflection preserving a convex body
in John's position to be the orthogonal reflection through the origin. -/
private lemma orthogonal_reflections_of_isJohnPosition_oblique_reflections [Nontrivial E]
    (KJ : ConvexBody E) (hJ : IsJohnPosition (KJ : Set E))
    (hrefl_J : ∀ u : E, ‖u‖ = 1 → ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' (KJ : Set E) = (KJ : Set E)) :
    ∀ u : E, ‖u‖ = 1 →
      (fun z => z - (2 * ⟪z, u⟫) • u) '' (KJ : Set E) = (KJ : Set E) := by
  intro u hu
  obtain ⟨p, w, hw, hinv⟩ := hrefl_J u hu
  let R : E ≃ₗ[ℝ] E := obliqueReflection u w hw
  let b : E := p - R p
  have hmap : ∀ z : E, p + R (z - p) = R z + b := fun z => by
    dsimp only [b]; rw [map_sub]; abel
  have hsub : (fun z => (R : E →ₗ[ℝ] E) z + b) '' closedBall (0 : E) 1 ⊆ (KJ : Set E) := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [LinearEquiv.coe_toLinearMap, ← hmap z, ← hinv]
    exact ⟨z, hJ.1 hz, rfl⟩
  obtain ⟨hb0, hRB⟩ := eq_closedBall_of_isJohnPosition_of_det_eq_one KJ hJ (R : E →ₗ[ℝ] E) b
    hsub (obliqueReflection_det u w hw)
  have hR_norm : ∀ z : E, ‖R z‖ = ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : ‖R (‖z‖⁻¹ • z)‖ ≤ 1 := by
      have hmem : R (‖z‖⁻¹ • z) ∈ closedBall (0 : E) 1 := by
        rw [← hRB]; exact ⟨‖z‖⁻¹ • z, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne'], rfl⟩
      exact mem_closedBall_zero_iff.mp hmem
    have hle : ‖R z‖ ≤ ‖z‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
        inv_mul_le_iff₀ hz_pos, mul_one] at h1
      exact h1
    have hge : ‖z‖ ≤ ‖R z‖ := by
      have hinv_z : R (R z) = z := by
        dsimp only [R]; rw [obliqueReflection_apply, obliqueReflection_apply, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real, real_inner_comm w u, hw]; module
      by_cases hRz : R z = 0
      · rw [hRz, map_zero] at hinv_z; exact absurd hinv_z.symm hz
      · have hRz_pos : 0 < ‖R z‖ := norm_pos_iff.mpr hRz
        have hmem : R (‖R z‖⁻¹ • R z) ∈ closedBall (0 : E) 1 := by
          rw [← hRB]; exact ⟨‖R z‖⁻¹ • R z, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hRz_pos), inv_mul_cancel₀ hRz_pos.ne'], rfl⟩
        have h3 := mem_closedBall_zero_iff.mp hmem
        rw [map_smul, hinv_z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRz_pos),
          inv_mul_le_iff₀ hRz_pos, mul_one] at h3
        exact h3
    exact le_antisymm hle hge
  have hw_eq_u : w = u := by
    let v : E := u - w
    have hvu : ⟪v, u⟫ = 0 := by
      dsimp only [v]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow, hw, sub_self]
    have hvw : ⟪v, w⟫ = -‖v‖ ^ 2 := by
      have : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      dsimp only [v] at this ⊢
      rw [inner_sub_right, hvu, zero_sub] at this
      linarith
    have hRv : R v = v + (2 * ‖v‖ ^ 2) • u := by
      dsimp only [R]; rw [obliqueReflection_apply, hvw]; module
    have hsq : ‖R v‖ ^ 2 = ‖v‖ ^ 2 + 4 * ‖v‖ ^ 4 := by
      rw [hRv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        hu, mul_one, inner_smul_right, hvu, mul_zero, mul_zero, add_zero]
      ring
    have hnorm_eq : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hR_norm v]
    have hv0 : ‖v‖ = 0 := eq_zero_of_pow_eq_zero (show ‖v‖ ^ 4 = 0 by linarith)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hv0)).symm
  have hinv' : (fun z => R z) '' (KJ : Set E) = (KJ : Set E) := by
    have hfun : (fun z => p + obliqueReflection u w hw (z - p)) = fun z => R z :=
      funext fun z => by rw [hmap z, hb0, add_zero]
    rwa [hfun] at hinv
  simpa only [R, hw_eq_u, obliqueReflection_apply] using hinv'

omit [FiniteDimensional ℝ E] in
/-- A convex body containing `B₁` that is invariant under orthogonal reflection across every
hyperplane through the origin is a centered closed Euclidean ball `closedBall 0 R` with `R > 0`. -/
private lemma eq_closedBall_of_orthogonal_reflections [Nontrivial E]
    (KJ : ConvexBody E) (hB1 : closedBall (0 : E) 1 ⊆ (KJ : Set E))
    (horth_J : ∀ u : E, ‖u‖ = 1 →
      (fun z => z - (2 * ⟪z, u⟫) • u) '' (KJ : Set E) = (KJ : Set E)) :
    ∃ R : ℝ, 0 < R ∧ (KJ : Set E) = closedBall (0 : E) R := by
  have hrot : ∀ x y : E, ‖x‖ = ‖y‖ → x ∈ (KJ : Set E) → y ∈ (KJ : Set E) := by
    intro x y hxy hx
    by_cases h : x = y
    · exact h ▸ hx
    have hne_xy : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    let u : E := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hne_xy]
    have hswap : x - (2 * ⟪x, u⟫) • u = y := by
      have hip : 2 * ⟪x, x - y⟫ = ‖x - y‖ ^ 2 := by
        have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
        rw [inner_sub_right, real_inner_self_eq_norm_sq, h1, ← hxy]
        ring
      dsimp only [u]
      rw [inner_smul_right, smul_smul]
      have hcoeff : 2 * (‖x - y‖⁻¹ * ⟪x, x - y⟫) * ‖x - y‖⁻¹ = 1 := by
        have : 2 * ⟪x, x - y⟫ = ‖x - y‖ ^ 2 := hip
        field_simp [hne_xy]; linarith
      rw [hcoeff, one_smul, sub_sub_cancel]
    rw [← horth_J u hu, ← hswap]
    exact ⟨x, hx, rfl⟩
  set R : ℝ := sSup (norm '' (KJ : Set E))
  have hR_bdd : BddAbove (norm '' (KJ : Set E)) :=
    (KJ.isCompact.image continuous_norm).bddAbove
  have hR_pos : 0 < R := by
    have h1 : (1 : ℝ) ≤ R := by
      obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
      have he_mem : e ∈ (KJ : Set E) := hB1 (by rw [mem_closedBall_zero_iff, he])
      exact (he ▸ le_csSup hR_bdd ⟨e, he_mem, rfl⟩)
    linarith
  refine ⟨R, hR_pos, ?_⟩
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hx; exact le_csSup hR_bdd ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨y, hyK, hyR⟩ := (KJ.isCompact.image continuous_norm).exists_isGreatest
      (KJ.nonempty.image norm)
    rcases hyK with ⟨z, hzK, rfl⟩
    have hzR : ‖z‖ = R :=
      le_antisymm (le_csSup hR_bdd ⟨z, hzK, rfl⟩) (csSup_le (KJ.nonempty.image norm) hyR)
    by_cases hx0 : x = 0
    · exact hx0 ▸ hB1 (mem_closedBall_self zero_le_one)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let w : E := (R / ‖x‖) • x
    have hw_norm : ‖w‖ = ‖z‖ := by
      rw [hzR, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hx_pos),
        div_mul_cancel₀ _ hx_pos.ne']
    have hwK : w ∈ (KJ : Set E) := hrot z w hw_norm.symm hzK
    have h0K : (0 : E) ∈ (KJ : Set E) := hB1 (mem_closedBall_self zero_le_one)
    have hx_eq : x = (‖x‖ / R) • w + (1 - ‖x‖ / R) • (0 : E) := by
      dsimp only [w]; rw [smul_zero, add_zero, smul_smul]
      have : ‖x‖ / R * (R / ‖x‖) = 1 := by field_simp [hR_pos.ne', hx_pos.ne']
      rw [this, one_smul]
    rw [hx_eq]
    exact KJ.convex hwK h0K (div_nonneg hx_pos.le hR_pos.le)
      (sub_nonneg.mpr ((div_le_one hR_pos).mpr hx)) (by ring)

/-- **Affine Characterization of Ellipsoids:**
if a convex body `K : ConvexBody E` with nonempty interior is invariant under an affine oblique
reflection along every unit direction `u`, then `K` is an affine ellipsoid. -/
theorem exists_eq_affine_ellipsoid_of_oblique_reflections [Nontrivial E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty)
    (hrefl : ∀ u : E, ‖u‖ = 1 → ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' (K : Set E) = (K : Set E)) :
    IsAffineEllipsoid (K : Set E) := by
  obtain ⟨A, hJ⟩ := exists_affineEquiv_isJohnPosition K hne
  have hA_cont : Continuous A := by
    have heq : (A : E → E) = fun x => A.linear x + A 0 := funext fun x => by
      simpa [vadd_eq_add] using A.map_vadd 0 x
    rw [heq]
    exact A.linear.toContinuousLinearEquiv.continuous.add continuous_const
  let KJ : ConvexBody E :=
    { carrier := A '' (K : Set E)
      convex' := K.convex.affine_image A.toAffineMap
      isCompact' := K.isCompact.image hA_cont
      nonempty' := K.nonempty.image A }
  have hrefl_J : ∀ u : E, ‖u‖ = 1 → ∃ (p w : E) (hw : ⟪w, u⟫ = 1),
      (fun z => p + obliqueReflection u w hw (z - p)) '' (KJ : Set E) = (KJ : Set E) :=
    affineEquiv_oblique_reflections (K : Set E) A hrefl
  have horth_J : ∀ u : E, ‖u‖ = 1 →
      (fun z => z - (2 * ⟪z, u⟫) • u) '' (KJ : Set E) = (KJ : Set E) :=
    orthogonal_reflections_of_isJohnPosition_oblique_reflections KJ hJ hrefl_J
  obtain ⟨R, hR_pos, hKJ_ball⟩ := eq_closedBall_of_orthogonal_reflections KJ hJ.1 horth_J
  -- Scale `A⁻¹` by `R` to obtain `K = B '' closedBall 0 1`.
  let S : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E R hR_pos.ne').toAffineEquiv
  refine ⟨S.trans A.symm, ?_⟩
  ext x
  simp only [mem_image, AffineEquiv.trans_apply]
  constructor
  · intro hx
    have hAx : A x ∈ closedBall (0 : E) R := by rw [← hKJ_ball]; exact ⟨x, hx, rfl⟩
    refine ⟨R⁻¹ • A x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
        inv_mul_le_iff₀ hR_pos, mul_one]
      exact mem_closedBall_zero_iff.mp hAx
    · simp only [S, LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply,
        smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, AffineEquiv.symm_apply_apply]
  · rintro ⟨y, hy, rfl⟩
    have hSy : S y ∈ (KJ : Set E) := by
      rw [hKJ_ball, mem_closedBall_zero_iff]
      simp only [S, LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply,
        norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      nlinarith
    rcases hSy with ⟨z, hz, hzy⟩
    have : A.symm (S y) = z := by rw [← hzy, AffineEquiv.symm_apply_apply]
    exact this ▸ hz

end EllipsoidCharacterization


end

end ConvexGeom
