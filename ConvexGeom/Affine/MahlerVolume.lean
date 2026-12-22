/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.Ellipsoid
public import ConvexGeom.Affine.Equiv

/-!
# Mahler volume

Origin-centered, point-centered, and Santaló volume products and their invariance under
linear and affine equivalences.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **origin-centered Mahler volume** (volume product) of `S ⊆ E` with respect to `μ`:
`mahlerVolume μ S := μ S * μ (polarBody S)`.

Note: `mahlerVolume` is `GL(E)`-invariant (`mahlerVolume_linearEquiv`) but depends on the choice
of origin (e.g., on `[-1, ε] ⊂ ℝ` with `0 < ε < 1`, `mahlerVolume volume [-1, ε] > 4`). For the
translation- and affine-invariant volume product over interior centers, see `santaloMahlerVolume` .
-/
@[expose]
noncomputable def mahlerVolume [MeasurableSpace E] (μ : Measure E) (S : Set E) : ℝ≥0∞ :=
  μ S * μ (polarBody S)

/-- **Linear (`GL(E)`) invariance of Mahler volume:**
for every invertible linear map `T : E ≃ₗ[ℝ] E` and every additive Haar measure `μ`,
`mahlerVolume μ (T '' S) = mahlerVolume μ S`. -/
theorem mahlerVolume_linearEquiv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃ₗ[ℝ] E) (S : Set E) :
    mahlerVolume μ (T '' S) = mahlerVolume μ S := by
  unfold mahlerVolume
  rw [polarBody_linearEquiv_image]
  change μ ((T : E →ₗ[ℝ] E) '' S) *
      μ ((adjointLinearEquiv T.symm : E →ₗ[ℝ] E) '' polarBody S) = _
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_image_linearMap,
    adjointLinearEquiv_toLinearMap, det_adjoint_eq_det, LinearEquiv.det_coe_symm]
  have hd : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := T.isUnit_det'.ne_zero
  have hmul : ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| *
      ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hd, abs_one,
      ENNReal.ofReal_one]
  calc
    ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| * μ S *
        (ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹| * μ (polarBody S))
      = (ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| *
          ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹|) * (μ S * μ (polarBody S)) := by
          ring
    _ = μ S * μ (polarBody S) := by rw [hmul, one_mul]

/-- Scale invariance of Mahler volume for any nonzero scalar `c`. -/
theorem mahlerVolume_smul [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    mahlerVolume μ (c • S) = mahlerVolume μ S := by
  rw [← smulOfNeZero_image hc]
  exact mahlerVolume_linearEquiv μ (LinearEquiv.smulOfNeZero ℝ E c hc) S

/-- Every centered ellipsoid has the same Mahler volume as the Euclidean unit ball:
`mahlerVolume μ (ellipsoid T) = μ (closedBall 0 1) ^ 2`. -/
theorem mahlerVolume_ellipsoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃ₗ[ℝ] E) :
    mahlerVolume μ (ellipsoid T) = μ (closedBall (0 : E) 1) ^ 2 := by
  rw [ellipsoid, mahlerVolume_linearEquiv, mahlerVolume, polarBody_closedBall one_pos, inv_one, sq]

/-- The **Mahler volume of `S` centered at `z`**:
`mahlerVolumeAt μ S z := mahlerVolume μ ((· - z) '' S)`. -/
@[expose]
noncomputable def mahlerVolumeAt [MeasurableSpace E] (μ : Measure E) (S : Set E) (z : E) : ℝ≥0∞ :=
  mahlerVolume μ ((fun x : E => x - z) '' S)

@[simp]
lemma mahlerVolumeAt_zero [MeasurableSpace E] (μ : Measure E) (S : Set E) :
    mahlerVolumeAt μ S 0 = mahlerVolume μ S := by
  simp [mahlerVolumeAt]

lemma mahlerVolumeAt_translate [MeasurableSpace E] (μ : Measure E) (S : Set E) (z a : E) :
    mahlerVolumeAt μ ((fun x : E => x + a) '' S) (z + a) = mahlerVolumeAt μ S z := by
  unfold mahlerVolumeAt
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by abel⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + a, ⟨x, hx, rfl⟩, by abel⟩

/-- Covariant transformation of centered Mahler volume under any affine equivalence `A : E ≃ᵃ[ℝ] E`
. -/
theorem mahlerVolumeAt_affineEquiv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃ᵃ[ℝ] E) (S : Set E) (z : E) :
    mahlerVolumeAt μ (A '' S) (A z) = mahlerVolumeAt μ S z := by
  rw [mahlerVolumeAt, mahlerVolumeAt, image_sub_affineEquiv, mahlerVolume_linearEquiv]

/-- The **Santaló Mahler volume** (affine-invariant volume product) of `S ⊆ E`:
$$\mathcal{P}^*_\mu(S) := \inf_{z \in \mathrm{int}(S)} \mu(S - z)\,\mu((S - z)^\circ).$$
Note: if `interior S = ∅`, this infimum over an empty subtype is `⊤`. -/
@[expose]
noncomputable def santaloMahlerVolume [MeasurableSpace E] (μ : Measure E) (S : Set E) : ℝ≥0∞ :=
  ⨅ z : interior S, mahlerVolumeAt μ S z.val

theorem santaloMahlerVolume_le_mahlerVolumeAt [MeasurableSpace E] (μ : Measure E) {S : Set E}
    {z : E} (hz : z ∈ interior S) :
    santaloMahlerVolume μ S ≤ mahlerVolumeAt μ S z :=
  iInf_le (fun w : interior S => mahlerVolumeAt μ S w.val) ⟨z, hz⟩

theorem santaloMahlerVolume_le_mahlerVolume [MeasurableSpace E] (μ : Measure E) {S : Set E}
    (h0 : (0 : E) ∈ interior S) :
    santaloMahlerVolume μ S ≤ mahlerVolume μ S := by
  simpa [mahlerVolumeAt_zero] using santaloMahlerVolume_le_mahlerVolumeAt μ h0

/-- **Translation invariance** of the Santaló Mahler volume. -/
theorem santaloMahlerVolume_translate [MeasurableSpace E] (μ : Measure E) (S : Set E) (a : E) :
    santaloMahlerVolume μ ((fun x : E => x + a) '' S) = santaloMahlerVolume μ S := by
  let h : E ≃ₜ E := Homeomorph.addRight a
  have hS : (fun x : E => x + a) '' S = h '' S := rfl
  have hint : interior ((fun x : E => x + a) '' S) = h '' interior S := by
    rw [hS, h.image_interior]
  let e : interior S ≃ interior ((fun x : E => x + a) '' S) :=
    { toFun := fun z => ⟨z.val + a, hint ▸ ⟨z.val, z.property, rfl⟩⟩
      invFun := fun w => ⟨w.val - a, by
        have hw : w.val ∈ h '' interior S := hint ▸ w.property
        rcases hw with ⟨x, hx, hxw⟩
        have hx' : w.val - a = x := by change x + a = w.val at hxw; rw [← hxw, add_sub_cancel_right]
        rwa [hx']⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right z.val a)
      right_inv := fun w => Subtype.ext (sub_add_cancel w.val a) }
  unfold santaloMahlerVolume
  rw [← e.iInf_comp]
  refine iInf_congr fun z => ?_
  exact mahlerVolumeAt_translate μ S z.val a

/-- **Full affine invariance** of the Santaló Mahler volume under any `A : E ≃ᵃ[ℝ] E`. -/
theorem santaloMahlerVolume_affineEquiv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃ᵃ[ℝ] E) (S : Set E) :
    santaloMahlerVolume μ (A '' S) = santaloMahlerVolume μ S := by
  let h : E ≃ₜ E := A.toContinuousAffineEquiv.toHomeomorph
  have hS : A '' S = h '' S := rfl
  have hint : interior (A '' S) = A '' interior S := by
    rw [hS, ← h.image_interior]
    rfl
  let e : interior S ≃ interior (A '' S) :=
    { toFun := fun z => ⟨A z.val, hint ▸ ⟨z.val, z.property, rfl⟩⟩
      invFun := fun w => ⟨A.symm w.val, by
        have hw : w.val ∈ A '' interior S := hint ▸ w.property
        rcases hw with ⟨x, hx, hxw⟩
        rw [← hxw, A.symm_apply_apply]
        exact hx⟩
      left_inv := fun z => Subtype.ext (A.symm_apply_apply z.val)
      right_inv := fun w => Subtype.ext (A.apply_symm_apply w.val) }
  unfold santaloMahlerVolume
  rw [← e.iInf_comp]
  refine iInf_congr fun z => ?_
  exact mahlerVolumeAt_affineEquiv μ A S z.val

/-- Scaling an ambient measure by `c ∈ (0, ∞)` scales `santaloMahlerVolume` by `c ^ 2`. -/
theorem santaloMahlerVolume_smul_measure [MeasurableSpace E] (μ : Measure E) (S : Set E)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    santaloMahlerVolume (c • μ) S = c ^ 2 * santaloMahlerVolume μ S := by
  unfold santaloMahlerVolume mahlerVolumeAt mahlerVolume
  have hfun : ∀ z : E,
      (c • μ) ((fun x => x - z) '' S) * (c • μ) (polarBody ((fun x => x - z) '' S)) =
      c ^ 2 * (μ ((fun x => x - z) '' S) * μ (polarBody ((fun x => x - z) '' S))) := fun z => by
    simp only [smul_apply, smul_eq_mul]; ring
  simp_rw [hfun]
  rw [← ENNReal.mul_iInf_of_ne (pow_ne_zero 2 hc0) (ENNReal.pow_ne_top hc_top)]

end

end ConvexGeom
