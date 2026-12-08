/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Affine

/-! Checks for `ConvexGeom.Affine`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-- Origin-centered Mahler volume counterexample on `K = [-1, ε]` (`0 < ε < 1`):
`mahlerVolume volume K > volume (closedBall 0 1) ^ 2` (`(1 + ε)(1 + ε⁻¹) > 4`),
whereas `santaloMahlerVolume volume K ≤ volume (closedBall 0 1) ^ 2`. -/
example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    volume (closedBall (0 : ℝ) 1) ^ 2 < mahlerVolume volume (Icc (-1 : ℝ) ε) ∧
      santaloMahlerVolume volume (Icc (-1 : ℝ) ε) ≤ volume (closedBall (0 : ℝ) 1) ^ 2 := by
  have hpol : polarBody (Icc (-1 : ℝ) ε) = Icc (-1 : ℝ) ε⁻¹ := by
    ext y
    rw [mem_polarBody]
    simp only [mem_Icc, RCLike.inner_apply, conj_trivial]
    constructor
    · intro hy
      refine ⟨?_, ?_⟩
      · have := hy (-1) ⟨le_rfl, by linarith⟩; linarith
      · have hεy : y * ε ≤ 1 := hy ε ⟨by linarith, le_rfl⟩
        calc
          y = (y * ε) * ε⁻¹ := by field_simp [hε0.ne']
          _ ≤ 1 * ε⁻¹ := mul_le_mul_of_nonneg_right hεy (inv_nonneg.mpr hε0.le)
          _ = ε⁻¹ := one_mul _
    · rintro ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩
      rcases le_total 0 y with hy0 | hy0
      · calc
          y * x ≤ y * ε := mul_le_mul_of_nonneg_left hx2 hy0
          _ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_right hy2 hε0.le
          _ = 1 := inv_mul_cancel₀ hε0.ne'
      · nlinarith
  constructor
  · rw [mahlerVolume, hpol, Real.volume_Icc, Real.volume_Icc, Real.volume_closedBall,
      ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ ε - -1), sq,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 1)]
    have hprod_pos : 0 < (ε - -1) * (ε⁻¹ - -1) :=
      mul_pos (by linarith) (by have := inv_pos.mpr hε0; linarith)
    apply (ENNReal.ofReal_lt_ofReal_iff hprod_pos).mpr
    have hsq : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε1)
    have hmul : (ε - -1) * (ε⁻¹ - -1) = 4 + (1 - ε) ^ 2 / ε := by
      field_simp [hε0.ne']; ring
    have hdiv_pos : 0 < (1 - ε) ^ 2 / ε := div_pos hsq hε0
    linarith
  · -- Centered at midpoint `mid = (ε - 1) / 2`, `K - mid = [-rad, rad]` has Mahler volume `4`.
    let mid : ℝ := (ε - 1) / 2
    let rad : ℝ := (ε + 1) / 2
    have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
    have hmid_int : mid ∈ interior (Icc (-1 : ℝ) ε) := by
      rw [interior_Icc]
      dsimp only [mid]
      constructor <;> linarith
    have hshift : (fun x : ℝ => x - mid) '' Icc (-1 : ℝ) ε = closedBall (0 : ℝ) rad := by
      ext y
      simp only [mem_image, mem_Icc, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        dsimp only [mid, rad]; constructor <;> linarith
      · rintro ⟨hy1, hy2⟩
        refine ⟨y + mid, ⟨?_, ?_⟩, add_sub_cancel_right y mid⟩
        · dsimp only [mid, rad] at hy1 hy2 ⊢; linarith
        · dsimp only [mid, rad] at hy1 hy2 ⊢; linarith
    have hAt : mahlerVolumeAt volume (Icc (-1 : ℝ) ε) mid = volume (closedBall (0 : ℝ) 1) ^ 2 := by
      rw [mahlerVolumeAt, hshift]
      have hsmul : closedBall (0 : ℝ) rad = rad • closedBall (0 : ℝ) 1 := by
        ext y
        simp only [mem_closedBall_zero_iff, Set.mem_smul_set, smul_eq_mul, Real.norm_eq_abs]
        constructor
        · intro hy
          refine ⟨rad⁻¹ * y, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hrad_pos.ne', one_mul]⟩
          rw [abs_mul, abs_of_pos (inv_pos.mpr hrad_pos), inv_mul_le_iff₀ hrad_pos, mul_one]
          exact hy
        · rintro ⟨u, hu, rfl⟩
          rw [abs_mul, abs_of_pos hrad_pos]
          nlinarith
      rw [hsmul, mahlerVolume_smul volume hrad_pos.ne', mahlerVolume, polarBody_closedBall one_pos,
        inv_one, sq]
    exact (santaloMahlerVolume_le_mahlerVolumeAt volume hmid_int).trans_eq hAt

/-- Blaschke–Santaló and Urysohn's inequality on `bodyClosedBall 0 3` in `ℝ` (where both are tight).
-/
example :
    santaloMahlerVolume (volume : Measure ℝ)
        (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3) : Set ℝ) ≤
      volume (closedBall (0 : ℝ) 1) ^ 2 ∧
    (volume.real (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3) : Set ℝ) /
        volume.real (closedBall (0 : ℝ) 1)) ^ (1 / (Module.finrank ℝ ℝ : ℝ)) ≤
      meanWidth (bodyClosedBall (0 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)) := by
  refine ⟨blaschke_santalo _ ⟨0, ?_⟩, urysohn_inequality _⟩
  rw [coe_bodyClosedBall]
  exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (by norm_num))

/-- Fritz John converse and Löwner minimality on the unit interval `[-1, 1]`. -/
example :
    IsJohnPosition (bodyClosedBall (0 : ℝ) zero_le_one : Set ℝ) ∧
      IsLoewnerPosition (bodyClosedBall (0 : ℝ) zero_le_one : Set ℝ) := by
  let B := bodyClosedBall (0 : ℝ) zero_le_one
  have hB : (B : Set ℝ) = closedBall (0 : ℝ) 1 := coe_bodyClosedBall 0 zero_le_one
  have hsym : IsOriginSymmetric (B : Set ℝ) := fun x hx => by
    simpa [hB, mem_closedBall_zero_iff] using hx
  have h0 : (0 : ℝ) ∈ interior (B : Set ℝ) := by
    rw [hB]; exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)
  let u : Fin 2 → ℝ := ![1, -1]
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hJ : IsJohnPosition (B : Set ℝ) := by
    refine isJohnPosition_of_john_decomposition B (by rw [hB]) (u := u) (c := c) ?_ ?_ ?_
    · refine ⟨fun i => by fin_cases i <;> simp [u],
        fun i => by fin_cases i <;> norm_num [c], ?_⟩
      ext
      simp [Fin.sum_univ_two, u, c, rankOne_apply]
      ring
    · simp [Fin.sum_univ_two, u, c]
    · intro i
      fin_cases i <;> simp [B, u, supportFn_bodyClosedBall]
  have hL : IsLoewnerPosition (B : Set ℝ) := by
    have hpol : polarBody (B : Set ℝ) = (B : Set ℝ) := by
      rw [hB, polarBody_closedBall zero_lt_one, inv_one]
    exact isLoewnerPosition_of_polar_isJohnPosition B hsym h0 (by rwa [hpol])
  exact ⟨hJ, hL⟩

/-- Löwner ellipsoid completeness (general, symmetric, and contact-point iff characterization). -/
example (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    ∃ A : ℝ ≃ᵃ[ℝ] ℝ,
      IsLoewnerPosition (A '' (K : Set ℝ)) ∧
      ((Module.finrank ℝ ℝ : ℝ)⁻¹ : ℝ) • closedBall (0 : ℝ) 1 ⊆ A '' (K : Set ℝ) ∧
      A '' (K : Set ℝ) ⊆ closedBall (0 : ℝ) 1 :=
  loewner_theorem K hne

example (K : ConvexBody ℝ) (hsym : IsOriginSymmetric (K : Set ℝ))
    (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) :
    ∃ T : ℝ ≃ₗ[ℝ] ℝ,
      IsLoewnerPosition (T '' (K : Set ℝ)) ∧
      IsJohnPosition (polarBody (T '' (K : Set ℝ))) ∧
      (Real.sqrt (Module.finrank ℝ ℝ : ℝ))⁻¹ • closedBall (0 : ℝ) 1 ⊆ T '' (K : Set ℝ) ∧
      T '' (K : Set ℝ) ⊆ closedBall (0 : ℝ) 1 :=
  loewner_theorem_symmetric K hsym h0

example (K : ConvexBody ℝ) (hsub : (K : Set ℝ) ⊆ closedBall (0 : ℝ) 1) :
    IsLoewnerPosition (K : Set ℝ) ↔
      ∃ (m : ℕ) (u : Fin m → ℝ) (c : Fin m → ℝ),
        IsJohnDecomposition u c ∧
        (∑ i, c i • u i = 0) ∧
        (∀ i : Fin m, u i ∈ (K : Set ℝ)) :=
  isLoewnerPosition_iff_john_decomposition K hsub

/-- General additive Haar measure variant of Blaschke–Santaló. -/
example (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    santaloMahlerVolume μ (K : Set ℝ) ≤ μ (closedBall (0 : ℝ) 1) ^ 2 :=
  blaschke_santalo_addHaar μ K hne

/-- Blaschke–Santaló and Urysohn equality characterizations (arbitrary additive Haar measure). -/
example (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (K : ConvexBody ℝ) (hne : (interior (K : Set ℝ)).Nonempty) :
    santaloMahlerVolume μ (K : Set ℝ) = μ (closedBall (0 : ℝ) 1) ^ 2 ↔
    IsAffineEllipsoid (K : Set ℝ) :=
  santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid_addHaar μ K hne

example (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (K : ConvexBody ℝ) (hsym : IsOriginSymmetric (K : Set ℝ))
    (h0 : (0 : ℝ) ∈ interior (K : Set ℝ)) :
    mahlerVolume μ (K : Set ℝ) = μ (closedBall (0 : ℝ) 1) ^ 2 ↔
    IsEllipsoid (K : Set ℝ) :=
  mahlerVolume_eq_iff_exists_eq_ellipsoid μ K hsym h0

example (μ : Measure ℝ) [μ.IsAddHaarMeasure] (K : ConvexBody ℝ) :
    (μ.real (K : Set ℝ) / μ.real (closedBall (0 : ℝ) 1)) ^
      (1 / (Module.finrank ℝ ℝ : ℝ)) = meanWidth K ↔
    ∃ (c : ℝ) (r : ℝ), 0 ≤ r ∧ (K : Set ℝ) = closedBall c r :=
  urysohn_inequality_eq_iff_exists_eq_closedBall_addHaar μ K

/-- Unified affine ellipsoid API: `bodyAffineEllipsoid`, add-Haar volume formula, and
translation-bridge characterization. -/
example (μ : Measure ℝ) [μ.IsAddHaarMeasure] (A : ℝ ≃ᵃ[ℝ] ℝ) :
    μ (bodyAffineEllipsoid A : Set ℝ) =
        ENNReal.ofReal |LinearMap.det (A.linear : ℝ →ₗ[ℝ] ℝ)| * μ (closedBall (0 : ℝ) 1) ∧
      IsAffineEllipsoid (affineEllipsoid A) :=
  ⟨by rw [coe_bodyAffineEllipsoid]; exact addHaar_affineEllipsoid μ A,
    isAffineEllipsoid_affineEllipsoid A⟩

/-- Covariance operator, isotropic position existence & `O(E)`-uniqueness, and sharp lower / John
upper bounds on `isotropicConstant`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    (∃ (A : E ≃ᵃ[ℝ] E) (K' : ConvexBody E), (K' : Set E) = A '' (K : Set E) ∧
        IsIsotropicPosition K') ∧
      isotropicConstant (bodyClosedBall (0 : E) zero_le_one) ≤ isotropicConstant K ∧
      isotropicConstant K ≤ (Module.finrank ℝ E : ℝ) / 2 :=
  ⟨exists_isotropicPosition K hK, isotropicConstant_ball_le K hK, isotropicConstant_le K hK⟩

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hK : volume (K : Set E) ≠ 0) :
    isotropicConstant K ≤ Real.sqrt (Module.finrank ℝ E : ℝ) / 2 :=
  isotropicConstant_le_of_isOriginSymmetric K hsym hK

/-- Fradelizi's central-section bound and Hensley's hyperplane-slice comparison (symmetric and
general bodies in isotropic position). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E)) (hiso : IsIsotropicPosition K)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) t) ≤
        Real.exp 1 *
          volume.real (slice (orthoSplitProd hu '' (-(centroid volume K) +ᵥ (K : Set E))) 0) ∧
      1 / 12 ≤ (volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) *
          isotropicConstant K) ^ 2 ∧
      (volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) *
          isotropicConstant K) ^ 2 ≤ 1 / 2 :=
  ⟨fradelizi_central_section K hiso.volume_ne_zero hu hd2 t,
    hensley_isotropic_slice_bounds_symmetric K hsym hiso hu hd2⟩

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hiso : IsIsotropicPosition K)
    {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    1 / (12 * Real.exp 2) ≤
        (volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) * isotropicConstant K) ^ 2 ∧
      (volume.real (slice (orthoSplitProd hu '' (K : Set E)) 0) * isotropicConstant K) ^ 2 ≤
        2 / 3 :=
  hensley_isotropic_slice_bounds K hiso hu hd2

/-- General Hahn–Banach John decomposition, `mapAffineEquiv`, and `santaloMahlerVolume` measure
scaling (`JohnEllipsoid`, `MahlerVolume`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {C : Set E} (hC_compact : IsCompact C) (hC_unit : ∀ u ∈ C, ‖u‖ = 1)
    (hno_sep : ∀ (H : E →ₗ[ℝ] E), H.IsSymmetric → 0 < LinearMap.trace ℝ E H →
      ∀ v : E, ¬ (∀ u ∈ C, ⟪H u, u⟫ + ⟪v, u⟫ < 0)) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
      IsJohnDecomposition u c ∧ (∑ i, c i • u i = 0) ∧ (∀ i, u i ∈ C) :=
  exists_johnDecomposition_of_no_strict_separator hC_compact hC_unit hno_sep

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (A : E ≃ᵃ[ℝ] E) (K : ConvexBody E) (μ : Measure E)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    (mapAffineEquiv A K : Set E) = A '' (K : Set E) ∧
      santaloMahlerVolume (c • μ) (K : Set E) = c ^ 2 * santaloMahlerVolume μ (K : Set E) :=
  ⟨coe_mapAffineEquiv A K, santaloMahlerVolume_smul_measure μ (K : Set E) hc0 hc_top⟩

end ConvexGeomChecks
