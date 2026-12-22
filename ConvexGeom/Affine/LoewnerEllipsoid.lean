/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnEllipsoid

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Löwner Minimal-Volume Enclosing Ellipsoid

This module establishes the polarity duality between John's position and Löwner's position for
origin-symmetric convex bodies, and the full existence, uniqueness, contact-point iff
characterization, and sandwich theorems for the minimal-volume enclosing (Löwner) ellipsoid of
arbitrary (not necessarily origin-symmetric) convex bodies.

## Main statements

* `ConvexGeom.isLoewnerPosition_of_polar_isJohnPosition`,
  `ConvexGeom.isJohnPosition_polar_of_isLoewnerPosition`: polarity equivalence between John's and
  Löwner's positions for origin-symmetric convex bodies.
* `ConvexGeom.eq_closedBall_of_isLoewnerPosition_of_det_eq_one`,
  `ConvexGeom.unique_min_det_enclosing_ellipsoid`: unconditional uniqueness of the minimal-volume
  enclosing ellipsoid for arbitrary convex bodies with nonempty interior.
* `ConvexGeom.john_decomposition_of_loewner_position`,
  `ConvexGeom.isLoewnerPosition_of_john_decomposition`,
  `ConvexGeom.isLoewnerPosition_iff_john_decomposition`: full contact-point iff characterization
  of Löwner's position.
* `ConvexGeom.loewner_theorem`, `ConvexGeom.loewner_theorem_symmetric`: general (`d⁻¹ • B₁ ⊆ A(K)
  ⊆ B₁`) and origin-symmetric (`(√d)⁻¹ • B₁ ⊆ T(K) ⊆ B₁`) Löwner sandwich theorems.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 3–4.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 2.
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Pointwise ENNReal Topology

namespace ConvexGeom

public section

section LoewnerEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polarity bridge from John's position to Löwner's position:**
for an origin-symmetric convex body `K` with `0 ∈ interior K`, if `polarBody K` is in John's
position then `K` is in Löwner's position (i.e. `closedBall 0 1` has minimal volume among all
enclosing affine ellipsoids `K ⊆ c + T(B₁)`). -/
theorem isLoewnerPosition_of_polar_isJohnPosition [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E))
    (hJ : IsJohnPosition (polarBody (K : Set E))) :
    IsLoewnerPosition (K : Set E) := by
  have hbipolar : (K : Set E) = polarBody (polarBody (K : Set E)) :=
    (polarBody_polarBody K.convex K.isClosed (interior_subset h0)).symm
  refine ⟨?_, fun T c hsub => ?_⟩
  · rw [hbipolar]
    have h1 := polarBody_antitone hJ.1
    rwa [polarBody_closedBall one_pos, inv_one] at h1
  · have hsub0 : (K : Set E) ⊆ T '' closedBall (0 : E) 1 := by
      intro y hy
      rcases hsub hy with ⟨x₁, hx₁, hx₁_eq⟩
      rcases hsub (hsym y hy) with ⟨x₂, hx₂, hx₂_eq⟩
      refine ⟨(1 / 2 : ℝ) • (x₁ - x₂), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 : ‖x₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₁
        have h2 : ‖x₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₂
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le x₁ x₂
        linarith
      · rw [map_smul, map_sub]
        have hdiff : T x₁ - T x₂ = (2 : ℝ) • y := by
          dsimp only at hx₁_eq hx₂_eq
          have : T x₁ + c - (T x₂ + c) = y - (-y) := by rw [hx₁_eq, hx₂_eq]
          rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ y] at this
          exact this
        rw [hdiff, smul_smul]
        norm_num
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hsurj : Function.Surjective T := by
      intro z
      by_cases hz : z = 0
      · exact ⟨0, by rw [hz, map_zero]⟩
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        set s : ℝ := r / (2 * ‖z‖)
        have hs : 0 < s := by positivity
        have hsz : s • z ∈ (K : Set E) := hball (by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          dsimp only [s]
          have : r / (2 * ‖z‖) * ‖z‖ = r / 2 := by field_simp [hzn.ne']
          linarith)
        rcases hsub0 hsz with ⟨x, _, hx_eq⟩
        refine ⟨s⁻¹ • x, ?_⟩
        rw [map_smul, hx_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    let Teq : E ≃ₗ[ℝ] E :=
      LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hTeq_coe : (Teq : E →ₗ[ℝ] E) = T := rfl
    have hpol_sub : (fun x => (adjointLinearEquiv Teq.symm : E →ₗ[ℝ] E) x + 0) ''
        closedBall (0 : E) 1 ⊆ polarBody (K : Set E) := by
      have h1 : polarBody (ellipsoid Teq) ⊆ polarBody (K : Set E) :=
        polarBody_antitone hsub0
      rw [polarBody_ellipsoid, ellipsoid] at h1
      simpa [add_zero] using h1
    have hdet_le := hJ.2 (adjointLinearEquiv Teq.symm : E →ₗ[ℝ] E) 0 hpol_sub
    rw [adjointLinearEquiv_toLinearMap, det_adjoint_eq_det, LinearEquiv.det_coe_symm,
      hTeq_coe, abs_inv] at hdet_le
    have hdet_pos : 0 < |LinearMap.det T| := abs_pos.mpr (hTeq_coe ▸ Teq.isUnit_det'.ne_zero)
    exact (inv_le_one₀ hdet_pos).mp hdet_le

/-- **Polarity converse from Löwner's position to John's position (origin-symmetric bodies):**
for an origin-symmetric convex body `K` with `0 ∈ interior K`, if `K` is in Löwner's position
then `polarBody K` is in John's position. -/
theorem isJohnPosition_polar_of_isLoewnerPosition [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E))
    (hL : IsLoewnerPosition (K : Set E)) :
    IsJohnPosition (polarBody (K : Set E)) := by
  have hbipolar : (K : Set E) = polarBody (polarBody (K : Set E)) :=
    (polarBody_polarBody K.convex K.isClosed (interior_subset h0)).symm
  have hpol_sym : IsOriginSymmetric (polarBody (K : Set E)) := isOriginSymmetric_polarBody hsym
  have hpol_conv : Convex ℝ (polarBody (K : Set E)) := convex_polarBody (K : Set E)
  refine ⟨?_, fun S b hSb => ?_⟩
  · have h1 := polarBody_antitone hL.1
    rwa [polarBody_closedBall one_pos, inv_one] at h1
  · by_cases hdet : LinearMap.det S = 0
    · rw [hdet, abs_zero]; exact zero_le_one
    · let Seq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero S hdet
      have hSeq_coe : (Seq : E →ₗ[ℝ] E) = S := rfl
      have hcent : ellipsoid Seq ⊆ polarBody (K : Set E) := by
        rintro _ ⟨x, hx, rfl⟩
        have h1 : S x + b ∈ polarBody (K : Set E) := hSb ⟨x, hx, rfl⟩
        have h2 : S (-x) + b ∈ polarBody (K : Set E) :=
          hSb ⟨-x, isOriginSymmetric_closedBall 1 x hx, rfl⟩
        have h3 : S x - b ∈ polarBody (K : Set E) := by
          have := hpol_sym _ h2
          rw [map_neg] at this
          simpa [sub_eq_add_neg, neg_add, add_comm] using this
        have hmid := hpol_conv h1 h3 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)
        have heq : (1 / 2 : ℝ) • (S x + b) + (1 / 2 : ℝ) • (S x - b) = S x := by module
        rwa [heq] at hmid
      have hK_sub : (K : Set E) ⊆
          (fun x => (adjointLinearEquiv Seq.symm : E →ₗ[ℝ] E) x + 0) '' closedBall (0 : E) 1 := by
        rw [hbipolar]
        have h1 := polarBody_antitone hcent
        rw [polarBody_ellipsoid, ellipsoid] at h1
        simpa [add_zero] using h1
      have hge := hL.2 (adjointLinearEquiv Seq.symm : E →ₗ[ℝ] E) 0 hK_sub
      rw [adjointLinearEquiv_toLinearMap, det_adjoint_eq_det, LinearEquiv.det_coe_symm,
        hSeq_coe, abs_inv] at hge
      have hdet_pos : 0 < |LinearMap.det S| := abs_pos.mpr hdet
      exact (one_le_inv₀ hdet_pos).mp hge

/-- For a symmetric positive-eigenvalue operator `A` with `det A = 1`, the midpoint operator
`M = (1/2)(I + A)` has determinant `∏ i, (1 + λᵢ) / 2 ≥ 1`. -/
private lemma det_mid_id_add_eq_prod_and_ge_one [FiniteDimensional ℝ E]
    {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric) (hA_det : LinearMap.det A = 1)
    (hA_pos_eig : ∀ i, 0 < hA_symm.eigenvalues rfl i) :
    let M : E →ₗ[ℝ] E := (1 / 2 : ℝ) • (LinearMap.id + A)
    LinearMap.det M = ∏ i, ((1 + hA_symm.eigenvalues rfl i) / 2) ∧ 1 ≤ LinearMap.det M := by
  intro M
  let bA := hA_symm.eigenvectorBasis rfl
  let lam := hA_symm.eigenvalues rfl
  have hM_eig : ∀ i, M (bA i) = ((1 + lam i) / 2) • (bA i) := fun i => by
    simp only [M, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    have hAi : A (bA i) = lam i • (bA i) := hA_symm.apply_eigenvectorBasis rfl i
    rw [hAi]
    have h1 : (bA i : E) + lam i • (bA i : E) = (1 + lam i) • (bA i : E) := by
      rw [add_smul, one_smul]
    rw [h1, smul_smul]; congr 1; ring
  have hM_det : LinearMap.det M = ∏ i, ((1 + lam i) / 2) := by
    rw [← LinearMap.det_toMatrix bA.toBasis]
    have hmat : LinearMap.toMatrix bA.toBasis bA.toBasis M =
        Matrix.diagonal (fun i => (1 + lam i) / 2) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hM_eig j, map_smul,
        smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_self, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hmat, Matrix.det_diagonal]
  refine ⟨hM_det, ?_⟩
  rw [hM_det]
  have h1 : ∏ i, Real.sqrt (lam i) ≤ ∏ i, ((1 + lam i) / 2) := by
    refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
    have hsq : 0 ≤ (Real.sqrt (lam i) - 1) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hA_pos_eig i).le]
  have hprod_sqrt : (∏ i, Real.sqrt (lam i)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    have hsq : ∀ i, Real.sqrt (lam i) ^ 2 = lam i := fun i => Real.sq_sqrt (hA_pos_eig i).le
    simp_rw [hsq]
    rw [← isSymmetric_det_eq_prod_eigenvalues hA_symm, hA_det]
  have hprod_eq : ∏ i, Real.sqrt (lam i) = 1 := by
    nlinarith [Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => Real.sqrt_nonneg (lam i))]
  linarith

/-- If a symmetric positive-eigenvalue operator `A` with `det A = 1` satisfies
`∏ i, (1 + λᵢ) / 2 ≤ 1`, then all eigenvalues equal `1` and `A = id`. -/
private lemma eq_id_of_prod_mid_eigenvalues_le_one [FiniteDimensional ℝ E]
    {A : E →ₗ[ℝ] E} (hA_symm : A.IsSymmetric) (hA_det : LinearMap.det A = 1)
    (hA_pos_eig : ∀ i, 0 < hA_symm.eigenvalues rfl i)
    (hprod_le : ∏ i, ((1 + hA_symm.eigenvalues rfl i) / 2) ≤ 1) :
    A = LinearMap.id := by
  let bA := hA_symm.eigenvectorBasis rfl
  let lam := hA_symm.eigenvalues rfl
  have hlam_eq_one : ∀ i, lam i = 1 := fun i => by
    by_contra hne
    have hstrict : Real.sqrt (lam i) < (1 + lam i) / 2 := by
      have hne1 : Real.sqrt (lam i) ≠ 1 := fun h1 => hne (by
        have := congrArg (· ^ 2) h1; rwa [Real.sq_sqrt (hA_pos_eig i).le, one_pow] at this)
      have hpos : 0 < (Real.sqrt (lam i) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
      nlinarith [Real.sq_sqrt (hA_pos_eig i).le]
    have hprod_lt : ∏ j, Real.sqrt (lam j) < ∏ j, ((1 + lam j) / 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Real.sqrt (lam j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => (1 + lam j) / 2) (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) ≤
          ∏ j ∈ Finset.univ.erase i, ((1 + lam j) / 2) :=
        Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => by
          nlinarith [sq_nonneg (Real.sqrt (lam j) - 1), Real.sq_sqrt (hA_pos_eig j).le]
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) :=
        Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hA_pos_eig j)
      calc
        Real.sqrt (lam i) * ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j)
          < ((1 + lam i) / 2) * ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) :=
            mul_lt_mul_of_pos_right hstrict hrest_pos
        _ ≤ ((1 + lam i) / 2) * ∏ j ∈ Finset.univ.erase i, ((1 + lam j) / 2) :=
            mul_le_mul_of_nonneg_left hrest (by linarith [hA_pos_eig i])
    have hprod_sqrt : ∏ j, Real.sqrt (lam j) = 1 := by
      have h1 : (∏ j, Real.sqrt (lam j)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        have hsq : ∀ j, Real.sqrt (lam j) ^ 2 = lam j := fun j => Real.sq_sqrt (hA_pos_eig j).le
        simp_rw [hsq]
        rw [← isSymmetric_det_eq_prod_eigenvalues hA_symm, hA_det]
      nlinarith [Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => Real.sqrt_nonneg (lam j))]
    linarith
  apply bA.toBasis.ext
  intro i
  change A (bA i) = bA i
  have hAi : A (bA i) = lam i • (bA i) := hA_symm.apply_eigenvectorBasis rfl i
  rw [hAi, hlam_eq_one i, one_smul]

/-- Parallelogram-law centering step: if a convex body `K` with nonempty interior is in Löwner's
position and also contained in `closedBall c 1`, then `c = 0`. -/
private lemma center_eq_zero_of_isLoewnerPosition_of_norm_sub_le_one
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    (hL : IsLoewnerPosition (K : Set E)) (c : E)
    (hsub_c : ∀ x ∈ (K : Set E), ‖x - c‖ ≤ 1) :
    c = 0 := by
  by_contra hc_ne
  have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
  have hmid_sq : ∀ x ∈ (K : Set E), ‖x - (1 / 2 : ℝ) • c‖ ^ 2 ≤ 1 - ‖c‖ ^ 2 / 4 := fun x hx => by
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hL.1 hx)
    have h2 : ‖x - c‖ ≤ 1 := hsub_c x hx
    have hpar : ‖x - (1 / 2 : ℝ) • c‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - c‖ ^ 2 - (1 / 4 : ℝ) * ‖c‖ ^ 2 := by
      have hsub1 : x - (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • (x + (x - c)) := by module
      rw [hsub1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow,
        norm_add_sq_real]
      have hinner : 2 * ⟪x, x - c⟫ = ‖x‖ ^ 2 + ‖x - c‖ ^ 2 - ‖c‖ ^ 2 := by
        have : ‖x - (x - c)‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x - c⟫ + ‖x - c‖ ^ 2 :=
          norm_sub_sq_real x (x - c)
        simp only [sub_sub_cancel] at this
        linarith
      linarith
    rw [hpar]
    nlinarith [norm_nonneg x, norm_nonneg (x - c)]
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hrad_pos : 0 < 1 - ‖c‖ ^ 2 / 4 := by
    have hx0_mem : x₀ ∈ (K : Set E) := interior_subset hx₀
    have hne_pt : ∃ y ∈ (K : Set E), y ≠ (1 / 2 : ℝ) • c := by
      by_cases h : x₀ = (1 / 2 : ℝ) • c
      · obtain ⟨w, hw⟩ := exists_ne (0 : E)
        let y := x₀ + (ρ / (2 * ‖w‖)) • w
        have hyK : y ∈ (K : Set E) := hball (by
          rw [mem_ball, dist_eq_norm]
          dsimp only [y]
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hw)))]
          have : ρ / (2 * ‖w‖) * ‖w‖ = ρ / 2 := by field_simp [norm_ne_zero_iff.mpr hw]
          linarith)
        refine ⟨y, hyK, fun heq => ?_⟩
        have h0 : (ρ / (2 * ‖w‖)) • w = 0 := by
          dsimp only [y] at heq; rw [h] at heq
          have := congrArg (· - (1 / 2 : ℝ) • c) heq
          simpa using this
        rcases smul_eq_zero.mp h0 with h1 | h2
        · exact (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hw))).ne' h1
        · exact hw h2
      · exact ⟨x₀, hx0_mem, h⟩
    obtain ⟨y, hyK, hy_ne⟩ := hne_pt
    have hy_pos : 0 < ‖y - (1 / 2 : ℝ) • c‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne))
    linarith [hmid_sq y hyK]
  let r : ℝ := Real.sqrt (1 - ‖c‖ ^ 2 / 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_lt1 : r < 1 := by
    have : 1 - ‖c‖ ^ 2 / 4 < 1 := by linarith
    calc
      r = Real.sqrt (1 - ‖c‖ ^ 2 / 4) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_pos.le this
      _ = 1 := Real.sqrt_one
  have hK_sub_r : (K : Set E) ⊆
      (fun x => (r • (LinearMap.id : E →ₗ[ℝ] E)) x + (1 / 2 : ℝ) • c) ''
        closedBall (0 : E) 1 := by
    intro x hx
    refine ⟨r⁻¹ • (x - (1 / 2 : ℝ) • c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_le_iff₀ hr_pos, mul_one]
      calc
        ‖x - (1 / 2 : ℝ) • c‖ = Real.sqrt (‖x - (1 / 2 : ℝ) • c‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (1 - ‖c‖ ^ 2 / 4) := Real.sqrt_le_sqrt (hmid_sq x hx)
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ hr_pos.ne', one_smul, sub_add_cancel]
  have hge := hL.2 (r • (LinearMap.id : E →ₗ[ℝ] E)) ((1 / 2 : ℝ) • c) hK_sub_r
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hr_pos _)] at hge
  have hlt1 : r ^ Module.finrank ℝ E < 1 :=
    pow_lt_one₀ hr_pos.le hr_lt1 (Nat.ne_of_gt Module.finrank_pos)
  linarith

/-- **Uniqueness of the Minimal-Volume Enclosing Ellipsoid (General Löwner Ellipsoid):**
for any convex body `K : ConvexBody E` with nonempty interior in Löwner's position (without
origin-symmetry assumptions), any enclosing affine ellipsoid `K ⊆ c + T(B₁)` attaining minimal
volume `|det T| = 1` satisfies `c = 0` and `T(B₁) = B₁`. -/
theorem eq_closedBall_of_isLoewnerPosition_of_det_eq_one [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    (hL : IsLoewnerPosition (K : Set E))
    (T : E →ₗ[ℝ] E) (c : E)
    (hsub : (K : Set E) ⊆ (fun x => T x + c) '' closedBall (0 : E) 1)
    (hdet : |LinearMap.det T| = 1) :
    c = 0 ∧ T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
  obtain ⟨P, hP_symm, hP_nn, hP_img, hP_det⟩ := exists_posSemidef_ellipsoid_eq T
  rw [hdet] at hP_det
  have hP_ne : LinearMap.det P ≠ 0 := by linarith
  let Peq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero P hP_ne
  let A : E →ₗ[ℝ] E := Peq.symm.toLinearMap
  have hA_symm : A.IsSymmetric := by
    intro x y
    have hx : x = P (A x) := (Peq.apply_symm_apply x).symm
    have hy : y = P (A y) := (Peq.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    exact (hP_symm (A x) (A y)).symm
  have hA_det : LinearMap.det A = 1 := by
    change LinearMap.det (Peq.symm : E →ₗ[ℝ] E) = 1
    rw [LinearEquiv.det_coe_symm]; change (LinearMap.det P)⁻¹ = 1; rw [hP_det, inv_one]
  let b : E := -A c
  have hA_encl : ∀ x ∈ (K : Set E), ‖A x + b‖ ≤ 1 := fun x hx => by
    rcases hsub hx with ⟨u, hu, hux⟩
    have hTu : T u ∈ P '' closedBall (0 : E) 1 := hP_img.symm ▸ ⟨u, hu, rfl⟩
    rcases hTu with ⟨v, hv, hPv⟩
    have heq : A x + b = v := by
      dsimp only [b]
      have h1 : x - c = P v := by rw [← hux, add_sub_cancel_right, hPv]
      have h2 : A (x - c) = v := by rw [h1]; exact Peq.symm_apply_apply v
      rw [map_sub] at h2
      rw [← h2]; abel
    rw [heq]
    exact mem_closedBall_zero_iff.mp hv
  let M : E →ₗ[ℝ] E := (1 / 2 : ℝ) • (LinearMap.id + A)
  let b' : E := (1 / 2 : ℝ) • b
  have hM_encl : ∀ x ∈ (K : Set E), ‖M x + b'‖ ≤ 1 := fun x hx => by
    have heq : M x + b' = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (A x + b) := by
      simp only [M, b', LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
      module
    rw [heq]
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hL.1 hx)
    have h2 : ‖A x + b‖ ≤ 1 := hA_encl x hx
    calc
      ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (A x + b)‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • (A x + b)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖A x + b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith
      _ = 1 := by norm_num
  have hA_pos_eig : ∀ i, 0 < hA_symm.eigenvalues rfl i := fun i => by
    let e := hA_symm.eigenvectorBasis rfl i
    have he_norm : ‖(e : E)‖ = 1 := (hA_symm.eigenvectorBasis rfl).orthonormal.1 i
    have hnn : 0 ≤ hA_symm.eigenvalues rfl i := by
      have h1 : hA_symm.eigenvalues rfl i = ⟪A e, e⟫ := by
        rw [hA_symm.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; rfl
      rw [h1]
      have h2 : ⟪A e, e⟫ = ⟪P (A e), A e⟫ := by
        have hpe : P (A e) = (e : E) := Peq.apply_symm_apply e
        calc
          ⟪A e, (e : E)⟫ = ⟪A e, P (A e)⟫ := by rw [hpe]
          _ = ⟪P (A e), A e⟫ := real_inner_comm _ _
      rw [h2]; exact hP_nn (A e)
    have hne : hA_symm.eigenvalues rfl i ≠ 0 := by
      intro h0
      have hprod := isSymmetric_det_eq_prod_eigenvalues hA_symm
      rw [hA_det] at hprod
      have hzero : ∏ j, hA_symm.eigenvalues rfl j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    exact lt_of_le_of_ne hnn hne.symm
  obtain ⟨hM_det, hM_det_ge⟩ := det_mid_id_add_eq_prod_and_ge_one hA_symm hA_det hA_pos_eig
  have hM_det_ne : LinearMap.det M ≠ 0 := by linarith
  let Meq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero M hM_det_ne
  have hM_sub : (K : Set E) ⊆
      (fun y => (Meq.symm : E →ₗ[ℝ] E) y + (-Meq.symm b')) '' closedBall (0 : E) 1 := by
    intro x hx
    refine ⟨M x + b', mem_closedBall_zero_iff.mpr (hM_encl x hx), ?_⟩
    change Meq.symm (Meq x + b') + (-Meq.symm b') = x
    rw [map_add, Meq.symm_apply_apply]; abel
  have hM_det_le : LinearMap.det M ≤ 1 := by
    have hge := hL.2 (Meq.symm : E →ₗ[ℝ] E) (-Meq.symm b') hM_sub
    rw [LinearEquiv.det_coe_symm, abs_inv] at hge
    change 1 ≤ |LinearMap.det M|⁻¹ at hge
    have hMpos : 0 < LinearMap.det M := by linarith
    rw [abs_of_pos hMpos] at hge
    exact (one_le_inv₀ hMpos).mp hge
  have hA_id : A = LinearMap.id :=
    eq_id_of_prod_mid_eigenvalues_le_one hA_symm hA_det hA_pos_eig (hM_det ▸ hM_det_le)
  have hP_id : P = LinearMap.id := by
    ext x
    have h1 : P (A x) = x := Peq.apply_symm_apply x
    rwa [hA_id, LinearMap.id_apply] at h1
  have hT_img : T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
    rw [← hP_img, hP_id]; simp
  have hc_zero : c = 0 :=
    center_eq_zero_of_isLoewnerPosition_of_norm_sub_le_one K hint hL c fun x hx => by
      rcases hsub hx with ⟨u, hu, hux⟩
      have hTu : T u ∈ closedBall (0 : E) 1 := hT_img ▸ ⟨u, hu, rfl⟩
      have hdiff : x - c = T u := by rw [← hux, add_sub_cancel_right]
      rw [hdiff]; exact mem_closedBall_zero_iff.mp hTu
  exact ⟨hc_zero, hT_img⟩

/-- **Uniqueness of the minimal-volume enclosing ellipsoid (arbitrary convex bodies):**
if `c₁ + T₁(B₁)` and `c₂ + T₂(B₁)` are both minimal-volume enclosing ellipsoids of `K`, then
they are identical as sets (`c₁ = c₂` and `T₁(B₁) = T₂(B₁)`). -/
theorem unique_min_det_enclosing_ellipsoid [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    (T₁ T₂ : E ≃ₗ[ℝ] E) (c₁ c₂ : E)
    (h1 : (K : Set E) ⊆ (fun x => T₁ x + c₁) '' closedBall (0 : E) 1)
    (hmin1 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' closedBall (0 : E) 1 →
        |LinearMap.det (T₁ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|)
    (h2 : (K : Set E) ⊆ (fun x => T₂ x + c₂) '' closedBall (0 : E) 1)
    (hmin2 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' closedBall (0 : E) 1 →
        |LinearMap.det (T₂ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|) :
    c₁ = c₂ ∧ (T₁ : E →ₗ[ℝ] E) '' closedBall (0 : E) 1 =
      (T₂ : E →ₗ[ℝ] E) '' closedBall (0 : E) 1 := by
  let B : E ≃ᵃ[ℝ] E := (T₁.toAffineEquiv).trans (AffineEquiv.vaddConst ℝ c₁)
  let A : E ≃ᵃ[ℝ] E := B.symm
  have hB_apply : ∀ x : E, B x = T₁ x + c₁ := fun x => by simp [B, vadd_eq_add, add_comm]
  let KA : ConvexBody E := mapAffineEquiv A K
  have hKA_coe : (KA : Set E) = A '' (K : Set E) := coe_mapAffineEquiv A K
  have hKA_int : (interior (KA : Set E)).Nonempty := by
    rw [hKA_coe]
    let hA : E ≃ₜ E := A.toContinuousAffineEquiv.toHomeomorph
    have hA_img : hA '' interior (K : Set E) = interior (A '' (K : Set E)) :=
      hA.image_interior (K : Set E)
    rw [← hA_img]; exact hint.image _
  have hKA_L : IsLoewnerPosition (KA : Set E) := by
    rw [hKA_coe]
    refine ⟨?_, fun S b hSb => ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      rcases h1 hk with ⟨x, hx, hxk⟩
      have hAk : A k = x := by
        dsimp only [A]; rw [← hxk]; change B.symm (T₁ x + c₁) = x
        rw [← hB_apply, B.symm_apply_apply]
      rwa [hAk]
    · have hcomp : (K : Set E) ⊆
          (fun x => (T₁.toLinearMap.comp S) x + (T₁ b + c₁)) '' closedBall (0 : E) 1 := by
        intro k hk
        rcases hSb ⟨k, hk, rfl⟩ with ⟨x, hx, hxk⟩
        refine ⟨x, hx, ?_⟩
        have hk_eq : k = B (S x + b) := by have := congrArg B hxk; simpa [A] using this.symm
        rw [hB_apply, map_add] at hk_eq
        change T₁ (S x) + (T₁ b + c₁) = k; rw [← add_assoc, ← hk_eq]
      have hle := hmin1 (T₁.toLinearMap.comp S) (T₁ b + c₁) hcomp
      rw [LinearMap.det_comp, abs_mul] at hle
      have hT1pos : 0 < |LinearMap.det (T₁ : E →ₗ[ℝ] E)| := abs_pos.mpr T₁.isUnit_det'.ne_zero
      exact le_of_mul_le_mul_left (by simpa [mul_one] using hle) hT1pos
  let S : E →ₗ[ℝ] E := T₁.symm.toLinearMap.comp T₂.toLinearMap
  let b : E := T₁.symm (c₂ - c₁)
  have hS_sub : (KA : Set E) ⊆ (fun x => S x + b) '' closedBall (0 : E) 1 := by
    rw [hKA_coe]
    rintro _ ⟨k, hk, rfl⟩
    rcases h2 hk with ⟨x, hx, hxk⟩
    refine ⟨x, hx, ?_⟩
    apply B.injective
    rw [show B (A k) = k from B.apply_symm_apply k, hB_apply]
    dsimp only [S, b]
    rw [LinearMap.comp_apply, map_add, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      T₁.apply_symm_apply, T₁.apply_symm_apply]
    have hT2 : T₂ x + c₂ = k := hxk
    rw [← hT2]; abel
  have hdet_eq : |LinearMap.det (T₁ : E →ₗ[ℝ] E)| = |LinearMap.det (T₂ : E →ₗ[ℝ] E)| :=
    le_antisymm (hmin1 T₂.toLinearMap c₂ h2) (hmin2 T₁.toLinearMap c₁ h1)
  have hS_det : |LinearMap.det S| = 1 := by
    dsimp only [S]
    rw [LinearMap.det_comp, abs_mul, LinearEquiv.det_coe_symm, abs_inv, hdet_eq,
      inv_mul_cancel₀ (abs_pos.mpr T₂.isUnit_det'.ne_zero).ne']
  obtain ⟨hb0, hS_img⟩ := eq_closedBall_of_isLoewnerPosition_of_det_eq_one KA hKA_int hKA_L S b
    hS_sub hS_det
  constructor
  · have : c₂ - c₁ = 0 := T₁.symm.injective (by simpa [b] using hb0)
    exact (sub_eq_zero.mp this).symm
  · have himg : T₁ '' (S '' closedBall (0 : E) 1) = T₁ '' closedBall (0 : E) 1 :=
      congrArg (T₁ '' ·) hS_img
    rw [Set.image_image] at himg
    have hcomp : (fun x => T₁ (S x)) = (fun x => T₂ x) := by
      ext x; simp [S]
    rw [hcomp] at himg
    exact himg.symm

/-- Helper for Löwner contact-point decomposition: if `H` is symmetric with `trace H > 0` and
`⟪H u, u⟫ + ⟪v, u⟫ < 0` for every contact point `u ∈ K ∩ sphere 0 1`, then there is an enclosing
ellipsoid with `|det| < 1`, contradicting `IsLoewnerPosition K`. -/
private lemma exists_enclosing_det_lt_one_of_neg_on_contact [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsub : (K : Set E) ⊆ closedBall (0 : E) 1)
    {H : E →ₗ[ℝ] E} (hH_symm : H.IsSymmetric) (hH_trace : 0 < LinearMap.trace ℝ E H)
    (v : E) (hneg : ∀ u : E, u ∈ (K : Set E) → ‖u‖ = 1 → ⟪H u, u⟫ + ⟪v, u⟫ < 0) :
    ∃ (T : E →ₗ[ℝ] E) (c : E),
      (K : Set E) ⊆ (fun x => T x + c) '' closedBall (0 : E) 1 ∧
      |LinearMap.det T| < 1 := by
  let g : E → ℝ := fun x => ⟪H x, x⟫ + ⟪v, x⟫
  have hg_cont : Continuous g :=
    (H.toContinuousLinearMap.continuous.inner continuous_id).add
      (continuous_const.inner continuous_id)
  let M_op : ℝ := ‖H.toContinuousLinearMap‖ + ‖v‖ + 1
  have hM_pos : 0 < M_op := by positivity
  have hHv_le : ∀ x ∈ (K : Set E), ‖H x + v‖ ≤ M_op := fun x hx => by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub hx)
    calc
      ‖H x + v‖ ≤ ‖H x‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖H.toContinuousLinearMap‖ * ‖x‖ + ‖v‖ := by
          gcongr; exact H.toContinuousLinearMap.le_opNorm x
      _ ≤ ‖H.toContinuousLinearMap‖ * 1 + ‖v‖ := by gcongr
      _ ≤ M_op := by dsimp only [M_op]; linarith
  let C : Set E := {u ∈ (K : Set E) | ‖u‖ = 1}
  have hC_compact : IsCompact C :=
    K.isCompact.of_isClosed_subset
      (K.isClosed.inter (isClosed_eq continuous_norm continuous_const)) (fun _ h => h.1)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, g u ≤ -2 * δ := by
    by_cases hne : C.Nonempty
    · obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hC_compact.exists_isMaxOn hne hg_cont.continuousOn
      have hlt : g u₀ < 0 := hneg u₀ hu₀_mem.1 hu₀_mem.2
      refine ⟨-g u₀ / 4, by linarith, fun u hu => ?_⟩
      have hle : g u ≤ g u₀ := hu₀_max hu
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun u hu => by rw [hne] at hu; exact hu.elim⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  let U' : Set E := {x : E | g x < -δ}
  have hU'_open : IsOpen U' := isOpen_lt hg_cont continuous_const
  let K_rem' : Set E := (K : Set E) \ U'
  have hK_rem'_compact : IsCompact K_rem' := K.isCompact.diff hU'_open
  have hK_rem'_lt1 : ∀ x ∈ K_rem', ‖x‖ < 1 := fun x hx => by
    have hle1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub hx.1)
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · exact hlt
    · have hgu : g x ≤ -2 * δ := hδ_le x ⟨hx.1, heq⟩
      have hnot : ¬ g x < -δ := hx.2
      linarith
  have hη'_ex : ∃ η' : ℝ, 0 < η' ∧ ∀ x ∈ K_rem', ‖x‖ ≤ 1 - η' := by
    by_cases hne : K_rem'.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
        hK_rem'_compact.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨(1 - ‖x₀‖) / 2, by linarith [hK_rem'_lt1 x₀ hx₀_mem], fun x hx => ?_⟩
      have hle : ‖x‖ ≤ ‖x₀‖ := hx₀_max hx
      linarith [hK_rem'_lt1 x₀ hx₀_mem]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, by norm_num, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨η', hη'_pos, hη'_le⟩ := hη'_ex
  let ε₀ : ℝ := min (2 * δ / M_op ^ 2) (η' / M_op)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨ε₁, hε₁_pos, hdet_gt_all⟩ := exists_det_id_add_smul_gt_one hH_symm hH_trace
  let ε : ℝ := min ε₀ (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos hε₁_pos)
  have hε_lt : ε ≤ ε₀ := min_le_left _ _
  have hdet_gt : 1 < LinearMap.det (LinearMap.id + ε • H) :=
    hdet_gt_all ε hε_pos ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos))
  let A : E →ₗ[ℝ] E := LinearMap.id + ε • H
  have hA_ne : LinearMap.det A ≠ 0 := by linarith
  let Aeq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero A hA_ne
  refine ⟨Aeq.symm.toLinearMap, -Aeq.symm (ε • v), ?_, ?_⟩
  · intro x hx
    refine ⟨A x + ε • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      by_cases hxU : x ∈ U'
      · have hgx : g x < -δ := hxU
        have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub hx)
        have hsq : ‖A x + ε • v‖ ^ 2 ≤ 1 := by
          have hexp : A x + ε • v = x + ε • (H x + v) := by
            simp only [A, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_add]
            abel
          rw [hexp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_pow,
            inner_smul_right, inner_add_right, real_inner_comm (H x) x, real_inner_comm v x]
          have hε1 : ε ≤ 2 * δ / M_op ^ 2 := hε_lt.trans (min_le_left _ _)
          have hHv : ‖H x + v‖ ^ 2 ≤ M_op ^ 2 := by
            nlinarith [hHv_le x hx, norm_nonneg (H x + v)]
          have hε_quad : ε * M_op ^ 2 ≤ 2 * δ := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mp hε1
          have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          have h2 : ⟪H x, x⟫ + ⟪v, x⟫ < -δ := hgx
          nlinarith
        nlinarith [norm_nonneg (A x + ε • v)]
      · have hxrem : ‖x‖ ≤ 1 - η' := hη'_le x ⟨hx, hxU⟩
        have hε2 : ε ≤ η' / M_op := hε_lt.trans (min_le_right _ _)
        have hexp : A x + ε • v = x + ε • (H x + v) := by
          simp only [A, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_add]
          abel
        rw [hexp]
        calc
          ‖x + ε • (H x + v)‖ ≤ ‖x‖ + ‖ε • (H x + v)‖ := norm_add_le _ _
          _ = ‖x‖ + ε * ‖H x + v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          _ ≤ (1 - η') + ε * M_op :=
              add_le_add hxrem (mul_le_mul_of_nonneg_left (hHv_le x hx) hε_pos.le)
          _ ≤ (1 - η') + η' := by linarith [(le_div_iff₀ hM_pos).mp hε2]
          _ = 1 := by ring
    · change Aeq.symm (Aeq x + ε • v) + (-Aeq.symm (ε • v)) = x
      rw [map_add, Aeq.symm_apply_apply]; abel
  · rw [LinearEquiv.det_coe_symm, abs_inv]
    change |LinearMap.det A|⁻¹ < 1
    rw [abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ hdet_gt

/-- **Löwner Contact-Point Decomposition (Necessity):**
if `K : ConvexBody E` is in Löwner's position in dimension `d ≥ 1`, then there exist finitely many
contact points `u : Fin m → E` (`u i ∈ K` and `‖u i‖ = 1`) and strictly positive weights
`c : Fin m → ℝ` satisfying `IsJohnDecomposition u c` and `∑ i, c i • u i = 0`. -/
theorem john_decomposition_of_loewner_position [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hL : IsLoewnerPosition (K : Set E)) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
      IsJohnDecomposition u c ∧
      (∑ i, c i • u i = 0) ∧
      (∀ i, u i ∈ (K : Set E)) := by
  let C : Set E := {u : E | u ∈ (K : Set E) ∧ ‖u‖ = 1}
  have hC_compact : IsCompact C :=
    K.isCompact.of_isClosed_subset
      (K.isClosed.inter (isClosed_eq continuous_norm continuous_const)) (fun _ h => h.1)
  obtain ⟨m, u, c, hJD, hsum0, huC⟩ := exists_johnDecomposition_of_no_strict_separator
    hC_compact (fun _ h => h.2) fun H hH_symm hH_tr v hneg => by
      obtain ⟨A, b, hsubK, hlt1⟩ := exists_enclosing_det_lt_one_of_neg_on_contact K hL.1 hH_symm
        hH_tr v (fun u hu1 hu2 => hneg u ⟨hu1, hu2⟩)
      linarith [hL.2 A b hsubK]
  exact ⟨m, u, c, hJD, hsum0, fun i => (huC i).1⟩

/-- **Löwner Sandwich Inclusion:**
if `K : ConvexBody E` has a Löwner contact-point decomposition (`u i ∈ K`,
`IsJohnDecomposition u c`, `∑ c i • u i = 0`), then `d⁻¹ • closedBall 0 1 ⊆ K`. -/
lemma inv_finrank_smul_subset_of_john_decomposition [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) {m : ℕ} {u : Fin m → E} {c : Fin m → ℝ}
    (hJD : IsJohnDecomposition u c) (hsum0 : ∑ i, c i • u i = 0)
    (hmem : ∀ i, u i ∈ (K : Set E)) :
    (Module.finrank ℝ E : ℝ)⁻¹ • closedBall (0 : E) 1 ⊆ (K : Set E) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hinv_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd_pos.le
  have hball_eq : (d : ℝ)⁻¹ • closedBall (0 : E) 1 = (bodyClosedBall (0 : E) hinv_nn : Set E) := by
    rw [coe_bodyClosedBall]
    ext y; simp only [mem_smul_set, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nn]
      exact (mul_le_mul_of_nonneg_left hx hinv_nn).trans_eq (mul_one _)
    · intro hy
      refine ⟨(d : ℝ) • y, ?_, by rw [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
      exact (mul_le_mul_of_nonneg_left hy hd_pos.le).trans_eq (mul_inv_cancel₀ hd_pos.ne')
  rw [hball_eq, ← supportFn_le_iff_subset]
  intro v
  rw [supportFn_bodyClosedBall, inner_zero_left, zero_add]
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [hv_eq, supportFn_smul K hv_pos.le, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos,
      hw_norm, mul_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hv_pos.le
    have hsum_inner0 : ∑ i, c i * ⟪u i, w⟫ = 0 := by
      have h0 : ⟪∑ i, c i • u i, w⟫ = 0 := by rw [hsum0, inner_zero_left]
      rw [sum_inner] at h0
      simpa [inner_smul_left, RCLike.conj_to_real] using h0
    have h1 : (1 : ℝ) = ∑ i, c i * ((⟪u i, w⟫ + 1) * ⟪u i, w⟫) := by
      have hsq := hJD.norm_sq_eq_sum w
      rw [hw_norm, one_pow] at hsq
      have hcomm : ∀ i, ⟪w, u i⟫ = ⟪u i, w⟫ := fun i => real_inner_comm (u i) w
      simp_rw [hcomm] at hsq
      have hexp : ∑ i, c i * ((⟪u i, w⟫ + 1) * ⟪u i, w⟫) =
          (∑ i, c i * ⟪u i, w⟫ ^ 2) + ∑ i, c i * ⟪u i, w⟫ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, ← hsq, hsum_inner0, add_zero]
    have hle : ∑ i, c i * ((⟪u i, w⟫ + 1) * ⟪u i, w⟫) ≤
        ∑ i, c i * ((⟪u i, w⟫ + 1) * supportFn K w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hge_neg1 : -1 ≤ ⟪u i, w⟫ := by
        have hcs := abs_real_inner_le_norm (u i) w
        rw [hJD.norm_eq_one i, hw_norm, mul_one] at hcs
        exact (abs_le.mp hcs).1
      have hle_sup : ⟪u i, w⟫ ≤ supportFn K w := inner_le_supportFn (hmem i) w
      have hnn : 0 ≤ ⟪u i, w⟫ + 1 := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sup hnn) (hJD.weight_pos i).le
    have hrhs : ∑ i, c i * ((⟪u i, w⟫ + 1) * supportFn K w) = (d : ℝ) * supportFn K w := by
      have hexp : ∑ i, c i * ((⟪u i, w⟫ + 1) * supportFn K w) =
          ((∑ i, c i * ⟪u i, w⟫) + ∑ i, c i) * supportFn K w := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hsum_inner0, zero_add, hJD.sum_weights]
    rw [← h1, hrhs] at hle
    exact (inv_le_iff_one_le_mul₀' hd_pos).mpr hle

/-- **Löwner Contact-Point Decomposition (Sufficiency):**
if `K : ConvexBody E` satisfies `K ⊆ closedBall 0 1` and admits contact points `u i ∈ K` with
`IsJohnDecomposition u c` and `∑ i, c i • u i = 0`, then `K` is in Löwner's position. -/
theorem isLoewnerPosition_of_john_decomposition [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsub : (K : Set E) ⊆ closedBall (0 : E) 1)
    {m : ℕ} {u : Fin m → E} {c : Fin m → ℝ}
    (hJD : IsJohnDecomposition u c) (hsum0 : ∑ i, c i • u i = 0)
    (hmem : ∀ i, u i ∈ (K : Set E)) :
    IsLoewnerPosition (K : Set E) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have h0K : (0 : E) ∈ interior (K : Set E) := by
    have hball_sub := inv_finrank_smul_subset_of_john_decomposition K hJD hsum0 hmem
    have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds 0 hinv_pos) ?_)
    intro x hx
    apply hball_sub
    refine ⟨(d : ℝ) • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
      have hxlt : ‖x‖ < (d : ℝ)⁻¹ := mem_ball_zero_iff.mp hx
      exact ((mul_lt_mul_of_pos_left hxlt hd_pos).trans_eq (mul_inv_cancel₀ hd_pos.ne')).le
    · change (d : ℝ)⁻¹ • ((d : ℝ) • x) = x
      rw [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
  refine ⟨hsub, fun S b hSb => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0K)
  have hS_surj : Function.Surjective S := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by rw [hz, map_zero]⟩
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set s : ℝ := r / (2 * ‖z‖)
      have hs : 0 < s := by positivity
      have h1 : (0 : E) ∈ (K : Set E) := interior_subset h0K
      have h2 : s • z ∈ (K : Set E) := hball (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        dsimp only [s]
        have hcalc : r / (2 * ‖z‖) * ‖z‖ = r / 2 := by field_simp [hzn.ne']
        linarith)
      rcases hSb h1 with ⟨y₁, _, hy₁⟩
      rcases hSb h2 with ⟨y₂, _, hy₂⟩
      refine ⟨s⁻¹ • (y₂ - y₁), ?_⟩
      have hdiff : S y₂ - S y₁ = s • z := by
        dsimp only at hy₁ hy₂
        have : (S y₂ + b) - (S y₁ + b) = s • z - 0 := by rw [hy₁, hy₂]
        simpa using this
      rw [map_smul, map_sub, hdiff, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  obtain ⟨P, hP_symm, hP_nn, hP_img, hP_det⟩ := exists_posSemidef_ellipsoid_eq S
  have hS_det_ne : LinearMap.det S ≠ 0 :=
    (LinearEquiv.ofBijective S
      ⟨LinearMap.injective_iff_surjective.mpr hS_surj, hS_surj⟩).isUnit_det'.ne_zero
  have hP_det_pos : 0 < LinearMap.det P := by rw [hP_det]; exact abs_pos.mpr hS_det_ne
  let Peq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero P hP_det_pos.ne'
  let A : E →ₗ[ℝ] E := Peq.symm.toLinearMap
  have hA_symm : A.IsSymmetric := by
    intro x y
    have hx : x = P (A x) := (Peq.apply_symm_apply x).symm
    have hy : y = P (A y) := (Peq.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    exact (hP_symm (A x) (A y)).symm
  let w : E := -A b
  have hAu_le : ∀ i, ‖A (u i) + w‖ ≤ 1 := fun i => by
    rcases hSb (hmem i) with ⟨x, hx, hxu⟩
    have hSx : S x ∈ P '' closedBall (0 : E) 1 := hP_img.symm ▸ ⟨x, hx, rfl⟩
    rcases hSx with ⟨y, hy, hPy⟩
    have heq : A (u i) + w = y := by
      dsimp only [w]
      have h1 : u i - b = P y := by rw [← hxu, add_sub_cancel_right, hPy]
      have h2 : A (u i - b) = y := by rw [h1]; exact Peq.symm_apply_apply y
      rw [map_sub] at h2; rw [← h2]; abel
    rw [heq]; exact mem_closedBall_zero_iff.mp hy
  have htr_le : LinearMap.trace ℝ E (A.comp A) ≤ (d : ℝ) := by
    have hsum_sq : ∑ i, c i * ‖A (u i) + w‖ ^ 2 ≤ (d : ℝ) := by
      calc
        ∑ i, c i * ‖A (u i) + w‖ ^ 2 ≤ ∑ i, c i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by nlinarith [hAu_le i, norm_nonneg (A (u i) + w)]) (hJD.weight_pos i).le
        _ = (d : ℝ) := by simp [hJD.sum_weights, d]
    have hcross : ∑ i, c i * ⟪A (u i), w⟫ = 0 := by
      have h0 : ⟪A (∑ i, c i • u i), w⟫ = 0 := by rw [hsum0, map_zero, inner_zero_left]
      rw [map_sum, sum_inner] at h0
      simpa [map_smul, inner_smul_left, RCLike.conj_to_real] using h0
    have htr_eq : ∑ i, c i * ‖A (u i)‖ ^ 2 = LinearMap.trace ℝ E (A.comp A) := by
      have h1 : ∀ i, ‖A (u i)‖ ^ 2 = ⟪(A.comp A) (u i), u i⟫ := fun i => by
        rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, hA_symm, real_inner_comm]
      simp_rw [h1]
      have h2 : (A.comp A) = ∑ i, c i • ((A.comp A).comp (rankOne (u i) (u i))) := by
        calc
          A.comp A = (A.comp A).comp LinearMap.id := (LinearMap.comp_id _).symm
          _ = (A.comp A).comp (∑ i, c i • rankOne (u i) (u i)) := by rw [hJD.sum_rankOne]
          _ = ∑ i, c i • ((A.comp A).comp (rankOne (u i) (u i))) := by
              ext x; simp [map_sum, map_smul]
      conv_rhs => rw [h2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have hcomp_r1 : (A.comp A).comp (rankOne (u i) (u i)) =
          rankOne ((A.comp A) (u i)) (u i) := by
        ext x; simp [rankOne_apply]
      rw [hcomp_r1, trace_rankOne]
    have hexp : ∑ i, c i * ‖A (u i) + w‖ ^ 2 =
        (∑ i, c i * ‖A (u i)‖ ^ 2) + 2 * (∑ i, c i * ⟪A (u i), w⟫) + (∑ i, c i) * ‖w‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [norm_add_sq_real]; ring
    rw [hexp, htr_eq, hcross, mul_zero, add_zero, hJD.sum_weights] at hsum_sq
    nlinarith [sq_nonneg ‖w‖]
  -- Apply AM-GM to the squared eigenvalues of `A`.
  let lam := hA_symm.eigenvalues rfl
  have htr_A2 : LinearMap.trace ℝ E (A.comp A) = ∑ k, lam k ^ 2 := by
    have hA2_symm : (A.comp A).IsSymmetric := fun x y => by
      simp only [LinearMap.comp_apply]; rw [hA_symm, hA_symm]
    let bA := hA_symm.eigenvectorBasis rfl
    rw [LinearMap.trace_eq_matrix_trace ℝ bA.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      LinearMap.comp_apply, hA_symm.apply_eigenvectorBasis rfl k, map_smul,
      hA_symm.apply_eigenvectorBasis rfl k, smul_smul, map_smul, smul_apply, smul_eq_mul,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self]
    simp [lam, sq]
  have hamgm : (∏ k, lam k ^ 2) ^ (1 / (d : ℝ)) ≤ (∑ k, lam k ^ 2) / (d : ℝ) := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d => (d : ℝ)⁻¹) (fun k => lam k ^ 2)
      (fun _ _ => inv_nonneg.mpr hd_pos.le)
      (by simp [hd_pos.ne']) (fun k _ => sq_nonneg (lam k))
    have hprod_rpow : (∏ k : Fin d, lam k ^ 2) ^ (d : ℝ)⁻¹ =
        ∏ k : Fin d, (lam k ^ 2) ^ (d : ℝ)⁻¹ := by
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _), ih]
    rw [one_div, hprod_rpow]
    simpa [← Finset.mul_sum, div_eq_inv_mul] using h
  rw [htr_A2] at htr_le
  have hdetA_sq : (LinearMap.det A) ^ 2 ≤ 1 := by
    have hprod_eq : ∏ k, lam k ^ 2 = (LinearMap.det A) ^ 2 := by
      rw [Finset.prod_pow, ← isSymmetric_det_eq_prod_eigenvalues hA_symm]
    rw [hprod_eq] at hamgm
    have hle1 : ((LinearMap.det A) ^ 2) ^ (1 / (d : ℝ)) ≤ 1 :=
      hamgm.trans ((div_le_one hd_pos).mpr htr_le)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hle1 hd_pos.le
    rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one,
      Real.one_rpow] at hpow
    exact hpow
  have hA_det_pos : 0 < LinearMap.det A := by
    change 0 < LinearMap.det (Peq.symm : E →ₗ[ℝ] E)
    rw [LinearEquiv.det_coe_symm]
    exact inv_pos.mpr hP_det_pos
  have hA_det_le : LinearMap.det A ≤ 1 := by nlinarith
  have hP_ge : 1 ≤ LinearMap.det P := by
    have h1 : (LinearMap.det P)⁻¹ ≤ 1 := by
      change LinearMap.det (Peq.symm : E →ₗ[ℝ] E) ≤ 1 at hA_det_le
      rwa [LinearEquiv.det_coe_symm] at hA_det_le
    exact (inv_le_one₀ hP_det_pos).mp h1
  rwa [← hP_det]

/-- **Full Characterization of Löwner's Position (Contact-Point Iff):**
for any `K : ConvexBody E` with `K ⊆ closedBall 0 1` in dimension `d ≥ 1`, `K` is in Löwner's
position iff there exist contact points `u : Fin m → E` in `K ∩ sphere 0 1` and positive weights
`c : Fin m → ℝ` forming a John decomposition of the identity with `∑ i, c i • u i = 0`. -/
theorem isLoewnerPosition_iff_john_decomposition [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsub : (K : Set E) ⊆ closedBall (0 : E) 1) :
    IsLoewnerPosition (K : Set E) ↔
      ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
        IsJohnDecomposition u c ∧
        (∑ i, c i • u i = 0) ∧
        (∀ i, u i ∈ (K : Set E)) :=
  ⟨john_decomposition_of_loewner_position K, fun ⟨_, _, _, hJD, hsum0, hmem⟩ =>
    isLoewnerPosition_of_john_decomposition K hsub hJD hsum0 hmem⟩

/-- **Löwner's Theorem (General Non-Symmetric Convex Bodies):**
for every convex body `K : ConvexBody E` with nonempty interior in dimension `d ≥ 1`, there exists
an affine equivalence `A : E ≃ᵃ[ℝ] E` such that `A '' K` is in Löwner's position and
`d⁻¹ • closedBall 0 1 ⊆ A '' K ⊆ closedBall 0 1`. -/
theorem loewner_theorem [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      IsLoewnerPosition (A '' (K : Set E)) ∧
      (Module.finrank ℝ E : ℝ)⁻¹ • closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ closedBall (0 : E) 1 := by
  obtain ⟨A, hL⟩ := exists_affineEquiv_isLoewnerPosition K hint
  let KA : ConvexBody E := mapAffineEquiv A K
  have hKA_coe : (KA : Set E) = A '' (K : Set E) := coe_mapAffineEquiv A K
  have hKA_L : IsLoewnerPosition (KA : Set E) := hKA_coe.symm ▸ hL
  obtain ⟨_, _, _, hJD, hsum0, hmem⟩ := john_decomposition_of_loewner_position KA hKA_L
  have hsub := inv_finrank_smul_subset_of_john_decomposition KA hJD hsum0 hmem
  rw [hKA_coe] at hsub
  exact ⟨A, hL, hsub, hL.1⟩

/-- **Löwner's Theorem (Minimal-Volume Enclosing Ellipsoid for Origin-Symmetric Bodies):**
for every origin-symmetric `K : ConvexBody E` with `0 ∈ interior K` in dimension `d ≥ 1`, there
exists `T : E ≃ₗ[ℝ] E` such that `T '' K` is in Löwner's position (minimal-volume enclosing
ellipsoid among all enclosing affine ellipsoids), `polarBody (T '' K)` is in John's position, and
`(√d)⁻¹ • closedBall 0 1 ⊆ T '' K ⊆ closedBall 0 1`. -/
theorem loewner_theorem_symmetric [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      IsLoewnerPosition (T '' (K : Set E)) ∧
      IsJohnPosition (polarBody (T '' (K : Set E))) ∧
      (Real.sqrt (Module.finrank ℝ E : ℝ))⁻¹ • closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ closedBall (0 : E) 1 := by
  set d := Module.finrank ℝ E
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  let Kpol : ConvexBody E := bodyPolar (K : Set E) h0
  have hKpol_sym : IsOriginSymmetric (Kpol : Set E) := by
    rw [coe_bodyPolar]; exact isOriginSymmetric_polarBody hsym
  have hKpol_0 : (0 : E) ∈ interior (Kpol : Set E) := by
    rw [coe_bodyPolar]; exact zero_mem_interior_polarBody_of_isBounded K.isBounded
  obtain ⟨S, hSJ, hBsub, hsubB⟩ := john_theorem_symmetric Kpol hKpol_sym hKpol_0
  let T : E ≃ₗ[ℝ] E := (adjointLinearEquiv S).symm
  have hpol_eq : polarBody (T '' (K : Set E)) = S '' (Kpol : Set E) := by
    rw [polarBody_linearEquiv_image, coe_bodyPolar]
    congr 1
    ext x
    have hinner : ∀ y : E, ⟪adjointLinearEquiv T.symm x, y⟫ = ⟪S x, y⟫ := fun y => by
      rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_left]
      have hTsym : (T.symm : E →ₗ[ℝ] E) = LinearMap.adjoint (S : E →ₗ[ℝ] E) := by
        dsimp only [T]
        rw [LinearEquiv.symm_symm, adjointLinearEquiv_toLinearMap]
      rw [hTsym, LinearMap.adjoint_inner_right]
      rfl
    exact ext_inner_right ℝ hinner
  have hbipolar : T '' (K : Set E) = polarBody (S '' (Kpol : Set E)) := by
    rw [← hpol_eq]
    exact (polarBody_polarBody (K.convex.linear_image T.toLinearMap)
      (K.isCompact.image T.toContinuousLinearEquiv.continuous).isClosed
      ⟨0, interior_subset h0, map_zero T⟩).symm
  let KT : ConvexBody E := mapLinear T.toContinuousLinearMap K
  have hKT_coe : (KT : Set E) = T '' (K : Set E) := coe_mapLinear _ K
  have hKT_sym : IsOriginSymmetric (KT : Set E) := by
    rw [hKT_coe]; exact isOriginSymmetric_linearMap_image T.toLinearMap hsym
  have hKT_0 : (0 : E) ∈ interior (KT : Set E) := by
    rw [hKT_coe]
    have hT0 : T 0 = 0 := map_zero T
    rw [← hT0]
    have hint : interior (T '' (K : Set E)) = T '' interior (K : Set E) :=
      (T.toContinuousLinearEquiv.toHomeomorph.image_interior (K : Set E)).symm
    rw [hint]
    exact ⟨0, h0, rfl⟩
  have hKT_J : IsJohnPosition (polarBody (KT : Set E)) := by
    rw [hKT_coe, hpol_eq]; exact hSJ
  have hLoewner : IsLoewnerPosition (T '' (K : Set E)) := by
    rw [← hKT_coe]
    exact isLoewnerPosition_of_polar_isJohnPosition KT hKT_sym hKT_0 hKT_J
  refine ⟨T, hLoewner, hpol_eq.symm ▸ hSJ, ?_, ?_⟩
  · rw [hbipolar]
    have h1 := polarBody_antitone hsubB
    rwa [polarBody_smul hsd_pos, polarBody_closedBall one_pos, inv_one] at h1
  · rw [hbipolar]
    have h1 := polarBody_antitone hBsub
    rwa [polarBody_closedBall one_pos, inv_one] at h1

end LoewnerEllipsoid

end

end ConvexGeom
