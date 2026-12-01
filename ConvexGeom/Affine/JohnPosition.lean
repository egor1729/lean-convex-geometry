/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.Ellipsoid
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rank-One Operators, John's Decomposition, and John's Position

This module defines rank-one operators, spectral determinant/trace identities, John's
decomposition of the identity, Ball's determinant inequality, and John's and Löwner's positions
for convex bodies in finite-dimensional real inner product spaces.

## Main definitions

* `ConvexGeom.rankOne`: rank-one linear operator `x ↦ ⟪x, v⟫ • u` (`u ⊗ v`), bridged to Mathlib's
  `InnerProductSpace.rankOne ℝ u v` via `rankOne_eq_toLinearMap_rankOne`.
* `ConvexGeom.IsJohnDecomposition`: isotropic contact decomposition `∑ i, c i • (u i ⊗ u i) = id`
  with unit vectors `u i` and strictly positive weights `c i`.
* `ConvexGeom.IsJohnPosition`: the unit ball is inscribed in `K` and maximizes `|det T|` among all
  inscribed affine ellipsoids `c + T(B₁) ⊆ K`.
* `ConvexGeom.IsLoewnerPosition`: the unit ball encloses `K` and minimizes `|det T|` among all
  enclosing affine ellipsoids `K ⊆ c + T(B₁)`.

## Main statements

* `ConvexGeom.isSymmetric_det_eq_prod_eigenvalues`,
  `ConvexGeom.isSymmetric_trace_eq_sum_eigenvalues`, `ConvexGeom.isSymmetric_det_id_add_smul`,
  `ConvexGeom.exists_det_id_add_smul_gt_one`, `ConvexGeom.exists_posSemidef_ellipsoid_eq`:
  spectral and PSD-ellipsoid prerequisites.
* `ConvexGeom.det_sum_rankOne_ge_prod`: Ball's determinant inequality.
* `ConvexGeom.exists_max_det_inscribed_ellipsoid`, `ConvexGeom.unique_max_det_inscribed_ellipsoid`:
  existence and uniqueness of the maximal-volume inscribed ellipsoid.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 3–4.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 2.
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Pointwise ENNReal Topology

namespace ConvexGeom

public section

/-! ### 1. Rank-One Operators, Spectral Identities, and Positive-Semidefinite Ellipsoids -/

section RankOneAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one linear operator `u ⊗ v : E →ₗ[ℝ] E`, mapping `x ↦ ⟪x, v⟫ • u`. -/
@[expose]
noncomputable def rankOne (u v : E) : E →ₗ[ℝ] E where
  toFun x := ⟪x, v⟫ • u
  map_add' x y := by rw [inner_add_left, add_smul]
  map_smul' c x := by simp [inner_smul_left, mul_smul]

@[simp]
lemma rankOne_apply (u v x : E) : rankOne u v x = ⟪x, v⟫ • u := rfl

/-- `rankOne u v` coincides with the underlying linear map of Mathlib's
`InnerProductSpace.rankOne ℝ u v`. -/
lemma rankOne_eq_toLinearMap_rankOne (u v : E) :
    rankOne u v = (InnerProductSpace.rankOne ℝ u v).toLinearMap := by
  ext x
  simp [rankOne_apply, InnerProductSpace.rankOne_apply, real_inner_comm]

lemma rankOne_isSymmetric (u : E) : (rankOne u u).IsSymmetric := by
  intro x y
  simp only [rankOne_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm y u]
  ring

lemma inner_rankOne_self (u x : E) : ⟪rankOne u u x, x⟫ = ⟪x, u⟫ ^ 2 := by
  rw [rankOne_apply, inner_smul_left, RCLike.conj_to_real, real_inner_comm u x, sq]

lemma trace_rankOne [FiniteDimensional ℝ E] (u v : E) :
    LinearMap.trace ℝ E (rankOne u v) = ⟪u, v⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  have hdiag : ∀ i, LinearMap.toMatrix b.toBasis b.toBasis (rankOne u v) i i =
      ⟪b i, v⟫ * ⟪u, b i⟫ := fun i => by
    rw [LinearMap.toMatrix_apply, rankOne_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      OrthonormalBasis.coe_toBasis]
    have hcoord : b.toBasis.repr u i = ⟪u, b i⟫ := by
      rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        real_inner_comm]
    rw [hcoord]
  simp_rw [Matrix.diag_apply, hdiag]
  have hsum := b.sum_inner_mul_inner u v
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  ring

lemma linearMap_id_eq_sum_rankOne
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    (LinearMap.id : E →ₗ[ℝ] E) = ∑ i, rankOne (b i) (b i) := by
  ext x
  simp only [LinearMap.id_apply, LinearMap.sum_apply, rankOne_apply]
  have h := b.sum_repr' x
  simpa [real_inner_comm] using h.symm

lemma sum_rankOne_isSymmetric {ι : Type*} (s : Finset ι) (u : ι → E) (c : ι → ℝ) :
    (∑ i ∈ s, c i • rankOne (u i) (u i)).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rankOne_isSymmetric (u i) x y]

/-- Determinant of a symmetric endomorphism equals the product of its eigenvalues. -/
theorem isSymmetric_det_eq_prod_eigenvalues [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    LinearMap.det T = ∏ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i :=
  hT.det_eq_prod_eigenvalues rfl

/-- Trace of a symmetric endomorphism equals the sum of its eigenvalues. -/
theorem isSymmetric_trace_eq_sum_eigenvalues [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    LinearMap.trace ℝ E T = ∑ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (hT.eigenvectorBasis rfl).toBasis,
    hT.toMatrix_eigenvectorBasis rfl, Matrix.trace_diagonal]
  simp

/-- Determinant of `id + ε • H` for a symmetric endomorphism `H`:
`det (id + ε • H) = ∏ i, (1 + ε * λ_i)`. -/
theorem isSymmetric_det_id_add_smul [FiniteDimensional ℝ E]
    {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (ε : ℝ) :
    LinearMap.det (LinearMap.id + ε • H) =
      ∏ i : Fin (Module.finrank ℝ E), (1 + ε * hH.eigenvalues rfl i) := by
  let b := (hH.eigenvectorBasis rfl).toBasis
  rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id,
    hH.toMatrix_eigenvectorBasis rfl]
  have hmat : (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) +
      ε • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues rfl) =
      Matrix.diagonal (fun i => 1 + ε * hH.eigenvalues rfl i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, Matrix.one_apply_ne hij, hij]
  rw [hmat, Matrix.det_diagonal]

/-- First-order determinant increase: if `H` is symmetric with strictly positive trace, then
`det (id + ε • H) > 1` for all sufficiently small `ε > 0`. -/
theorem exists_det_id_add_smul_gt_one [FiniteDimensional ℝ E]
    {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (htr : 0 < LinearMap.trace ℝ E H) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      1 < LinearMap.det (LinearMap.id + ε • H) := by
  set d := Module.finrank ℝ E
  let lam : Fin d → ℝ := hH.eigenvalues rfl
  have hsum : 0 < ∑ i : Fin d, lam i := by
    rwa [← isSymmetric_trace_eq_sum_eigenvalues hH]
  let f : ℝ → ℝ := fun ε => ∏ i : Fin d, (1 + ε * lam i)
  have hf_deriv : HasDerivAt f (∑ i : Fin d, lam i) 0 := by
    have hd := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun (i : Fin d) (ε : ℝ) => 1 + ε * lam i) (f' := lam) (x := (0 : ℝ))
      fun i _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lam i)).const_add 1
    simpa [f] using hd
  have hslope : Tendsto (fun ε : ℝ => (f ε - f 0) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Fin d, lam i)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => ne_of_gt hx))
    simpa [smul_eq_mul, inv_mul_eq_div] using h
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < (f ε - f 0) / ε :=
    hslope.eventually (Ioi_mem_nhds hsum)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hprop⟩ := hev
  refine ⟨ε₀, hε₀, fun ε hε0 hεlt => ?_⟩
  have hdist : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact hεlt
  have hpos : 0 < (f ε - f 0) / ε := hprop hdist hε0
  have hf0 : f 0 = 1 := by simp [f]
  have hlt : 1 < f ε := by
    rw [hf0, div_pos_iff_of_pos_right hε0] at hpos
    linarith
  rwa [isSymmetric_det_id_add_smul hH ε]

/-- **Positive-semidefinite canonical form of an ellipsoid:**
for any linear map `T : E →ₗ[ℝ] E` in finite dimensions, there exists a symmetric
positive-semidefinite operator `P : E →ₗ[ℝ] E` such that
`P '' closedBall 0 1 = T '' closedBall 0 1` and `det P = |det T|`. -/
theorem exists_posSemidef_ellipsoid_eq [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    ∃ P : E →ₗ[ℝ] E, P.IsSymmetric ∧ (∀ x : E, 0 ≤ ⟪P x, x⟫) ∧
      P '' closedBall (0 : E) 1 = T '' closedBall (0 : E) 1 ∧
      LinearMap.det P = |LinearMap.det T| := by
  let S : E →ₗ[ℝ] E := T.comp (LinearMap.adjoint T)
  have hS_symm : S.IsSymmetric := by
    intro x y
    change ⟪T (LinearMap.adjoint T x), y⟫ = ⟪x, T (LinearMap.adjoint T y)⟫
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  have hS_nn : ∀ x : E, 0 ≤ ⟪S x, x⟫ := fun x => by
    change 0 ≤ ⟪T (LinearMap.adjoint T x), x⟫
    rw [← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  let b := hS_symm.eigenvectorBasis rfl
  let lam := hS_symm.eigenvalues rfl
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => by
    have h := hS_nn (b i)
    rw [hS_symm.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h
    exact h
  let P : E →ₗ[ℝ] E :=
    Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (fun i => Real.sqrt (lam i)))
  have hP_apply : ∀ i, P (b i) = Real.sqrt (lam i) • b i := fun i => by
    change Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (fun i =>
      Real.sqrt (lam i))) (b.toBasis i) = _
    rw [Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  have hP_symm : P.IsSymmetric := by
    intro x y
    have hinner : ∀ u v : E, ⟪P u, v⟫ = ∑ i, Real.sqrt (lam i) * ⟪b i, u⟫ * ⟪b i, v⟫ :=
      fun u v => by
      have hu := (b.sum_repr' u).symm
      have hv := (b.sum_repr' v).symm
      conv_lhs => rw [hu, hv]
      simp only [map_sum, map_smul, hP_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]; ring
      · intro j _ hji
        rw [b.orthonormal.2 hji, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hinner x y, real_inner_comm (P y) x, hinner y x]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hP_nn : ∀ x : E, 0 ≤ ⟪P x, x⟫ := fun x => by
    have hinner : ⟪P x, x⟫ = ∑ i, Real.sqrt (lam i) * ⟪b i, x⟫ ^ 2 := by
      have hx := (b.sum_repr' x).symm
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, hP_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]; ring
      · intro j _ hji
        rw [b.orthonormal.2 hji, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hinner]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hP_sq : P.comp P = S := by
    apply b.toBasis.ext
    intro i
    change P (P (b i)) = S (b i)
    rw [hP_apply, map_smul, hP_apply, smul_smul, Real.mul_self_sqrt (hlam_nn i),
      hS_symm.apply_eigenvectorBasis rfl i]
    rfl
  have hnorm_eq : ∀ y : E, ‖P y‖ = ‖LinearMap.adjoint T y‖ := fun y => by
    have hsq : ‖P y‖ ^ 2 = ‖LinearMap.adjoint T y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hP_symm (P y) y]
      change ⟪(P.comp P) y, y⟫ = _
      rw [hP_sq]
      change ⟪T (LinearMap.adjoint T y), y⟫ = _
      rw [← LinearMap.adjoint_inner_right]
    nlinarith [norm_nonneg (P y), norm_nonneg (LinearMap.adjoint T y)]
  have himg_eq : P '' closedBall (0 : E) 1 = T '' closedBall (0 : E) 1 := by
    let KP : ConvexBody E := mapLinear P.toContinuousLinearMap (bodyClosedBall (0 : E) zero_le_one)
    let KT : ConvexBody E := mapLinear T.toContinuousLinearMap (bodyClosedBall (0 : E) zero_le_one)
    have hbody : KP = KT := by
      apply supportFn_injective
      ext y
      have hsup : ∀ A : E →ₗ[ℝ] E,
          supportFn (mapLinear A.toContinuousLinearMap (bodyClosedBall (0 : E) zero_le_one)) y =
            ‖LinearMap.adjoint A y‖ := fun A => by
        apply le_antisymm
        · rw [supportFn_le_iff]
          intro z hz
          rw [← SetLike.mem_coe, coe_mapLinear, coe_bodyClosedBall] at hz
          rcases hz with ⟨x, hx, rfl⟩
          have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
          change ⟪A x, y⟫ ≤ ‖LinearMap.adjoint A y‖
          rw [← LinearMap.adjoint_inner_right]
          exact (real_inner_le_norm x _).trans (by nlinarith [norm_nonneg (LinearMap.adjoint A y)])
        · by_cases hy : LinearMap.adjoint A y = 0
          · rw [hy, norm_zero]
            have h0 : (0 : E) ∈ mapLinear A.toContinuousLinearMap
                (bodyClosedBall (0 : E) zero_le_one) := by
              rw [← SetLike.mem_coe, coe_mapLinear, coe_bodyClosedBall]
              exact ⟨0, mem_closedBall_self zero_le_one, map_zero A⟩
            simpa using inner_le_supportFn h0 y
          · have hpos : 0 < ‖LinearMap.adjoint A y‖ := norm_pos_iff.mpr hy
            let x : E := ‖LinearMap.adjoint A y‖⁻¹ • LinearMap.adjoint A y
            have hx : x ∈ closedBall (0 : E) 1 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
            have hmem : A x ∈ mapLinear A.toContinuousLinearMap
                (bodyClosedBall (0 : E) zero_le_one) := by
              rw [← SetLike.mem_coe, coe_mapLinear, coe_bodyClosedBall]
              exact ⟨x, hx, rfl⟩
            have hval : ⟪A x, y⟫ = ‖LinearMap.adjoint A y‖ := by
              rw [← LinearMap.adjoint_inner_right]
              dsimp only [x]
              rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
              field_simp [hpos.ne']
            rw [← hval]
            exact inner_le_supportFn hmem y
      have hPadj : LinearMap.adjoint P = P := hP_symm.adjoint_eq
      rw [hsup P, hsup T, hPadj, hnorm_eq y]
    simpa [KP, KT, coe_mapLinear, coe_bodyClosedBall] using congrArg SetLike.coe hbody
  have hdet_P_nn : 0 ≤ LinearMap.det P := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    simp only [P, LinearMap.toMatrix_toLin, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  have hdet_sq : LinearMap.det P ^ 2 = LinearMap.det T ^ 2 := by
    rw [sq, ← LinearMap.det_comp, hP_sq]
    change LinearMap.det (T.comp (LinearMap.adjoint T)) = _
    rw [LinearMap.det_comp, det_adjoint_eq_det, sq]
  have hdet_eq : LinearMap.det P = |LinearMap.det T| := by
    nlinarith [sq_abs (LinearMap.det T), abs_nonneg (LinearMap.det T)]
  exact ⟨P, hP_symm, hP_nn, himg_eq, hdet_eq⟩

/-- The determinant is continuous on `E →L[ℝ] E` in finite dimensions. -/
lemma continuous_det_clm [FiniteDimensional ℝ E] :
    Continuous (fun T : E →L[ℝ] E => LinearMap.det (T : E →ₗ[ℝ] E)) := by
  let b := stdOrthonormalBasis ℝ E
  have heq : (fun T : E →L[ℝ] E => LinearMap.det (T : E →ₗ[ℝ] E)) =
      fun T => Matrix.det (fun i j => ⟪T (b j), b i⟫) := by
    ext T
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, real_inner_comm]
    rfl
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  exact ((ContinuousLinearMap.apply ℝ E (b j)).continuous).inner continuous_const

end RankOneAndSpectrum

/-! ### 2. John's Decomposition of the Identity, Ball's Determinant Inequality & Dvoretzky–Rogers -/

section JohnDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **John's decomposition of the identity:** a finite family of unit vectors `u : ι → E` and
strictly positive weights `c : ι → ℝ` satisfying `∑ i, c i • (u i ⊗ u i) = id`. -/
@[expose]
def IsJohnDecomposition {ι : Type*} [Fintype ι] (u : ι → E) (c : ι → ℝ) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < c i) ∧
    ∑ i, c i • rankOne (u i) (u i) = (LinearMap.id : E →ₗ[ℝ] E)

namespace IsJohnDecomposition

variable {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}

lemma norm_eq_one (h : IsJohnDecomposition u c) (i : ι) : ‖u i‖ = 1 := h.1 i

lemma weight_pos (h : IsJohnDecomposition u c) (i : ι) : 0 < c i := h.2.1 i

lemma sum_rankOne (h : IsJohnDecomposition u c) :
    ∑ i, c i • rankOne (u i) (u i) = (LinearMap.id : E →ₗ[ℝ] E) := h.2.2

lemma sum_smul_inner (h : IsJohnDecomposition u c) (x : E) :
    ∑ i, (c i * ⟪x, u i⟫) • u i = x := by
  have hx := congrArg (fun f : E →ₗ[ℝ] E => f x) h.sum_rankOne
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul] using hx

lemma inner_eq_sum (h : IsJohnDecomposition u c) (x y : E) :
    ⟪x, y⟫ = ∑ i, c i * ⟪x, u i⟫ * ⟪y, u i⟫ := by
  conv_lhs => rw [← h.sum_smul_inner x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (u i) y]

lemma norm_sq_eq_sum (h : IsJohnDecomposition u c) (x : E) :
    ‖x‖ ^ 2 = ∑ i, c i * ⟪x, u i⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_eq_sum x x]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The weights of a John decomposition sum to `finrank ℝ E`. -/
theorem sum_weights [FiniteDimensional ℝ E] (h : IsJohnDecomposition u c) :
    ∑ i, c i = (Module.finrank ℝ E : ℝ) := by
  have htr := congrArg (LinearMap.trace ℝ E) h.sum_rankOne
  rw [map_sum, LinearMap.trace_id] at htr
  have hterm : ∀ i, LinearMap.trace ℝ E (c i • rankOne (u i) (u i)) = c i := fun i => by
    rw [map_smul, smul_eq_mul, trace_rankOne, real_inner_self_eq_norm_sq, h.norm_eq_one i,
      one_pow, mul_one]
  simp_rw [hterm] at htr
  simpa using htr

/-- Dual Bessel inequality for a John decomposition:
`‖∑ i, (c i * s i) • u i‖² ≤ ∑ i, c i * s i ^ 2` for every scalar family `s : ι → ℝ`. -/
theorem norm_sum_smul_sq_le (h : IsJohnDecomposition u c) (s : ι → ℝ) :
    ‖∑ i, (c i * s i) • u i‖ ^ 2 ≤ ∑ i, c i * s i ^ 2 := by
  set w : E := ∑ i, (c i * s i) • u i
  have hinner : ‖w‖ ^ 2 = ∑ i, (Real.sqrt (c i) * s i) * (Real.sqrt (c i) * ⟪w, u i⟫) := by
    have h1 : ‖w‖ ^ 2 = ⟪∑ i, (c i * s i) • u i, w⟫ := by
      rw [← real_inner_self_eq_norm_sq]
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm w (u i)]
    have hsq : Real.sqrt (c i) * Real.sqrt (c i) = c i := Real.mul_self_sqrt (h.weight_pos i).le
    calc
      c i * s i * ⟪w, u i⟫ = (Real.sqrt (c i) * Real.sqrt (c i)) * s i * ⟪w, u i⟫ := by rw [hsq]
      _ = (Real.sqrt (c i) * s i) * (Real.sqrt (c i) * ⟪w, u i⟫) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (c i) * s i) (fun i => Real.sqrt (c i) * ⟪w, u i⟫)
  have h1 : ∑ i, (Real.sqrt (c i) * s i) ^ 2 = ∑ i, c i * s i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  have h2 : ∑ i, (Real.sqrt (c i) * ⟪w, u i⟫) ^ 2 = ‖w‖ ^ 2 := by
    rw [h.norm_sq_eq_sum w]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (h.weight_pos i).le]
  rw [← hinner, h1, h2] at hcs
  by_cases hw : ‖w‖ = 0
  · rw [hw, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_pos i).le (sq_nonneg _)
  · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
    have hcs' : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (∑ i, c i * s i ^ 2) * (‖w‖ ^ 2) := by
      simpa [sq] using hcs
    exact le_of_mul_le_mul_right hcs' hw_pos

/-- **Ball's Determinant Inequality (Ball, Lecture 6):**
for any John decomposition `∑ i, c i • (u i ⊗ u i) = id` and positive weights `a : ι → ℝ`:
$$\prod_{i} a_i^{c_i} \le \det\!\left(\sum_{i} c_i a_i (u_i \otimes u_i)\right).$$ -/
theorem det_sum_rankOne_ge_prod [FiniteDimensional ℝ E]
    (h : IsJohnDecomposition u c) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∏ i, a i ^ c i ≤
      LinearMap.det (∑ i, (c i * a i) • rankOne (u i) (u i)) := by
  let A : E →ₗ[ℝ] E := ∑ i, (c i * a i) • rankOne (u i) (u i)
  have hA_symm : A.IsSymmetric := sum_rankOne_isSymmetric Finset.univ u (fun i => c i * a i)
  let b := hA_symm.eigenvectorBasis rfl
  let lam := hA_symm.eigenvalues rfl
  let w : Fin (Module.finrank ℝ E) → ι → ℝ := fun k i => c i * ⟪b k, u i⟫ ^ 2
  have hw_nn : ∀ k i, 0 ≤ w k i := fun k i => mul_nonneg (h.weight_pos i).le (sq_nonneg _)
  have hw_sum_i : ∀ k, ∑ i, w k i = 1 := fun k => by
    dsimp only [w]
    rw [← h.norm_sq_eq_sum (b k), b.orthonormal.1 k, one_pow]
  have hw_sum_k : ∀ i, ∑ k, w k i = c i := fun i => by
    dsimp only [w]
    rw [← Finset.mul_sum]
    have hnorm := b.sum_sq_inner_right (u i)
    rw [h.norm_eq_one i, one_pow] at hnorm
    rw [hnorm, mul_one]
  have hlam_eq : ∀ k, lam k = ∑ i, w k i * a i := fun k => by
    have heig : ⟪A (b k), b k⟫ = lam k := by
      rw [hA_symm.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
      rfl
    rw [← heig]
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, sum_inner,
      inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    rw [real_inner_comm (u i) (b k)]
    ring
  have hlam_ge : ∀ k, ∏ i, a i ^ w k i ≤ lam k := fun k => by
    rw [hlam_eq k]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (w k) a
      (fun i _ => hw_nn k i) (hw_sum_i k) (fun i _ => (ha i).le)
  have hprod_nonneg : ∀ k, 0 ≤ ∏ i, a i ^ w k i := fun k =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ha i).le _
  rw [isSymmetric_det_eq_prod_eigenvalues hA_symm]
  calc
    ∏ i, a i ^ c i = ∏ i, a i ^ (∑ k, w k i) := by
        refine Finset.prod_congr rfl fun i _ => by rw [hw_sum_k i]
    _ = ∏ i, ∏ k, a i ^ w k i := by
        refine Finset.prod_congr rfl fun i _ => Real.rpow_sum_of_pos (ha i) _ _
    _ = ∏ k, ∏ i, a i ^ w k i := Finset.prod_comm
    _ ≤ ∏ k, lam k := Finset.prod_le_prod₀ (fun k _ => hprod_nonneg k) (fun k _ => hlam_ge k)

/-- **Projection lower bound (Dvoretzky–Rogers step):**
for any subspace `H : Submodule ℝ E`, some vector `u i` of a John decomposition has
squared orthogonal projection onto `H` at least `finrank H / finrank E`. -/
theorem exists_sq_norm_proj_ge [FiniteDimensional ℝ E] [Nontrivial E]
    (h : IsJohnDecomposition u c) (H : Submodule ℝ E) :
    ∃ i : ι, (Module.finrank ℝ H : ℝ) / (Module.finrank ℝ E : ℝ) ≤
      ‖H.orthogonalProjectionOnto (u i)‖ ^ 2 := by
  set d := Module.finrank ℝ E
  set r := Module.finrank ℝ H
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ i, c i * ‖H.orthogonalProjectionOnto (u i)‖ ^ 2 = (r : ℝ) := by
    let bH := stdOrthonormalBasis ℝ H
    have hproj_sq : ∀ x : E,
        ‖H.orthogonalProjectionOnto x‖ ^ 2 = ∑ j : Fin r, ⟪x, (bH j : E)⟫ ^ 2 := fun x => by
      have h1 := bH.sum_sq_inner_right (H.orthogonalProjectionOnto x)
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 := H.inner_orthogonalProjectionOnto_eq_of_mem_left (bH j) x
      rw [h2, real_inner_comm]
    simp_rw [hproj_sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_j : ∀ j : Fin r, ∑ i, c i * ⟪u i, (bH j : E)⟫ ^ 2 = 1 := fun j => by
      have hnorm := h.norm_sq_eq_sum (bH j : E)
      have hb1 : ‖(bH j : E)‖ = 1 := bH.orthonormal.1 j
      rw [hb1, one_pow] at hnorm
      have hcomm : ∑ i, c i * ⟪u i, (bH j : E)⟫ ^ 2 = ∑ i, c i * ⟪(bH j : E), u i⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
      rw [hcomm, ← hnorm]
    simp_rw [hinner_j]
    simp
  by_contra hnot
  push Not at hnot
  have hne : Nonempty ι := by
    by_contra hemp
    have : IsEmpty ι := not_nonempty_iff.mp hemp
    have hsw := h.sum_weights
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsw
    linarith
  have hlt : ∑ i, c i * ‖H.orthogonalProjectionOnto (u i)‖ ^ 2 <
      ∑ i, c i * ((r : ℝ) / (d : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    exact mul_lt_mul_of_pos_left (hnot i) (h.weight_pos i)
  rw [← Finset.sum_mul, h.sum_weights, mul_div_cancel₀ _ hd_pos.ne'] at hlt
  linarith

end IsJohnDecomposition

end JohnDecomposition

/-! ### 3. Maximal-Volume Inscribed Ellipsoid and John's Position -/

section JohnPosition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `K ⊆ E` is in **John's position** if the unit closed ball `closedBall 0 1` is inscribed
in `K` and maximizes `|det T|` among all affine ellipsoids `c + T(closedBall 0 1) ⊆ K`. -/
@[expose]
def IsJohnPosition (K : Set E) : Prop :=
  closedBall (0 : E) 1 ⊆ K ∧
    ∀ (T : E →ₗ[ℝ] E) (c : E),
      (fun x => T x + c) '' closedBall (0 : E) 1 ⊆ K → |LinearMap.det T| ≤ 1

/-- **Existence of a maximal-volume inscribed ellipsoid (John ellipsoid):**
every convex body `K : ConvexBody E` with nonempty interior admits an invertible linear map
`T : E ≃ₗ[ℝ] E` and center `c ∈ E` such that `c + T(B₁) ⊆ K` maximizes `|det S|` among all
inscribed affine ellipsoids `b + S(B₁) ⊆ K`. -/
theorem exists_max_det_inscribed_ellipsoid [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ (T : E ≃ₗ[ℝ] E) (c : E),
      (fun x => T x + c) '' closedBall (0 : E) 1 ⊆ (K : Set E) ∧
      ∀ (S : E →ₗ[ℝ] E) (b : E),
        (fun x => S x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E) →
          |LinearMap.det S| ≤ |LinearMap.det (T : E →ₗ[ℝ] E)| := by
  let F : Set ((E →L[ℝ] E) × E) :=
    {p | (fun x => p.1 x + p.2) '' closedBall (0 : E) 1 ⊆ (K : Set E)}
  -- Compactness of `F`: closed and bounded in finite-dimensional `(E →L[ℝ] E) × E`.
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ x ∈ closedBall (0 : E) 1,
      {p : (E →L[ℝ] E) × E | p.1 x + p.2 ∈ (K : Set E)} := by
      ext p
      simp [F, Set.subset_def]
    rw [heq]
    refine isClosed_biInter fun x _ => K.isClosed.preimage ?_
    exact (((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst).add continuous_snd)
  obtain ⟨R, hKR⟩ := K.isBounded.subset_closedBall (0 : E)
  have hR_nn : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    exact (norm_nonneg x₀).trans (mem_closedBall_zero_iff.mp (hKR hx₀))
  have hF_bdd : Bornology.IsBounded F := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : (E →L[ℝ] E) × E)).mpr ⟨2 * R,
      fun p hp => ?_⟩
    have hc_mem : p.2 ∈ (K : Set E) := hp ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    have hc_norm : ‖p.2‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hc_mem)
    have hop : ‖p.1‖ ≤ 2 * R := by
      refine ContinuousLinearMap.opNorm_le_bound p.1 (by linarith) fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : E := ‖x‖⁻¹ • x
        have hu : u ∈ closedBall (0 : E) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
        have hmem : p.1 u + p.2 ∈ (K : Set E) := hp ⟨u, hu, rfl⟩
        have hnorm1 : ‖p.1 u + p.2‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hmem)
        have hnormu : ‖p.1 u‖ ≤ 2 * R := by
          calc
            ‖p.1 u‖ = ‖(p.1 u + p.2) - p.2‖ := by congr 1; abel
            _ ≤ ‖p.1 u + p.2‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add hnorm1 hc_norm
            _ = 2 * R := by ring
        have hscale : ‖p.1 u‖ = ‖x‖⁻¹ * ‖p.1 x‖ := by
          dsimp only [u]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn)]
        rw [hscale, inv_mul_le_iff₀ hxn] at hnormu
        linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hop (by linarith)
  have hF_compact : IsCompact F := Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd
  -- Nonemptiness with strictly positive determinant using `hint`.
  obtain ⟨c₀, hc₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₀)
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hp₀_mem : ((r' • ContinuousLinearMap.id ℝ E), c₀) ∈ F := by
    rintro _ ⟨x, hx, rfl⟩
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hsub : (r' • ContinuousLinearMap.id ℝ E) x + c₀ - c₀ = r' • x := by simp
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr']
    dsimp only [r']
    nlinarith
  have hF_ne : F.Nonempty := ⟨_, hp₀_mem⟩
  let obj : (E →L[ℝ] E) × E → ℝ := fun p => |LinearMap.det (p.1 : E →ₗ[ℝ] E)|
  have hobj_cont : Continuous obj := continuous_abs.comp (continuous_det_clm.comp continuous_fst)
  obtain ⟨⟨T₀, c⟩, hp_mem, hp_max⟩ := hF_compact.exists_isMaxOn hF_ne hobj_cont.continuousOn
  have hdet_pos : 0 < |LinearMap.det (T₀ : E →ₗ[ℝ] E)| := by
    have h0 : |LinearMap.det ((r' • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| ≤
        |LinearMap.det (T₀ : E →ₗ[ℝ] E)| := hp_max hp₀_mem
    have hval : LinearMap.det ((r' • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        r' ^ Module.finrank ℝ E := by
      change LinearMap.det (r' • (LinearMap.id : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [hval, abs_of_pos (pow_pos hr' _)] at h0
    exact lt_of_lt_of_le (pow_pos hr' _) h0
  have hdet_ne : LinearMap.det (T₀ : E →ₗ[ℝ] E) ≠ 0 := abs_pos.mp hdet_pos
  let T : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero (T₀ : E →ₗ[ℝ] E) hdet_ne
  refine ⟨T, c, hp_mem, fun S b hSb => ?_⟩
  have hSb' : (S.toContinuousLinearMap, b) ∈ F := hSb
  exact hp_max hSb'

/-- For an origin-symmetric convex body `K` with `0 ∈ interior K`, there exists a **centered**
maximal-volume inscribed ellipsoid `T(B₁) ⊆ K` which maximizes `|det S|` over ALL (including
translated!) inscribed affine ellipsoids `b + S(B₁) ⊆ K`. -/
theorem exists_max_det_centered_ellipsoid [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      ellipsoid T ⊆ (K : Set E) ∧
      ∀ (S : E →ₗ[ℝ] E) (b : E),
        (fun x => S x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E) →
          |LinearMap.det S| ≤ |LinearMap.det (T : E →ₗ[ℝ] E)| := by
  obtain ⟨T, c, hTc, hmax⟩ := exists_max_det_inscribed_ellipsoid K ⟨0, h0⟩
  refine ⟨T, ?_, hmax⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : T x + c ∈ (K : Set E) := hTc ⟨x, hx, rfl⟩
  have hnegx : -x ∈ closedBall (0 : E) 1 := isOriginSymmetric_closedBall 1 x hx
  have h2 : T (-x) + c ∈ (K : Set E) := hTc ⟨-x, hnegx, rfl⟩
  have h3 : T x - c ∈ (K : Set E) := by
    have := hsym _ h2
    rw [map_neg] at this
    simpa [sub_eq_add_neg, neg_add, add_comm] using this
  have hmid := K.convex h1 h3 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (T x + c) + (1 / 2 : ℝ) • (T x - c) = T x := by module
  rwa [heq] at hmid

/-- Every convex body `K` with nonempty interior has an affine image `A '' K` in John's position. -/
theorem exists_affineEquiv_isJohnPosition [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E, IsJohnPosition (A '' (K : Set E)) := by
  obtain ⟨T, c, hTc, hmax⟩ := exists_max_det_inscribed_ellipsoid K hint
  let B : E ≃ᵃ[ℝ] E := (T.toAffineEquiv).trans (AffineEquiv.vaddConst ℝ c)
  let A : E ≃ᵃ[ℝ] E := B.symm
  have hB_apply : ∀ x : E, B x = T x + c := fun x => by
    simp [B, vadd_eq_add, add_comm]
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    refine ⟨B x, ?_, B.symm_apply_apply x⟩
    rw [hB_apply]
    exact hTc ⟨x, hx, rfl⟩
  · intro S b hSb
    have hcomp : (fun x => (T.toLinearMap.comp S) x + (T b + c)) '' closedBall (0 : E) 1 ⊆
        (K : Set E) := by
      rintro _ ⟨x, hx, rfl⟩
      have hmem : S x + b ∈ A '' (K : Set E) := hSb ⟨x, hx, rfl⟩
      rcases hmem with ⟨k, hk, hAk⟩
      have hk_eq : k = B (S x + b) := by
        have := congrArg B hAk
        simpa [A] using this
      rw [hB_apply, map_add] at hk_eq
      change T (S x) + (T b + c) ∈ (K : Set E)
      rw [← add_assoc, ← hk_eq]
      exact hk
    have hle := hmax (T.toLinearMap.comp S) (T b + c) hcomp
    rw [LinearMap.det_comp, abs_mul] at hle
    have hTpos : 0 < |LinearMap.det (T : E →ₗ[ℝ] E)| := abs_pos.mpr T.isUnit_det'.ne_zero
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hle) hTpos

/-- Every origin-symmetric convex body `K` with `0 ∈ interior K` has a linear image `T '' K`
in John's position (which remains origin-symmetric). -/
theorem exists_linearEquiv_isJohnPosition_of_isOriginSymmetric [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E, IsJohnPosition (T '' (K : Set E)) := by
  obtain ⟨S, hSK, hmax⟩ := exists_max_det_centered_ellipsoid K hsym h0
  refine ⟨S.symm, ?_, ?_⟩
  · intro x hx
    exact ⟨S x, hSK ⟨x, hx, rfl⟩, S.symm_apply_apply x⟩
  · intro U b hUb
    have hcomp : (fun x =>
      (S.toLinearMap.comp U) x + S b) '' closedBall (0 : E) 1 ⊆ (K : Set E) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hUb ⟨x, hx, rfl⟩ with ⟨k, hk, hSk⟩
      have hk_eq : k = S (U x + b) := by
        have := congrArg S hSk
        simpa using this
      rw [map_add] at hk_eq
      change S (U x) + S b ∈ (K : Set E)
      rwa [← hk_eq]
    have hle := hmax (S.toLinearMap.comp U) (S b) hcomp
    rw [LinearMap.det_comp, abs_mul] at hle
    have hSpos : 0 < |LinearMap.det (S : E →ₗ[ℝ] E)| := abs_pos.mpr S.isUnit_det'.ne_zero
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hle) hSpos

/-- A set `K ⊆ E` is in **Löwner's position** if `K ⊆ closedBall 0 1` and the unit closed ball
minimizes `|det T|` among all enclosing affine ellipsoids `K ⊆ c + T(closedBall 0 1)`. -/
@[expose]
def IsLoewnerPosition (K : Set E) : Prop :=
  K ⊆ closedBall (0 : E) 1 ∧
    ∀ (T : E →ₗ[ℝ] E) (c : E),
      K ⊆ (fun x => T x + c) '' closedBall (0 : E) 1 → 1 ≤ |LinearMap.det T|

/-- **Existence of a minimal-volume enclosing ellipsoid (Löwner ellipsoid):**
every convex body `K : ConvexBody E` with nonempty interior admits an invertible linear map
`T : E ≃ₗ[ℝ] E` and center `c ∈ E` such that `K ⊆ c + T(B₁)` minimizes `|det S|` among all
enclosing affine ellipsoids `K ⊆ b + S(B₁)`. -/
theorem exists_min_det_enclosing_ellipsoid [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ (T : E ≃ₗ[ℝ] E) (c : E),
      (K : Set E) ⊆ (fun x => T x + c) '' closedBall (0 : E) 1 ∧
      ∀ (S : E →ₗ[ℝ] E) (b : E),
        (K : Set E) ⊆ (fun x => S x + b) '' closedBall (0 : E) 1 →
          |LinearMap.det (T : E →ₗ[ℝ] E)| ≤ |LinearMap.det S| := by
  let F : Set ((E →L[ℝ] E) × E) :=
    {p | ∀ x ∈ (K : Set E), ‖p.1 x + p.2‖ ≤ 1}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ x ∈ (K : Set E),
        {p : (E →L[ℝ] E) × E | ‖p.1 x + p.2‖ ≤ 1} := by
      ext p; simp [F]
    rw [heq]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact (((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst).add
      continuous_snd).norm
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : closedBall x₀ r' ⊆ (K : Set E) := fun y hy =>
    hball (by
      rw [mem_ball]
      exact (mem_closedBall.mp hy).trans_lt (half_lt_self hr))
  have hF_bdd : Bornology.IsBounded F := by
    let Bnd : ℝ := max (2 / r') (1 + (2 / r') * ‖x₀‖)
    refine (Metric.isBounded_iff_subset_closedBall (0 : (E →L[ℝ] E) × E)).mpr ⟨Bnd,
      fun p hp => ?_⟩
    have hx₀_mem : x₀ ∈ (K : Set E) := hcb_sub (mem_closedBall_self hr'.le)
    have h0 : ‖p.1 x₀ + p.2‖ ≤ 1 := hp x₀ hx₀_mem
    have hop : ‖p.1‖ ≤ 2 / r' := by
      refine ContinuousLinearMap.opNorm_le_bound p.1 (by positivity) fun v => ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let w : E := (r' / ‖v‖) • v
        have hw_mem : x₀ + w ∈ (K : Set E) := hcb_sub (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr' hvn),
            div_mul_cancel₀ _ hvn.ne'])
        have h1 : ‖p.1 (x₀ + w) + p.2‖ ≤ 1 := hp (x₀ + w) hw_mem
        have hpw : ‖p.1 w‖ ≤ 2 := by
          have hsub : p.1 w = (p.1 (x₀ + w) + p.2) - (p.1 x₀ + p.2) := by
            rw [map_add]; abel
          rw [hsub]
          calc
            ‖(p.1 (x₀ + w) + p.2) - (p.1 x₀ + p.2)‖
              ≤ ‖p.1 (x₀ + w) + p.2‖ + ‖p.1 x₀ + p.2‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add h1 h0
            _ = 2 := by norm_num
        have hscale : ‖p.1 w‖ = (r' / ‖v‖) * ‖p.1 v‖ := by
          dsimp only [w]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr' hvn)]
        rw [hscale] at hpw
        have hmul : r' * ‖p.1 v‖ ≤ 2 * ‖v‖ := by
          have := mul_le_mul_of_nonneg_right hpw hvn.le
          rwa [mul_comm (r' / ‖v‖) ‖p.1 v‖, mul_assoc, div_mul_cancel₀ _ hvn.ne',
            mul_comm ‖p.1 v‖ r'] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ hr']
        linarith
    have hb : ‖p.2‖ ≤ 1 + (2 / r') * ‖x₀‖ := by
      have hsub : p.2 = (p.1 x₀ + p.2) - p.1 x₀ := by abel
      rw [hsub]
      calc
        ‖(p.1 x₀ + p.2) - p.1 x₀‖ ≤ ‖p.1 x₀ + p.2‖ + ‖p.1 x₀‖ := norm_sub_le _ _
        _ ≤ 1 + ‖p.1‖ * ‖x₀‖ := add_le_add h0 (p.1.le_opNorm x₀)
        _ ≤ 1 + (2 / r') * ‖x₀‖ := by gcongr
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hop.trans (le_max_left _ _)) (hb.trans (le_max_right _ _))
  have hF_compact : IsCompact F := Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd
  obtain ⟨R₀, hKR₀⟩ := K.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp₀_mem : ((R⁻¹ • ContinuousLinearMap.id ℝ E), (0 : E)) ∈ F := by
    intro x hx
    simp only [smul_apply, ContinuousLinearMap.id_apply, add_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    have hxR : ‖x‖ ≤ R := (mem_closedBall_zero_iff.mp (hKR₀ hx)).trans (le_max_left _ _)
    rw [inv_mul_le_iff₀ hR_pos, mul_one]
    exact hxR
  let obj : (E →L[ℝ] E) × E → ℝ := fun p => |LinearMap.det (p.1 : E →ₗ[ℝ] E)|
  have hobj_cont : Continuous obj := continuous_abs.comp (continuous_det_clm.comp continuous_fst)
  obtain ⟨⟨A₀, b₀⟩, hp_mem, hp_max⟩ := hF_compact.exists_isMaxOn ⟨_, hp₀_mem⟩ hobj_cont.continuousOn
  have hdet_pos : 0 < |LinearMap.det (A₀ : E →ₗ[ℝ] E)| := by
    have h0 : |LinearMap.det ((R⁻¹ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| ≤
        |LinearMap.det (A₀ : E →ₗ[ℝ] E)| := hp_max hp₀_mem
    have hval : LinearMap.det ((R⁻¹ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        R⁻¹ ^ Module.finrank ℝ E := by
      change LinearMap.det (R⁻¹ • (LinearMap.id : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [hval, abs_of_pos (pow_pos (inv_pos.mpr hR_pos) _)] at h0
    exact lt_of_lt_of_le (pow_pos (inv_pos.mpr hR_pos) _) h0
  have hdet_ne : LinearMap.det (A₀ : E →ₗ[ℝ] E) ≠ 0 := abs_pos.mp hdet_pos
  let Aeq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero (A₀ : E →ₗ[ℝ] E) hdet_ne
  let T : E ≃ₗ[ℝ] E := Aeq.symm
  let c : E := -Aeq.symm b₀
  refine ⟨T, c, ?_, fun S b hSb => ?_⟩
  · intro x hx
    refine ⟨Aeq x + b₀, mem_closedBall_zero_iff.mpr (hp_mem x hx), ?_⟩
    dsimp only [T, c]
    rw [map_add, Aeq.symm_apply_apply]
    abel
  · have hS_surj : Function.Surjective S := by
      intro z
      by_cases hz : z = 0
      · exact ⟨0, by rw [hz, map_zero]⟩
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        set s : ℝ := r' / ‖z‖
        have hs : 0 < s := div_pos hr' hzn
        have h1 : x₀ ∈ (K : Set E) := hcb_sub (mem_closedBall_self hr'.le)
        have h2 : x₀ + s • z ∈ (K : Set E) := hcb_sub (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs]
          dsimp only [s]; rw [div_mul_cancel₀ _ hzn.ne'])
        rcases hSb h1 with ⟨y₁, _, hy₁⟩
        rcases hSb h2 with ⟨y₂, _, hy₂⟩
        refine ⟨s⁻¹ • (y₂ - y₁), ?_⟩
        have hdiff : S y₂ - S y₁ = s • z := by
          dsimp only at hy₁ hy₂
          have : (S y₂ + b) - (S y₁ + b) = (x₀ + s • z) - x₀ := by rw [hy₁, hy₂]
          simpa using this
        rw [map_smul, map_sub, hdiff, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    let Seq : E ≃ₗ[ℝ] E :=
      LinearEquiv.ofBijective S ⟨LinearMap.injective_iff_surjective.mpr hS_surj, hS_surj⟩
    have hSeq_mem : (Seq.symm.toLinearMap.toContinuousLinearMap, -Seq.symm b) ∈ F := by
      intro x hx
      rcases hSb hx with ⟨y, hy, hyx⟩
      have heq : Seq.symm x + (-Seq.symm b) = y := by
        have h1 : Seq.symm (S y + b) = Seq.symm x := congrArg Seq.symm hyx
        rw [map_add] at h1
        have h2 : Seq.symm (S y) = y := Seq.symm_apply_apply y
        rw [h2] at h1
        rw [← h1]; abel
      change ‖Seq.symm x + (-Seq.symm b)‖ ≤ 1
      rw [heq]
      exact mem_closedBall_zero_iff.mp hy
    have hle := hp_max hSeq_mem
    have hSeq_det : |LinearMap.det (Seq.symm : E →ₗ[ℝ] E)| = |LinearMap.det S|⁻¹ := by
      rw [LinearEquiv.det_coe_symm, abs_inv]; rfl
    have hA_det : |LinearMap.det (A₀ : E →ₗ[ℝ] E)| = |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ := by
      change |LinearMap.det (Aeq : E →ₗ[ℝ] E)| = |LinearMap.det (Aeq.symm : E →ₗ[ℝ] E)|⁻¹
      rw [LinearEquiv.det_coe_symm, abs_inv, inv_inv]
    change |LinearMap.det (Seq.symm : E →ₗ[ℝ] E)| ≤ |LinearMap.det (A₀ : E →ₗ[ℝ] E)| at hle
    rw [hSeq_det, hA_det] at hle
    have hTpos : 0 < |LinearMap.det (T : E →ₗ[ℝ] E)| := abs_pos.mpr T.isUnit_det'.ne_zero
    have hSpos : 0 < |LinearMap.det S| := abs_pos.mpr (Seq.isUnit_det'.ne_zero)
    exact (inv_le_inv₀ hSpos hTpos).mp hle

/-- Every convex body `K` with nonempty interior has an affine image `A '' K` in Löwner's
position. -/
theorem exists_affineEquiv_isLoewnerPosition [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E, IsLoewnerPosition (A '' (K : Set E)) := by
  obtain ⟨T, c, hTc, hmin⟩ := exists_min_det_enclosing_ellipsoid K hint
  let B : E ≃ᵃ[ℝ] E := (T.toAffineEquiv).trans (AffineEquiv.vaddConst ℝ c)
  let A : E ≃ᵃ[ℝ] E := B.symm
  have hB_apply : ∀ x : E, B x = T x + c := fun x => by
    simp [B, vadd_eq_add, add_comm]
  refine ⟨A, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    rcases hTc hk with ⟨x, hx, hxk⟩
    have hAk : A k = x := by
      dsimp only [A]
      rw [← hxk]; change B.symm (T x + c) = x; rw [← hB_apply, B.symm_apply_apply]
    rwa [hAk]
  · intro S b hSb
    have hcomp : (K : Set E) ⊆
        (fun x => (T.toLinearMap.comp S) x + (T b + c)) '' closedBall (0 : E) 1 := by
      intro k hk
      rcases hSb ⟨k, hk, rfl⟩ with ⟨x, hx, hxk⟩
      refine ⟨x, hx, ?_⟩
      have hk_eq : k = B (S x + b) := by
        have := congrArg B hxk
        simpa [A] using this.symm
      rw [hB_apply, map_add] at hk_eq
      change T (S x) + (T b + c) = k
      rw [← add_assoc, ← hk_eq]
    have hle := hmin (T.toLinearMap.comp S) (T b + c) hcomp
    rw [LinearMap.det_comp, abs_mul] at hle
    have hTpos : 0 < |LinearMap.det (T : E →ₗ[ℝ] E)| := abs_pos.mpr T.isUnit_det'.ne_zero
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hle) hTpos

end JohnPosition

end

end ConvexGeom
